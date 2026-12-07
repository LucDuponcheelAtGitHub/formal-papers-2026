module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitendra Prajapati, "A counterexample to
   the Etzion-Silberstein conjecture", arXiv:2608.08478 (v2), https://arxiv.org/abs/2608.08478v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08478.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Reduction to the Kernel-Lift Problem, Duality, and Rank-Two Filter

This module formalizes Sections 3--5 of the paper:

* **Lemma 2** (`exists_code_diagramE_12_3_iff_kernelLift`): a binary `[\mathcal{E}, 12, 3]` code
  exists if and only if some binary `[4 × 4, 12, 2]` MRD code admits a kernel-lift pair `(K, R)`.
* **Left--right invariance** (`hasKernelLift_of_lrEquiv`, `lrEquiv_delsarteDual`,
  `hasKernelLift_delsarteDual_of_lrEquiv`): the kernel-lift property is preserved by left--right
  equivalence, and left--right equivalence commutes with Delsarte duality.
* **Lemma 3** (`isSpreadCode4_delsarteDual`): the Delsarte dual of a binary `[4 × 4, 12, 2]` MRD
  code is a `[4 × 4, 4, 4]` spread code.
* **Lemma 4 and Dual Rank-3 Criterion** (`finrank_inter_killSubspace_eq_two`, `rankTwoCount_eq_105`,
  `rank_ge_three_of_mem_delsarteDual_of_kernelLift`): any kernel-lift triple `(U, K, R)` has
  `finrank (K ⊓ killSubspace U N) = 2` for every 2-dimensional subspace `N ≤ \mathbb{F}_2^4`,
  exactly `105` rank-2 matrices in `K`, and minimum nonzero rank at least `3` in `K^\perp`.

All proofs use standard Lean axioms only.

## Main declarations

* `Papers.arxiv_2608_08478.exists_code_diagramE_12_3_iff_kernelLift`: Lemma 2.
* `Papers.arxiv_2608_08478.hasKernelLift_of_lrEquiv`,
  `Papers.arxiv_2608_08478.lrEquiv_delsarteDual`,
  `Papers.arxiv_2608_08478.hasKernelLift_delsarteDual_of_lrEquiv`: left--right invariance.
* `Papers.arxiv_2608_08478.isSpreadCode4_delsarteDual`: Lemma 3.
* `Papers.arxiv_2608_08478.mem_rowSpace_iff_forall_ker`,
  `Papers.arxiv_2608_08478.not_mem_rowSpace_iff_exists_ker`: row-space duality characterization.
* `Papers.arxiv_2608_08478.killSubspace`, `Papers.arxiv_2608_08478.rankTwoCount`,
  `Papers.arxiv_2608_08478.finrank_inter_killSubspace_eq_two`,
  `Papers.arxiv_2608_08478.rankTwoCount_eq_105`: Lemma 4.
* `Papers.arxiv_2608_08478.rank_ge_three_of_mem_delsarteDual_of_kernelLift`: dual rank-`≥ 3`
  criterion for `K^\perp`.

## Source correspondence

* `main.tex` (`arXiv:2608.08478v2`):
  Section 3 (lines 134--178), Section 4 (lines 180--205), Section 5 (lines 236--292).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2608_08478

/-! ### 1. Row-Space and Rank Helpers -/

private lemma range_transpose_mulVecLin {F : Type*} [Field F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    LinearMap.range Aᵀ.mulVecLin = rowSpace A := by
  rw [rowSpace_def]
  apply SetLike.ext
  intro w
  rw [LinearMap.mem_range, show Set.range A = Set.range (fun i : Fin m ↦ A i) from rfl,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v, ?_⟩
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]
  · rintro ⟨v, rfl⟩
    refine ⟨v, ?_⟩
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]

/-- The rank of a matrix equals the dimension of its row space. -/
theorem rank_eq_finrank_rowSpace {F : Type*} [Field F] {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    A.rank = Module.finrank F (rowSpace A) := by
  rw [← Matrix.rank_transpose, Matrix.rank, range_transpose_mulVecLin]

private lemma finrank_map_of_inj {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {f : V →ₗ[F] W} (hf : Function.Injective f) (S : Submodule F V) :
    Module.finrank F (S.map f) = Module.finrank F S :=
  (Submodule.equivMapOfInjective f hf S).symm.finrank_eq

private lemma finrank_sup_span_singleton_of_mem {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (S : Submodule F V) {v : V} (hv : v ∈ S) :
    Module.finrank F ↥(Submodule.span F {v} ⊔ S) = Module.finrank F S := by
  have hle : Submodule.span F {v} ≤ S :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  rw [sup_eq_right.mpr hle]

private lemma finrank_sup_span_singleton_of_not_mem {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] (S : Submodule F V) {v : V} (hv : v ∉ S) :
    Module.finrank F ↥(Submodule.span F {v} ⊔ S) = Module.finrank F S + 1 := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ S.zero_mem)
  have hinf : Submodule.span F {v} ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx.1 with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso
      have : v ∈ S := by
        have := S.smul_mem c⁻¹ hx.2
        simpa [inv_smul_smul₀ hc] using this
      exact hv this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {v}) S
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hsum
  omega

private lemma finrank_span_singleton_le_one {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (v : V) : Module.finrank F (Submodule.span F {v}) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv
    rw [Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
    exact Nat.zero_le 1
  · rw [finrank_span_singleton hv]

private lemma rank_add_finrank_ker_eq {F : Type*} [Field F] {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) F) :
    M.rank + Module.finrank F (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank]
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  simpa [Module.finrank_fin_fun] using h

private lemma rank_eq_card_of_isUnit_det {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hA : IsUnit A.det) : A.rank = n := by
  have hker : LinearMap.ker A.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have h0 : A⁻¹.mulVec (A.mulVec v) = 0 := by rw [hv, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec] at h0
    exact h0
  have h := rank_add_finrank_ker_eq A
  rw [hker, finrank_bot, add_zero] at h
  exact h

private lemma exists_ne_zero_mulVec_eq_zero_of_not_isUnit_det {F : Type*} [Field F] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) F} (hA : ¬ IsUnit A.det) :
    ∃ v : Fin n → F, v ≠ 0 ∧ A.mulVec v = 0 := by
  have hker : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro hbot
    apply hA
    have hinj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp hbot
    have hbij : Function.Bijective A.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let e : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.ofBijective A.mulVecLin hbij
    let B : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix' e.symm.toLinearMap
    have hmul : A * B = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have hB : Matrix.toLin' B = e.symm.toLinearMap := Matrix.toLin'_toMatrix' _
      have h1 : Matrix.toLin' A ((Matrix.toLin' B) v) = v := by
        rw [hB]
        exact e.apply_symm_apply v
      simpa [Matrix.toLin'_mul, Matrix.toLin'_one] using h1
    exact isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨v, hv0, by simpa [LinearMap.mem_ker] using hv⟩

/-! ### 2. Block Decomposition and Lemma 2 (`lem:reduction`) -/

private def blockM : Matrix (Fin 5) (Fin 6) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2)
    where
  toFun A i j := A i.succ ⟨j.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma blockM_apply (A : Matrix (Fin 5) (Fin 6) (ZMod 2)) (i j : Fin 4) :
    blockM A i j = A i.succ ⟨j.val, by omega⟩ := rfl

private def blockR : Matrix (Fin 5) (Fin 6) (ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun A j := A 0 ⟨j.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma blockR_apply (A : Matrix (Fin 5) (Fin 6) (ZMod 2)) (j : Fin 4) :
    blockR A j = A 0 ⟨j.val, by omega⟩ := rfl

private def blockT : Matrix (Fin 5) (Fin 6) (ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun A j := A 0 ⟨j.val + 4, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma blockT_apply (A : Matrix (Fin 5) (Fin 6) (ZMod 2)) (j : Fin 2) :
    blockT A j = A 0 ⟨j.val + 4, by omega⟩ := rfl

private def ofBlock (r : Fin 4 → ZMod 2) (t : Fin 2 → ZMod 2)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of fun i j ↦
    if hi : i = 0 then
      if hj : j.val < 4 then r ⟨j.val, hj⟩ else t ⟨j.val - 4, by omega⟩
    else
      if hj : j.val < 4 then M ⟨i.val - 1, by omega⟩ ⟨j.val, hj⟩ else 0

private lemma ofBlock_add (r₁ r₂ : Fin 4 → ZMod 2) (t₁ t₂ : Fin 2 → ZMod 2)
    (M₁ M₂ : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    ofBlock (r₁ + r₂) (t₁ + t₂) (M₁ + M₂) = ofBlock r₁ t₁ M₁ + ofBlock r₂ t₂ M₂ := by
  ext i j
  simp only [ofBlock, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

private lemma ofBlock_smul (c : ZMod 2) (r : Fin 4 → ZMod 2) (t : Fin 2 → ZMod 2)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    ofBlock (c • r) (c • t) (c • M) = c • ofBlock r t M := by
  ext i j
  simp only [ofBlock, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma ofBlock_mem_diagramE (r : Fin 4 → ZMod 2) (t : Fin 2 → ZMod 2)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    ofBlock r t M ∈ diagramE.matrixSpace (ZMod 2) := by
  rw [RectFerrersDiagram.mem_matrixSpace_iff_colHeight]
  intro i j hij
  rw [colHeight_diagramE] at hij
  have h1 : 1 ≤ i.val ∧ 4 ≤ j.val := by
    fin_cases j <;> simp_all <;> omega
  have hi0 : i ≠ 0 := fun h ↦ by subst h; simp at h1
  have hj4 : ¬ j.val < 4 := by omega
  simp [ofBlock, hi0, hj4]

private lemma ofBlock_block_eq {A : Matrix (Fin 5) (Fin 6) (ZMod 2)}
    (hA : A ∈ diagramE.matrixSpace (ZMod 2)) :
    ofBlock (blockR A) (blockT A) (blockM A) = A := by
  rw [RectFerrersDiagram.mem_matrixSpace_iff_colHeight] at hA
  ext i j
  simp only [ofBlock, Matrix.of_apply]
  split_ifs with hi hj hj
  · subst hi; rw [blockR_apply]
  · subst hi
    rw [blockT_apply]
    have hj' : (⟨j.val - 4 + 4, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
    rw [hj']
  · rw [blockM_apply]
    have hi' : (⟨i.val - 1, by omega⟩ : Fin 4).succ = i := by
      have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
      exact Fin.ext (by dsimp; omega)
    have hj' : (⟨j.val, by omega⟩ : Fin 6) = j := Fin.ext rfl
    rw [hi', hj']
  · symm
    apply hA i j
    rw [colHeight_diagramE]
    have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
    fin_cases j <;> simp_all

private lemma blockM_ofBlock (r : Fin 4 → ZMod 2) (t : Fin 2 → ZMod 2)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) : blockM (ofBlock r t M) = M := by
  ext i j
  rw [blockM_apply]
  simp [ofBlock]

private def padRow : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2) where
  toFun v j := if h : j.val < 4 then v ⟨j.val, h⟩ else 0
  map_add' u v := by ext j; by_cases h : j.val < 4 <;> simp [h]
  map_smul' c v := by ext j; by_cases h : j.val < 4 <;> simp [h]

private lemma padRow_apply (v : Fin 4 → ZMod 2) (j : Fin 6) :
    padRow v j = if h : j.val < 4 then v ⟨j.val, h⟩ else 0 := rfl

private lemma padRow_injective : Function.Injective padRow := by
  intro u v huv
  ext j
  have h := congr_fun huv ⟨j.val, by omega⟩
  simpa [padRow_apply, j.isLt] using h

private def appendRow (r : Fin 4 → ZMod 2) (t : Fin 2 → ZMod 2) : Fin 6 → ZMod 2 :=
  fun j ↦ if h : j.val < 4 then r ⟨j.val, h⟩ else t ⟨j.val - 4, by omega⟩

private lemma rowSpace_ofBlock (r : Fin 4 → ZMod 2) (t : Fin 2 → ZMod 2)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    rowSpace (ofBlock r t M) =
      Submodule.span (ZMod 2) {appendRow r t} ⊔ (rowSpace M).map padRow := by
  rw [rowSpace_def, rowSpace_def, Submodule.map_span]
  have hset : Set.range (ofBlock r t M) =
      {appendRow r t} ∪ padRow '' Set.range M := by
    ext w
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = 0
      · left; subst hi; ext j; simp [ofBlock, appendRow]
      · right
        refine ⟨M ⟨i.val - 1, by omega⟩, ⟨⟨i.val - 1, by omega⟩, rfl⟩, ?_⟩
        ext j; simp [ofBlock, padRow_apply, hi]
    · rintro (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩)
      · exact ⟨0, by ext j; simp [ofBlock, appendRow]⟩
      · refine ⟨i.succ, ?_⟩
        ext j; simp [ofBlock, padRow_apply]
  rw [hset, Submodule.span_union]

private lemma appendRow_mem_map_padRow_iff (r : Fin 4 → ZMod 2) (t : Fin 2 → ZMod 2)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    appendRow r t ∈ (rowSpace M).map padRow ↔ t = 0 ∧ r ∈ rowSpace M := by
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨v, hv, hveq⟩
    have ht : t = 0 := by
      ext j
      have h := congr_fun hveq ⟨j.val + 4, by omega⟩
      have hnot : ¬ (j.val + 4 < 4) := by omega
      simp only [padRow_apply, appendRow, hnot, ↓reduceDIte] at h
      have hj : (⟨j.val + 4 - 4, by omega⟩ : Fin 2) = j := Fin.ext (by dsimp; omega)
      simpa [hj] using h.symm
    have hr : v = r := by
      ext j
      have h := congr_fun hveq ⟨j.val, by omega⟩
      simpa [padRow_apply, appendRow, j.isLt] using h
    exact ⟨ht, hr ▸ hv⟩
  · rintro ⟨rfl, hr⟩
    refine ⟨r, hr, ?_⟩
    ext j
    by_cases hj : j.val < 4 <;> simp [padRow_apply, appendRow, hj]

private lemma rank_ofBlock_le (r : Fin 4 → ZMod 2) (t : Fin 2 → ZMod 2)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    (ofBlock r t M).rank ≤ M.rank + 1 := by
  rw [rank_eq_finrank_rowSpace, rowSpace_ofBlock]
  by_cases hmem : appendRow r t ∈ (rowSpace M).map padRow
  · rw [finrank_sup_span_singleton_of_mem _ hmem, finrank_map_of_inj padRow_injective,
      ← rank_eq_finrank_rowSpace]
    omega
  · rw [finrank_sup_span_singleton_of_not_mem _ hmem, finrank_map_of_inj padRow_injective,
      ← rank_eq_finrank_rowSpace]

private lemma rank_ofBlock_ge (r : Fin 4 → ZMod 2) (t : Fin 2 → ZMod 2)
    (M : Matrix (Fin 4) (Fin 4) (ZMod 2)) :
    M.rank ≤ (ofBlock r t M).rank := by
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, rowSpace_ofBlock,
    ← finrank_map_of_inj padRow_injective]
  exact Submodule.finrank_mono le_sup_right

private lemma rank_ofBlock_eq_of_mem {r : Fin 4 → ZMod 2} {t : Fin 2 → ZMod 2}
    {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (ht : t = 0) (hr : r ∈ rowSpace M) :
    (ofBlock r t M).rank = M.rank := by
  have hmem : appendRow r t ∈ (rowSpace M).map padRow :=
    (appendRow_mem_map_padRow_iff r t M).mpr ⟨ht, hr⟩
  rw [rank_eq_finrank_rowSpace, rowSpace_ofBlock, finrank_sup_span_singleton_of_mem _ hmem,
    finrank_map_of_inj padRow_injective, ← rank_eq_finrank_rowSpace]

private lemma rank_ofBlock_eq_succ_of_not {r : Fin 4 → ZMod 2} {t : Fin 2 → ZMod 2}
    {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (h : ¬ (t = 0 ∧ r ∈ rowSpace M)) :
    (ofBlock r t M).rank = M.rank + 1 := by
  have hnot : appendRow r t ∉ (rowSpace M).map padRow := fun hm ↦
    h ((appendRow_mem_map_padRow_iff r t M).mp hm)
  rw [rank_eq_finrank_rowSpace, rowSpace_ofBlock, finrank_sup_span_singleton_of_not_mem _ hnot,
    finrank_map_of_inj padRow_injective, ← rank_eq_finrank_rowSpace]

private def proj54 : Matrix (Fin 5) (Fin 6) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin 5) (Fin 4) (ZMod 2)
    where
  toFun A i j := A i ⟨j.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma proj54_apply (A : Matrix (Fin 5) (Fin 6) (ZMod 2)) (i : Fin 5) (j : Fin 4) :
    proj54 A i j = A i ⟨j.val, by omega⟩ := rfl

private lemma rank_proj54_of_tail_zero {A : Matrix (Fin 5) (Fin 6) (ZMod 2)}
    (hA : A ∈ diagramE.matrixSpace (ZMod 2)) (ht : blockT A = 0) :
    (proj54 A).rank = A.rank := by
  have hcol : ∀ i (j : Fin 6), 4 ≤ j.val → A i j = 0 := by
    intro i j hj
    by_cases hi : i = 0
    · subst hi
      have h := congr_fun ht ⟨j.val - 4, by omega⟩
      rw [blockT_apply, Pi.zero_apply] at h
      have hj' : (⟨j.val - 4 + 4, by omega⟩ : Fin 6) = j := Fin.ext (by dsimp; omega)
      rwa [hj'] at h
    · rw [RectFerrersDiagram.mem_matrixSpace_iff_colHeight] at hA
      apply hA i j
      rw [colHeight_diagramE]
      have hi1 : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
      fin_cases j <;> simp_all
  have hrow : rowSpace A = (rowSpace (proj54 A)).map padRow := by
    rw [rowSpace_def, rowSpace_def, Submodule.map_span]
    congr 1
    ext w
    simp only [Set.mem_image]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨proj54 A i, ⟨i, rfl⟩, ?_⟩
      ext j
      by_cases hj : j.val < 4
      · simp [padRow_apply, proj54_apply, hj]
      · simp [padRow_apply, hj, hcol i j (by omega)]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      ext j
      by_cases hj : j.val < 4
      · simp [padRow_apply, proj54_apply, hj]
      · simp [padRow_apply, hj, hcol i j (by omega)]
  rw [rank_eq_finrank_rowSpace, rank_eq_finrank_rowSpace, hrow,
    finrank_map_of_inj padRow_injective]

/-- **Lemma 2 (`lem:reduction`)**: A binary `[\mathcal{E}, 12, 3]` Ferrers-diagram code exists
if and only if there is a binary `[4 × 4, 12, 2]` MRD code admitting a kernel-lift pair `(K, R)`. -/
theorem exists_code_diagramE_12_3_iff_kernelLift :
    (∃ C : Submodule (ZMod 2) (Matrix (Fin 5) (Fin 6) (ZMod 2)),
      IsRectFerrersCode (ZMod 2) diagramE 12 3 C) ↔
    ∃ U, HasKernelLift U := by
  constructor
  · rintro ⟨C, hC⟩
    rw [isRectFerrersCode_iff] at hC
    rcases hC with ⟨hsub, hdim, hrank⟩
    let p : C →ₗ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2) := blockM.comp C.subtype
    have hp_inj : Function.Injective p := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      by_contra hx0
      have hAx0 : x.1 ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
      have h3 : 3 ≤ x.1.rank := hrank x.1 x.2 hAx0
      have hEq : ofBlock (blockR x.1) (blockT x.1) (blockM x.1) = x.1 :=
        ofBlock_block_eq (hsub x.2)
      have hM0 : blockM x.1 = 0 := hx
      have hr : x.1.rank ≤ 1 := by
        calc x.1.rank = (ofBlock (blockR x.1) (blockT x.1) (blockM x.1)).rank := by rw [hEq]
          _ ≤ (blockM x.1).rank + 1 := rank_ofBlock_le _ _ _
          _ = 1 := by rw [hM0, Matrix.rank_zero, zero_add]
      omega
    let U : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) := LinearMap.range p
    let e : C ≃ₗ[ZMod 2] U := LinearEquiv.ofInjective p hp_inj
    have hU_dim : Module.finrank (ZMod 2) U = 12 := by
      rw [← e.finrank_eq, hdim]
    have hU_rank : ∀ M ∈ U, M ≠ 0 → 2 ≤ M.rank := by
      intro M hM hM0
      rcases hM with ⟨x, rfl⟩
      have hx0 : x.1 ≠ 0 := fun h ↦ hM0 (by simp [p, h])
      have h3 : 3 ≤ x.1.rank := hrank x.1 x.2 hx0
      have hEq : ofBlock (blockR x.1) (blockT x.1) (blockM x.1) = x.1 :=
        ofBlock_block_eq (hsub x.2)
      have hle : x.1.rank ≤ (blockM x.1).rank + 1 := by
        rw [← hEq]; exact rank_ofBlock_le _ _ _
      change 2 ≤ (blockM x.1).rank
      omega
    have hU_mrd : IsBinaryMRD12 U := (isBinaryMRD12_iff U).mpr ⟨hU_dim, hU_rank⟩
    let rMap : U →ₗ[ZMod 2] (Fin 4 → ZMod 2) := (blockR.comp C.subtype).comp e.symm.toLinearMap
    let tMap : U →ₗ[ZMod 2] (Fin 2 → ZMod 2) := (blockT.comp C.subtype).comp e.symm.toLinearMap
    let Ksub : Submodule (ZMod 2) U := LinearMap.ker tMap
    let K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) := Ksub.map U.subtype
    have hK_le : K ≤ U := Submodule.map_subtype_le U Ksub
    have hK_dim_eq : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (LinearMap.ker tMap) :=
      finrank_map_of_inj U.subtype_injective Ksub
    have hK_ge : 10 ≤ Module.finrank (ZMod 2) K := by
      have hrn := LinearMap.finrank_range_add_finrank_ker tMap
      have hrg : Module.finrank (ZMod 2) (LinearMap.range tMap) ≤ 2 := by
        calc Module.finrank (ZMod 2) (LinearMap.range tMap)
            ≤ Module.finrank (ZMod 2) (Fin 2 → ZMod 2) := Submodule.finrank_le _
          _ = 2 := Module.finrank_fin_fun (ZMod 2)
      rw [hU_dim] at hrn
      rw [hK_dim_eq]
      omega
    have hK_le10 : Module.finrank (ZMod 2) K ≤ 10 := by
      let f : Ksub →ₗ[ZMod 2] Matrix (Fin 5) (Fin 4) (ZMod 2) :=
        (proj54.comp C.subtype).comp (e.symm.toLinearMap.comp Ksub.subtype)
      have hf_inj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro u hu
        rw [LinearMap.mem_ker] at hu
        let c : C := e.symm u.1
        have htc : blockT c.1 = 0 := u.2
        have hEq : ofBlock (blockR c.1) (blockT c.1) (blockM c.1) = c.1 :=
          ofBlock_block_eq (hsub c.2)
        have h54 : proj54 c.1 = 0 := hu
        have hc0 : c.1 = 0 := by
          ext i j
          by_cases hj : j.val < 4
          · have h := congr_fun (congr_fun h54 i) ⟨j.val, hj⟩
            rwa [proj54_apply] at h
          · rw [← hEq]; simp only [ofBlock, Matrix.of_apply, hj, ↓reduceDIte]
            split_ifs
            · exact congr_fun htc ⟨j.val - 4, by omega⟩
            · rfl
        have hc0' : c = 0 := Subtype.ext hc0
        have hu1 : u.1 = 0 := by
          have : e.symm u.1 = e.symm 0 := by simpa [c] using hc0'
          exact e.symm.injective this
        exact Subtype.ext hu1
      have hrg_rank : ∀ B ∈ LinearMap.range f, B ≠ 0 → 3 ≤ B.rank := by
        rintro _ ⟨u, rfl⟩ hne
        let c : C := e.symm u.1
        have htc : blockT c.1 = 0 := u.2
        have hc0 : c.1 ≠ 0 := fun h ↦ hne (by simp [f, c, h])
        have h3 : 3 ≤ c.1.rank := hrank c.1 c.2 hc0
        change 3 ≤ (proj54 c.1).rank
        rwa [rank_proj54_of_tail_zero (hsub c.2) htc]
      have hbound := RankMetric.finrank_le_max_mul_min_sub_of_forall_rank_ge
        (C := LinearMap.range f) (d := 3) (by omega) hrg_rank
      have hdim_f : Module.finrank (ZMod 2) (LinearMap.range f) =
          Module.finrank (ZMod 2) (LinearMap.ker tMap) :=
        (LinearEquiv.ofInjective f hf_inj).symm.finrank_eq
      rw [hK_dim_eq, ← hdim_f]
      simpa using hbound
    have hK_dim : Module.finrank (ZMod 2) K = 10 := le_antisymm hK_le10 hK_ge
    let inclKU : K →ₗ[ZMod 2] U := Submodule.inclusion hK_le
    let R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2) := rMap.comp inclKU
    refine ⟨U, ?_⟩
    rw [hasKernelLift_iff]
    refine ⟨K, R, ?_⟩
    rw [isKernelLiftTriple_iff]
    refine ⟨hU_mrd, hK_le, hK_dim, ?_⟩
    intro M hM2 hRmem
    have hMsub : (⟨M.1, hK_le M.2⟩ : U) ∈ Ksub := by
      rcases M.2 with ⟨u, hu, heq⟩
      have : (⟨M.1, hK_le M.2⟩ : U) = u := Subtype.ext heq.symm
      rwa [this]
    let c : C := e.symm ⟨M.1, hK_le M.2⟩
    have hMc : blockM c.1 = M.1 := by
      have h1 : e c = ⟨M.1, hK_le M.2⟩ := e.apply_symm_apply _
      exact congrArg Subtype.val h1
    have htc : blockT c.1 = 0 := hMsub
    have hrc : blockR c.1 = R M := rfl
    have hc0 : c.1 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hMc
      rw [← hMc, Matrix.rank_zero] at hM2
      omega
    have h3 : 3 ≤ c.1.rank := hrank c.1 c.2 hc0
    have hEq : ofBlock (blockR c.1) (blockT c.1) (blockM c.1) = c.1 :=
      ofBlock_block_eq (hsub c.2)
    have hrk : c.1.rank = M.1.rank := by
      rw [← hEq, htc, hrc, hMc]
      exact rank_ofBlock_eq_of_mem rfl hRmem
    omega
  · rintro ⟨U, hU⟩
    rw [hasKernelLift_iff] at hU
    rcases hU with ⟨K, R, hTriple⟩
    rw [isKernelLiftTriple_iff] at hTriple
    rcases hTriple with ⟨hU_mrd, hK_le, hK_dim, hR_avoid⟩
    rw [isBinaryMRD12_iff] at hU_mrd
    rcases hU_mrd with ⟨hU_dim, hU_rank⟩
    let Ksub : Submodule (ZMod 2) U := K.comap U.subtype
    have hKsub_map : Ksub.map U.subtype = K := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hK_le]
    have hKsub_dim : Module.finrank (ZMod 2) Ksub = 10 := by
      rw [← finrank_map_of_inj U.subtype_injective Ksub, hKsub_map, hK_dim]
    let eK : Ksub ≃ₗ[ZMod 2] K :=
      { toFun := fun u ↦ ⟨u.1.1, u.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun m ↦ ⟨⟨m.1, hK_le m.2⟩, m.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    obtain ⟨rMap, hrMap⟩ := LinearMap.exists_extend (R.comp eK.toLinearMap)
    have hquot_dim : Module.finrank (ZMod 2) (U ⧸ Ksub) = 2 := by
      have h := Submodule.finrank_quotient_add_finrank Ksub
      omega
    have hquot_equiv : Nonempty ((U ⧸ Ksub) ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)) := by
      refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
      rw [hquot_dim, Module.finrank_fin_fun]
    obtain ⟨qEquiv⟩ := hquot_equiv
    let tMap : U →ₗ[ZMod 2] (Fin 2 → ZMod 2) := qEquiv.toLinearMap.comp Ksub.mkQ
    have hker_t : LinearMap.ker tMap = Ksub := by
      rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
    let lift : U →ₗ[ZMod 2] Matrix (Fin 5) (Fin 6) (ZMod 2) :=
      { toFun := fun u ↦ ofBlock (rMap u) (tMap u) u.1
        map_add' := fun u v ↦ by simp [ofBlock_add]
        map_smul' := fun c u ↦ by simp [ofBlock_smul] }
    have hlift_inj : Function.Injective lift := by
      intro u v huv
      have hM : u.1 = v.1 := by
        have := congrArg blockM huv
        simpa [lift, blockM_ofBlock] using this
      exact Subtype.ext hM
    refine ⟨LinearMap.range lift, ?_⟩
    rw [isRectFerrersCode_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩
      exact ofBlock_mem_diagramE _ _ _
    · rw [(LinearEquiv.ofInjective lift hlift_inj).symm.finrank_eq, hU_dim]
    · rintro _ ⟨u, rfl⟩ hne
      have hu0 : u.1 ≠ 0 := fun h ↦ hne (by
        have : u = 0 := Subtype.ext h
        simp [this])
      have hge2 : 2 ≤ u.1.rank := hU_rank u.1 u.2 hu0
      change 3 ≤ (ofBlock (rMap u) (tMap u) u.1).rank
      by_cases h3 : 3 ≤ u.1.rank
      · exact h3.trans (rank_ofBlock_ge _ _ _)
      · have hu2 : u.1.rank = 2 := by omega
        by_cases hmem : u ∈ Ksub
        · have hr_eq : rMap u = R ⟨u.1, hmem⟩ := by
            have := LinearMap.congr_fun hrMap ⟨u, hmem⟩
            simpa [eK] using this
          have hnot : rMap u ∉ rowSpace u.1 := by
            rw [hr_eq]
            exact hR_avoid ⟨u.1, hmem⟩ hu2
          rw [rank_ofBlock_eq_succ_of_not (fun hc ↦ hnot hc.2)]
          omega
        · have htne : tMap u ≠ 0 := by
            intro h0; exact hmem (hker_t ▸ h0)
          rw [rank_ofBlock_eq_succ_of_not (fun hc ↦ htne hc.1)]
          omega

/-! ### 3. Left--Right Equivalence Invariance and Delsarte Duality -/

private lemma rank_mul_of_isUnit_left {F : Type*} [Field F] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) F) (M : Matrix (Fin n) (Fin n) F) :
    (A.1 * M).rank = M.rank := by
  have h1 : (A.1 * M).rank ≤ M.rank := Matrix.rank_mul_le_right A.1 M
  have h2 : M.rank ≤ (A.1 * M).rank := by
    have heq : A⁻¹.1 * (A.1 * M) = M := by simp [← Matrix.mul_assoc]
    simpa [heq] using Matrix.rank_mul_le_right A⁻¹.1 (A.1 * M)
  exact le_antisymm h1 h2

private lemma rank_mul_of_isUnit_right {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (B : Matrix.GeneralLinearGroup (Fin n) F) :
    (M * B.1).rank = M.rank := by
  have h1 : (M * B.1).rank ≤ M.rank := Matrix.rank_mul_le_left M B.1
  have h2 : M.rank ≤ (M * B.1).rank := by
    have heq : (M * B.1) * B⁻¹.1 = M := by simp [Matrix.mul_assoc]
    simpa [heq] using Matrix.rank_mul_le_left (M * B.1) B⁻¹.1
  exact le_antisymm h1 h2

private lemma rank_lrAction {F : Type*} [Field F] {n : ℕ}
    (A B : Matrix.GeneralLinearGroup (Fin n) F) (M : Matrix (Fin n) (Fin n) F) :
    (lrAction A B M).rank = M.rank := by
  rw [lrAction_apply, rank_mul_of_isUnit_right, rank_mul_of_isUnit_left]

private lemma rowSpace_mul_left_le {F : Type*} [Field F] {n : ℕ}
    (A M : Matrix (Fin n) (Fin n) F) :
    rowSpace (A * M) ≤ rowSpace M := by
  rw [rowSpace_def, rowSpace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hrow : (A * M) i = ∑ k : Fin n, A i k • M k := by
    ext j; simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hrow]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

private lemma rowSpace_mul_left_eq {F : Type*} [Field F] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) F) (M : Matrix (Fin n) (Fin n) F) :
    rowSpace (A.1 * M) = rowSpace M := by
  apply le_antisymm (rowSpace_mul_left_le A.1 M)
  have heq : A⁻¹.1 * (A.1 * M) = M := by simp [← Matrix.mul_assoc]
  simpa [heq] using rowSpace_mul_left_le A⁻¹.1 (A.1 * M)

private lemma rowSpace_mul_right {F : Type*} [Field F] {n : ℕ}
    (M B : Matrix (Fin n) (Fin n) F) :
    rowSpace (M * B) = (rowSpace M).map Bᵀ.mulVecLin := by
  rw [rowSpace_def, rowSpace_def, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨M i, ⟨i, rfl⟩, ?_⟩
    ext j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    ext j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

private def glTranspose {F : Type*} [Field F] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) F) : Matrix.GeneralLinearGroup (Fin n) F where
  val := A.1ᵀ
  inv := A⁻¹.1ᵀ
  val_inv := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]

private lemma mulVecLin_transpose_injective {F : Type*} [Field F] {n : ℕ}
    (B : Matrix.GeneralLinearGroup (Fin n) F) :
    Function.Injective B.1ᵀ.mulVecLin := by
  intro u v huv
  have h : (glTranspose B)⁻¹.1.mulVec (B.1ᵀ.mulVec u) =
      (glTranspose B)⁻¹.1.mulVec (B.1ᵀ.mulVec v) := congrArg _ huv
  have h1 : (glTranspose B)⁻¹.1 * B.1ᵀ = 1 := Units.inv_mul (glTranspose B)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.one_mulVec] at h
  exact h

/-- Left--right equivalence preserves the existence of a kernel-lift pair. -/
theorem hasKernelLift_of_lrEquiv
    {U₁ U₂ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    (h : LREquiv U₁ U₂) (h1 : HasKernelLift U₁) : HasKernelLift U₂ := by
  rw [lrEquiv_iff] at h
  rcases h with ⟨A, B, rfl⟩
  rw [hasKernelLift_iff] at h1 ⊢
  rcases h1 with ⟨K₁, R₁, hTriple⟩
  rw [isKernelLiftTriple_iff] at hTriple
  rcases hTriple with ⟨hU₁_mrd, hK₁_le, hK₁_dim, hR₁_avoid⟩
  rw [isBinaryMRD12_iff] at hU₁_mrd
  rcases hU₁_mrd with ⟨hU₁_dim, hU₁_rank⟩
  let K₂ := K₁.map (lrAction A B).toLinearMap
  have hK₂_le : K₂ ≤ U₁.map (lrAction A B).toLinearMap := Submodule.map_mono hK₁_le
  have hK₂_dim : Module.finrank (ZMod 2) K₂ = 10 := by
    rw [LinearEquiv.finrank_map_eq, hK₁_dim]
  have hU₂_mrd : IsBinaryMRD12 (U₁.map (lrAction A B).toLinearMap) := by
    rw [isBinaryMRD12_iff]
    refine ⟨by rw [LinearEquiv.finrank_map_eq, hU₁_dim], ?_⟩
    rintro _ ⟨M, hM, rfl⟩ hne
    have hM0 : M ≠ 0 := fun h ↦ hne (by simp [h])
    change 2 ≤ (lrAction A B M).rank
    rw [rank_lrAction]
    exact hU₁_rank M hM hM0
  let invK : K₂ →ₗ[ZMod 2] K₁ :=
    { toFun := fun x ↦ ⟨(lrAction A B).symm x.1, by
        rcases x.2 with ⟨M, hM, hEq⟩
        have : (lrAction A B).symm x.1 = M := by
          rw [← hEq]; exact (lrAction A B).symm_apply_apply M
        rwa [this]⟩
      map_add' := fun _ _ ↦ Subtype.ext ((lrAction A B).symm.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext ((lrAction A B).symm.map_smul _ _) }
  let R₂ : K₂ →ₗ[ZMod 2] (Fin 4 → ZMod 2) := (B.1ᵀ.mulVecLin.comp R₁).comp invK
  refine ⟨K₂, R₂, ?_⟩
  rw [isKernelLiftTriple_iff]
  refine ⟨hU₂_mrd, hK₂_le, hK₂_dim, ?_⟩
  intro x hx2 hmem
  let M : K₁ := invK x
  have hxEq : x.1 = lrAction A B M.1 := ((lrAction A B).apply_symm_apply x.1).symm
  have hM2 : M.1.rank = 2 := by
    rw [hxEq, rank_lrAction] at hx2; exact hx2
  rw [hxEq, lrAction_apply, rowSpace_mul_right, rowSpace_mul_left_eq] at hmem
  rcases hmem with ⟨v, hv, hveq⟩
  have hEqv : v = R₁ M := mulVecLin_transpose_injective B hveq
  exact hR₁_avoid M hM2 (hEqv ▸ hv)

private lemma traceInner_lrAction {F : Type*} [Field F] {n : ℕ}
    (A B : Matrix.GeneralLinearGroup (Fin n) F) (M N : Matrix (Fin n) (Fin n) F) :
    RankMetric.traceInner (A.1 * M * B.1) N =
      RankMetric.traceInner M (A.1ᵀ * N * B.1ᵀ) := by
  rw [RankMetric.traceInner_def, RankMetric.traceInner_def]
  have htr : (A.1ᵀ * N * B.1ᵀ)ᵀ = B.1 * Nᵀ * A.1 := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [htr]
  calc (A.1 * M * B.1 * Nᵀ).trace
      = (A.1 * (M * B.1 * Nᵀ)).trace := by simp [Matrix.mul_assoc]
    _ = ((M * B.1 * Nᵀ) * A.1).trace := Matrix.trace_mul_comm _ _
    _ = (M * (B.1 * Nᵀ * A.1)).trace := by simp [Matrix.mul_assoc]

/-- Left--right equivalence is preserved under Delsarte duality. -/
theorem lrEquiv_delsarteDual
    {S₁ S₂ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    (h : LREquiv S₁ S₂) :
    LREquiv (RankMetric.delsarteDual S₁) (RankMetric.delsarteDual S₂) := by
  rw [lrEquiv_iff] at h ⊢
  rcases h with ⟨A, B, rfl⟩
  let A' := (glTranspose A)⁻¹
  let B' := (glTranspose B)⁻¹
  refine ⟨A', B', ?_⟩
  ext N
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, lrAction_apply,
    RankMetric.mem_delsarteDual_iff]
  constructor
  · rintro ⟨K, hK, rfl⟩ _ ⟨M, hM, rfl⟩
    rw [traceInner_lrAction]
    have hA' : A.1ᵀ * A'.1 = 1 := Units.mul_inv (glTranspose A)
    have hB' : B'.1 * B.1ᵀ = 1 := Units.inv_mul (glTranspose B)
    have hsimp : A.1ᵀ * (A'.1 * K * B'.1) * B.1ᵀ = K := by
      calc A.1ᵀ * (A'.1 * K * B'.1) * B.1ᵀ
          = (A.1ᵀ * A'.1) * K * (B'.1 * B.1ᵀ) := by simp [Matrix.mul_assoc]
        _ = K := by rw [hA', hB']; simp
    rw [hsimp]
    exact hK M hM
  · intro hN
    refine ⟨A.1ᵀ * N * B.1ᵀ, ?_, ?_⟩
    · intro M hM
      rw [← traceInner_lrAction]
      exact hN _ ⟨M, hM, rfl⟩
    · have hA' : A'.1 * A.1ᵀ = 1 := Units.inv_mul (glTranspose A)
      have hB' : B.1ᵀ * B'.1 = 1 := Units.mul_inv (glTranspose B)
      calc A'.1 * (A.1ᵀ * N * B.1ᵀ) * B'.1
          = (A'.1 * A.1ᵀ) * N * (B.1ᵀ * B'.1) := by simp [Matrix.mul_assoc]
        _ = N := by rw [hA', hB']; simp

/-- Left--right equivalence of spread codes preserves the kernel-lift property of their Delsarte
duals. -/
theorem hasKernelLift_delsarteDual_of_lrEquiv
    {S₁ S₂ : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    (h : LREquiv S₁ S₂) (h1 : HasKernelLift (RankMetric.delsarteDual S₁)) :
    HasKernelLift (RankMetric.delsarteDual S₂) :=
  hasKernelLift_of_lrEquiv (lrEquiv_delsarteDual h) h1

/-! ### 4. Lemma 3 (`lem:dual`): Delsarte Dual of a `[4 × 4, 12, 2]` MRD Code -/

private def rankOneMap (x : Fin 4 → ZMod 2) :
    (Fin 4 → ZMod 2) →ₗ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2) where
  toFun y := Matrix.vecMulVec x y
  map_add' y₁ y₂ := by ext i j; simp [Matrix.vecMulVec_apply, mul_add]
  map_smul' c y := by ext i j; simp [Matrix.vecMulVec_apply]; ring

private lemma rankOneMap_injective {x : Fin 4 → ZMod 2} (hx : x ≠ 0) :
    Function.Injective (rankOneMap x) := by
  have ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  intro y₁ y₂ hy
  ext j
  have hij := congr_fun (congr_fun hy i₀) j
  simp only [rankOneMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.vecMulVec_apply] at hij
  exact mul_left_cancel₀ hi₀ hij

private lemma rank_vecMulVec_le_one (x y : Fin 4 → ZMod 2) :
    (Matrix.vecMulVec x y).rank ≤ 1 := by
  rw [rank_eq_finrank_rowSpace]
  have hle : rowSpace (Matrix.vecMulVec x y) ≤ Submodule.span (ZMod 2) {y} := by
    rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hrow : Matrix.vecMulVec x y i = x i • y := by
      ext j; simp [Matrix.vecMulVec_apply]
    rw [hrow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  exact (Submodule.finrank_mono hle).trans (finrank_span_singleton_le_one y)

/-- **Lemma 3 (`lem:dual`)**: The Delsarte dual of a binary `[4 × 4, 12, 2]` MRD code is a
binary `[4 × 4, 4, 4]` spread code. -/
theorem isSpreadCode4_delsarteDual
    {U : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    (hU : IsBinaryMRD12 U) : IsSpreadCode4 (RankMetric.delsarteDual U) := by
  rw [isBinaryMRD12_iff] at hU
  rcases hU with ⟨hU_dim, hU_rank⟩
  rw [isSpreadCode4_iff]
  refine ⟨?_, ?_⟩
  · rw [RankMetric.finrank_delsarteDual, hU_dim]; norm_num
  · intro A hA hA0
    by_contra hnot
    have hnotT : ¬ IsUnit Aᵀ.det := by simpa [Matrix.det_transpose] using hnot
    obtain ⟨x, hx0, hxA⟩ := exists_ne_zero_mulVec_eq_zero_of_not_isUnit_det hnotT
    let W : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
      LinearMap.range (rankOneMap x)
    have hW_dim : Module.finrank (ZMod 2) W = 4 := by
      rw [(LinearEquiv.ofInjective (rankOneMap x) (rankOneMap_injective hx0)).symm.finrank_eq,
        Module.finrank_fin_fun]
    let H : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
      RankMetric.delsarteDual (Submodule.span (ZMod 2) {A})
    have hH_dim : Module.finrank (ZMod 2) H = 15 := by
      rw [RankMetric.finrank_delsarteDual, finrank_span_singleton hA0]; norm_num
    have hU_le : U ≤ H := by
      intro M hM
      rw [RankMetric.mem_delsarteDual_iff]
      intro X hX
      rcases Submodule.mem_span_singleton.mp hX with ⟨c, rfl⟩
      have h0 : RankMetric.traceInner M A = 0 :=
        (RankMetric.mem_delsarteDual_iff.mp hA) M hM
      rw [RankMetric.traceInner_eq_sum] at h0 ⊢
      have : ∑ i : Fin 4, ∑ j : Fin 4, (c • A) i j * M i j =
          c * ∑ i : Fin 4, ∑ j : Fin 4, M i j * A i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [mul_comm, mul_left_comm]
      rw [this, h0, mul_zero]
    have hW_le : W ≤ H := by
      rintro _ ⟨y, rfl⟩
      rw [RankMetric.mem_delsarteDual_iff]
      intro X hX
      rcases Submodule.mem_span_singleton.mp hX with ⟨c, rfl⟩
      rw [RankMetric.traceInner_eq_sum]
      have h0 : ∑ i : Fin 4, ∑ j : Fin 4, A i j * (rankOneMap x y i j) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hcol : ∑ i : Fin 4, A i j * (x i * y j) =
            y j * (Aᵀ.mulVec x j) := by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        simp [rankOneMap, Matrix.vecMulVec_apply, hcol, hxA]
      have : ∑ i : Fin 4, ∑ j : Fin 4, (c • A) i j * (rankOneMap x y i j) =
          c * ∑ i : Fin 4, ∑ j : Fin 4, A i j * (rankOneMap x y i j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [mul_assoc]
      rw [this, h0, mul_zero]
    have hsup_le : Module.finrank (ZMod 2) ↥(U ⊔ W) ≤ 15 :=
      (Submodule.finrank_mono (sup_le hU_le hW_le)).trans_eq hH_dim
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hU_dim, hW_dim] at hsum
    have hinf_pos : 0 < Module.finrank (ZMod 2) ↥(U ⊓ W) := by omega
    have hinf_ne : U ⊓ W ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hinf_pos; omega
    obtain ⟨M, hM, hM0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    have hge2 : 2 ≤ M.rank := hU_rank M hM.1 hM0
    rcases hM.2 with ⟨y, rfl⟩
    have hle1 : (rankOneMap x y).rank ≤ 1 := rank_vecMulVec_le_one x y
    omega

/-! ### 5. Row-Space / Right-Nullspace Duality (Equation `\eqref{eq:constraint}`) -/

private def dotPerp (S : Submodule (ZMod 2) (Fin 4 → ZMod 2)) :
    Submodule (ZMod 2) (Fin 4 → ZMod 2) where
  carrier := {y | ∀ v ∈ S, dotProduct y v = 0}
  add_mem' := fun ha hb v hv ↦ by simp [add_dotProduct, ha v hv, hb v hv]
  zero_mem' := fun _ _ ↦ by simp
  smul_mem' := fun c _ ha v hv ↦ by simp [smul_dotProduct, ha v hv]

private lemma finrank_dotPerp (S : Submodule (ZMod 2) (Fin 4 → ZMod 2)) :
    Module.finrank (ZMod 2) (dotPerp S) + Module.finrank (ZMod 2) S = 4 := by
  let ev : (Fin 4 → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) S :=
    { toFun := fun y ↦
        { toFun := fun v ↦ dotProduct y v.1
          map_add' := fun u v ↦ by simp [dotProduct_add]
          map_smul' := fun c v ↦ by simp [dotProduct_smul] }
      map_add' := fun y₁ y₂ ↦ by ext v; simp [add_dotProduct]
      map_smul' := fun c y ↦ by ext v; simp [smul_dotProduct] }
  have hker : LinearMap.ker ev = dotPerp S := by
    ext y
    simp only [LinearMap.mem_ker, dotPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    constructor
    · intro h v hv
      exact LinearMap.congr_fun h ⟨v, hv⟩
    · intro h
      ext ⟨v, hv⟩
      exact h v hv
  have hsurj : Function.Surjective ev := by
    intro φ
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ
    refine ⟨fun i ↦ ψ (Pi.single i 1), ?_⟩
    ext ⟨v, hv⟩
    have hv_sum : v = ∑ i : Fin 4, v i • Pi.single i (1 : ZMod 2) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h1 : φ ⟨v, hv⟩ = ψ v := (LinearMap.congr_fun hψ ⟨v, hv⟩).symm
    rw [h1]
    conv_rhs => rw [hv_sum]
    rw [map_sum]
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, map_smul, smul_eq_mul, mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker ev
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    Module.finrank_fin_fun] at hrn
  omega

/-- A row vector `y` lies in `rowSpace M` if and only if it is orthogonal to the right nullspace
of `M`. -/
theorem mem_rowSpace_iff_forall_ker {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (y : Fin 4 → ZMod 2) :
    y ∈ rowSpace M ↔ ∀ v : Fin 4 → ZMod 2, M.mulVec v = 0 → dotProduct y v = 0 := by
  have hle : rowSpace M ≤ dotPerp (LinearMap.ker M.mulVecLin) := by
    rw [rowSpace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩ v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    exact congr_fun hv i
  have hdim : Module.finrank (ZMod 2) (rowSpace M) =
      Module.finrank (ZMod 2) (dotPerp (LinearMap.ker M.mulVecLin)) := by
    have h1 := rank_add_finrank_ker_eq M
    have h2 := finrank_dotPerp (LinearMap.ker M.mulVecLin)
    rw [rank_eq_finrank_rowSpace] at h1
    omega
  have heq : rowSpace M = dotPerp (LinearMap.ker M.mulVecLin) :=
    Submodule.eq_of_le_of_finrank_eq hle hdim
  rw [heq]
  rfl

/-- Over `\mathbb{F}_2`, a row vector `y` avoids `rowSpace M` if and only if some right-nullspace
vector `v` of `M` satisfies `y ⬝ᵥ v = 1` (equation `\eqref{eq:constraint}`). -/
theorem not_mem_rowSpace_iff_exists_ker {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (y : Fin 4 → ZMod 2) :
    y ∉ rowSpace M ↔ ∃ v : Fin 4 → ZMod 2, M.mulVec v = 0 ∧ dotProduct y v = 1 := by
  rw [mem_rowSpace_iff_forall_ker]
  push Not
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  generalize dotProduct y v = z
  have hz : z = 0 ∨ z = 1 := by
    rcases z with ⟨k, hk⟩
    interval_cases k
    · left; rfl
    · right; rfl
  rcases hz with rfl | rfl <;> simp

/-! ### 6. Lemma 4 (`lem:filter`) and the Dual Rank-`\ge 3` Criterion -/

/-- The subspace `V_N = \{M \in U : N \le \ker M\}` of matrices in `U` annihilating `N`. -/
def killSubspace (U : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)))
    (N : Submodule (ZMod 2) (Fin 4 → ZMod 2)) :
    Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) where
  carrier := {M ∈ U | ∀ v ∈ N, M.mulVec v = 0}
  add_mem' := fun hA hB ↦ ⟨U.add_mem hA.1 hB.1, fun v hv ↦ by
    rw [Matrix.add_mulVec, hA.2 v hv, hB.2 v hv, add_zero]⟩
  zero_mem' := ⟨U.zero_mem, fun _ _ ↦ Matrix.zero_mulVec _⟩
  smul_mem' := fun c _ hA ↦ ⟨U.smul_mem c hA.1, fun v hv ↦ by
    rw [Matrix.smul_mulVec, hA.2 v hv, smul_zero]⟩

@[simp] lemma mem_killSubspace_iff
    {U : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    {N : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} :
    M ∈ killSubspace U N ↔ M ∈ U ∧ ∀ v ∈ N, M.mulVec v = 0 := by rfl

lemma killSubspace_le (U : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)))
    (N : Submodule (ZMod 2) (Fin 4 → ZMod 2)) :
    killSubspace U N ≤ U :=
  fun _ hM ↦ hM.1

/-- The number `A_2(K)` of rank-two matrices in a matrix code `K`. -/
noncomputable def rankTwoCount
    (K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) : ℕ :=
  Nat.card {M : K // M.1.rank = 2}

/-- Unfolding characterization of `rankTwoCount`. -/
lemma rankTwoCount_def (K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))) :
    rankTwoCount K = Nat.card {M : K // M.1.rank = 2} := by rfl

/-- For a binary `[4 × 4, 12, 2]` MRD code `U` and a 2-dimensional subspace `N ≤ \mathbb{F}_2^4`,
the subspace `V_N = killSubspace U N` has dimension `4`. -/
theorem finrank_killSubspace_eq_four
    {U : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))} (hU : IsBinaryMRD12 U)
    {N : Submodule (ZMod 2) (Fin 4 → ZMod 2)} (hN : Module.finrank (ZMod 2) N = 2) :
    Module.finrank (ZMod 2) (killSubspace U N) = 4 := by
  rw [isBinaryMRD12_iff] at hU
  rcases hU with ⟨hU_dim, hU_rank⟩
  let res : Matrix (Fin 4) (Fin 4) (ZMod 2) →ₗ[ZMod 2] (N →ₗ[ZMod 2] (Fin 4 → ZMod 2)) :=
    { toFun := fun M ↦ M.mulVecLin.comp N.subtype
      map_add' := fun A B ↦ by ext ⟨v, _⟩; simp
      map_smul' := fun c A ↦ by ext ⟨v, _⟩; simp }
  have hker_eq : killSubspace U N = U ⊓ LinearMap.ker res := by
    ext M
    simp only [mem_killSubspace_iff, Submodule.mem_inf, LinearMap.mem_ker, res, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.ext_iff, LinearMap.comp_apply, Submodule.coe_subtype,
      Matrix.mulVecLin_apply, LinearMap.zero_apply, Subtype.forall]
  have hker_ge : 8 ≤ Module.finrank (ZMod 2) (LinearMap.ker res) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    have hdom : Module.finrank (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) = 16 := by
      simp [Module.finrank_matrix]
    have hcod : Module.finrank (ZMod 2) (LinearMap.range res) ≤ 8 := by
      calc Module.finrank (ZMod 2) (LinearMap.range res)
          ≤ Module.finrank (ZMod 2) (N →ₗ[ZMod 2] (Fin 4 → ZMod 2)) := Submodule.finrank_le _
        _ = Module.finrank (ZMod 2) N * Module.finrank (ZMod 2) (Fin 4 → ZMod 2) :=
            Module.finrank_linearMap (ZMod 2) (ZMod 2) N (Fin 4 → ZMod 2)
        _ = 8 := by rw [hN, Module.finrank_fin_fun]
    rw [hdom] at hrn
    omega
  have hge4 : 4 ≤ Module.finrank (ZMod 2) (killSubspace U N) := by
    rw [hker_eq]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker res)
    have hsup : Module.finrank (ZMod 2) ↥(U ⊔ LinearMap.ker res) ≤ 16 := by
      calc Module.finrank (ZMod 2) ↥(U ⊔ LinearMap.ker res)
          ≤ Module.finrank (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)) := Submodule.finrank_le _
        _ = 16 := by simp [Module.finrank_matrix]
    rw [hU_dim] at hsum
    omega
  have hle4 : Module.finrank (ZMod 2) (killSubspace U N) ≤ 4 := by
    obtain ⟨P, hP⟩ := Submodule.exists_isCompl N
    have hP_dim : Module.finrank (ZMod 2) P = 2 := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq N P
      rw [hP.sup_eq_top, hP.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun, hN] at hsum
      omega
    have heP : Nonempty ((Fin 2 → ZMod 2) ≃ₗ[ZMod 2] P) :=
      ⟨LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hP_dim])⟩
    obtain ⟨eP⟩ := heP
    let φ : killSubspace U N →ₗ[ZMod 2] Matrix (Fin 4) (Fin 2) (ZMod 2) :=
      { toFun := fun M ↦
          LinearMap.toMatrix' ((M.1.mulVecLin.comp P.subtype).comp eP.toLinearMap)
        map_add' := fun A B ↦ by
          rw [← map_add]
          congr 1; ext v; simp
        map_smul' := fun c A ↦ by
          rw [← map_smul]
          congr 1; ext v; simp }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro M hM
      rw [LinearMap.mem_ker] at hM
      have hlin : (M.1.mulVecLin.comp P.subtype).comp eP.toLinearMap = 0 :=
        LinearMap.toMatrix'.injective (by simpa [φ] using hM)
      apply Subtype.ext
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      have hv_mem : v ∈ N ⊔ P := by rw [hP.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hv_mem with ⟨n, hn, p, hp, rfl⟩
      have h1 : M.1.mulVec n = 0 := M.2.2 n hn
      have h2 : M.1.mulVec p = 0 := by
        have := LinearMap.congr_fun hlin (eP.symm ⟨p, hp⟩)
        simpa using this
      simp [Matrix.mulVec_add, h1, h2]
    have hφ_rank : ∀ B ∈ LinearMap.range φ, B ≠ 0 → 2 ≤ B.rank := by
      rintro _ ⟨M, rfl⟩ hne
      have hM0 : M.1 ≠ 0 := fun h ↦ hne (by
        have : M = 0 := Subtype.ext h
        simp [this])
      have hrange : LinearMap.range (φ M).mulVecLin = LinearMap.range M.1.mulVecLin := by
        have hlin : (φ M).mulVecLin = (M.1.mulVecLin.comp P.subtype).comp eP.toLinearMap := by
          apply LinearMap.ext
          intro x
          exact LinearMap.congr_fun
            (Matrix.toLin'_toMatrix' ((M.1.mulVecLin.comp P.subtype).comp eP.toLinearMap)) x
        rw [hlin]
        ext w
        simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearEquiv.coe_coe, Matrix.mulVecLin_apply]
        constructor
        · rintro ⟨x, rfl⟩; exact ⟨(eP x).1, rfl⟩
        · rintro ⟨v, rfl⟩
          have hv_mem : v ∈ N ⊔ P := by rw [hP.sup_eq_top]; trivial
          rcases Submodule.mem_sup.mp hv_mem with ⟨n, hn, p, hp, rfl⟩
          refine ⟨eP.symm ⟨p, hp⟩, ?_⟩
          have h1 : M.1.mulVec n = 0 := M.2.2 n hn
          simp [Matrix.mulVec_add, h1]
      have hreq : (φ M).rank = M.1.rank := by rw [Matrix.rank, Matrix.rank, hrange]
      rw [hreq]
      exact hU_rank M.1 M.2.1 hM0
    have hbound := RankMetric.finrank_le_max_mul_min_sub_of_forall_rank_ge
      (C := LinearMap.range φ) (d := 2) (by omega) hφ_rank
    have hdim_φ : Module.finrank (ZMod 2) (LinearMap.range φ) =
        Module.finrank (ZMod 2) (killSubspace U N) :=
      (LinearEquiv.ofInjective φ hφ_inj).symm.finrank_eq
    rw [← hdim_φ]
    simpa using hbound
  exact le_antisymm hle4 hge4

private lemma rank_eq_two_and_ker_eq_of_mem_killSubspace
    {U : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))} (hU : IsBinaryMRD12 U)
    {N : Submodule (ZMod 2) (Fin 4 → ZMod 2)} (hN : Module.finrank (ZMod 2) N = 2)
    {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} (hM : M ∈ killSubspace U N) (hM0 : M ≠ 0) :
    M.rank = 2 ∧ LinearMap.ker M.mulVecLin = N := by
  have hge2 : 2 ≤ M.rank := (isBinaryMRD12_iff U).mp hU |>.2 M hM.1 hM0
  have hNle : N ≤ LinearMap.ker M.mulVecLin := fun v hv ↦ hM.2 v hv
  have hmono : Module.finrank (ZMod 2) N ≤ Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) :=
    Submodule.finrank_mono hNle
  have hrn := rank_add_finrank_ker_eq M
  have hr2 : M.rank = 2 := by omega
  have hker2 : Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) = 2 := by omega
  exact ⟨hr2, (Submodule.eq_of_le_of_finrank_eq hNle (hN.trans hker2.symm)).symm⟩

/-- For any kernel-lift triple `(U, K, R)` and any 2-dimensional subspace `N ≤ \mathbb{F}_2^4`,
the intersection `K ⊓ killSubspace U N` has dimension exactly `2`. -/
theorem finrank_inter_killSubspace_eq_two
    {U K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    {R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2)} (h : IsKernelLiftTriple U K R)
    (N : Submodule (ZMod 2) (Fin 4 → ZMod 2)) (hN : Module.finrank (ZMod 2) N = 2) :
    Module.finrank (ZMod 2) ↥(K ⊓ killSubspace U N) = 2 := by
  rw [isKernelLiftTriple_iff] at h
  rcases h with ⟨hU, hK_le, hK_dim, hR_avoid⟩
  have hU_dim : Module.finrank (ZMod 2) U = 12 := (isBinaryMRD12_iff U).mp hU |>.1
  have hVN_dim : Module.finrank (ZMod 2) (killSubspace U N) = 4 :=
    finrank_killSubspace_eq_four hU hN
  have hge2 : 2 ≤ Module.finrank (ZMod 2) ↥(K ⊓ killSubspace U N) := by
    have hsup_le : Module.finrank (ZMod 2) ↥(K ⊔ killSubspace U N) ≤ 12 :=
      (Submodule.finrank_mono (sup_le hK_le (killSubspace_le U N))).trans_eq hU_dim
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq K (killSubspace U N)
    rw [hK_dim, hVN_dim] at hsum
    omega
  let Φ : ↥(K ⊓ killSubspace U N) →ₗ[ZMod 2] Module.Dual (ZMod 2) N :=
    { toFun := fun M ↦
        { toFun := fun v ↦ dotProduct (R ⟨M.1, M.2.1⟩) v.1
          map_add' := fun u v ↦ by simp [dotProduct_add]
          map_smul' := fun c v ↦ by simp [dotProduct_smul] }
      map_add' := fun M₁ M₂ ↦ by
        ext v
        change R (⟨M₁.1, M₁.2.1⟩ + ⟨M₂.1, M₂.2.1⟩) ⬝ᵥ v.1 =
          R ⟨M₁.1, M₁.2.1⟩ ⬝ᵥ v.1 + R ⟨M₂.1, M₂.2.1⟩ ⬝ᵥ v.1
        rw [map_add, add_dotProduct]
      map_smul' := fun c M ↦ by
        ext v
        change R (c • ⟨M.1, M.2.1⟩) ⬝ᵥ v.1 = c * (R ⟨M.1, M.2.1⟩ ⬝ᵥ v.1)
        rw [map_smul, smul_dotProduct, smul_eq_mul] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro M hM
    rw [LinearMap.mem_ker] at hM
    by_contra hM0
    have hM10 : M.1 ≠ 0 := fun h0 ↦ hM0 (Subtype.ext h0)
    obtain ⟨hr2, hker⟩ := rank_eq_two_and_ker_eq_of_mem_killSubspace hU hN M.2.2 hM10
    have hmem : R ⟨M.1, M.2.1⟩ ∈ rowSpace M.1 := by
      rw [mem_rowSpace_iff_forall_ker]
      intro v hv
      have hvN : v ∈ N := hker ▸ (show v ∈ LinearMap.ker M.1.mulVecLin from hv)
      exact LinearMap.congr_fun hM ⟨v, hvN⟩
    exact hR_avoid ⟨M.1, M.2.1⟩ hr2 hmem
  have hle2 : Module.finrank (ZMod 2) ↥(K ⊓ killSubspace U N) ≤ 2 := by
    have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    rwa [Subspace.dual_finrank_eq, hN] at hle
  exact le_antisymm hle2 hge2

private lemma card_distinct_nonzero_pairs {α : Type*} [DecidableEq α] [Fintype α] [Zero α] :
    (Finset.univ.filter (fun p : α × α ↦ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2)).card =
      (Fintype.card α - 1) * (Fintype.card α - 2) := by
  let NZ : Finset α := Finset.univ.erase 0
  let mkPair : α → α ↪ α × α := fun u ↦ ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hpart : Finset.univ.filter (fun p : α × α ↦ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2) =
      NZ.biUnion (fun u ↦ (NZ.erase u).map (mkPair u)) := by
    ext ⟨u, v⟩
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_map, and_true]
    constructor
    · rintro ⟨hu, hv, huv⟩
      exact ⟨u, hu, v, ⟨huv.symm, hv⟩, rfl⟩
    · rintro ⟨u', hu', v', ⟨hvu', hv'⟩, heq⟩
      have h1 : u' = u := congrArg Prod.fst heq
      have h2 : v' = v := congrArg Prod.snd heq
      subst h1; subst h2
      exact ⟨hu', hv', hvu'.symm⟩
  have hNZ : NZ.card = Fintype.card α - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [hpart, Finset.card_biUnion]
  · have hconst : ∀ u ∈ NZ, ((NZ.erase u).map (mkPair u)).card = Fintype.card α - 2 := by
      intro u hu
      rw [Finset.card_map, Finset.card_erase_of_mem hu, hNZ]
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hNZ, smul_eq_mul]
  · intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩
    exact hne (congrArg Prod.fst heq).symm

private lemma natCard_finrank_eq_two_subspaces :
    Nat.card {N : Submodule (ZMod 2) (Fin 4 → ZMod 2) // Module.finrank (ZMod 2) N = 2} = 35 := by
  classical
  let Sub2 := {N : Submodule (ZMod 2) (Fin 4 → ZMod 2) // Module.finrank (ZMod 2) N = 2}
  let Pairs := {p : (Fin 4 → ZMod 2) × (Fin 4 → ZMod 2) //
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2}
  have hspan_dim : ∀ u v : Fin 4 → ZMod 2, u ≠ 0 → v ≠ 0 → u ≠ v →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({u, v} : Set (Fin 4 → ZMod 2))) = 2 := by
    intro u v hu hv huv
    have hset : ({u, v} : Set (Fin 4 → ZMod 2)) = {v} ∪ {u} := by ext x; simp
    have hnot : v ∉ Submodule.span (ZMod 2) {u} := by
      intro hmem
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, rfl⟩
      have hc : c = 0 ∨ c = 1 := by
        rcases c with ⟨k, hk⟩
        interval_cases k
        · left; rfl
        · right; rfl
      rcases hc with rfl | rfl
      · exact hv (by simp)
      · exact huv (by simp)
    rw [hset, Submodule.span_union, finrank_sup_span_singleton_of_not_mem _ hnot,
      finrank_span_singleton hu]
  let f : Pairs → Sub2 := fun p ↦
    ⟨Submodule.span (ZMod 2) {p.1.1, p.1.2}, hspan_dim p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2⟩
  have hPairs_card : Nat.card Pairs = 210 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_distinct_nonzero_pairs]
    simp
  have hfiber : ∀ N : Sub2, Nat.card {p : Pairs // f p = N} = 6 := by
    intro N
    have hN_card : Fintype.card N.1 = 4 := by
      have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := N.1)
      rw [N.2, ZMod.card] at h
      simpa using h
    let eFib : {p : Pairs // f p = N} ≃ {q : N.1 × N.1 // q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ q.1 ≠ q.2} :=
      { toFun := fun ⟨⟨⟨u, v⟩, hp⟩, hfp⟩ ↦
          have huN : u ∈ N.1 := by
            have : u ∈ (f ⟨(u, v), hp⟩).1 := Submodule.subset_span (by simp)
            rwa [hfp] at this
          have hvN : v ∈ N.1 := by
            have : v ∈ (f ⟨(u, v), hp⟩).1 := Submodule.subset_span (by simp)
            rwa [hfp] at this
          ⟨(⟨u, huN⟩, ⟨v, hvN⟩),
            fun h ↦ hp.1 (congrArg Subtype.val h),
            fun h ↦ hp.2.1 (congrArg Subtype.val h),
            fun h ↦ hp.2.2 (congrArg Subtype.val h)⟩
        invFun := fun ⟨⟨u, v⟩, hq⟩ ↦
          have hp : u.1 ≠ 0 ∧ v.1 ≠ 0 ∧ u.1 ≠ v.1 :=
            ⟨fun h ↦ hq.1 (Subtype.ext h), fun h ↦ hq.2.1 (Subtype.ext h),
              fun h ↦ hq.2.2 (Subtype.ext h)⟩
          ⟨⟨(u.1, v.1), hp⟩, Subtype.ext <| by
            apply Submodule.eq_of_le_of_finrank_eq
            · rw [Submodule.span_le]
              rintro x (rfl | rfl) <;> exact Subtype.coe_prop _
            · rw [hspan_dim u.1 v.1 hp.1 hp.2.1 hp.2.2, N.2]⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Nat.card_congr eFib, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_distinct_nonzero_pairs, hN_card]
  have hdouble : Nat.card Pairs = Nat.card Sub2 * 6 := by
    have heq : Pairs ≃ Σ N : Sub2, {p : Pairs // f p = N} :=
      (Equiv.sigmaFiberEquiv f).symm
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum : ∑ N : Sub2, Fintype.card {p : Pairs // f p = N} = ∑ _N : Sub2, 6 := by
      refine Finset.sum_congr rfl fun N _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, hfiber N]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  change Nat.card Sub2 = 35
  omega

/-- **Lemma 4 (`lem:filter`)**: Every kernel-lift triple `(U, K, R)` has exactly `105` rank-two
matrices in `K`. -/
theorem rankTwoCount_eq_105
    {U K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    {R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2)} (h : IsKernelLiftTriple U K R) :
    rankTwoCount K = 105 := by
  classical
  have hTriple := h
  rw [isKernelLiftTriple_iff] at h
  rcases h with ⟨hU, hK_le, _, _⟩
  let Sub2 := {N : Submodule (ZMod 2) (Fin 4 → ZMod 2) // Module.finrank (ZMod 2) N = 2}
  let g : {M : K // M.1.rank = 2} → Sub2 := fun M ↦
    ⟨LinearMap.ker M.1.1.mulVecLin, by
      have hrn := rank_add_finrank_ker_eq M.1.1
      have hr2 := M.2
      omega⟩
  have hfiber : ∀ N : Sub2, Nat.card {M : {M : K // M.1.rank = 2} // g M = N} = 3 := by
    intro N
    let W := K ⊓ killSubspace U N.1
    have hW_dim : Module.finrank (ZMod 2) W = 2 :=
      finrank_inter_killSubspace_eq_two hTriple N.1 N.2
    have hW_card : Fintype.card W = 4 := by
      have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
      rw [hW_dim, ZMod.card] at hc
      simpa using hc
    let eFib : {M : {M : K // M.1.rank = 2} // g M = N} ≃ {M : W // M ≠ 0} :=
      { toFun := fun ⟨⟨M, hM2⟩, hgM⟩ ↦
          have hker : LinearMap.ker M.1.mulVecLin = N.1 := congrArg Subtype.val hgM
          have hMkill : M.1 ∈ killSubspace U N.1 :=
            ⟨hK_le M.2, fun v hv ↦ by
              have : v ∈ LinearMap.ker M.1.mulVecLin := hker ▸ hv
              exact this⟩
          ⟨⟨M.1, M.2, hMkill⟩, fun h0 ↦ by
            have hM0 : M.1 = 0 := congrArg Subtype.val h0
            rw [hM0, Matrix.rank_zero] at hM2
            omega⟩
        invFun := fun ⟨M, hM0⟩ ↦
          have hM10 : M.1 ≠ 0 := fun h0 ↦ hM0 (Subtype.ext h0)
          have hboth := rank_eq_two_and_ker_eq_of_mem_killSubspace hU N.2 M.2.2 hM10
          ⟨⟨⟨M.1, M.2.1⟩, hboth.1⟩, Subtype.ext hboth.2⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Nat.card_congr eFib, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun M : W ↦ M ≠ 0)) = Finset.univ.erase 0 := by
      ext M; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hW_card]
  rw [rankTwoCount_def]
  have heq : {M : K // M.1.rank = 2} ≃ Σ N : Sub2, {M : {M : K // M.1.rank = 2} // g M = N} :=
    (Equiv.sigmaFiberEquiv g).symm
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum : ∑ N : Sub2, Fintype.card {M : {M : K // M.1.rank = 2} // g M = N} =
      ∑ _N : Sub2, 3 := by
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [← Nat.card_eq_fintype_card, hfiber N]
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    natCard_finrank_eq_two_subspaces]

private lemma exists_finrank_two_ge {S : Submodule (ZMod 2) (Fin 4 → ZMod 2)}
    (hS : Module.finrank (ZMod 2) S ≤ 2) :
    ∃ N : Submodule (ZMod 2) (Fin 4 → ZMod 2), S ≤ N ∧ Module.finrank (ZMod 2) N = 2 := by
  by_cases h2 : Module.finrank (ZMod 2) S = 2
  · exact ⟨S, le_rfl, h2⟩
  · have hlt2 : Module.finrank (ZMod 2) S < 2 := by omega
    have hne_top : S ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top, Module.finrank_fin_fun] at hlt2
      omega
    have hv1 : ∃ v₁ : Fin 4 → ZMod 2, v₁ ∉ S := by
      by_contra hall; push Not at hall
      exact hne_top (eq_top_iff.mpr fun v _ ↦ hall v)
    rcases hv1 with ⟨v₁, hv₁⟩
    let S₁ := Submodule.span (ZMod 2) {v₁} ⊔ S
    have hS₁_dim : Module.finrank (ZMod 2) S₁ = Module.finrank (ZMod 2) S + 1 :=
      finrank_sup_span_singleton_of_not_mem S hv₁
    by_cases h1 : Module.finrank (ZMod 2) S₁ = 2
    · exact ⟨S₁, le_sup_right, h1⟩
    · have hS₁_lt : Module.finrank (ZMod 2) S₁ < 2 := by omega
      have hne_top₁ : S₁ ≠ ⊤ := by
        intro htop
        rw [htop, finrank_top, Module.finrank_fin_fun] at hS₁_lt
        omega
      have hv2 : ∃ v₂ : Fin 4 → ZMod 2, v₂ ∉ S₁ := by
        by_contra hall; push Not at hall
        exact hne_top₁ (eq_top_iff.mpr fun v _ ↦ hall v)
      rcases hv2 with ⟨v₂, hv₂⟩
      let S₂ := Submodule.span (ZMod 2) {v₂} ⊔ S₁
      have hS₂_dim : Module.finrank (ZMod 2) S₂ = 2 := by
        have h2' : Module.finrank (ZMod 2) S₂ = Module.finrank (ZMod 2) S₁ + 1 :=
          finrank_sup_span_singleton_of_not_mem S₁ hv₂
        omega
      exact ⟨S₂, le_sup_right.trans le_sup_right, hS₂_dim⟩

/-- **Dual Rank-`\ge 3` Criterion**: If `(U, K, R)` is a kernel-lift triple, then every nonzero
matrix in the 6-dimensional Delsarte dual `K^\perp` has rank at least `3`. -/
theorem rank_ge_three_of_mem_delsarteDual_of_kernelLift
    {U K : Submodule (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2))}
    {R : K →ₗ[ZMod 2] (Fin 4 → ZMod 2)} (h : IsKernelLiftTriple U K R)
    {A : Matrix (Fin 4) (Fin 4) (ZMod 2)} (hA : A ∈ RankMetric.delsarteDual K) (hA0 : A ≠ 0) :
    3 ≤ A.rank := by
  by_contra hlt
  have hA_le2 : A.rank ≤ 2 := by omega
  have hTriple := h
  rw [isKernelLiftTriple_iff] at h
  rcases h with ⟨hU, hK_le, hK_dim, _⟩
  let S := RankMetric.delsarteDual U
  have hS_spread : IsSpreadCode4 S := isSpreadCode4_delsarteDual hU
  rw [isSpreadCode4_iff] at hS_spread
  have hA_not_S : A ∉ S := by
    intro hAS
    have hdet : IsUnit A.det := hS_spread.2 A hAS hA0
    have hr4 : A.rank = 4 := rank_eq_card_of_isUnit_det hdet
    omega
  have hS_le : S ≤ RankMetric.delsarteDual K := RankMetric.delsarteDual_antitone hK_le
  let S' := Submodule.span (ZMod 2) {A} ⊔ S
  have hS'_le : S' ≤ RankMetric.delsarteDual K :=
    sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hA)) hS_le
  have hS'_dim : Module.finrank (ZMod 2) S' = 5 := by
    rw [finrank_sup_span_singleton_of_not_mem S hA_not_S, hS_spread.1]
  let K' := RankMetric.delsarteDual S'
  have hK_le_K' : K ≤ K' := by
    rw [← RankMetric.delsarteDual_delsarteDual K]
    exact RankMetric.delsarteDual_antitone hS'_le
  have hK'_dim : Module.finrank (ZMod 2) K' = 11 := by
    rw [RankMetric.finrank_delsarteDual, hS'_dim]; norm_num
  have hrow_le2 : Module.finrank (ZMod 2) (rowSpace A) ≤ 2 := by
    rwa [← rank_eq_finrank_rowSpace]
  obtain ⟨N, hrowN, hN_dim⟩ := exists_finrank_two_ge hrow_le2
  let VN := killSubspace U N
  have hVN_dim : Module.finrank (ZMod 2) VN = 4 := finrank_killSubspace_eq_four hU hN_dim
  have hVN_le_K' : VN ≤ K' := by
    intro M hM
    rw [RankMetric.mem_delsarteDual_iff]
    intro X hX
    rcases Submodule.mem_sup.mp hX with ⟨Y, hY, Z, hZ, rfl⟩
    rcases Submodule.mem_span_singleton.mp hY with ⟨c, rfl⟩
    have hMZ : RankMetric.traceInner Z M = 0 := by
      rw [RankMetric.traceInner_comm]
      exact (RankMetric.mem_delsarteDual_iff.mp hZ) M hM.1
    have hMA : RankMetric.traceInner A M = 0 := by
      rw [RankMetric.traceInner_comm, RankMetric.traceInner_eq_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hAiN : A i ∈ N := hrowN (by rw [rowSpace_def]; exact Submodule.subset_span ⟨i, rfl⟩)
      have hmul : M.mulVec (A i) = 0 := hM.2 (A i) hAiN
      exact congr_fun hmul i
    rw [RankMetric.traceInner_eq_sum] at hMZ hMA ⊢
    calc ∑ i : Fin 4, ∑ j : Fin 4, (c • A + Z) i j * M i j
        = c * (∑ i : Fin 4, ∑ j : Fin 4, A i j * M i j) +
            ∑ i : Fin 4, ∑ j : Fin 4, Z i j * M i j := by
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
            Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      _ = 0 := by rw [hMA, hMZ]; ring
  have hsup_le : Module.finrank (ZMod 2) ↥(K ⊔ VN) ≤ 11 :=
    (Submodule.finrank_mono (sup_le hK_le_K' hVN_le_K')).trans_eq hK'_dim
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq K VN
  rw [hK_dim, hVN_dim] at hsum
  have hinf2 : Module.finrank (ZMod 2) ↥(K ⊓ VN) = 2 :=
    finrank_inter_killSubspace_eq_two hTriple N hN_dim
  omega

end Papers.arxiv_2608_08478
