module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "The V/L recursion for
   Macdonald's 7th Variation Schur polynomials", arXiv:2605.26775 (arXiv:2605.26775v2),
   https://arxiv.org/abs/2605.26775v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.Combinatorics.Young.YoungDiagram

import TauCeti.Combinatorics.Young.Diagram

/-!
# Cauchy–Binet Formulas and Determinant Sign Scaling

This module formalizes Appendix A.1 of Darij Grinberg,
*"The $V/L$ recursion for Macdonald's 7th Variation Schur polynomials"*, `arXiv:2605.26775v2`
(June 1, 2026; dedicated under CC0 1.0), proved under standard Lean axioms.

Building on `Matrix.det_mul_eq_sum_fin_orderEmb` and `Matrix.det_mul_eq_sum_orderEmb` from
`PaperLib.LinearAlgebra.Matrix.Adjugate`, it develops:

1. **General rectangular Cauchy–Binet minor expansions**: for `Fin`-indexed matrices, finite
   linearly ordered inner index types (summing over order embeddings `Fin u ↪o P`), and strictly
   decreasing tuples `{g : Fin u → P // StrictAnti g}` via `Fin.rev`.
2. **Upper-triangular Cauchy–Binet refinement**: a pigeonhole too-many-zeroes vanishing criterion
   for square matrices with an `X × Y` zero submatrix satisfying `u < X.card + Y.card`, and the
   resulting restriction of Cauchy–Binet for upper-triangular matrices to tuples bounded pointwise
   between `i` and `j`.
3. **Locally finite upper-triangular matrix multiplication**: `triMul` on arbitrary (possibly
   infinite) locally finite linearly ordered index types such as `ℤ`, preserving upper
   triangularity and satisfying the bounded strictly decreasing Cauchy–Binet formula.
4. **Partition determinant sign scaling**: factoring out row and column signs from
   `(-1) ^ (λ_i - ν_j - i + j) * C i j` to recover `(-1) ^ (|λ| - |ν|) * C.det`.

## Main declarations

* `Papers.arxiv_2605_26775.det_submatrix_mul_fin`: Cauchy–Binet minor expansion for `Fin`-indexed
  matrices.
* `Papers.arxiv_2605_26775.det_submatrix_mul_orderEmb`: Cauchy–Binet minor expansion for finite
  index types with linearly ordered middle type `P`.
* `Papers.arxiv_2605_26775.orderEmbEquivStrictAnti`,
  `Papers.arxiv_2605_26775.orderEmbEquivStrictAnti_apply`,
  `Papers.arxiv_2605_26775.orderEmbEquivStrictAnti_symm_apply`: equivalence
  `(Fin u ↪o P) ≃ {g // StrictAnti g}` via `Fin.rev`.
* `Papers.arxiv_2605_26775.det_submatrix_mul_strictAnti`: Cauchy–Binet minor expansion summed over
  strictly decreasing tuples.
* `Papers.arxiv_2605_26775.det_eq_zero_of_submatrix_eq_zero`: too-many-zeroes determinant
  vanishing lemma.
* `Papers.arxiv_2605_26775.det_submatrix_mul_upperTriangular`: upper-triangular Cauchy–Binet minor
  expansion.
* `Papers.arxiv_2605_26775.triMul`, `Papers.arxiv_2605_26775.triMul_def`,
  `Papers.arxiv_2605_26775.triMul_apply`, `Papers.arxiv_2605_26775.triMul_eq_zero_of_lt`,
  `Papers.arxiv_2605_26775.triMul_eq_mul`: upper-triangular matrix multiplication over locally
  finite orders.
* `Papers.arxiv_2605_26775.det_submatrix_triMul_upperTriangular`: Cauchy–Binet minor expansion for
  `triMul`.
* `Papers.arxiv_2605_26775.det_neg_one_pow_partition_scale`: determinant sign scaling by Young
  diagram row lengths.

## Source correspondence

* `mcd7frec.tex` (`arXiv:2605.26775v2`), Appendix A.1:
  - `\label{prop.CB1}` -> `Papers.arxiv_2605_26775.det_submatrix_mul_fin`
  - `\label{prop.CB2}` -> `Papers.arxiv_2605_26775.det_submatrix_mul_orderEmb`
  - `\label{prop.CB3}` -> `Papers.arxiv_2605_26775.orderEmbEquivStrictAnti`,
    `Papers.arxiv_2605_26775.det_submatrix_mul_strictAnti`
  - Too-many-zeroes lemma -> `Papers.arxiv_2605_26775.det_eq_zero_of_submatrix_eq_zero`
  - `\label{prop.CB4}` -> `Papers.arxiv_2605_26775.det_submatrix_mul_upperTriangular`
  - `\label{prop.CB5}` -> `Papers.arxiv_2605_26775.triMul`,
    `Papers.arxiv_2605_26775.triMul_eq_zero_of_lt`,
    `Papers.arxiv_2605_26775.det_submatrix_triMul_upperTriangular`
  - `\label{lem.detscalesign}` -> `Papers.arxiv_2605_26775.det_neg_one_pow_partition_scale`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_26775

open Matrix

/-! ### 1. Cauchy–Binet minor expansions and upper-triangular refinement -/

section CauchyBinet

variable {R : Type*} [CommRing R]

/-- **Cauchy–Binet minor expansion on `Fin`.** Over a commutative ring `R`, the `u × u` minor of
`A * B` selected by `i : Fin u → Fin n` and `j : Fin u → Fin m` equals the sum over all order
embeddings `g : Fin u ↪o Fin p` of `(A.submatrix i g).det * (B.submatrix g j).det`. -/
theorem det_submatrix_mul_fin {n p m u : ℕ} (A : Matrix (Fin n) (Fin p) R)
    (B : Matrix (Fin p) (Fin m) R) (i : Fin u → Fin n) (j : Fin u → Fin m) :
    ((A * B).submatrix i j).det =
      ∑ g : Fin u ↪o Fin p, (A.submatrix i g).det * (B.submatrix g j).det := by
  have hmul : (A * B).submatrix i j = A.submatrix i id * B.submatrix id j := by
    ext a b
    simp [Matrix.mul_apply]
  rw [hmul, det_mul_eq_sum_fin_orderEmb]
  exact Finset.sum_congr rfl fun g _ ↦ by simp [Matrix.submatrix_submatrix]

/-- **Cauchy–Binet minor expansion for arbitrary outer index types.** For a finite linearly
ordered middle index type `P` and arbitrary outer index types `N` and `M`, the `u × u` minor of
`A * B` selected by `i : Fin u → N` and `j : Fin u → M` equals the sum over all order embeddings
`g : Fin u ↪o P` of `(A.submatrix i g).det * (B.submatrix g j).det`. -/
theorem det_submatrix_mul_orderEmb {N M P : Type*} [Fintype P] [LinearOrder P] {u : ℕ}
    (A : Matrix N P R) (B : Matrix P M R) (i : Fin u → N) (j : Fin u → M) :
    ((A * B).submatrix i j).det =
      ∑ g : Fin u ↪o P, (A.submatrix i g).det * (B.submatrix g j).det := by
  have hmul : (A * B).submatrix i j = A.submatrix i id * B.submatrix id j := by
    ext a b
    simp [Matrix.mul_apply]
  rw [hmul, det_mul_eq_sum_orderEmb]
  exact Finset.sum_congr rfl fun g _ ↦ by simp [Matrix.submatrix_submatrix]

/-- Equivalence between order embeddings `Fin u ↪o P` and strictly decreasing tuples
`{g : Fin u → P // StrictAnti g}`, given by precomposition with `Fin.rev`. -/
def orderEmbEquivStrictAnti (u : ℕ) (P : Type*) [Preorder P] :
    (Fin u ↪o P) ≃ {g : Fin u → P // StrictAnti g} where
  toFun f := ⟨f ∘ Fin.rev, f.strictMono.comp_strictAnti Fin.rev_strictAnti⟩
  invFun g := OrderEmbedding.ofStrictMono (g.1 ∘ Fin.rev) (g.2.comp Fin.rev_strictAnti)
  left_inv f := by
    ext k
    simp
  right_inv g := by
    ext k
    simp

/-- Evaluating `orderEmbEquivStrictAnti u P f` at `k` reverses the `Fin u` index. -/
@[simp]
theorem orderEmbEquivStrictAnti_apply (u : ℕ) {P : Type*} [Preorder P]
    (f : Fin u ↪o P) (k : Fin u) :
    (orderEmbEquivStrictAnti u P f).1 k = f k.rev :=
  rfl

/-- Evaluating the inverse of `orderEmbEquivStrictAnti u P` at `k` reverses the `Fin u` index. -/
@[simp]
theorem orderEmbEquivStrictAnti_symm_apply (u : ℕ) {P : Type*} [Preorder P]
    (g : {g : Fin u → P // StrictAnti g}) (k : Fin u) :
    (orderEmbEquivStrictAnti u P).symm g k = g.1 k.rev :=
  rfl

/-- **Cauchy–Binet minor expansion over strictly decreasing tuples.** For a finite linearly ordered
middle index type `P` and arbitrary outer index types `N` and `M`, the `u × u` minor of `A * B`
selected by `i : Fin u → N` and `j : Fin u → M` equals the sum over all strictly decreasing tuples
`g : Fin u → P` of `(A.submatrix i g).det * (B.submatrix g j).det`. -/
theorem det_submatrix_mul_strictAnti {N M P : Type*} [Fintype P] [LinearOrder P] {u : ℕ}
    (A : Matrix N P R) (B : Matrix P M R) (i : Fin u → N) (j : Fin u → M) :
    ((A * B).submatrix i j).det =
      ∑ g : {g : Fin u → P // StrictAnti g},
        (A.submatrix i g.1).det * (B.submatrix g.1 j).det := by
  rw [det_submatrix_mul_orderEmb, ← (orderEmbEquivStrictAnti u P).sum_comp]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hA : A.submatrix i (orderEmbEquivStrictAnti u P f).1 =
      (A.submatrix i f).submatrix id Fin.revPerm := by
    ext a b
    simp
  have hB : B.submatrix (orderEmbEquivStrictAnti u P f).1 j =
      (B.submatrix f j).submatrix Fin.revPerm id := by
    ext a b
    simp
  rw [hA, hB, det_permute', det_permute]
  have hsign : ((Equiv.Perm.sign (Fin.revPerm (n := u)) : ℤ) : R) *
      ((Equiv.Perm.sign (Fin.revPerm (n := u)) : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := u))) with h | h <;> simp [h]
  calc
    (A.submatrix i f).det * (B.submatrix f j).det =
      (((Equiv.Perm.sign (Fin.revPerm (n := u)) : ℤ) : R) *
        ((Equiv.Perm.sign (Fin.revPerm (n := u)) : ℤ) : R)) *
        ((A.submatrix i f).det * (B.submatrix f j).det) := by rw [hsign, one_mul]
    _ = ((Equiv.Perm.sign (Fin.revPerm (n := u)) : ℤ) : R) * (A.submatrix i f).det *
        (((Equiv.Perm.sign (Fin.revPerm (n := u)) : ℤ) : R) * (B.submatrix f j).det) := by ring

/-- **Too-many-zeroes lemma.** If a `u × u` matrix `C` over a commutative ring `R` vanishes on
`X × Y` for subsets `X, Y : Finset (Fin u)` satisfying `u < X.card + Y.card`, then `C.det = 0`. -/
theorem det_eq_zero_of_submatrix_eq_zero {u : ℕ} (C : Matrix (Fin u) (Fin u) R)
    (X Y : Finset (Fin u)) (hcard : u < X.card + Y.card)
    (hzero : ∀ x ∈ X, ∀ y ∈ Y, C x y = 0) : C.det = 0 := by
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hnot : ¬ Disjoint (X.map σ.symm.toEmbedding) Y := by
    intro hdisj
    have hle : (X.map σ.symm.toEmbedding ∪ Y).card ≤ u := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (X.map σ.symm.toEmbedding ∪ Y)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hle
    omega
  obtain ⟨y, hyX, hyY⟩ := Finset.not_disjoint_iff.mp hnot
  obtain ⟨x, hxX, hxy⟩ := Finset.mem_map.mp hyX
  have hσy : σ y = x := by
    have := congrArg σ hxy
    simpa using this.symm
  have hprod : ∏ a : Fin u, C (σ a) a = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
    rw [hσy]
    exact hzero x hxX y hyY
  rw [hprod, mul_zero]

private lemma det_submatrix_eq_zero_of_lt {P : Type*} [LinearOrder P] {u : ℕ}
    (M : Matrix P P R) (hM : ∀ x y, y < x → M x y = 0)
    {p q : Fin u → P} (hp : StrictAnti p) (hq : StrictAnti q)
    (k : Fin u) (hk : q k < p k) :
    (M.submatrix p q).det = 0 := by
  have hunion : Finset.Iic k ∪ Finset.Ici k = Finset.univ := by
    ext x
    simp [le_total]
  have hinter : Finset.Iic k ∩ Finset.Ici k = {k} := by
    ext x
    simp [le_antisymm_iff]
  have hcard : u < (Finset.Iic k).card + (Finset.Ici k).card := by
    rw [← Finset.card_union_add_card_inter, hunion, hinter, Finset.card_univ,
      Fintype.card_fin, Finset.card_singleton]
    omega
  refine det_eq_zero_of_submatrix_eq_zero (M.submatrix p q) (Finset.Iic k) (Finset.Ici k)
    hcard fun x hx y hy ↦ ?_
  rw [Finset.mem_Iic] at hx
  rw [Finset.mem_Ici] at hy
  have hpx : p k ≤ p x := hp.antitone hx
  have hqy : q y ≤ q k := hq.antitone hy
  exact hM (p x) (q y) ((hqy.trans_lt hk).trans_le hpx)

/-- **Upper-triangular Cauchy–Binet minor expansion on a finite linearly ordered index type.**
If `A` and `B` are upper-triangular (`y < x → A x y = 0` and `y < x → B x y = 0`) and `i`, `j`
are strictly decreasing, then `((A * B).submatrix i j).det` sums only over strictly decreasing
tuples `g` satisfying `i k ≤ g k ≤ j k` for every `k : Fin u`. -/
theorem det_submatrix_mul_upperTriangular {P : Type*} [Fintype P] [LinearOrder P]
    {u : ℕ} (A B : Matrix P P R)
    (hA : ∀ x y, y < x → A x y = 0) (hB : ∀ x y, y < x → B x y = 0)
    (i j : Fin u → P) (hi : StrictAnti i) (hj : StrictAnti j) :
    ((A * B).submatrix i j).det =
      ∑ g ∈ Finset.univ.filter (fun g : {g : Fin u → P // StrictAnti g} ↦
          ∀ k, i k ≤ g.1 k ∧ g.1 k ≤ j k),
        (A.submatrix i g.1).det * (B.submatrix g.1 j).det := by
  rw [det_submatrix_mul_strictAnti]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun g _ hg ↦ ?_).symm
  rw [Finset.mem_filter] at hg
  push Not at hg
  obtain ⟨k, hk⟩ := hg (Finset.mem_univ g)
  by_cases hik : i k ≤ g.1 k
  · rw [det_submatrix_eq_zero_of_lt B hB g.2 hj k (hk hik), mul_zero]
  · have hki : g.1 k < i k := lt_of_not_ge hik
    rw [det_submatrix_eq_zero_of_lt A hA hi g.2 k hki, zero_mul]

end CauchyBinet

/-! ### 2. Locally finite upper-triangular matrix multiplication -/

section TriMul

/-- Upper-triangular product of two `P × P` matrices over a locally finite preorder `P`: the
`(x, y)`-th entry is the finite sum `∑ k ∈ Finset.Icc x y, A x k * B k y`. -/
def triMul {P R : Type*} [Preorder P] [LocallyFiniteOrder P] [AddCommMonoid R] [Mul R]
    (A B : Matrix P P R) : Matrix P P R :=
  Matrix.of fun x y ↦ ∑ k ∈ Finset.Icc x y, A x k * B k y

/-- Definitional formula for `triMul`. -/
theorem triMul_def {P R : Type*} [Preorder P] [LocallyFiniteOrder P]
    [AddCommMonoid R] [Mul R] (A B : Matrix P P R) :
    triMul A B = Matrix.of fun x y ↦ ∑ k ∈ Finset.Icc x y, A x k * B k y :=
  rfl

/-- Entry `(x, y)` of `triMul A B` equals `∑ k ∈ Finset.Icc x y, A x k * B k y`. -/
@[simp, grind =]
theorem triMul_apply {P R : Type*} [Preorder P] [LocallyFiniteOrder P]
    [AddCommMonoid R] [Mul R] (A B : Matrix P P R) (x y : P) :
    triMul A B x y = ∑ k ∈ Finset.Icc x y, A x k * B k y :=
  rfl

/-- Every entry of `triMul A B` strictly below the diagonal vanishes. -/
theorem triMul_eq_zero_of_lt {P R : Type*} [Preorder P] [LocallyFiniteOrder P]
    [AddCommMonoid R] [Mul R] (A B : Matrix P P R) {x y : P} (hyx : y < x) :
    triMul A B x y = 0 := by
  rw [triMul_apply, Finset.Icc_eq_empty (not_le_of_gt hyx), Finset.sum_empty]

/-- On a finite linearly ordered index type `P`, `triMul A B` agrees with the ordinary
matrix product `A * B` whenever `A` and `B` are upper-triangular. -/
theorem triMul_eq_mul {P R : Type*} [Fintype P] [LinearOrder P] [LocallyFiniteOrder P]
    [NonUnitalNonAssocSemiring R] (A B : Matrix P P R)
    (hA : ∀ x y, y < x → A x y = 0) (hB : ∀ x y, y < x → B x y = 0) :
    triMul A B = A * B := by
  ext x y
  rw [triMul_apply, Matrix.mul_apply]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hkx | hyk
  · rw [hA x k hkx, zero_mul]
  · rw [hB k y hyk, mul_zero]

/-- **Cauchy–Binet minor expansion for `triMul` on locally finite linear orders.** Over a
locally finite linearly ordered index type `P` and commutative ring `R`, if `A, B : Matrix P P R`
are upper-triangular and `i, j : Fin u → P` are strictly decreasing, then
`((triMul A B).submatrix i j).det` equals the finite sum over strictly decreasing tuples
`g : Fin u → P` satisfying `i k ≤ g k ≤ j k` for all `k` of
`(A.submatrix i g).det * (B.submatrix g j).det`. -/
theorem det_submatrix_triMul_upperTriangular {P R : Type*} [LinearOrder P]
    [LocallyFiniteOrder P] [CommRing R] {u : ℕ} (A B : Matrix P P R)
    (hA : ∀ x y, y < x → A x y = 0) (hB : ∀ x y, y < x → B x y = 0)
    (i j : Fin u → P) (hi : StrictAnti i) (hj : StrictAnti j) :
    ((triMul A B).submatrix i j).det =
      ∑ g ∈ (Fintype.piFinset fun k ↦ Finset.Icc (i k) (j k)).filter StrictAnti,
        (A.submatrix i g).det * (B.submatrix g j).det := by
  cases u with
  | zero =>
      have huniq :
          ((Fintype.piFinset fun k : Fin 0 ↦ Finset.Icc (i k) (j k)).filter StrictAnti) =
            {finZeroElim} := by
        ext g
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
        constructor
        · intro _
          ext k
          exact Fin.elim0 k
        · rintro rfl
          exact ⟨fun k ↦ Fin.elim0 k, fun a b hab ↦ Fin.elim0 a⟩
      rw [huniq, Finset.sum_singleton, det_isEmpty, det_isEmpty, det_isEmpty, mul_one]
  | succ u' =>
      let mMinus : P := min (i (Fin.last u')) (j (Fin.last u'))
      let mPlus : P := max (i 0) (j 0)
      have hi_mem : ∀ k : Fin (u' + 1), i k ∈ Finset.Icc mMinus mPlus := fun k ↦ by
        rw [Finset.mem_Icc]
        exact ⟨le_trans (min_le_left _ _) (hi.antitone (Fin.le_last k)),
          le_trans (hi.antitone (Fin.zero_le k)) (le_max_left _ _)⟩
      have hj_mem : ∀ k : Fin (u' + 1), j k ∈ Finset.Icc mMinus mPlus := fun k ↦ by
        rw [Finset.mem_Icc]
        exact ⟨le_trans (min_le_right _ _) (hj.antitone (Fin.le_last k)),
          le_trans (hj.antitone (Fin.zero_le k)) (le_max_right _ _)⟩
      let Q := Finset.Icc mMinus mPlus
      let A' : Matrix Q Q R := A.submatrix Subtype.val Subtype.val
      let B' : Matrix Q Q R := B.submatrix Subtype.val Subtype.val
      let i' : Fin (u' + 1) → Q := fun k ↦ ⟨i k, hi_mem k⟩
      let j' : Fin (u' + 1) → Q := fun k ↦ ⟨j k, hj_mem k⟩
      have hA' : ∀ x y : Q, y < x → A' x y = 0 := fun x y hyx ↦ hA x.1 y.1 hyx
      have hB' : ∀ x y : Q, y < x → B' x y = 0 := fun x y hyx ↦ hB x.1 y.1 hyx
      have hi' : StrictAnti i' := fun a b hab ↦ hi hab
      have hj' : StrictAnti j' := fun a b hab ↦ hj hab
      have hsub : (triMul A B).submatrix i j = (A' * B').submatrix i' j' := by
        ext a b
        simp only [submatrix_apply, triMul_apply, Matrix.mul_apply, A', B', i', j']
        rw [Finset.sum_coe_sort (Finset.Icc mMinus mPlus) fun k ↦ A (i a) k * B k (j b)]
        have hIcc_sub : Finset.Icc (i a) (j b) ⊆ Finset.Icc mMinus mPlus := by
          intro k hk
          rw [Finset.mem_Icc] at hk ⊢
          exact ⟨le_trans (Finset.mem_Icc.mp (hi_mem a)).1 hk.1,
            le_trans hk.2 (Finset.mem_Icc.mp (hj_mem b)).2⟩
        refine Finset.sum_subset hIcc_sub fun k _ hk ↦ ?_
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
        rcases hk with hkia | hjbk
        · rw [hA (i a) k hkia, zero_mul]
        · rw [hB k (j b) hjbk, mul_zero]
      rw [hsub, det_submatrix_mul_upperTriangular A' B' hA' hB' i' j' hi' hj']
      refine Finset.sum_bij (fun g' _ ↦ fun k ↦ (g'.1 k).1) ?_ ?_ ?_ ?_
      · intro g' hg'
        rw [Finset.mem_filter] at hg' ⊢
        refine ⟨Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_Icc.mpr (hg'.2 k),
          fun a b hab ↦ g'.2 hab⟩
      · intro g₁ _ g₂ _ h
        ext k
        exact congrFun h k
      · intro g hg
        rw [Finset.mem_filter, Fintype.mem_piFinset] at hg
        have hg_mem : ∀ k : Fin (u' + 1), g k ∈ Q := fun k ↦ by
          have hk := Finset.mem_Icc.mp (hg.1 k)
          rw [Finset.mem_Icc]
          exact ⟨le_trans (Finset.mem_Icc.mp (hi_mem k)).1 hk.1,
            le_trans hk.2 (Finset.mem_Icc.mp (hj_mem k)).2⟩
        refine ⟨⟨fun k ↦ ⟨g k, hg_mem k⟩, fun a b hab ↦ hg.2 hab⟩, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun k ↦
          ⟨(Finset.mem_Icc.mp (hg.1 k)).1, (Finset.mem_Icc.mp (hg.1 k)).2⟩⟩
      · intro g' _
        rfl

end TriMul

/-! ### 3. Determinant sign scaling by partition row lengths -/

section PartitionScale

private lemma prod_negOnePow_cast {ι R : Type*} [CommRing R] (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (Int.negOnePow (f i) : R) = (Int.negOnePow (∑ i ∈ s, f i) : R) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, Int.negOnePow_add, Units.val_mul, Int.cast_mul]

/-- **Determinant sign scaling by partition row lengths.** If `lam` and `nu` are Young diagrams
with at most `u` rows (`lam.colLen 0 ≤ u` and `nu.colLen 0 ≤ u`), then scaling entry `(i, j)` of
a `u × u` matrix `C` by `(-1) ^ (lam.rowLen i - nu.rowLen j - i + j)` multiplies `C.det` by
`(-1) ^ (lam.card - nu.card)`. -/
theorem det_neg_one_pow_partition_scale {R : Type*} [CommRing R] {u : ℕ}
    (lam nu : YoungDiagram) (hlam : lam.colLen 0 ≤ u) (hnu : nu.colLen 0 ≤ u)
    (C : Matrix (Fin u) (Fin u) R) :
    (Matrix.of fun i j : Fin u ↦
      (Int.negOnePow ((lam.rowLen i : ℤ) - (nu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)) : R) *
        C i j).det =
      (Int.negOnePow ((lam.card : ℤ) - (nu.card : ℤ)) : R) * C.det := by
  let rowSign : Fin u → R := fun i ↦ (Int.negOnePow ((lam.rowLen i : ℤ) - (i : ℤ)) : R)
  let colSign : Fin u → R := fun j ↦ (Int.negOnePow ((j : ℤ) - (nu.rowLen j : ℤ)) : R)
  let C' : Matrix (Fin u) (Fin u) R := Matrix.of fun i j : Fin u ↦ colSign j * C i j
  have hmat :
      (Matrix.of fun i j : Fin u ↦
        (Int.negOnePow ((lam.rowLen i : ℤ) - (nu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ)) : R) *
          C i j) =
        Matrix.of fun i j : Fin u ↦ rowSign i * C' i j := by
    ext i j
    simp only [Matrix.of_apply, rowSign, colSign, C']
    have hexp :
        (lam.rowLen i : ℤ) - (nu.rowLen j : ℤ) - (i : ℤ) + (j : ℤ) =
          ((lam.rowLen i : ℤ) - (i : ℤ)) + ((j : ℤ) - (nu.rowLen j : ℤ)) := by ring
    rw [hexp, Int.negOnePow_add, Units.val_mul, Int.cast_mul, mul_assoc]
  rw [hmat, Matrix.det_mul_column rowSign C', Matrix.det_mul_row colSign C, ← mul_assoc]
  congr 1
  simp only [rowSign, colSign, prod_negOnePow_cast]
  rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  have hsum_lam : ∑ i : Fin u, (lam.rowLen i : ℤ) = (lam.card : ℤ) := by
    have hcard := YoungDiagram.card_eq_sum_range_rowLen lam hlam
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ lam.rowLen i) u] at hcard
    exact_mod_cast hcard.symm
  have hsum_nu : ∑ j : Fin u, (nu.rowLen j : ℤ) = (nu.card : ℤ) := by
    have hcard := YoungDiagram.card_eq_sum_range_rowLen nu hnu
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ nu.rowLen j) u] at hcard
    exact_mod_cast hcard.symm
  have hexp_sum :
      (∑ i : Fin u, ((lam.rowLen i : ℤ) - (i : ℤ))) +
          ∑ j : Fin u, ((j : ℤ) - (nu.rowLen j : ℤ)) =
        (lam.card : ℤ) - (nu.card : ℤ) := by
    simp only [Finset.sum_sub_distrib, hsum_lam, hsum_nu]
    ring
  rw [hexp_sum]

end PartitionScale

end Papers.arxiv_2605_26775
