module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huynh Viet Khanh, Vo Hoang Thanh, "Matrix
   generators for the unit groups of $L_K(1,d)$", arXiv:2607.10351,
   https://arxiv.org/abs/2607.10351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Thompson.PrefixSubst
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2607_10351.DiagonalSubalgebra
public import Papers.arxiv_2607_10351.LeafMatrix

/-!
# The Monomial Subgroup and Thompson's Group $V$ in $L_K(1, 2)^\times$

This module formalizes monomial leaf-matrix presentations, Thompson's group $V = G_{2,1}$ and its
isomorphism with `ThompsonGroupV`, and the semidirect product decomposition
$\mathcal{M}_2(K) \simeq C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K^\times) \rtimes V$
(`prop:monomial-subgroup`, Section 6) from Huynh Viet Khanh and Vo Hoang Thanh,
*Matrix generators for the unit groups of $L_K(1,d)$* (`arXiv:2607.10351`).

## Main declarations

* `Papers.arxiv_2607_10351.IsMonomialMatrix`,
  `Papers.arxiv_2607_10351.isMonomialMatrix_coe_iff_isMonomial`: monomial matrix predicate and
  equivalence with canonical `PaperLib.Matrix.GeneralLinearGroup.IsMonomial`.
* `Papers.arxiv_2607_10351.thompsonV`, `Papers.arxiv_2607_10351.thompsonVHomeo`,
  `Papers.arxiv_2607_10351.thompsonVEquivThompsonGroupV`: Higman--Thompson group $V = G_{2,1}$
  in $L_K(1, 2)^\times$, its faithful Cantor-space action, and isomorphism `thompsonV K ≃*
  ThompsonGroupV`.
* `Papers.arxiv_2607_10351.monomialSubgroup`, `Papers.arxiv_2607_10351.monomialSubgroupEquiv`,
  `Papers.arxiv_2607_10351.monomialSubgroupEquivThompsonGroupV`: monomial subgroup
  $\mathcal{M}_2(K)$ and the semidirect product isomorphisms (`prop:monomial-subgroup`).

## Source correspondence

* Section 6 (`sec:subgroups`, Proposition 6.1 `prop:monomial-subgroup`) of `arXiv:2607.10351`.

## Formalization notes

None.
-/

public section

open scoped BigOperators
open TauCeti TauCeti.LeavittPathAlgebra

namespace Papers.arxiv_2607_10351

/-! ### Monomial matrices and row-reordered diagonal presentations -/

/-- A square matrix over a type with zero is *monomial* if each row and each column contains
a unique nonzero entry. -/
def IsMonomialMatrix {n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ i : Fin n, ∃! j : Fin n, M i j ≠ 0) ∧ (∀ j : Fin n, ∃! i : Fin n, M i j ≠ 0)

theorem isMonomialMatrix_def {n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R) :
    IsMonomialMatrix M =
      ((∀ i : Fin n, ∃! j : Fin n, M i j ≠ 0) ∧ (∀ j : Fin n, ∃! i : Fin n, M i j ≠ 0)) := by
  rw [IsMonomialMatrix]

@[simp]
theorem isMonomialMatrix_iff {n : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin n) (Fin n) R) :
    IsMonomialMatrix M ↔
      (∀ i : Fin n, ∃! j : Fin n, M i j ≠ 0) ∧ (∀ j : Fin n, ∃! i : Fin n, M i j ≠ 0) :=
  Iff.rfl

theorem isMonomialMatrix_iff_exists_perm {n : ℕ} {R : Type*} [Zero R]
    (M : Matrix (Fin n) (Fin n) R) :
    IsMonomialMatrix M ↔
      ∃ (σ : Equiv.Perm (Fin n)) (c : Fin n → R),
        (∀ j, c j ≠ 0) ∧ ∀ i j, M i j = if i = σ j then c j else 0 := by
  classical
  constructor
  · rintro ⟨hrow, hcol⟩
    choose σ hσ_ne hσ_uniq using hcol
    have hσ_inj : Function.Injective σ := fun j₁ j₂ heq ↦
      (hrow (σ j₁)).unique (hσ_ne j₁) (heq ▸ hσ_ne j₂)
    refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj),
      fun j ↦ M (σ j) j, hσ_ne, fun i j ↦ ?_⟩
    by_cases hij : i = σ j
    · simp [hij]
    · simp only [hij, Equiv.coe_ofBijective, ↓reduceIte]
      by_contra hne; exact hij (hσ_uniq j i hne)
  · rintro ⟨σ, c, hc, hM⟩
    refine ⟨fun i ↦ ⟨σ.symm i, by simp [hM, hc], fun j hj ↦ ?_⟩,
      fun j ↦ ⟨σ j, by simp [hM, hc], fun i hi ↦ ?_⟩⟩
    · by_contra hji
      have hij : i ≠ σ j := fun h ↦ hji (by simp [h])
      simp [hM, hij] at hj
    · by_contra hij; simp [hM, hij] at hi

/-- Equivalence between `IsMonomialMatrix` and canonical
`PaperLib.Matrix.GeneralLinearGroup.IsMonomial` for invertible matrices over any commutative
ring. -/
theorem isMonomialMatrix_coe_iff_isMonomial {n : ℕ} {R : Type*} [CommRing R]
    (U : GL (Fin n) R) :
    IsMonomialMatrix (U : Matrix (Fin n) (Fin n) R) ↔
      PaperLib.Matrix.GeneralLinearGroup.IsMonomial U :=
  (isMonomialMatrix_iff_exists_perm _).trans
    (PaperLib.Matrix.GeneralLinearGroup.isMonomial_def U).symm

theorem isMonomial_diagGL {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R] (t : Fin n → Rˣ) :
    PaperLib.Matrix.GeneralLinearGroup.IsMonomial (TauCeti.diagGL t) :=
  (PaperLib.Matrix.GeneralLinearGroup.isMonomial_def _).mpr
    ⟨1, fun j ↦ (t j : R), fun j ↦ Units.ne_zero (t j), fun i j ↦ by
      rw [TauCeti.diagGL_coe]
      split_ifs with h
      · subst h; exact Matrix.diagonal_apply_eq _ _
      · exact Matrix.diagonal_apply_ne _ h⟩

theorem isMonomial_one {n : ℕ} {R : Type*} [CommRing R] [Nontrivial R] :
    PaperLib.Matrix.GeneralLinearGroup.IsMonomial (1 : GL (Fin n) R) := by
  simpa only [map_one] using isMonomial_diagGL (n := n) (R := R) 1

theorem isMonomialMatrix_diagonal {n : ℕ} {R : Type*} [Zero R]
    {d : Fin n → R} (hd : ∀ i : Fin n, d i ≠ 0) :
    IsMonomialMatrix (Matrix.diagonal d) :=
  (isMonomialMatrix_iff_exists_perm _).mpr
    ⟨1, d, hd, fun i j ↦ by by_cases h : i = j <;> simp [h]⟩

theorem isMonomialMatrix_one {n : ℕ} {R : Type*} [MulZeroOneClass R] [Nontrivial R] :
    IsMonomialMatrix (1 : Matrix (Fin n) (Fin n) R) := by
  rw [← Matrix.diagonal_one]; exact isMonomialMatrix_diagonal fun _ ↦ one_ne_zero

/-- Reordering an ordered $d$-ary leaf set by a permutation `e : Fin n ≃ Fin n`. -/
def OrderedLeafSet.reindex {d n : ℕ} (A : OrderedLeafSet d n) (e : Fin n ≃ Fin n) :
    OrderedLeafSet d n where
  word i := A.word (e i)
  injective := A.injective.comp e.injective
  isLeafSet := by
    have himg : Finset.univ.image (fun i ↦ A.word (e i)) = Finset.univ.image A.word := by
      ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
    rw [himg]; exact A.isLeafSet

@[simp]
theorem OrderedLeafSet.reindex_word {d n : ℕ} (A : OrderedLeafSet d n) (e : Fin n ≃ Fin n)
    (i : Fin n) : (A.reindex e).word i = A.word (e i) := by
  rw [OrderedLeafSet.reindex]

/-- After reordering the rows (`A`), any leaf-matrix presentation with monomial matrix `M` over a
field `K` takes the diagonal form `leafMatrix K A' (Matrix.diagonal _) B` over `Kˣ`. -/
theorem exists_diagonal_eq_of_isMonomialMatrix (K : Type*) [Field K] {d n : ℕ}
    (A B : OrderedLeafSet d n) (M : Matrix (Fin n) (Fin n) K) (hM : IsMonomialMatrix M) :
    ∃ (A' : OrderedLeafSet d n) (t : Fin n → Kˣ),
      leafMatrix K A M B = leafMatrix K A' (Matrix.diagonal fun i ↦ (t i : K)) B := by
  obtain ⟨σ, c, hc, hMc⟩ := (isMonomialMatrix_iff_exists_perm M).mp hM
  let t : Fin n → Kˣ := fun j ↦ Units.mk0 (c j) (hc j)
  refine ⟨A.reindex σ, t, ?_⟩
  rw [leafMatrix_def, Finset.sum_comm, leafMatrix_def]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (σ j)
      (fun i _ hij ↦ by simp [hMc i j, hij]) (fun hj ↦ absurd (Finset.mem_univ _) hj),
    Finset.sum_eq_single j
      (fun i _ hij ↦ by simp [Matrix.diagonal_apply_ne _ hij])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp [hMc (σ j) j, t]

/-- Unit form of `exists_diagonal_eq_of_isMonomialMatrix` for
`PaperLib.Matrix.GeneralLinearGroup.IsMonomial`. -/
theorem exists_diagGL_eq_of_isMonomial (K : Type*) [Field K] {d n : ℕ} [NeZero d]
    (A B : OrderedLeafSet d n) (U : GL (Fin n) K)
    (hU : PaperLib.Matrix.GeneralLinearGroup.IsMonomial U) :
    ∃ (A' : OrderedLeafSet d n) (t : Fin n → Kˣ),
      leafMatrixUnit K A U B = leafMatrixUnit K A' (TauCeti.diagGL t) B := by
  obtain ⟨A', t, h⟩ := exists_diagonal_eq_of_isMonomialMatrix K A B
    (U : Matrix (Fin n) (Fin n) K) ((isMonomialMatrix_coe_iff_isMonomial U).mpr hU)
  exact ⟨A', t, by ext; simpa [coe_leafMatrixUnit, TauCeti.diagGL_coe] using h⟩

theorem leafMatrix_mul_realWord_append (K : Type*) [CommRing K] {d n : ℕ} [NeZero d]
    (A B : OrderedLeafSet d n) (M : Matrix (Fin n) (Fin n) K) (j : Fin n) (δ : Word d) :
    leafMatrix K A M B * realWord K d (B.word j ++ δ) =
      ∑ i : Fin n, M i j • realWord K d (A.word i ++ δ) := by
  rw [leafMatrix_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_eq_single j]
  · simp only [realWord_append, Algebra.smul_def, mul_assoc]
    rw [← mul_assoc (ghostWord K d (B.word j)), OrderedLeafSet.ghostWord_mul_realWord]; simp
  · intro l _ hlj; simp only [mul_assoc]
    rw [← List.append_nil (B.word l), ghostWord_mul_realWord_of_incomparable
      (prefixIncomparable_append_left (B.prefixIncomparable hlj) [] δ), mul_zero, mul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

theorem leafMatrixUnit_diag_mul_realWord_append (K : Type*) [Field K] {d n : ℕ} [NeZero d]
    (A B : OrderedLeafSet d n) (t : Fin n → Kˣ) (j : Fin n) (δ : Word d) :
    ((leafMatrixUnit K A (TauCeti.diagGL t) B : (leavittAlgebra K d)ˣ) : leavittAlgebra K d) *
      realWord K d (B.word j ++ δ) = (t j : K) • realWord K d (A.word j ++ δ) := by
  rw [coe_leafMatrixUnit, TauCeti.diagGL_coe, leafMatrix_mul_realWord_append,
    Finset.sum_eq_single j]
  · simp
  · exact fun i _ hij ↦ by simp [Matrix.diagonal_apply_ne _ hij]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private theorem prefixWord_eq_append_of_mem_cylinder {d : ℕ} {u : Word d} {ξ : CantorSpace d}
    (h : ξ ∈ cylinder u) {M : ℕ} (hM : u.length ≤ M) :
    (List.ofFn fun m : Fin M ↦ ξ m.val) =
      u ++ List.ofFn fun m : Fin (M - u.length) ↦ ξ (u.length + m.val) := by
  apply List.ext_getElem (by simp; omega)
  intro m hm₁ _; simp only [List.getElem_ofFn]
  by_cases hm : m < u.length
  · rw [List.getElem_append_left hm]; exact mem_cylinder_iff.mp h ⟨m, hm⟩
  · rw [List.getElem_append_right (Nat.le_of_not_gt hm)]
    simp only [List.getElem_ofFn]; congr 1; omega

theorem false_of_smul_realWord_eq_smul_of_ne {K : Type*} [Field K] {u v : Word 2}
    {a b : K} (ha : a ≠ 0) (huv : u ≠ v) (heq : a • realWord K 2 u = b • realWord K 2 v) :
    False := by
  let s : Finset (Word 2) := {u, v}
  let c : Word 2 → K := fun w ↦ (if w = u then a else 0) + (if w = v then -b else 0)
  have hsum : ∑ w ∈ s, c w • realWord K 2 w = 0 := by
    simp only [c, add_smul, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single u (fun w _ hw ↦ by simp [hw]) (by simp [s]),
      Finset.sum_eq_single v (fun w _ hw ↦ by simp [hw]) (by simp [s])]
    simp [heq]
  have hcoeff := linearIndependent_iff'.mp (linearIndependent_realWord K (by decide : 2 ≤ 2))
    s c hsum u (Finset.mem_insert_self _ _)
  simp only [c, ↓reduceIte, huv, add_zero] at hcoeff; exact ha hcoeff

/-! ### Uniform-layer right refinement -/

/-- Maximum word length in an ordered $d$-ary leaf set. -/
def OrderedLeafSet.maxWordLen {d n : ℕ} (A : OrderedLeafSet d n) : ℕ :=
  Finset.univ.sup fun i ↦ (A.word i).length

theorem OrderedLeafSet.length_le_maxWordLen {d n : ℕ} (A : OrderedLeafSet d n) (i : Fin n) :
    (A.word i).length ≤ A.maxWordLen :=
  Finset.le_sup (f := fun j ↦ (A.word j).length) (Finset.mem_univ i)

private theorem OrderedLeafSet.append_eq_append_iff {d n : ℕ} [NeZero d] (A : OrderedLeafSet d n)
    {i₁ i₂ : Fin n} {w₁ w₂ : Word d} :
    A.word i₁ ++ w₁ = A.word i₂ ++ w₂ ↔ i₁ = i₂ ∧ w₁ = w₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  let η : CantorSpace d := fun _ ↦ ⟨0, NeZero.pos d⟩
  let ξ : CantorSpace d := prependWord (A.word i₁ ++ w₁) η
  have h1 : ξ ∈ cylinder (A.word i₁) :=
    cylinder_subset_cylinder_of_prefix ⟨w₁, rfl⟩ (prependWord_mem_cylinder _ η)
  have h2 : ξ ∈ cylinder (A.word i₂) := by
    have hξ : ξ = prependWord (A.word i₂ ++ w₂) η := by dsimp [ξ]; rw [h]
    rw [hξ]; exact cylinder_subset_cylinder_of_prefix ⟨w₂, rfl⟩ (prependWord_mem_cylinder _ η)
  have hi : i₁ = i₂ := A.injective ((isLeafSet_iff.mp A.isLeafSet ξ).unique
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i₁), h1⟩
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i₂), h2⟩)
  exact ⟨hi, List.append_cancel_left (hi ▸ h)⟩

/-- Map extending a leaf index `i` and a length-`(N - (B.word i).length)` suffix to a word of
length `N`. -/
def extendWordToLayer {d n : ℕ} [NeZero d] (B : OrderedLeafSet d n) (N : ℕ)
    (p : Σ i : Fin n, (Fin (N - (B.word i).length) → Fin d)) : Fin N → Fin d :=
  fun k ↦ if hk : k.val < (B.word p.1).length then (B.word p.1)[k.val]
    else if hk2 : k.val - (B.word p.1).length < N - (B.word p.1).length then
      p.2 ⟨k.val - (B.word p.1).length, hk2⟩
    else ⟨0, NeZero.pos d⟩

private theorem list_ofFn_extendWordToLayer {d n : ℕ} [NeZero d] (B : OrderedLeafSet d n) {N : ℕ}
    (hN : ∀ i : Fin n, (B.word i).length ≤ N)
    (p : Σ i : Fin n, (Fin (N - (B.word i).length) → Fin d)) :
    List.ofFn (extendWordToLayer B N p) = B.word p.1 ++ List.ofFn p.2 := by
  have hlen := hN p.1
  apply List.ext_getElem (by simp; omega)
  intro k hk₁ _; simp only [List.getElem_ofFn, extendWordToLayer]
  by_cases hk : k < (B.word p.1).length
  · simp [hk, List.getElem_append_left hk]
  · have hk2 : k - (B.word p.1).length < N - (B.word p.1).length := by simp at hk₁; omega
    simp [hk, hk2, List.getElem_append_right (Nat.le_of_not_gt hk)]

theorem extendWordToLayer_bijective {d n : ℕ} [NeZero d] (B : OrderedLeafSet d n) {N : ℕ}
    (hN : ∀ i : Fin n, (B.word i).length ≤ N) :
    Function.Bijective (extendWordToLayer B N) := by
  constructor
  · rintro ⟨i₁, w₁⟩ ⟨i₂, w₂⟩ heq
    have hword : B.word i₁ ++ List.ofFn w₁ = B.word i₂ ++ List.ofFn w₂ := by
      rw [← list_ofFn_extendWordToLayer B hN ⟨i₁, w₁⟩,
        ← list_ofFn_extendWordToLayer B hN ⟨i₂, w₂⟩, heq]
    obtain ⟨rfl, hw⟩ := B.append_eq_append_iff.mp hword
    rw [List.ofFn_injective hw]
  · intro y
    let η : CantorSpace d := fun _ ↦ ⟨0, NeZero.pos d⟩
    let ξ : CantorSpace d := prependWord (List.ofFn y) η
    obtain ⟨u, ⟨huB, hξu⟩, _⟩ := isLeafSet_iff.mp B.isLeafSet ξ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huB
    have hle : (B.word i).length ≤ N := hN i
    refine ⟨⟨i, fun k ↦ y ⟨(B.word i).length + k.val, by omega⟩⟩, funext fun k ↦ ?_⟩
    simp only [extendWordToLayer]
    by_cases hk : k.val < (B.word i).length
    · simp only [hk, ↓reduceDIte]
      have h1 := mem_cylinder_iff.mp hξu ⟨k.val, hk⟩
      have h2 := mem_cylinder_iff.mp (prependWord_mem_cylinder (List.ofFn y) η) ⟨k.val, by simp⟩
      simp only [ξ, List.getElem_ofFn] at h1 h2; rw [← h1, h2]
    · have hk2 : k.val - (B.word i).length < N - (B.word i).length := by omega
      simp only [hk, hk2, ↓reduceDIte]; congr 1; ext; dsimp only; omega

/-- Refining a diagonal leaf-matrix presentation on the right to `uniformLayerLeafSet d N` for
any `N` bounding the right-hand word lengths. -/
theorem exists_refine_right_to_uniformLayer (K : Type*) [Field K] {d n : ℕ} [NeZero d]
    (A B : OrderedLeafSet d n) (t : Fin n → Kˣ) {N : ℕ}
    (hN : ∀ i : Fin n, (B.word i).length ≤ N) :
    ∃ (A' : OrderedLeafSet d (d ^ N)) (t' : Fin (d ^ N) → Kˣ),
      leafMatrixUnit K A (TauCeti.diagGL t) B =
        leafMatrixUnit K A' (TauCeti.diagGL t') (uniformLayerLeafSet d N) ∧
      ∀ k : Fin (d ^ N), t' k = t ((layerEquiv d N).trans
        (Equiv.ofBijective (extendWordToLayer B N)
          (extendWordToLayer_bijective B hN)).symm k).1 := by
  let extEquiv : (Σ i : Fin n, (Fin (N - (B.word i).length) → Fin d)) ≃ (Fin N → Fin d) :=
    Equiv.ofBijective (extendWordToLayer B N) (extendWordToLayer_bijective B hN)
  let idxEquiv : Fin (d ^ N) ≃ Σ i : Fin n, (Fin (N - (B.word i).length) → Fin d) :=
    (layerEquiv d N).trans extEquiv.symm
  have hext_word : ∀ k : Fin (d ^ N),
      (uniformLayerLeafSet d N).word k =
        B.word (idxEquiv k).1 ++ List.ofFn (idxEquiv k).2 := fun k ↦ by
    rw [uniformLayerLeafSet_word, ← extEquiv.apply_symm_apply (layerEquiv d N k)]
    change List.ofFn (extendWordToLayer B N (idxEquiv k)) = _
    exact list_ofFn_extendWordToLayer B hN (idxEquiv k)
  let leftWord : Fin (d ^ N) → Word d :=
    fun k ↦ A.word (idxEquiv k).1 ++ List.ofFn (idxEquiv k).2
  have hleft_inj : Function.Injective leftWord := fun k₁ k₂ heq ↦ by
    have hword : A.word (idxEquiv k₁).1 ++ List.ofFn (idxEquiv k₁).2 =
        A.word (idxEquiv k₂).1 ++ List.ofFn (idxEquiv k₂).2 := heq
    obtain ⟨hi, hw⟩ := A.append_eq_append_iff.mp hword
    apply idxEquiv.injective
    rcases h1 : idxEquiv k₁ with ⟨i₁, w₁⟩; rcases h2 : idxEquiv k₂ with ⟨i₂, w₂⟩
    have hi' : i₁ = i₂ := by rw [h1, h2] at hi; exact hi
    subst hi'
    have hw' : w₁ = w₂ := List.ofFn_injective (by rw [h1, h2] at hw; exact hw)
    subst hw'; rfl
  have hleft_incomp : ∀ a b : Fin (d ^ N), a ≠ b →
      PrefixIncomparable (leftWord a) (leftWord b) := by
    have hnot : ∀ a b : Fin (d ^ N), a ≠ b → ¬ (leftWord a <+: leftWord b) := by
      rintro a b hab ⟨s, hs⟩
      have h1 : A.word (idxEquiv a).1 ++ (List.ofFn (idxEquiv a).2 ++ s) =
          A.word (idxEquiv b).1 ++ List.ofFn (idxEquiv b).2 := by
        simpa [leftWord, List.append_assoc] using hs
      obtain ⟨hi, hw⟩ := A.append_eq_append_iff.mp h1
      have hlen := congrArg List.length hw
      simp only [List.length_append, List.length_ofFn, hi] at hlen
      have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact hab (hleft_inj (by simpa [hs0] using hs))
    exact fun a b hab ↦ prefixIncomparable_iff.mpr ⟨hnot a b hab, hnot b a hab.symm⟩
  have hleft_leaf : IsLeafSet d (Finset.univ.image leftWord) := by
    rw [isLeafSet_iff]; intro ξ
    obtain ⟨u, ⟨huA, hξu⟩, _⟩ := isLeafSet_iff.mp A.isLeafSet ξ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huA
    let w : Fin (N - (B.word i).length) → Fin d := fun m ↦ ξ ((A.word i).length + m.val)
    let k₀ : Fin (d ^ N) := idxEquiv.symm ⟨i, w⟩
    have hlw : leftWord k₀ = A.word i ++ List.ofFn w :=
      congrArg (fun p : Σ j : Fin n, (Fin (N - (B.word j).length) → Fin d) ↦
        A.word p.1 ++ List.ofFn p.2) (idxEquiv.apply_symm_apply ⟨i, w⟩)
    have hξk₀ : ξ ∈ cylinder (leftWord k₀) := hlw ▸ mem_cylinder_iff.mpr fun m ↦ by
      by_cases hm : m.val < (A.word i).length
      · rw [List.getElem_append_left hm]; exact mem_cylinder_iff.mp hξu ⟨m.val, hm⟩
      · rw [List.getElem_append_right (Nat.le_of_not_gt hm), List.getElem_ofFn]
        simp only [w, Nat.add_sub_of_le (Nat.le_of_not_gt hm)]
    refine ⟨leftWord k₀, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k₀), hξk₀⟩, ?_⟩
    rintro v ⟨hv, hξv⟩; obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv; by_contra hne
    exact Set.disjoint_left.mp (disjoint_cylinder_of_incomparable
      (hleft_incomp k k₀ fun hk ↦ hne (by rw [hk]))) hξv hξk₀
  let A' : OrderedLeafSet d (d ^ N) :=
    { word := leftWord, injective := hleft_inj, isLeafSet := hleft_leaf }
  let t' : Fin (d ^ N) → Kˣ := fun k ↦ t (idxEquiv k).1
  refine ⟨A', t', ?_, fun k ↦ rfl⟩
  ext; simp only [coe_leafMatrixUnit, TauCeti.diagGL_coe, leafMatrix_def]
  have hdiag : ∀ {m : ℕ} (C D : OrderedLeafSet d m) (s : Fin m → Kˣ),
      (∑ i : Fin m, ∑ j : Fin m, algebraMap K (leavittAlgebra K d)
        (Matrix.diagonal (fun r ↦ (s r : K)) i j) *
        realWord K d (C.word i) * ghostWord K d (D.word j)) =
      ∑ i : Fin m, algebraMap K (leavittAlgebra K d) (s i : K) *
        (realWord K d (C.word i) * ghostWord K d (D.word i)) := fun C D s ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single i (fun j _ hij ↦ by simp [Matrix.diagonal_apply_ne _ (Ne.symm hij)])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [mul_assoc]
  rw [hdiag A B t, hdiag A' (uniformLayerLeafSet d N) t']
  have hrefine : ∀ i : Fin n,
      algebraMap K (leavittAlgebra K d) (t i : K) *
        (realWord K d (A.word i) * ghostWord K d (B.word i)) =
      ∑ w : Fin (N - (B.word i).length) → Fin d,
        algebraMap K (leavittAlgebra K d) (t i : K) *
          (realWord K d (A.word i ++ List.ofFn w) *
            ghostWord K d (B.word i ++ List.ofFn w)) := fun i ↦ by
    rw [realWord_mul_ghostWord_eq_sum_layer K (A.word i) (B.word i) (N - (B.word i).length),
      Finset.mul_sum]
  simp_rw [hrefine]
  rw [← Fintype.sum_sigma (f := fun p : Σ i : Fin n, (Fin (N - (B.word i).length) → Fin d) ↦
    algebraMap K (leavittAlgebra K d) (t p.1 : K) *
      (realWord K d (A.word p.1 ++ List.ofFn p.2) *
        ghostWord K d (B.word p.1 ++ List.ofFn p.2)))]
  refine Fintype.sum_bijective idxEquiv.symm idxEquiv.symm.bijective _ _ fun p ↦ ?_
  have hp : idxEquiv (idxEquiv.symm p) = p := idxEquiv.apply_symm_apply p
  rw [hext_word]
  change algebraMap K (leavittAlgebra K d) (t p.1 : K) *
      (realWord K d (A.word p.1 ++ List.ofFn p.2) *
        ghostWord K d (B.word p.1 ++ List.ofFn p.2)) =
    algebraMap K (leavittAlgebra K d) (t (idxEquiv (idxEquiv.symm p)).1 : K) *
      (realWord K d (A.word (idxEquiv (idxEquiv.symm p)).1 ++
          List.ofFn (idxEquiv (idxEquiv.symm p)).2) *
        ghostWord K d (B.word (idxEquiv (idxEquiv.symm p)).1 ++
          List.ofFn (idxEquiv (idxEquiv.symm p)).2))
  rw [hp]

/-! ### Thompson's group $V$, Cantor-space action, and `ThompsonGroupV` -/

@[simp]
theorem dropWord_prependWord {d : ℕ} (u : Word d) (η : CantorSpace d) :
    dropWord u (prependWord u η) = η := by
  funext k; simp [dropWord_apply, PiNat.prependWord_apply_length_add]

theorem prependWord_dropWord_of_mem_cylinder {d : ℕ} {u : Word d} {ξ : CantorSpace d}
    (h : ξ ∈ cylinder u) : prependWord u (dropWord u ξ) = ξ := by
  funext n; by_cases hn : n < u.length
  · rw [prependWord_apply_lt u _ hn]; exact (mem_cylinder_iff.mp h ⟨n, hn⟩).symm
  · have hle : u.length ≤ n := Nat.le_of_not_gt hn
    rw [prependWord_apply_ge u _ hle, dropWord_apply, Nat.add_sub_of_le hle]

theorem eq_of_forall_prependWord_eq {d : ℕ} (hd2 : 2 ≤ d) {u v : Word d}
    (h : ∀ η : CantorSpace d, prependWord u η = prependWord v η) : u = v := by
  let η₀ : CantorSpace d := fun _ ↦ ⟨0, by omega⟩
  let η₁ : CantorSpace d := fun _ ↦ ⟨1, by omega⟩
  have h0 := congrFun (h η₀); have h1 := congrFun (h η₁)
  have hlen : u.length = v.length := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have e0 := h0 u.length; have e1 := h1 u.length
      rw [prependWord_apply_ge u _ (le_refl _), prependWord_apply_lt v _ hlt] at e0 e1
      exact absurd (Fin.ext_iff.mp (e0.trans e1.symm)) Nat.zero_ne_one
    · have e0 := h0 v.length; have e1 := h1 v.length
      rw [prependWord_apply_lt u _ hgt, prependWord_apply_ge v _ (le_refl _)] at e0 e1
      exact absurd (Fin.ext_iff.mp (e0.symm.trans e1)) Nat.zero_ne_one
  apply List.ext_getElem hlen; intro k hk₁ hk₂; have ek := h0 k
  rwa [prependWord_apply_lt u _ hk₁, prependWord_apply_lt v _ hk₂] at ek

theorem OrderedLeafSet.existsUnique_mem_cylinder {d n : ℕ} (B : OrderedLeafSet d n)
    (ξ : CantorSpace d) : ∃! i : Fin n, ξ ∈ cylinder (B.word i) := by
  obtain ⟨u, ⟨huB, hξu⟩, hu_uniq⟩ := isLeafSet_iff.mp B.isLeafSet ξ
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp huB
  exact ⟨i, hξu, fun j hj ↦
    B.injective (hu_uniq (B.word j) ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩)⟩

/-- The unique leaf index `i : Fin n` of `B` whose cylinder contains `ξ`. -/
noncomputable def OrderedLeafSet.leafIdx {d n : ℕ} (B : OrderedLeafSet d n)
    (ξ : CantorSpace d) : Fin n :=
  Classical.choose (B.existsUnique_mem_cylinder ξ)

theorem OrderedLeafSet.mem_cylinder_leafIdx {d n : ℕ} (B : OrderedLeafSet d n)
    (ξ : CantorSpace d) : ξ ∈ cylinder (B.word (B.leafIdx ξ)) :=
  (Classical.choose_spec (B.existsUnique_mem_cylinder ξ)).1

theorem OrderedLeafSet.leafIdx_eq_of_mem_cylinder {d n : ℕ} (B : OrderedLeafSet d n)
    {ξ : CantorSpace d} {i : Fin n} (h : ξ ∈ cylinder (B.word i)) : B.leafIdx ξ = i :=
  ((Classical.choose_spec (B.existsUnique_mem_cylinder ξ)).2 i h).symm

@[simp]
theorem OrderedLeafSet.leafIdx_prependWord {d n : ℕ} (B : OrderedLeafSet d n)
    (i : Fin n) (η : CantorSpace d) : B.leafIdx (prependWord (B.word i) η) = i :=
  B.leafIdx_eq_of_mem_cylinder (prependWord_mem_cylinder (B.word i) η)

/-- Canonical equivalence `Fin 2 ≃ Bool` (`0 ↦ false`, `1 ↦ true`). -/
def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun | 0 => false | 1 => true
  invFun | false => 0 | true => 1
  left_inv | 0 => rfl | 1 => rfl
  right_inv | false => rfl | true => rfl

/-- Canonical homeomorphism `CantorSpace 2 ≃ₜ (ℕ → Bool)` induced by `finTwoEquivBool`. -/
def finTwoCantorHomeo : CantorSpace 2 ≃ₜ (ℕ → Bool) where
  toFun ξ k := finTwoEquivBool (ξ k)
  invFun x k := finTwoEquivBool.symm (x k)
  left_inv ξ := funext fun k ↦ finTwoEquivBool.left_inv (ξ k)
  right_inv x := funext fun k ↦ finTwoEquivBool.right_inv (x k)
  continuous_toFun := continuous_pi fun k ↦ continuous_of_discreteTopology.comp (continuous_apply k)
  continuous_invFun :=
    continuous_pi fun k ↦ continuous_of_discreteTopology.comp (continuous_apply k)

@[simp]
theorem finTwoCantorHomeo_prependWord (u : Word 2) (η : CantorSpace 2) :
    finTwoCantorHomeo (prependWord u η) =
      PiNat.prependWord (u.map finTwoEquivBool) (finTwoCantorHomeo η) := by
  funext k; by_cases hk : k < u.length
  · simp [finTwoCantorHomeo, prependWord_apply_lt _ _ hk, PiNat.prependWord_apply_of_lt, hk]
  · have hle : u.length ≤ k := Nat.le_of_not_gt hk
    simp [finTwoCantorHomeo, prependWord_apply_ge _ _ hle, PiNat.prependWord_apply_of_le, hle]

private theorem finTwoCantorHomeo_mem_wordCylinder {u : Word 2} {ξ : CantorSpace 2} :
    finTwoCantorHomeo ξ ∈ PiNat.wordCylinder (u.map finTwoEquivBool) ↔ ξ ∈ cylinder u := by
  rw [PiNat.mem_wordCylinder_iff, mem_cylinder_iff]
  simp only [List.length_map, List.getElem_map]
  exact ⟨fun h k ↦ finTwoEquivBool.injective (h k.val k.isLt),
    fun h i hi ↦ congrArg finTwoEquivBool (h ⟨i, hi⟩)⟩

private theorem finTwoCantorHomeo_symm_mem_cylinder {u : List Bool} {x : ℕ → Bool} :
    finTwoCantorHomeo.symm x ∈ cylinder (u.map finTwoEquivBool.symm) ↔
      x ∈ PiNat.wordCylinder u := by
  have hu : (u.map finTwoEquivBool.symm).map finTwoEquivBool = u := by
    simp [List.map_map]
  have hx : finTwoCantorHomeo (finTwoCantorHomeo.symm x) = x :=
    finTwoCantorHomeo.apply_symm_apply x
  have hmem := finTwoCantorHomeo_mem_wordCylinder (u := u.map finTwoEquivBool.symm)
    (ξ := finTwoCantorHomeo.symm x)
  rw [hu, hx] at hmem
  exact hmem.symm

private noncomputable def OrderedLeafSet.toTreeEquiv {n : ℕ} (A : OrderedLeafSet 2 n) :
    Σ t : BinaryTree Unit,
      {e : Fin t.numLeaves ≃ Fin n // ∀ p, (A.word (e p)).map finTwoEquivBool = t.leafAddr p} :=
  let S : Finset (List Bool) := Finset.univ.image fun i ↦ (A.word i).map finTwoEquivBool
  have hS_inc : (S : Set (List Bool)).Pairwise PiNat.Incomparable := by
    intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    have hij : i ≠ j := fun h ↦ huv (by rw [h])
    refine PiNat.disjoint_wordCylinder_iff_incomparable.mp (Set.disjoint_left.mpr fun x h1 h2 ↦ ?_)
    have hx1 : finTwoCantorHomeo.symm x ∈ cylinder (A.word i) := by
      have h1' : finTwoCantorHomeo.symm x ∈
          cylinder ((List.map finTwoEquivBool (A.word i)).map finTwoEquivBool.symm) :=
        finTwoCantorHomeo_symm_mem_cylinder.mpr h1
      simpa [List.map_map] using h1'
    have hx2 : finTwoCantorHomeo.symm x ∈ cylinder (A.word j) := by
      have h2' : finTwoCantorHomeo.symm x ∈
          cylinder ((List.map finTwoEquivBool (A.word j)).map finTwoEquivBool.symm) :=
        finTwoCantorHomeo_symm_mem_cylinder.mpr h2
      simpa [List.map_map] using h2'
    exact Set.disjoint_left.mp (disjoint_cylinder_of_incomparable (A.prefixIncomparable hij))
      hx1 hx2
  have hcov : (⋃ u ∈ S, PiNat.wordCylinder u) = Set.univ := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion₂.mpr ⟨(A.word (A.leafIdx (finTwoCantorHomeo.symm x))).map finTwoEquivBool,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), by
      have hmem := finTwoCantorHomeo_mem_wordCylinder.mpr
        (A.mem_cylinder_leafIdx (finTwoCantorHomeo.symm x))
      rwa [finTwoCantorHomeo.apply_symm_apply] at hmem⟩
  let t := (BinaryTree.exists_unique_tree_of_cone_partition hS_inc hcov).choose
  have ht : t.leaves.toFinset = S :=
    (BinaryTree.exists_unique_tree_of_cone_partition hS_inc hcov).choose_spec.1
  have hmemS (p : Fin t.numLeaves) : ∃ i : Fin n, (A.word i).map finTwoEquivBool = t.leafAddr p :=
    let ⟨i, _, hi⟩ := Finset.mem_image.mp (ht ▸ List.mem_toFinset.mpr (t.leafAddr_mem_leaves p))
    ⟨i, hi⟩
  have hmemT (i : Fin n) : ∃ p : Fin t.numLeaves, t.leafAddr p = (A.word i).map finTwoEquivBool :=
    BinaryTree.mem_leaves_iff_exists_leafAddr.mp
      (List.mem_toFinset.mp (ht.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hinj : Function.Injective (fun i ↦ (A.word i).map finTwoEquivBool) := fun i j h ↦
    A.injective (by simpa [List.map_map] using congrArg (List.map finTwoEquivBool.symm) h)
  ⟨t, ⟨{ toFun := fun p ↦ (hmemS p).choose
         invFun := fun i ↦ (hmemT i).choose
         left_inv := fun p ↦
           t.leafAddr_injective ((hmemT _).choose_spec.trans (hmemS p).choose_spec)
         right_inv := fun i ↦ hinj ((hmemS _).choose_spec.trans (hmemT i).choose_spec) },
       fun p ↦ (hmemS p).choose_spec⟩⟩

private noncomputable def treePairOfLeafSets {n : ℕ} (A B : OrderedLeafSet 2 n) : ThompsonGroupV :=
  let tB := B.toTreeEquiv; let tA := A.toTreeEquiv
  ThompsonGroupV.mkTreePair tB.1 tA.1 (tB.2.1.trans tA.2.1.symm)

private theorem treePairOfLeafSets_smul_prependWord {n : ℕ} (A B : OrderedLeafSet 2 n)
    (i : Fin n) (η : CantorSpace 2) :
    treePairOfLeafSets A B • finTwoCantorHomeo (prependWord (B.word i) η) =
      finTwoCantorHomeo (prependWord (A.word i) η) := by
  let tB := B.toTreeEquiv; let tA := A.toTreeEquiv
  have hB : List.map finTwoEquivBool (B.word i) = tB.1.leafAddr (tB.2.1.symm i) := by
    have h := tB.2.2 (tB.2.1.symm i)
    rwa [tB.2.1.apply_symm_apply] at h
  have hA : tA.1.leafAddr (tA.2.1.symm i) = List.map finTwoEquivBool (A.word i) := by
    have h := tA.2.2 (tA.2.1.symm i)
    rw [tA.2.1.apply_symm_apply] at h
    exact h.symm
  change ThompsonGroupV.mkTreePair tB.1 tA.1 (tB.2.1.trans tA.2.1.symm) •
    finTwoCantorHomeo (prependWord (B.word i) η) = _
  rw [finTwoCantorHomeo_prependWord, hB, ThompsonGroupV.mkTreePair_smul_prependWord,
    Equiv.trans_apply, Equiv.apply_symm_apply, hA, finTwoCantorHomeo_prependWord]

/-- The homeomorphism of `CantorSpace 2` induced by a binary tree pair `(A, B)`, sending
`prependWord (B.word i) η ↦ prependWord (A.word i) η`. -/
noncomputable def leafHomeo {n : ℕ} (A B : OrderedLeafSet 2 n) :
    CantorSpace 2 ≃ₜ CantorSpace 2 :=
  finTwoCantorHomeo.trans
    (((treePairOfLeafSets A B : (ℕ → Bool) ≃ₜ (ℕ → Bool))).trans finTwoCantorHomeo.symm)

@[simp]
theorem leafHomeo_prependWord {n : ℕ} (A B : OrderedLeafSet 2 n) (i : Fin n) (η : CantorSpace 2) :
    leafHomeo A B (prependWord (B.word i) η) = prependWord (A.word i) η := by
  simp only [leafHomeo, Homeomorph.trans_apply]
  rw [← ThompsonGroupV.smul_def, treePairOfLeafSets_smul_prependWord,
    finTwoCantorHomeo.symm_apply_apply]

private theorem leafHomeo_self {n : ℕ} (A : OrderedLeafSet 2 n) :
    leafHomeo A A = Homeomorph.refl (CantorSpace 2) := by
  ext ξ : 1
  conv_lhs => rw [← prependWord_dropWord_of_mem_cylinder (A.mem_cylinder_leafIdx ξ),
    leafHomeo_prependWord, prependWord_dropWord_of_mem_cylinder (A.mem_cylinder_leafIdx ξ)]
  rfl

private theorem prependWord_dropWord_apply_eq_append {d : ℕ} (u v : Word d) (ξ : CantorSpace d)
    (M : ℕ) {k : ℕ} (hk : k < v.length + (M - u.length)) :
    prependWord v (dropWord u ξ) k =
      (v ++ List.ofFn fun m : Fin (M - u.length) ↦ ξ (u.length + m.val))[k]'(by simp; omega) := by
  by_cases hkv : k < v.length
  · rw [prependWord_apply_lt _ _ hkv, List.getElem_append_left hkv]
  · have hle : v.length ≤ k := Nat.le_of_not_gt hkv
    rw [prependWord_apply_ge _ _ hle, List.getElem_append_right hle]; simp [dropWord_apply]

private theorem leafHomeo_eq_of_leafMatrixUnit_diagGL_eq (K : Type*) [Field K] {n₁ n₂ : ℕ}
    {A₁ B₁ : OrderedLeafSet 2 n₁} {A₂ B₂ : OrderedLeafSet 2 n₂}
    {t₁ : Fin n₁ → Kˣ} {t₂ : Fin n₂ → Kˣ}
    (h : leafMatrixUnit K A₁ (TauCeti.diagGL t₁) B₁ =
      leafMatrixUnit K A₂ (TauCeti.diagGL t₂) B₂) :
    leafHomeo A₁ B₁ = leafHomeo A₂ B₂ := by
  ext ξ : 1; funext k
  let i₁ := B₁.leafIdx ξ; let i₂ := B₂.leafIdx ξ
  let M : ℕ := max ((B₁.word i₁).length + k + 1) ((B₂.word i₂).length + k + 1)
  let δ₁ : Word 2 := List.ofFn fun m : Fin (M - (B₁.word i₁).length) ↦
    ξ ((B₁.word i₁).length + m.val)
  let δ₂ : Word 2 := List.ofFn fun m : Fin (M - (B₂.word i₂).length) ↦
    ξ ((B₂.word i₂).length + m.val)
  have hμ₁ := prefixWord_eq_append_of_mem_cylinder (B₁.mem_cylinder_leafIdx ξ)
    (show (B₁.word i₁).length ≤ M by dsimp only [M, i₁]; omega)
  have hμ₂ := prefixWord_eq_append_of_mem_cylinder (B₂.mem_cylinder_leafIdx ξ)
    (show (B₂.word i₂).length ≤ M by dsimp only [M, i₂]; omega)
  have hsmul : (t₁ i₁ : K) • realWord K 2 (A₁.word i₁ ++ δ₁) =
      (t₂ i₂ : K) • realWord K 2 (A₂.word i₂ ++ δ₂) := by
    rw [← leafMatrixUnit_diag_mul_realWord_append K A₁ B₁ t₁ i₁ δ₁,
      ← leafMatrixUnit_diag_mul_realWord_append K A₂ B₂ t₂ i₂ δ₂, ← hμ₁, congrArg Units.val h, hμ₂]
  have hword : A₁.word i₁ ++ δ₁ = A₂.word i₂ ++ δ₂ := by
    by_contra hne; exact false_of_smul_realWord_eq_smul_of_ne (Units.ne_zero (t₁ i₁)) hne hsmul
  have hk₁ : k < (A₁.word i₁ ++ δ₁).length := by
    simp only [List.length_append, δ₁, List.length_ofFn]; dsimp only [M, i₁]; omega
  have h1 : leafHomeo A₁ B₁ ξ = prependWord (A₁.word i₁) (dropWord (B₁.word i₁) ξ) := by
    conv_lhs => rw [← prependWord_dropWord_of_mem_cylinder (B₁.mem_cylinder_leafIdx ξ),
      leafHomeo_prependWord]
  have h2 : leafHomeo A₂ B₂ ξ = prependWord (A₂.word i₂) (dropWord (B₂.word i₂) ξ) := by
    conv_lhs => rw [← prependWord_dropWord_of_mem_cylinder (B₂.mem_cylinder_leafIdx ξ),
      leafHomeo_prependWord]
  rw [h1, h2, prependWord_dropWord_apply_eq_append _ _ _ M
      (by simp only [List.length_append, δ₁, List.length_ofFn] at hk₁; omega),
    prependWord_dropWord_apply_eq_append _ _ _ M (by dsimp only [M, i₂]; omega)]
  exact List.getElem_of_eq hword hk₁

theorem leafHomeo_eq_of_leafMatrixUnit_eq (K : Type*) [Field K] {n₁ n₂ : ℕ}
    {A₁ B₁ : OrderedLeafSet 2 n₁} {A₂ B₂ : OrderedLeafSet 2 n₂}
    (h : leafMatrixUnit K A₁ 1 B₁ = leafMatrixUnit K A₂ 1 B₂) :
    leafHomeo A₁ B₁ = leafHomeo A₂ B₂ :=
  leafHomeo_eq_of_leafMatrixUnit_diagGL_eq K (t₁ := 1) (t₂ := 1)
    (by simpa only [map_one] using h)

private theorem refine_thompsonV_to_uniformLayer (K : Type*) [Field K] {d n : ℕ} [NeZero d]
    (A B : OrderedLeafSet d n) {N : ℕ} (hN : ∀ i : Fin n, (B.word i).length ≤ N) :
    ∃ A' : OrderedLeafSet d (d ^ N),
      leafMatrixUnit K A 1 B = leafMatrixUnit K A' 1 (uniformLayerLeafSet d N) := by
  obtain ⟨A', t', h1, hdata⟩ := exists_refine_right_to_uniformLayer K A B 1 hN
  have ht' : t' = 1 := funext fun k ↦ by rw [hdata k]; rfl
  rw [map_one, ht', map_one] at h1; exact ⟨A', h1⟩

private theorem exists_refine_thompsonV_pair (K : Type*) [Field K] {n₁ n₂ : ℕ}
    (A₁ B₁ : OrderedLeafSet 2 n₁) (A₂ B₂ : OrderedLeafSet 2 n₂) :
    ∃ (N : ℕ) (A₁' B₂' : OrderedLeafSet 2 (2 ^ N)),
      leafMatrixUnit K A₁ 1 B₁ = leafMatrixUnit K A₁' 1 (uniformLayerLeafSet 2 N) ∧
      leafMatrixUnit K A₂ 1 B₂ = leafMatrixUnit K (uniformLayerLeafSet 2 N) 1 B₂' := by
  let N : ℕ := max B₁.maxWordLen A₂.maxWordLen
  obtain ⟨A₁', h1⟩ := refine_thompsonV_to_uniformLayer K A₁ B₁
    fun i ↦ le_trans (B₁.length_le_maxWordLen i) (le_max_left _ _)
  obtain ⟨B₂', h2⟩ := refine_thompsonV_to_uniformLayer K B₂ A₂
    fun i ↦ le_trans (A₂.length_le_maxWordLen i) (le_max_right _ _)
  refine ⟨N, A₁', B₂', h1, ?_⟩
  rw [← inv_inv (leafMatrixUnit K A₂ 1 B₂), leafMatrixUnit_inv, inv_one, h2,
    leafMatrixUnit_inv, inv_one]

/-- The Higman--Thompson group $V = G_{2, 1}$ realized as the subgroup of $L_K(1, 2)^\times$
consisting of units admitting a leaf-matrix presentation $u(A, I_n, B)$. -/
noncomputable def thompsonV (K : Type*) [Field K] : Subgroup (leavittAlgebra K 2)ˣ where
  carrier := {u | ∃ (n : ℕ) (A B : OrderedLeafSet 2 n), leafMatrixUnit K A 1 B = u}
  one_mem' := ⟨2, OrderedLeafSet.petals 2, OrderedLeafSet.petals 2, by ext; simp⟩
  mul_mem' := by
    rintro _ _ ⟨n₁, A₁, B₁, rfl⟩ ⟨n₂, A₂, B₂, rfl⟩
    obtain ⟨N, A₁', B₂', h1, h2⟩ := exists_refine_thompsonV_pair K A₁ B₁ A₂ B₂
    exact ⟨2 ^ N, A₁', B₂', by rw [h1, h2, leafMatrixUnit_mul, mul_one]⟩
  inv_mem' := by rintro _ ⟨n, A, B, rfl⟩; exact ⟨n, B, A, by rw [leafMatrixUnit_inv, inv_one]⟩

theorem thompsonV_def (K : Type*) [Field K] :
    (thompsonV K : Set (leavittAlgebra K 2)ˣ) =
      {u : (leavittAlgebra K 2)ˣ |
        ∃ (n : ℕ) (A B : OrderedLeafSet 2 n), leafMatrixUnit K A 1 B = u} := by ext u; rfl

@[simp]
theorem mem_thompsonV_iff (K : Type*) [Field K] {u : (leavittAlgebra K 2)ˣ} :
    u ∈ thompsonV K ↔ ∃ (n : ℕ) (A B : OrderedLeafSet 2 n), leafMatrixUnit K A 1 B = u := Iff.rfl

theorem leafMatrixUnit_one_mem_thompsonV (K : Type*) [Field K] {n : ℕ}
    (A B : OrderedLeafSet 2 n) : leafMatrixUnit K A 1 B ∈ thompsonV K := ⟨n, A, B, rfl⟩

private noncomputable def binaryTreeLeafSet (t : BinaryTree Unit)
    : OrderedLeafSet 2 t.numLeaves where
  word i := (t.leafAddr i).map finTwoEquivBool.symm
  injective i j h := t.leafAddr_injective
    (by simpa [List.map_map] using congrArg (List.map finTwoEquivBool) h)
  isLeafSet := by
    rw [isLeafSet_iff]; intro ξ
    let x := finTwoCantorHomeo ξ; let i := t.leafIdx x
    have hmem : ξ ∈ cylinder ((t.leafAddr i).map finTwoEquivBool.symm) := by
      have h1 := finTwoCantorHomeo_symm_mem_cylinder.mpr (t.mem_wordCylinder_leafAddr_leafIdx x)
      rwa [finTwoCantorHomeo.symm_apply_apply] at h1
    refine ⟨(t.leafAddr i).map finTwoEquivBool.symm,
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hmem⟩, ?_⟩
    rintro v ⟨hv, hξv⟩; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    have hjx : x ∈ PiNat.wordCylinder (t.leafAddr j) := by
      refine finTwoCantorHomeo_symm_mem_cylinder.mp ?_
      change finTwoCantorHomeo.symm (finTwoCantorHomeo ξ) ∈
        cylinder ((t.leafAddr j).map finTwoEquivBool.symm)
      rw [finTwoCantorHomeo.symm_apply_apply]
      exact hξv
    exact congrArg (fun k ↦ (t.leafAddr k).map finTwoEquivBool.symm)
      ((t.mem_wordCylinder_leafAddr_iff j x).mp hjx).symm

private theorem treePairOfLeafSets_eq_of_leafMatrixUnit_eq (K : Type*) [Field K] {n₁ n₂ : ℕ}
    {A₁ B₁ : OrderedLeafSet 2 n₁} {A₂ B₂ : OrderedLeafSet 2 n₂}
    (h : leafMatrixUnit K A₁ 1 B₁ = leafMatrixUnit K A₂ 1 B₂) :
    treePairOfLeafSets A₁ B₁ = treePairOfLeafSets A₂ B₂ := by
  have hl := leafHomeo_eq_of_leafMatrixUnit_eq K h
  apply Subtype.ext; ext x : 1
  have h1 := congrFun (congrArg DFunLike.coe hl) (finTwoCantorHomeo.symm x)
  have h2 := congrArg finTwoCantorHomeo h1
  simpa [leafHomeo] using h2

private noncomputable def treePairOfThompsonV {K : Type*} [Field K] (g : thompsonV K) :
    ThompsonGroupV :=
  treePairOfLeafSets g.2.choose_spec.choose g.2.choose_spec.choose_spec.choose

private theorem treePairOfThompsonV_eq {K : Type*} [Field K] (g : thompsonV K)
    {n : ℕ} (A B : OrderedLeafSet 2 n) (h : leafMatrixUnit K A 1 B = g.1) :
    treePairOfThompsonV g = treePairOfLeafSets A B :=
  treePairOfLeafSets_eq_of_leafMatrixUnit_eq K
    (g.2.choose_spec.choose_spec.choose_spec.trans h.symm)

private theorem thompsonVEquiv_map_mul (K : Type*) [Field K] (g₁ g₂ : thompsonV K) :
    treePairOfThompsonV (g₁ * g₂) = treePairOfThompsonV g₁ * treePairOfThompsonV g₂ := by
  obtain ⟨n₁, A₁, B₁, h₁⟩ := g₁.2
  obtain ⟨n₂, A₂, B₂, h₂⟩ := g₂.2
  obtain ⟨N, A₁', B₂', r1, r2⟩ := exists_refine_thompsonV_pair K A₁ B₁ A₂ B₂
  have h12 : leafMatrixUnit K A₁' 1 B₂' = (g₁ * g₂).1 := by
    calc
      leafMatrixUnit K A₁' 1 B₂'
          = leafMatrixUnit K A₁' (1 * 1) B₂' := by rw [mul_one]
      _ = leafMatrixUnit K A₁' 1 (uniformLayerLeafSet 2 N) *
            leafMatrixUnit K (uniformLayerLeafSet 2 N) 1 B₂' :=
        (leafMatrixUnit_mul K A₁' (uniformLayerLeafSet 2 N) B₂' 1 1).symm
      _ = (g₁ * g₂).1 := by rw [← r1, ← r2, h₁, h₂]; rfl
  rw [treePairOfThompsonV_eq (g₁ * g₂) A₁' B₂' h12,
    treePairOfThompsonV_eq g₁ A₁' (uniformLayerLeafSet 2 N) (r1.symm.trans h₁),
    treePairOfThompsonV_eq g₂ (uniformLayerLeafSet 2 N) B₂' (r2.symm.trans h₂)]
  apply Subtype.ext; ext x : 1
  let ξ := finTwoCantorHomeo.symm x
  let i := B₂'.leafIdx ξ; let w := dropWord (B₂'.word i) ξ
  have hξ : prependWord (B₂'.word i) w = ξ :=
    prependWord_dropWord_of_mem_cylinder (B₂'.mem_cylinder_leafIdx ξ)
  have hx : x = finTwoCantorHomeo (prependWord (B₂'.word i) w) := by
    rw [hξ]; exact (finTwoCantorHomeo.apply_symm_apply x).symm
  rw [hx]
  simp only [Subgroup.coe_mul, Homeomorph.mul_apply, ← ThompsonGroupV.smul_def,
    treePairOfLeafSets_smul_prependWord]

private theorem OrderedLeafSet.ext_word {d n : ℕ} {A B : OrderedLeafSet d n}
    (h : A.word = B.word) : A = B := by
  cases A; cases B; cases h; rfl

private theorem thompsonVEquiv_injective (K : Type*) [Field K] :
    Function.Injective (treePairOfThompsonV (K := K)) := by
  intro g₁ g₂ hg
  obtain ⟨n₁, A₁, B₁, h₁⟩ := g₁.2
  obtain ⟨n₂, A₂, B₂, h₂⟩ := g₂.2
  let N : ℕ := max B₁.maxWordLen B₂.maxWordLen
  let L := uniformLayerLeafSet 2 N
  obtain ⟨A₁', r1⟩ := refine_thompsonV_to_uniformLayer K A₁ B₁
    fun i ↦ le_trans (B₁.length_le_maxWordLen i) (le_max_left _ _)
  obtain ⟨A₂', r2⟩ := refine_thompsonV_to_uniformLayer K A₂ B₂
    fun i ↦ le_trans (B₂.length_le_maxWordLen i) (le_max_right _ _)
  have hg1 : treePairOfThompsonV g₁ = treePairOfLeafSets A₁' L :=
    treePairOfThompsonV_eq g₁ A₁' L (r1.symm.trans h₁)
  have hg2 : treePairOfThompsonV g₂ = treePairOfLeafSets A₂' L :=
    treePairOfThompsonV_eq g₂ A₂' L (r2.symm.trans h₂)
  have h12 : treePairOfLeafSets A₁' L = treePairOfLeafSets A₂' L :=
    hg1.symm.trans (hg.trans hg2)
  have hA_word : A₁'.word = A₂'.word := by
    funext i
    apply eq_of_forall_prependWord_eq (le_refl 2)
    intro η
    have h1' := treePairOfLeafSets_smul_prependWord A₁' L i η
    have h2' := treePairOfLeafSets_smul_prependWord A₂' L i η
    rw [h12] at h1'
    exact finTwoCantorHomeo.injective (h1'.symm.trans h2')
  have hA : A₁' = A₂' := OrderedLeafSet.ext_word hA_word
  apply Subtype.ext
  calc
    (g₁ : (leavittAlgebra K 2)ˣ) = leafMatrixUnit K A₁ 1 B₁ := h₁.symm
    _ = leafMatrixUnit K A₁' 1 L := r1
    _ = leafMatrixUnit K A₂' 1 L := by rw [hA]
    _ = leafMatrixUnit K A₂ 1 B₂ := r2.symm
    _ = (g₂ : (leavittAlgebra K 2)ˣ) := h₂

private theorem thompsonVEquiv_surjective (K : Type*) [Field K] :
    Function.Surjective (treePairOfThompsonV (K := K)) := by
  intro h
  obtain ⟨D, R, σ, rfl⟩ := ThompsonGroupV.exists_mkTreePair h
  let B := binaryTreeLeafSet D
  let A : OrderedLeafSet 2 D.numLeaves :=
    { word := fun i ↦ (binaryTreeLeafSet R).word (σ i)
      injective := (binaryTreeLeafSet R).injective.comp σ.injective
      isLeafSet := by
        have himg : Finset.univ.image (fun i ↦ (binaryTreeLeafSet R).word (σ i)) =
            Finset.univ.image (binaryTreeLeafSet R).word := by
          ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩
        rw [himg]; exact (binaryTreeLeafSet R).isLeafSet }
  let g : thompsonV K := ⟨leafMatrixUnit K A 1 B, leafMatrixUnit_one_mem_thompsonV K A B⟩
  refine ⟨g, ?_⟩
  rw [treePairOfThompsonV_eq g A B rfl]
  apply Subtype.ext; ext x : 1
  let ξ := finTwoCantorHomeo.symm x
  let i := D.leafIdx x; let w := dropWord (B.word i) ξ
  have hxi : x = PiNat.prependWord (D.leafAddr i) (finTwoCantorHomeo w) := by
    have hmem : ξ ∈ cylinder (B.word i) := finTwoCantorHomeo_symm_mem_cylinder.mpr
      (by simpa [ξ] using D.mem_wordCylinder_leafAddr_leafIdx x)
    have hmap : (B.word i).map finTwoEquivBool = D.leafAddr i := by
      simp [B, binaryTreeLeafSet, List.map_map]
    have hpre := congrArg finTwoCantorHomeo (prependWord_dropWord_of_mem_cylinder hmem).symm
    simpa [ξ, hmap] using hpre
  rw [hxi, ← ThompsonGroupV.smul_def, ← ThompsonGroupV.smul_def,
    ThompsonGroupV.mkTreePair_smul_prependWord]
  have hB : PiNat.prependWord (D.leafAddr i) (finTwoCantorHomeo w) =
      finTwoCantorHomeo (prependWord (B.word i) w) := by
    simp [B, binaryTreeLeafSet, List.map_map]
  rw [hB, treePairOfLeafSets_smul_prependWord]
  simp [A, binaryTreeLeafSet, List.map_map]

/-- Canonical group isomorphism `thompsonV K ≃* ThompsonGroupV` identifying the Leavitt-algebra
realization of $V$ with `PaperLib`'s `ThompsonGroupV` via `finTwoCantorHomeo`. -/
noncomputable def thompsonVEquivThompsonGroupV (K : Type*) [Field K] :
    thompsonV K ≃* ThompsonGroupV :=
  let φ : thompsonV K →* ThompsonGroupV :=
    { toFun := treePairOfThompsonV
      map_one' := by
        rw [treePairOfThompsonV_eq (1 : thompsonV K)
          (OrderedLeafSet.petals 2) (OrderedLeafSet.petals 2) (by ext; simp)]
        apply Subtype.ext; ext x : 1
        have h1 := congrFun (congrArg DFunLike.coe (leafHomeo_self (OrderedLeafSet.petals 2)))
          (finTwoCantorHomeo.symm x)
        simpa [leafHomeo] using congrArg finTwoCantorHomeo h1
      map_mul' := thompsonVEquiv_map_mul K }
  MulEquiv.ofBijective φ ⟨thompsonVEquiv_injective K, thompsonVEquiv_surjective K⟩

private theorem thompsonVEquivThompsonGroupV_mk (K : Type*) [Field K] {n : ℕ}
    (A B : OrderedLeafSet 2 n) :
    thompsonVEquivThompsonGroupV K
        ⟨leafMatrixUnit K A 1 B, leafMatrixUnit_one_mem_thompsonV K A B⟩ =
      treePairOfLeafSets A B := by
  change treePairOfThompsonV
      ⟨leafMatrixUnit K A 1 B, leafMatrixUnit_one_mem_thompsonV K A B⟩ =
    treePairOfLeafSets A B
  exact treePairOfThompsonV_eq _ A B rfl

/-- Canonical faithful homomorphism from `thompsonV K` to `(CantorSpace 2 ≃ₜ CantorSpace 2)`. -/
noncomputable def thompsonVHomeo (K : Type*) [Field K] :
    thompsonV K →* (CantorSpace 2 ≃ₜ CantorSpace 2) where
  toFun g := finTwoCantorHomeo.trans
    (((thompsonVEquivThompsonGroupV K g : (ℕ → Bool) ≃ₜ (ℕ → Bool))).trans
      finTwoCantorHomeo.symm)
  map_one' := by ext ξ; simp
  map_mul' g₁ g₂ := by ext ξ; simp [Homeomorph.mul_apply]

theorem thompsonVHomeo_mk (K : Type*) [Field K] {n : ℕ} (A B : OrderedLeafSet 2 n) :
    thompsonVHomeo K ⟨leafMatrixUnit K A 1 B, leafMatrixUnit_one_mem_thompsonV K A B⟩ =
      leafHomeo A B := by
  ext ξ : 1
  simp only [thompsonVHomeo, MonoidHom.coe_mk, OneHom.coe_mk, leafHomeo, Homeomorph.trans_apply,
    thompsonVEquivThompsonGroupV_mk]

@[simp]
theorem thompsonVHomeo_mk_prependWord (K : Type*) [Field K] {n : ℕ}
    (A B : OrderedLeafSet 2 n) (i : Fin n) (η : CantorSpace 2) :
    thompsonVHomeo K ⟨leafMatrixUnit K A 1 B, leafMatrixUnit_one_mem_thompsonV K A B⟩
      (prependWord (B.word i) η) = prependWord (A.word i) η := by
  rw [thompsonVHomeo_mk, leafHomeo_prependWord]

theorem thompsonVHomeo_injective (K : Type*) [Field K] :
    Function.Injective (thompsonVHomeo K) := by
  intro g₁ g₂ h; apply (thompsonVEquivThompsonGroupV K).injective; apply Subtype.ext; ext x : 1
  have h1 := congrFun (congrArg DFunLike.coe h) (finTwoCantorHomeo.symm x)
  simpa [thompsonVHomeo] using congrArg finTwoCantorHomeo h1

@[simp]
theorem thompsonVEquivThompsonGroupV_smul (K : Type*) [Field K] (g : thompsonV K)
    (ξ : CantorSpace 2) :
    thompsonVEquivThompsonGroupV K g • finTwoCantorHomeo ξ =
      finTwoCantorHomeo (thompsonVHomeo K g ξ) := by
  simp only [thompsonVHomeo, MonoidHom.coe_mk, OneHom.coe_mk, Homeomorph.trans_apply,
    finTwoCantorHomeo.apply_symm_apply]
  rfl

/-- The monomial subgroup $\mathcal{M}_2(K) \le L_K(1, 2)^\times$ consisting of units admitting a
leaf-matrix presentation $u(A, U, B)$ with $U$ monomial
(`PaperLib.Matrix.GeneralLinearGroup.IsMonomial`). -/
noncomputable def monomialSubgroup (K : Type*) [Field K] : Subgroup (leavittAlgebra K 2)ˣ where
  carrier := {u | ∃ (n : ℕ) (A B : OrderedLeafSet 2 n) (U : GL (Fin n) K),
    PaperLib.Matrix.GeneralLinearGroup.IsMonomial U ∧ leafMatrixUnit K A U B = u}
  one_mem' := ⟨2, OrderedLeafSet.petals 2, OrderedLeafSet.petals 2, 1,
    isMonomial_one, by ext; simp⟩
  mul_mem' := by
    rintro _ _ ⟨n₁, A₁, B₁, U₁, hU₁, rfl⟩ ⟨n₂, A₂, B₂, U₂, hU₂, rfl⟩
    obtain ⟨A₁', t₁, hdiag₁⟩ := exists_diagGL_eq_of_isMonomial K A₁ B₁ U₁ hU₁
    obtain ⟨A₂', t₂, hdiag₂⟩ := exists_diagGL_eq_of_isMonomial K A₂ B₂ U₂ hU₂
    let N : ℕ := max B₁.maxWordLen A₂'.maxWordLen
    obtain ⟨C₁, s₁, href₁, _⟩ := exists_refine_right_to_uniformLayer K A₁' B₁ t₁
      fun i ↦ le_trans (B₁.length_le_maxWordLen i) (le_max_left _ _)
    obtain ⟨C₂, s₂, href₂, _⟩ := exists_refine_right_to_uniformLayer K B₂ A₂' t₂⁻¹
      fun i ↦ le_trans (A₂'.length_le_maxWordLen i) (le_max_right _ _)
    have h2_inv : leafMatrixUnit K A₂' (TauCeti.diagGL t₂) B₂ =
        leafMatrixUnit K (uniformLayerLeafSet 2 N) (TauCeti.diagGL s₂⁻¹) C₂ := by
      have hinv : (leafMatrixUnit K A₂' (TauCeti.diagGL t₂) B₂)⁻¹ =
          leafMatrixUnit K C₂ (TauCeti.diagGL s₂) (uniformLayerLeafSet 2 N) := by
        rw [leafMatrixUnit_inv, ← map_inv, href₂]
      rw [← inv_inv (leafMatrixUnit K A₂' (TauCeti.diagGL t₂) B₂), hinv, leafMatrixUnit_inv,
        ← map_inv]
    exact ⟨2 ^ N, C₁, C₂, TauCeti.diagGL (s₁ * s₂⁻¹), isMonomial_diagGL _, by
      rw [hdiag₁, hdiag₂, href₁, h2_inv, leafMatrixUnit_mul, ← map_mul]⟩
  inv_mem' := by
    rintro _ ⟨n, A, B, U, hU, rfl⟩
    obtain ⟨A', t, hdiag⟩ := exists_diagGL_eq_of_isMonomial K A B U hU
    exact ⟨n, B, A', TauCeti.diagGL t⁻¹, isMonomial_diagGL _, by
      rw [hdiag, leafMatrixUnit_inv, map_inv]⟩

theorem monomialSubgroup_def (K : Type*) [Field K] :
    (monomialSubgroup K : Set (leavittAlgebra K 2)ˣ) =
      {u : (leavittAlgebra K 2)ˣ | ∃ (n : ℕ) (A B : OrderedLeafSet 2 n) (U : GL (Fin n) K),
        PaperLib.Matrix.GeneralLinearGroup.IsMonomial U ∧ leafMatrixUnit K A U B = u} := by
  ext u; rfl

@[simp]
theorem mem_monomialSubgroup_iff (K : Type*) [Field K] {u : (leavittAlgebra K 2)ˣ} :
    u ∈ monomialSubgroup K ↔
      ∃ (n : ℕ) (A B : OrderedLeafSet 2 n) (U : GL (Fin n) K),
        PaperLib.Matrix.GeneralLinearGroup.IsMonomial U ∧ leafMatrixUnit K A U B = u := Iff.rfl

theorem mem_monomialSubgroup_iff_isMonomialMatrix (K : Type*) [Field K]
    {u : (leavittAlgebra K 2)ˣ} :
    u ∈ monomialSubgroup K ↔
      ∃ (n : ℕ) (A B : OrderedLeafSet 2 n) (U : GL (Fin n) K),
        IsMonomialMatrix (U : Matrix (Fin n) (Fin n) K) ∧ leafMatrixUnit K A U B = u := by
  simp only [mem_monomialSubgroup_iff, isMonomialMatrix_coe_iff_isMonomial]

theorem mem_monomialSubgroup_iff_exists_diagGL (K : Type*) [Field K] {u : (leavittAlgebra K 2)ˣ} :
    u ∈ monomialSubgroup K ↔
      ∃ (n : ℕ) (A B : OrderedLeafSet 2 n) (t : Fin n → Kˣ),
        leafMatrixUnit K A (TauCeti.diagGL t) B = u := by
  constructor
  · rintro ⟨n, A, B, U, hU, rfl⟩
    obtain ⟨A', t, h⟩ := exists_diagGL_eq_of_isMonomial K A B U hU; exact ⟨n, A', B, t, h.symm⟩
  · rintro ⟨n, A, B, t, rfl⟩; exact ⟨n, A, B, TauCeti.diagGL t, isMonomial_diagGL t, rfl⟩

/-- Pullback action of canonical `ThompsonGroupV` on `LocallyConstant (CantorSpace 2) Kˣ`
via `finTwoCantorHomeo`. -/
noncomputable def thompsonGroupVPullbackAction (K : Type*) [Field K] :
    ThompsonGroupV →* MulAut (LocallyConstant (CantorSpace 2) Kˣ) where
  toFun g :=
    let toCMap (h : ThompsonGroupV) : C(CantorSpace 2, CantorSpace 2) :=
      ⟨finTwoCantorHomeo.trans ((h : (ℕ → Bool) ≃ₜ (ℕ → Bool)).trans finTwoCantorHomeo.symm),
        (finTwoCantorHomeo.trans ((h : (ℕ → Bool) ≃ₜ (ℕ → Bool)).trans
          finTwoCantorHomeo.symm)).continuous⟩
    { toFun := fun μ ↦ μ.comap (toCMap g⁻¹)
      invFun := fun ν ↦ ν.comap (toCMap g)
      left_inv := fun μ ↦ by
        ext x
        dsimp only [LocallyConstant.coe_comap, Function.comp_apply, toCMap,
          ContinuousMap.coe_mk, Homeomorph.trans_apply]
        have hmul := congrFun (congrArg DFunLike.coe
          (congrArg Subtype.val (inv_mul_cancel g))) (finTwoCantorHomeo x)
        rw [Subgroup.coe_mul, OneMemClass.coe_one, Homeomorph.mul_apply,
          Homeomorph.one_apply] at hmul
        rw [finTwoCantorHomeo.apply_symm_apply, hmul, finTwoCantorHomeo.symm_apply_apply]
      right_inv := fun ν ↦ by
        ext x
        dsimp only [LocallyConstant.coe_comap, Function.comp_apply, toCMap,
          ContinuousMap.coe_mk, Homeomorph.trans_apply]
        have hmul := congrFun (congrArg DFunLike.coe
          (congrArg Subtype.val (mul_inv_cancel g))) (finTwoCantorHomeo x)
        rw [Subgroup.coe_mul, OneMemClass.coe_one, Homeomorph.mul_apply,
          Homeomorph.one_apply] at hmul
        rw [finTwoCantorHomeo.apply_symm_apply, hmul, finTwoCantorHomeo.symm_apply_apply]
      map_mul' := fun _ _ ↦ by ext x; simp [LocallyConstant.coe_comap] }
  map_one' := by ext μ x; simp [LocallyConstant.coe_comap]
  map_mul' _ _ := by ext μ x; simp [LocallyConstant.coe_comap, Homeomorph.mul_apply]

@[simp]
theorem thompsonGroupVPullbackAction_apply (K : Type*) [Field K] (g : ThompsonGroupV)
    (μ : LocallyConstant (CantorSpace 2) Kˣ) (x : CantorSpace 2) :
    (thompsonGroupVPullbackAction K g μ) x =
      μ (finTwoCantorHomeo.symm (g⁻¹ • finTwoCantorHomeo x)) := by
  rfl

/-- Pullback action of `thompsonV K` on `LocallyConstant (CantorSpace 2) Kˣ`. -/
noncomputable def thompsonVPullbackAction (K : Type*) [Field K] :
    thompsonV K →* MulAut (LocallyConstant (CantorSpace 2) Kˣ) :=
  (thompsonGroupVPullbackAction K).comp (thompsonVEquivThompsonGroupV K).toMonoidHom

@[simp]
theorem thompsonVPullbackAction_apply (K : Type*) [Field K] (g : thompsonV K)
    (μ : LocallyConstant (CantorSpace 2) Kˣ) (x : CantorSpace 2) :
    (thompsonVPullbackAction K g μ) x = μ (thompsonVHomeo K g⁻¹ x) := by
  have h1 : (thompsonVPullbackAction K g μ) x =
      μ (finTwoCantorHomeo.symm ((thompsonVEquivThompsonGroupV K g)⁻¹ • finTwoCantorHomeo x)) :=
    rfl
  have h2 : (thompsonVEquivThompsonGroupV K g)⁻¹ = thompsonVEquivThompsonGroupV K g⁻¹ :=
    (map_inv (thompsonVEquivThompsonGroupV K) g).symm
  have hsmul := thompsonVEquivThompsonGroupV_smul K g⁻¹ x
  rw [h1, h2, hsmul, finTwoCantorHomeo.symm_apply_apply]

/-- The locally constant function on `CantorSpace 2` taking value `t i` on `cylinder (A.word i)`. -/
noncomputable def locallyConstantOfLeafValues {n : ℕ} {Y : Type*}
    (A : OrderedLeafSet 2 n) (t : Fin n → Y) : LocallyConstant (CantorSpace 2) Y where
  toFun ξ := t (A.leafIdx ξ)
  isLocallyConstant := by
    rw [IsLocallyConstant.iff_exists_open]; intro ξ
    exact ⟨cylinder (A.word (A.leafIdx ξ)), isOpen_cylinder _, A.mem_cylinder_leafIdx ξ,
      fun η hη ↦ by rw [A.leafIdx_eq_of_mem_cylinder hη]⟩

/-- Diagonal unit embedding $C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K^\times) \to*
L_K(1, 2)^\times$ factored through `diagonalSubalgebraUnitsEquiv K`. -/
noncomputable def diagonalLeafUnitHom (K : Type*) [Field K] :
    LocallyConstant (CantorSpace 2) Kˣ →* (leavittAlgebra K 2)ˣ :=
  (Units.map (diagonalSubalgebra K).val.toMonoidHom).comp
    (diagonalSubalgebraUnitsEquiv K).toMonoidHom

/-- The diagonal unit $d_\mu \in L_K(1, 2)^\times$ associated to `μ`. -/
noncomputable abbrev diagonalLeafUnit (K : Type*) [Field K]
    (μ : LocallyConstant (CantorSpace 2) Kˣ) : (leavittAlgebra K 2)ˣ :=
  diagonalLeafUnitHom K μ

private theorem diagonalLeafUnitHom_injective (K : Type*) [Field K] :
    Function.Injective (diagonalLeafUnitHom K) :=
  (Units.map_injective Subtype.val_injective).comp (diagonalSubalgebraUnitsEquiv K).injective

private theorem diagonalLeafUnit_eq_leafMatrixUnit_of_const (K : Type*) [Field K]
    (μ : LocallyConstant (CantorSpace 2) Kˣ) {n : ℕ} (A : OrderedLeafSet 2 n) (t : Fin n → Kˣ)
    (hconst : ∀ (i : Fin n) (x : CantorSpace 2), x ∈ cylinder (A.word i) → μ x = t i) :
    diagonalLeafUnit K μ = leafMatrixUnit K A (TauCeti.diagGL t) A := by
  let M : ℕ := A.maxWordLen
  have hsub_cyl : ∀ (w : Fin M → Fin 2) (x : CantorSpace 2), x ∈ cylinder (List.ofFn w) →
      cylinder (List.ofFn w) ⊆ cylinder (A.word (A.leafIdx x)) := fun w x hx ↦ by
    apply cylinder_subset_cylinder_of_prefix
    refine List.prefix_iff_getElem.mpr ⟨by simpa using A.length_le_maxWordLen (A.leafIdx x), ?_⟩
    intro k hk
    have hkx := mem_cylinder_iff.mp (A.mem_cylinder_leafIdx x) ⟨k, hk⟩
    have hkw := mem_cylinder_iff.mp hx ⟨k, by
      simpa using Nat.lt_of_lt_of_le hk (A.length_le_maxWordLen (A.leafIdx x))⟩
    exact hkx.symm.trans hkw
  have hconstM : ∀ w : Fin M → Fin 2, ∀ x ∈ cylinder (List.ofFn w),
      ∀ y ∈ cylinder (List.ofFn w), (μ.map Units.val) x = (μ.map Units.val) y := by
    intro w x hx y hy; have hsub := hsub_cyl w x hx
    simp only [LocallyConstant.map_apply, Function.comp_apply]
    rw [hconst _ x (hsub hx), hconst _ y (hsub hy)]
  ext
  change (((diagonalSubalgebraUnitsEquiv K μ : (diagonalSubalgebra K)ˣ) :
      diagonalSubalgebra K) : leavittAlgebra K 2) = _
  rw [coe_diagonalSubalgebraUnitsEquiv_apply, coe_diagonalSubalgebraAlgEquiv_of_const K _ hconstM,
    coe_leafMatrixUnit, TauCeti.diagGL_coe, leafMatrix_def]
  have hdiag : ∀ i : Fin n,
      (∑ j : Fin n, algebraMap K (leavittAlgebra K 2)
        (Matrix.diagonal (fun m ↦ (t m : K)) i j) *
        realWord K 2 (A.word i) * ghostWord K 2 (A.word j)) =
      (t i : K) • (realWord K 2 (A.word i) * ghostWord K 2 (A.word i)) := fun i ↦ by
    rw [Finset.sum_eq_single i (fun j _ hij ↦ by simp [Matrix.diagonal_apply_ne _ (Ne.symm hij)])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [Algebra.smul_def, mul_assoc]
  simp_rw [hdiag]
  have hrefine : ∀ i : Fin n,
      (t i : K) • (realWord K 2 (A.word i) * ghostWord K 2 (A.word i)) =
        ∑ w : Fin (M - (A.word i).length) → Fin 2,
          (t i : K) • (realWord K 2 (A.word i ++ List.ofFn w) *
            ghostWord K 2 (A.word i ++ List.ofFn w)) := fun i ↦ by
    rw [realWord_mul_ghostWord_eq_sum_layer K (A.word i) (A.word i) (M - (A.word i).length),
      Finset.smul_sum]
  simp_rw [hrefine]
  rw [← Fintype.sum_sigma (f := fun p : Σ i : Fin n, (Fin (M - (A.word i).length) → Fin 2) ↦
    (t p.1 : K) • (realWord K 2 (A.word p.1 ++ List.ofFn p.2) *
      ghostWord K 2 (A.word p.1 ++ List.ofFn p.2)))]; symm
  refine Fintype.sum_bijective (extendWordToLayer A M)
    (extendWordToLayer_bijective A A.length_le_maxWordLen) _ _ fun ⟨i, w⟩ ↦ ?_
  rw [list_ofFn_extendWordToLayer A A.length_le_maxWordLen ⟨i, w⟩]
  have hmem : prependWord (A.word i ++ List.ofFn w) (fun _ ↦ 0) ∈ cylinder (A.word i) :=
    cylinder_subset_cylinder_of_prefix ⟨List.ofFn w, rfl⟩ (prependWord_mem_cylinder _ _)
  change (t i : K) • (realWord K 2 (A.word i ++ List.ofFn w) *
      ghostWord K 2 (A.word i ++ List.ofFn w)) =
    (μ (prependWord (A.word i ++ List.ofFn w) (fun _ ↦ 0)) : K) •
      (realWord K 2 (A.word i ++ List.ofFn w) * ghostWord K 2 (A.word i ++ List.ofFn w))
  rw [hconst i _ hmem]

private theorem thompsonV_conj_diagUnitHom (K : Type*) [Field K] (g : thompsonV K)
    (μ : LocallyConstant (CantorSpace 2) Kˣ) :
    g.1 * diagonalLeafUnit K μ * g.1⁻¹ = diagonalLeafUnit K (thompsonVPullbackAction K g μ) := by
  obtain ⟨n, A, B, hg⟩ := (mem_thompsonV_iff K).mp g.2
  let N₀ := (exists_uniformLayer_const_of_locallyConstant μ).choose
  let M : ℕ := max N₀ B.maxWordLen
  obtain ⟨A', href⟩ := refine_thompsonV_to_uniformLayer K A B
    fun i ↦ le_trans (B.length_le_maxWordLen i) (le_max_right _ _)
  have hg' : g.1 = leafMatrixUnit K A' 1 (uniformLayerLeafSet 2 M) := hg.symm.trans href
  let L := uniformLayerLeafSet 2 M
  let lam : Fin (2 ^ M) → Kˣ := fun k ↦ μ (prependWord (L.word k) (fun _ ↦ 0))
  have hc_mu : ∀ k x, x ∈ cylinder (L.word k) → μ x = lam k := fun k x hx ↦
    locallyConstant_const_on_uniformLayer_of_le μ (le_max_left _ _)
      (exists_uniformLayer_const_of_locallyConstant μ).choose_spec k x hx
  have hc_pull : ∀ k x, x ∈ cylinder (A'.word k) →
      (thompsonVPullbackAction K g μ) x = lam k := fun k x hx ↦ by
    rw [thompsonVPullbackAction_apply,
      show g⁻¹ = ⟨leafMatrixUnit K L 1 A', leafMatrixUnit_one_mem_thompsonV K L A'⟩ from
        Subtype.ext (by rw [Subgroup.coe_inv, hg', leafMatrixUnit_inv, inv_one]),
      thompsonVHomeo_mk]
    have hact : leafHomeo L A' x = prependWord (L.word k) (dropWord (A'.word k) x) := by
      conv_lhs => rw [← prependWord_dropWord_of_mem_cylinder hx]
      rw [leafHomeo_prependWord]
    rw [hact]; exact hc_mu k _ (prependWord_mem_cylinder _ _)
  rw [hg', diagonalLeafUnit_eq_leafMatrixUnit_of_const K μ L lam hc_mu, leafMatrixUnit_inv,
    inv_one, leafMatrixUnit_mul, leafMatrixUnit_mul, one_mul, mul_one,
    diagonalLeafUnit_eq_leafMatrixUnit_of_const K _ A' lam hc_pull]

private noncomputable def monomialSubgroupInvHom (K : Type*) [Field K] :
    LocallyConstant (CantorSpace 2) Kˣ ⋊[thompsonVPullbackAction K] thompsonV K →*
      monomialSubgroup K where
  toFun p :=
    ⟨diagonalLeafUnitHom K p.left * p.right.1, by
      obtain ⟨n, A, B, hg⟩ := p.right.2
      let N₀ := (exists_uniformLayer_const_of_locallyConstant p.left).choose
      let M : ℕ := max N₀ A.maxWordLen
      obtain ⟨B', href⟩ := refine_thompsonV_to_uniformLayer K B A
        fun i ↦ le_trans (A.length_le_maxWordLen i) (le_max_right _ _)
      have hg' : p.right.1 = leafMatrixUnit K (uniformLayerLeafSet 2 M) 1 B' := by
        rw [← hg, ← inv_inv (leafMatrixUnit K A 1 B), leafMatrixUnit_inv, inv_one, href,
          leafMatrixUnit_inv, inv_one]
      let L := uniformLayerLeafSet 2 M
      let lam : Fin (2 ^ M) → Kˣ := fun k ↦ p.left (prependWord (L.word k) (fun _ ↦ 0))
      have hc : ∀ k x, x ∈ cylinder (L.word k) → p.left x = lam k := fun k x hx ↦
        locallyConstant_const_on_uniformLayer_of_le p.left (le_max_left _ _)
          (exists_uniformLayer_const_of_locallyConstant p.left).choose_spec k x hx
      rw [show diagonalLeafUnitHom K p.left = diagonalLeafUnit K p.left from rfl,
        diagonalLeafUnit_eq_leafMatrixUnit_of_const K p.left L lam hc, hg',
        leafMatrixUnit_mul, mul_one]
      exact ⟨2 ^ M, L, B', TauCeti.diagGL lam, isMonomial_diagGL lam, rfl⟩⟩
  map_one' := by ext; simp
  map_mul' p q := by
    ext
    simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul]
    rw [show diagonalLeafUnitHom K ((thompsonVPullbackAction K) p.right q.left) =
      p.right.1 * diagonalLeafUnitHom K q.left * p.right.1⁻¹ from
      (thompsonV_conj_diagUnitHom K p.right q.left).symm]
    group

private theorem monomialSubgroupInvHom_bijective (K : Type*) [Field K] :
    Function.Bijective (monomialSubgroupInvHom K) := by
  constructor
  · rw [injective_iff_map_eq_one]; intro p hp
    have hunit : diagonalLeafUnitHom K p.left * p.right.1 = 1 := congrArg Subtype.val hp
    have hg_eq : p.right.1 = diagonalLeafUnit K p.left⁻¹ := by
      rw [diagonalLeafUnit, map_inv]; exact eq_inv_of_mul_eq_one_right hunit
    obtain ⟨n, A, B, hg⟩ := (mem_thompsonV_iff K).mp p.right.2
    let N := (exists_uniformLayer_const_of_locallyConstant p.left⁻¹).choose
    let L := uniformLayerLeafSet 2 N
    let nu : Fin (2 ^ N) → Kˣ := fun j ↦ p.left⁻¹ (prependWord (L.word j) (fun _ ↦ 0))
    have hdiag_val : diagonalLeafUnit K p.left⁻¹ = leafMatrixUnit K L (TauCeti.diagGL nu) L :=
      diagonalLeafUnit_eq_leafMatrixUnit_of_const K p.left⁻¹ L nu fun k x hx ↦
        locallyConstant_const_on_uniformLayer_of_le p.left⁻¹ (le_refl N)
          (exists_uniformLayer_const_of_locallyConstant p.left⁻¹).choose_spec k x hx
    have hleaf_eq : leafHomeo A B = leafHomeo L L :=
      leafHomeo_eq_of_leafMatrixUnit_diagGL_eq K (by
        rw [map_one, hg, hg_eq, hdiag_val])
    have hg_one : p.right = 1 := by
      apply thompsonVHomeo_injective K; rw [map_one]
      rw [show p.right = ⟨leafMatrixUnit K A 1 B, leafMatrixUnit_one_mem_thompsonV K A B⟩ from
        Subtype.ext hg.symm, thompsonVHomeo_mk, hleaf_eq, leafHomeo_self]; rfl
    exact SemidirectProduct.ext (diagonalLeafUnitHom_injective K
      (by simpa [hg_one] using hunit)) hg_one
  · rintro ⟨u, hu⟩
    obtain ⟨n, A, B, t, rfl⟩ := (mem_monomialSubgroup_iff_exists_diagGL K).mp hu
    let μ := locallyConstantOfLeafValues A t
    let g : thompsonV K := ⟨leafMatrixUnit K A 1 B, leafMatrixUnit_one_mem_thompsonV K A B⟩
    refine ⟨⟨μ, g⟩, ?_⟩; ext
    have hdiag : diagonalLeafUnit K μ = leafMatrixUnit K A (TauCeti.diagGL t) A :=
      diagonalLeafUnit_eq_leafMatrixUnit_of_const K μ A t fun i x hx ↦ by
        simp [μ, locallyConstantOfLeafValues, A.leafIdx_eq_of_mem_cylinder hx]
    change ((diagonalLeafUnit K μ * g.1 : (leavittAlgebra K 2)ˣ) : leavittAlgebra K 2) = _
    rw [hdiag, show g.1 = leafMatrixUnit K A 1 B from rfl, leafMatrixUnit_mul, mul_one]

/-- Explicit group isomorphism (`prop:monomial-subgroup`)
$\mathcal{M}_2(K) \simeq C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K^\times) \rtimes V$. -/
noncomputable def monomialSubgroupEquiv (K : Type*) [Field K] :
    monomialSubgroup K ≃*
      LocallyConstant (CantorSpace 2) Kˣ ⋊[thompsonVPullbackAction K] thompsonV K where
  toFun := Function.surjInv (monomialSubgroupInvHom_bijective K).2
  invFun := monomialSubgroupInvHom K
  left_inv := Function.surjInv_eq (monomialSubgroupInvHom_bijective K).2
  right_inv p := (monomialSubgroupInvHom_bijective K).1
    (Function.surjInv_eq (monomialSubgroupInvHom_bijective K).2 (monomialSubgroupInvHom K p))
  map_mul' _ _ := (monomialSubgroupInvHom_bijective K).1 (by
    rw [map_mul, Function.surjInv_eq (monomialSubgroupInvHom_bijective K).2,
      Function.surjInv_eq (monomialSubgroupInvHom_bijective K).2,
      Function.surjInv_eq (monomialSubgroupInvHom_bijective K).2])

@[simp]
theorem monomialSubgroupEquiv_symm_apply_val (K : Type*) [Field K]
    (p : LocallyConstant (CantorSpace 2) Kˣ ⋊[thompsonVPullbackAction K] thompsonV K) :
    (((monomialSubgroupEquiv K).symm p : monomialSubgroup K) : (leavittAlgebra K 2)ˣ) =
      diagonalLeafUnit K p.left * p.right.1 := by
  rw [monomialSubgroupEquiv]; rfl

@[simp]
theorem monomialSubgroupEquiv_diag_mul_thompsonV (K : Type*) [Field K] {n : ℕ}
    (A B : OrderedLeafSet 2 n) (t : Fin n → Kˣ) :
    monomialSubgroupEquiv K
      ⟨leafMatrixUnit K A (TauCeti.diagGL t) B,
        (mem_monomialSubgroup_iff_exists_diagGL K).mpr ⟨n, A, B, t, rfl⟩⟩ =
      ⟨locallyConstantOfLeafValues A t,
        ⟨leafMatrixUnit K A 1 B, leafMatrixUnit_one_mem_thompsonV K A B⟩⟩ := by
  apply (monomialSubgroupEquiv K).symm.injective
  rw [MulEquiv.symm_apply_apply]; ext; rw [monomialSubgroupEquiv_symm_apply_val]
  have hdiag : diagonalLeafUnit K (locallyConstantOfLeafValues A t) =
      leafMatrixUnit K A (TauCeti.diagGL t) A :=
    diagonalLeafUnit_eq_leafMatrixUnit_of_const K _ A t fun i x hx ↦ by
      simp [locallyConstantOfLeafValues, A.leafIdx_eq_of_mem_cylinder hx]
  rw [hdiag, leafMatrixUnit_mul, mul_one]

/-- Every diagonal leaf unit `diagonalLeafUnit K μ` belongs to `monomialSubgroup K`. -/
theorem diagonalLeafUnit_mem_monomialSubgroup (K : Type*) [Field K]
    (μ : LocallyConstant (CantorSpace 2) Kˣ) :
    diagonalLeafUnit K μ ∈ monomialSubgroup K := by
  let N := (exists_uniformLayer_const_of_locallyConstant μ).choose
  let L := uniformLayerLeafSet 2 N
  let t : Fin (2 ^ N) → Kˣ := fun k ↦ μ (prependWord (L.word k) (fun _ ↦ 0))
  have hc : ∀ k x, x ∈ cylinder (L.word k) → μ x = t k := fun k x hx ↦
    locallyConstant_const_on_uniformLayer_of_le μ (le_refl N)
      (exists_uniformLayer_const_of_locallyConstant μ).choose_spec k x hx
  rw [diagonalLeafUnit_eq_leafMatrixUnit_of_const K μ L t hc]
  exact ⟨2 ^ N, L, L, TauCeti.diagGL t, isMonomial_diagGL t, rfl⟩

/-- Under `monomialSubgroupEquiv K`, every `g : thompsonV K` corresponds to
`SemidirectProduct.inr g` (`{1} ⋊ V` in Section 6 of `arXiv:2607.10351`). -/
@[simp]
theorem monomialSubgroupEquiv_thompsonV (K : Type*) [Field K] (g : thompsonV K)
    (hg : (g : (leavittAlgebra K 2)ˣ) ∈ monomialSubgroup K) :
    monomialSubgroupEquiv K ⟨g.1, hg⟩ = SemidirectProduct.inr g := by
  apply (monomialSubgroupEquiv K).symm.injective
  rw [MulEquiv.symm_apply_apply]; ext; rw [monomialSubgroupEquiv_symm_apply_val]
  rw [SemidirectProduct.left_inr, SemidirectProduct.right_inr, diagonalLeafUnit,
    (diagonalLeafUnitHom K).map_one, one_mul]

/-- Under `monomialSubgroupEquiv K`, every diagonal leaf unit `diagonalLeafUnit K μ` corresponds
to `SemidirectProduct.inl μ` (`C_lc({0,1}^ℕ, Kˣ) ⋊ {1}`). -/
@[simp]
theorem monomialSubgroupEquiv_diagonalLeafUnit (K : Type*) [Field K]
    (μ : LocallyConstant (CantorSpace 2) Kˣ)
    (hμ : diagonalLeafUnit K μ ∈ monomialSubgroup K) :
    monomialSubgroupEquiv K ⟨diagonalLeafUnit K μ, hμ⟩ = SemidirectProduct.inl μ := by
  apply (monomialSubgroupEquiv K).symm.injective
  rw [MulEquiv.symm_apply_apply]; ext; rw [monomialSubgroupEquiv_symm_apply_val]
  rw [SemidirectProduct.left_inl, SemidirectProduct.right_inl, OneMemClass.coe_one, mul_one]

/-- Explicit group isomorphism (`prop:monomial-subgroup`) onto the semidirect product with
canonical `ThompsonGroupV`:
$\mathcal{M}_2(K) \simeq C_{\mathrm{lc}}(\{0,1\}^{\mathbb{N}}, K^\times) \rtimes V$. -/
noncomputable def monomialSubgroupEquivThompsonGroupV (K : Type*) [Field K] :
    monomialSubgroup K ≃*
      LocallyConstant (CantorSpace 2) Kˣ ⋊[thompsonGroupVPullbackAction K] ThompsonGroupV :=
  (monomialSubgroupEquiv K).trans
    { toFun := fun p ↦ ⟨p.left, thompsonVEquivThompsonGroupV K p.right⟩
      invFun := fun q ↦ ⟨q.left, (thompsonVEquivThompsonGroupV K).symm q.right⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      map_mul' := fun p q ↦ by
        apply SemidirectProduct.ext
        · simp only [SemidirectProduct.mul_left]
          rfl
        · simp only [SemidirectProduct.mul_right, map_mul] }

/-- Under `monomialSubgroupEquivThompsonGroupV K`, every `g : thompsonV K` corresponds to
`SemidirectProduct.inr (thompsonVEquivThompsonGroupV K g)`. -/
@[simp]
theorem monomialSubgroupEquivThompsonGroupV_thompsonV (K : Type*) [Field K] (g : thompsonV K)
    (hg : (g : (leavittAlgebra K 2)ˣ) ∈ monomialSubgroup K) :
    monomialSubgroupEquivThompsonGroupV K ⟨g.1, hg⟩ =
      SemidirectProduct.inr (thompsonVEquivThompsonGroupV K g) := by
  rw [monomialSubgroupEquivThompsonGroupV, MulEquiv.trans_apply, monomialSubgroupEquiv_thompsonV]
  rfl

/-! ### Non-vacuity witness -/

/-- Unconditional non-degenerate non-vacuity witness instantiating `monomialSubgroupEquiv ℚ`,
`monomialSubgroupEquivThompsonGroupV ℚ`, and `thompsonVEquivThompsonGroupV ℚ` on nontrivial
monomial and Thompson-$V$ units over $\mathbb{Q}$. -/
theorem witness_monomialSubgroup :
    (let t : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), 1];
      let u : (leavittAlgebra ℚ 2)ˣ :=
        leafMatrixUnit ℚ (OrderedLeafSet.petals 2) (TauCeti.diagGL t) (OrderedLeafSet.petals 2);
      ∃ hu : u ∈ monomialSubgroup ℚ,
        u ≠ 1 ∧
        monomialSubgroupEquiv ℚ ⟨u, hu⟩ ≠ 1 ∧
        monomialSubgroupEquivThompsonGroupV ℚ ⟨u, hu⟩ ≠ 1) ∧
      (let swapPetals : OrderedLeafSet 2 2 :=
        (OrderedLeafSet.petals 2).reindex (Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩);
      let rootTree : BinaryTree Unit := BinaryTree.node () BinaryTree.nil BinaryTree.nil;
      let idx0 : Fin rootTree.numLeaves :=
        Fin.castAdd BinaryTree.nil.numLeaves ⟨0, BinaryTree.nil.numLeaves_pos⟩;
      let idx1 : Fin rootTree.numLeaves :=
        Fin.natAdd BinaryTree.nil.numLeaves ⟨0, BinaryTree.nil.numLeaves_pos⟩;
      let rootSwapPair : ThompsonGroupV :=
        ThompsonGroupV.mkTreePair rootTree rootTree (Equiv.swap idx0 idx1);
      let g : thompsonV ℚ :=
        ⟨leafMatrixUnit ℚ swapPetals 1 (OrderedLeafSet.petals 2),
          leafMatrixUnit_one_mem_thompsonV ℚ swapPetals (OrderedLeafSet.petals 2)⟩;
      ∃ hg : (g : (leavittAlgebra ℚ 2)ˣ) ∈ monomialSubgroup ℚ,
        g ≠ 1 ∧
        thompsonVEquivThompsonGroupV ℚ g = rootSwapPair ∧
        monomialSubgroupEquiv ℚ ⟨g.1, hg⟩ = SemidirectProduct.inr g ∧
        monomialSubgroupEquivThompsonGroupV ℚ ⟨g.1, hg⟩ =
          SemidirectProduct.inr rootSwapPair) := by
  let t : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), 1]
  let u : (leavittAlgebra ℚ 2)ˣ :=
    leafMatrixUnit ℚ (OrderedLeafSet.petals 2) (TauCeti.diagGL t) (OrderedLeafSet.petals 2)
  have hu : u ∈ monomialSubgroup ℚ :=
    (mem_monomialSubgroup_iff_exists_diagGL ℚ).mpr
      ⟨2, OrderedLeafSet.petals 2, OrderedLeafSet.petals 2, t, rfl⟩
  have hu_ne : u ≠ 1 := fun h ↦ by
    have hmul : (u : leavittAlgebra ℚ 2) * realWord ℚ 2 [0] =
        (2 : ℚ) • realWord ℚ 2 [0] := by
      simpa [u, t] using leafMatrixUnit_diag_mul_realWord_append ℚ
        (OrderedLeafSet.petals 2) (OrderedLeafSet.petals 2) t 0 []
    rw [h, Units.val_one, one_mul] at hmul
    have h1 : (1 : ℚ) • realWord ℚ 2 [0] = (2 : ℚ) • realWord ℚ 2 [0] := by
      rw [one_smul]; exact hmul
    exact false_of_smul_realWord_eq_smul_of_ne (one_ne_zero' ℚ) (fun _ ↦ by
      have hsub := sub_eq_zero.mpr h1.symm
      rw [← sub_smul] at hsub
      have hcoeff := linearIndependent_iff'.mp (linearIndependent_realWord ℚ (by decide : 2 ≤ 2))
        {[0]} (fun _ ↦ (2 : ℚ) - 1) (by simpa using hsub) [0] (Finset.mem_singleton_self _)
      norm_num at hcoeff) h1
  refine ⟨⟨hu, hu_ne, fun h ↦ hu_ne <| Subtype.ext_iff.mp <|
      (monomialSubgroupEquiv ℚ).injective (h.trans (map_one _).symm),
      fun h ↦ hu_ne <| Subtype.ext_iff.mp <|
        (monomialSubgroupEquivThompsonGroupV ℚ).injective (h.trans (map_one _).symm)⟩, ?_⟩
  let σ : Equiv.Perm (Fin 2) := Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩
  let swapPetals : OrderedLeafSet 2 2 := (OrderedLeafSet.petals 2).reindex σ
  let rootTree : BinaryTree Unit := BinaryTree.node () BinaryTree.nil BinaryTree.nil
  let idx0 : Fin rootTree.numLeaves :=
    Fin.castAdd BinaryTree.nil.numLeaves ⟨0, BinaryTree.nil.numLeaves_pos⟩
  let idx1 : Fin rootTree.numLeaves :=
    Fin.natAdd BinaryTree.nil.numLeaves ⟨0, BinaryTree.nil.numLeaves_pos⟩
  let rootSwapPair : ThompsonGroupV :=
    ThompsonGroupV.mkTreePair rootTree rootTree (Equiv.swap idx0 idx1)
  let g : thompsonV ℚ :=
    ⟨leafMatrixUnit ℚ swapPetals 1 (OrderedLeafSet.petals 2),
      leafMatrixUnit_one_mem_thompsonV ℚ swapPetals (OrderedLeafSet.petals 2)⟩
  have hg : (g : (leavittAlgebra ℚ 2)ˣ) ∈ monomialSubgroup ℚ :=
    ⟨2, swapPetals, OrderedLeafSet.petals 2, 1, isMonomial_one, rfl⟩
  have hg_tp : thompsonVEquivThompsonGroupV ℚ g = rootSwapPair := by
    apply Subtype.ext; ext x : 1
    let ξ := finTwoCantorHomeo.symm x
    let i := (OrderedLeafSet.petals 2).leafIdx ξ
    let w := dropWord ((OrderedLeafSet.petals 2).word i) ξ
    have hξ : prependWord ((OrderedLeafSet.petals 2).word i) w = ξ :=
      prependWord_dropWord_of_mem_cylinder ((OrderedLeafSet.petals 2).mem_cylinder_leafIdx ξ)
    have hx : x = finTwoCantorHomeo (prependWord ((OrderedLeafSet.petals 2).word i) w) := by
      rw [hξ]; exact (finTwoCantorHomeo.apply_symm_apply x).symm
    rw [hx, ← ThompsonGroupV.smul_def, thompsonVEquivThompsonGroupV_smul,
      thompsonVHomeo_mk_prependWord]
    have hroot : (rootSwapPair : (ℕ → Bool) ≃ₜ (ℕ → Bool))
        (finTwoCantorHomeo (prependWord ((OrderedLeafSet.petals 2).word i) w)) =
        rootSwapPair •
          PiNat.prependWord (List.map finTwoEquivBool ((OrderedLeafSet.petals 2).word i))
            (finTwoCantorHomeo w) := by
      rw [← ThompsonGroupV.smul_def, finTwoCantorHomeo_prependWord]
    rw [hroot]
    have h0_addr : rootTree.leafAddr idx0 = [false] := by
      rw [BinaryTree.leafAddr_node_castAdd, BinaryTree.leafAddr_nil]
    have h1_addr : rootTree.leafAddr idx1 = [true] := by
      rw [BinaryTree.leafAddr_node_natAdd, BinaryTree.leafAddr_nil]
    rcases (by omega : i.val = 0 ∨ i.val = 1) with hval | hval
    · have hi : i = 0 := Fin.ext hval
      have h0 : List.map finTwoEquivBool ((OrderedLeafSet.petals 2).word 0) =
          rootTree.leafAddr idx0 := by
        simp [h0_addr, finTwoEquivBool]
      have h1 : List.map finTwoEquivBool (swapPetals.word 0) =
          rootTree.leafAddr (Equiv.swap idx0 idx1 idx0) := by
        rw [Equiv.swap_apply_left]
        simp [swapPetals, σ, h1_addr, finTwoEquivBool]
      rw [hi, h0, ThompsonGroupV.mkTreePair_smul_prependWord, ← h1, finTwoCantorHomeo_prependWord]
    · have hi : i = 1 := Fin.ext hval
      have h0 : List.map finTwoEquivBool ((OrderedLeafSet.petals 2).word 1) =
          rootTree.leafAddr idx1 := by
        simp [h1_addr, finTwoEquivBool]
      have h1 : List.map finTwoEquivBool (swapPetals.word 1) =
          rootTree.leafAddr (Equiv.swap idx0 idx1 idx1) := by
        rw [Equiv.swap_apply_right]
        simp [swapPetals, σ, h0_addr, finTwoEquivBool]
      rw [hi, h0, ThompsonGroupV.mkTreePair_smul_prependWord, ← h1, finTwoCantorHomeo_prependWord]
  have hnotF : rootSwapPair ∉ ThompsonGroupV.thompsonF := by
    rw [ThompsonGroupV.mkTreePair_mem_thompsonF_iff, ThompsonGroupV.isOrderEquiv_iff]
    intro h
    have h0 := h idx0
    rw [Equiv.swap_apply_left] at h0
    have hpos := (BinaryTree.nil : BinaryTree Unit).numLeaves_pos
    simp only [idx0, idx1, Fin.val_castAdd, Fin.val_natAdd] at h0
    omega
  have hg_ne : g ≠ 1 := fun h ↦ by
    have hswap : rootSwapPair = 1 := by rw [← hg_tp, h, map_one]
    exact hnotF (hswap ▸ ThompsonGroupV.thompsonF.one_mem)
  exact ⟨hg, hg_ne, hg_tp, monomialSubgroupEquiv_thompsonV ℚ g hg,
    by rw [monomialSubgroupEquivThompsonGroupV_thompsonV ℚ g hg, hg_tp]⟩

end Papers.arxiv_2607_10351

end
