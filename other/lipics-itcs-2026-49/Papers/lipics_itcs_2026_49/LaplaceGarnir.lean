module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anakin Dey and Zeyu Guo, "Debordering Closure
   Results in Determinantal and Pfaffian Ideals", lipics-itcs-2026-49, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.49. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_49.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal

/-!
# Block Laplace Expansion, Sylvester–Garnir Straightening, and Theorem 18

This file proves:
* Generalized block-Laplace determinant expansion along row blocks and column blocks
  (`det_laplace_rowBlock`, `det_laplace_colBlock`).
* The two-row Sylvester / Garnir straightening step for a conjugate-semistandard column
  violation (`garnir_two_rows`), expressing the product of two minors as a `ℤ`-linear
  combination of products with strictly larger partition shape `τ >_lex σ` (`|τ| = |σ|`) or the
  same shape with strictly smaller first-row entry sum.
* **Theorem 18 (Straightening Law)**: every bideterminant `(S | T)(X)` of shape `σ` (`|σ| = d`)
  is an `R`-linear (in fact `ℤ`-linear) combination of standard bideterminants `(S' | T')(X)`
  of shape `τ ≥_lex σ` with `|τ| = |σ|`, over any `CommRing R`.
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset MvPolynomial

/-! ### Generalized Block-Laplace Expansion -/

/-- A choice of `p` indices out of `Fin (p + q)` (and its `q`-element complement). -/
abbrev BlockSplit (p q : ℕ) : Type := {W : Finset (Fin (p + q)) // W.card = p}

lemma BlockSplit.card_compl {p q : ℕ} (W : BlockSplit p q) : W.1ᶜ.card = q := by
  rw [Finset.card_compl, Fintype.card_fin, W.2]
  omega

/-- The bijection `Fin p ⊕ Fin q ≃ Fin (p + q)` mapping `Sum.inl` order-preservingly onto `W`
and `Sum.inr` order-preservingly onto `Wᶜ`. -/
noncomputable def blockSplitSumEquiv {p q : ℕ} (W : BlockSplit p q) :
    Fin p ⊕ Fin q ≃ Fin (p + q) :=
  let eW := W.1.orderEmbOfFin W.2
  let eWc := W.1ᶜ.orderEmbOfFin W.card_compl
  let f : Fin p ⊕ Fin q → Fin (p + q) := Sum.elim eW eWc
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨by
    intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl i' => exact congrArg Sum.inl (eW.injective hab)
      | inr j =>
        have hi : eW i ∈ W.1 := W.1.orderEmbOfFin_mem W.2 i
        have hj : eWc j ∈ W.1ᶜ := W.1ᶜ.orderEmbOfFin_mem W.card_compl j
        rw [Finset.mem_compl] at hj
        change eW i = eWc j at hab
        rw [hab] at hi
        exact absurd hi hj
    | inr j =>
      cases b with
      | inl i =>
        have hi : eW i ∈ W.1 := W.1.orderEmbOfFin_mem W.2 i
        have hj : eWc j ∈ W.1ᶜ := W.1ᶜ.orderEmbOfFin_mem W.card_compl j
        rw [Finset.mem_compl] at hj
        change eWc j = eW i at hab
        rw [← hab] at hi
        exact absurd hi hj
      | inr j' => exact congrArg Sum.inr (eWc.injective hab), by simp⟩)

/-- The shuffle permutation `Equiv.Perm (Fin (p + q))` sending the first `p` positions onto `W`
in increasing order and the last `q` positions onto `Wᶜ` in increasing order. -/
noncomputable def blockSplitPerm {p q : ℕ} (W : BlockSplit p q) : Equiv.Perm (Fin (p + q)) :=
  finSumFinEquiv.symm.trans (blockSplitSumEquiv W)

@[simp]
lemma blockSplitPerm_castAdd {p q : ℕ} (W : BlockSplit p q) (i : Fin p) :
    blockSplitPerm W (Fin.castAdd q i) = W.1.orderEmbOfFin W.2 i := by
  simp [blockSplitPerm, blockSplitSumEquiv, finSumFinEquiv_symm_apply_castAdd]

@[simp]
lemma blockSplitPerm_natAdd {p q : ℕ} (W : BlockSplit p q) (j : Fin q) :
    blockSplitPerm W (Fin.natAdd p j) = W.1ᶜ.orderEmbOfFin W.card_compl j := by
  simp [blockSplitPerm, blockSplitSumEquiv, finSumFinEquiv_symm_apply_natAdd]

private noncomputable def permDecompToFun {p q : ℕ}
    (x : BlockSplit p q × Equiv.Perm (Fin p) × Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p + q)) :=
  (finSumFinEquiv.permCongr (Equiv.Perm.sumCongr x.2.1 x.2.2)).trans (blockSplitPerm x.1)

private noncomputable def permDecompInvFun {p q : ℕ} (σ : Equiv.Perm (Fin (p + q))) :
    BlockSplit p q × Equiv.Perm (Fin p) × Equiv.Perm (Fin q) :=
  have hcast_inj : Function.Injective (fun i : Fin p ↦ σ (Fin.castAdd q i)) :=
    σ.injective.comp fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let W : BlockSplit p q :=
    ⟨Finset.univ.image (fun i : Fin p ↦ σ (Fin.castAdd q i)),
      by rw [Finset.card_image_of_injective _ hcast_inj, Finset.card_fin]⟩
  have hmemW : ∀ i : Fin p, σ (Fin.castAdd q i) ∈ W.1 := fun i ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hmemWc : ∀ j : Fin q, σ (Fin.natAdd p j) ∈ W.1ᶜ := by
    intro j
    rw [Finset.mem_compl, Finset.mem_image]
    rintro ⟨i, _, hi⟩
    have heq := congrArg Fin.val (σ.injective hi)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at heq
    omega
  let αf : Fin p → Fin p := fun i ↦
    ((W.1.orderIsoOfFin W.2).symm ⟨σ (Fin.castAdd q i), hmemW i⟩)
  let βf : Fin q → Fin q := fun j ↦
    ((W.1ᶜ.orderIsoOfFin W.card_compl).symm ⟨σ (Fin.natAdd p j), hmemWc j⟩)
  have hα_inj : Function.Injective αf := by
    intro i₁ i₂ h
    have h1 := congrArg (fun x ↦ ((W.1.orderIsoOfFin W.2 x : Fin (p + q)))) h
    simp only [αf, OrderIso.apply_symm_apply] at h1
    exact Fin.ext (Fin.mk.inj (σ.injective h1))
  have hβ_inj : Function.Injective βf := by
    intro j₁ j₂ h
    have h1 := congrArg (fun x ↦ ((W.1ᶜ.orderIsoOfFin W.card_compl x : Fin (p + q)))) h
    simp only [βf, OrderIso.apply_symm_apply] at h1
    have h2 := congrArg Fin.val (σ.injective h1)
    simp only [Fin.val_natAdd] at h2
    exact Fin.ext (by omega)
  (W, Equiv.ofBijective αf ((Fintype.bijective_iff_injective_and_card αf).2 ⟨hα_inj, rfl⟩),
      Equiv.ofBijective βf ((Fintype.bijective_iff_injective_and_card βf).2 ⟨hβ_inj, rfl⟩))

private lemma permDecompToFun_right_inv {p q : ℕ} (σ : Equiv.Perm (Fin (p + q))) :
    permDecompToFun (permDecompInvFun σ) = σ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · dsimp only [permDecompToFun, permDecompInvFun, Equiv.trans_apply, Equiv.permCongr_apply]
    rw [finSumFinEquiv_symm_apply_castAdd, Equiv.Perm.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, blockSplitPerm_castAdd, Equiv.ofBijective_apply]
    exact congrArg Fin.val (congrArg Subtype.val
      ((Finset.univ.image (fun i ↦ σ (Fin.castAdd q i))).orderIsoOfFin
        _ |>.apply_symm_apply ⟨σ (Fin.castAdd q i), _⟩))
  · dsimp only [permDecompToFun, permDecompInvFun, Equiv.trans_apply, Equiv.permCongr_apply]
    rw [finSumFinEquiv_symm_apply_natAdd, Equiv.Perm.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, blockSplitPerm_natAdd, Equiv.ofBijective_apply]
    exact congrArg Fin.val (congrArg Subtype.val
      ((Finset.univ.image (fun i ↦ σ (Fin.castAdd q i)))ᶜ.orderIsoOfFin
        _ |>.apply_symm_apply ⟨σ (Fin.natAdd p j), _⟩))

private lemma permDecompToFun_inj {p q : ℕ} :
    Function.Injective (@permDecompToFun p q) := by
  rintro ⟨W₁, α₁, β₁⟩ ⟨W₂, α₂, β₂⟩ heq
  have himg : ∀ W : BlockSplit p q, ∀ α : Equiv.Perm (Fin p), ∀ β : Equiv.Perm (Fin q),
      Finset.univ.image (fun i : Fin p ↦
        permDecompToFun (W, α, β) (Fin.castAdd q i)) = W.1 := by
    intro W α β
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, permDecompToFun, Equiv.trans_apply,
      Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.Perm.sumCongr_apply,
      Sum.map_inl, finSumFinEquiv_apply_left, blockSplitPerm_castAdd]
    constructor
    · rintro ⟨i, rfl⟩; exact W.1.orderEmbOfFin_mem W.2 _
    · intro hz
      obtain ⟨k, hk⟩ := (W.1.orderIsoOfFin W.2).surjective ⟨z, hz⟩
      refine ⟨α.symm k, ?_⟩
      rw [α.apply_symm_apply]
      exact congrArg Subtype.val hk
  have hW_eq : W₁ = W₂ := Subtype.ext (by
    rw [← himg W₁ α₁ β₁, ← himg W₂ α₂ β₂, heq])
  subst hW_eq
  have hperm : Equiv.Perm.sumCongr α₁ β₁ = Equiv.Perm.sumCongr α₂ β₂ := by
    apply finSumFinEquiv.permCongr.injective
    apply Equiv.ext
    intro k
    have h1 := Equiv.congr_fun heq k
    simp only [permDecompToFun, Equiv.trans_apply] at h1
    exact (blockSplitPerm W₁).injective h1
  have hα : α₁ = α₂ := by
    ext i
    have h1 := Equiv.congr_fun hperm (Sum.inl i)
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl] at h1
    exact congrArg Fin.val (@Sum.inl.inj (Fin p) (Fin q) _ _ h1)
  have hβ : β₁ = β₂ := by
    ext j
    have h1 := Equiv.congr_fun hperm (Sum.inr j)
    simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr] at h1
    exact congrArg Fin.val (@Sum.inr.inj (Fin p) (Fin q) _ _ h1)
  subst hα; subst hβ; rfl

private noncomputable def permDecompEquiv (p q : ℕ) :
    BlockSplit p q × Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ≃
      Equiv.Perm (Fin (p + q)) where
  toFun := permDecompToFun
  invFun := permDecompInvFun
  left_inv x := permDecompToFun_inj (permDecompToFun_right_inv (permDecompToFun x))
  right_inv := permDecompToFun_right_inv

/-- **Generalized row-block Laplace expansion**: expanding `det M` for
`M : Matrix (Fin (p + q)) (Fin (p + q)) R` along the top `p` rows and bottom `q` rows. -/
theorem det_laplace_rowBlock {R : Type*} [CommRing R] {p q : ℕ}
    (M : Matrix (Fin (p + q)) (Fin (p + q)) R) :
    M.det = ∑ W : BlockSplit p q,
      (Equiv.Perm.sign (blockSplitPerm W) : R) *
        (M.submatrix (Fin.castAdd q) (W.1.orderEmbOfFin W.2)).det *
        (M.submatrix (Fin.natAdd p) (W.1ᶜ.orderEmbOfFin W.card_compl)).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rw [← (permDecompEquiv p q).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)),
      ((Equiv.Perm.sign (permDecompEquiv p q (W, α, β)) : ℤ) : R) *
        (∏ k : Fin (p + q), M.transpose (permDecompEquiv p q (W, α, β) k) k) =
      ((Equiv.Perm.sign (blockSplitPerm W) : R) *
        (((Equiv.Perm.sign α : ℤ) : R) * ∏ i : Fin p,
          (M.submatrix (Fin.castAdd q) (W.1.orderEmbOfFin W.2)) i (α i))) *
        (((Equiv.Perm.sign β : ℤ) : R) * ∏ j : Fin q,
          (M.submatrix (Fin.natAdd p) (W.1ᶜ.orderEmbOfFin W.card_compl)) j (β j)) := by
    intro α β
    have hsign : Equiv.Perm.sign (permDecompEquiv p q (W, α, β)) =
        Equiv.Perm.sign (blockSplitPerm W) * (Equiv.Perm.sign α * Equiv.Perm.sign β) := by
      simp [permDecompEquiv, permDecompToFun, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    have hprod : (∏ k : Fin (p + q), M.transpose (permDecompEquiv p q (W, α, β) k) k) =
        (∏ i : Fin p, (M.submatrix (Fin.castAdd q) (W.1.orderEmbOfFin W.2)) i (α i)) *
        (∏ j : Fin q, (M.submatrix (Fin.natAdd p) (W.1ᶜ.orderEmbOfFin W.card_compl)) j (β j)) := by
      rw [Fin.prod_univ_add]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [permDecompEquiv, permDecompToFun, Matrix.transpose_apply, Matrix.submatrix_apply,
          finSumFinEquiv_symm_apply_castAdd]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [permDecompEquiv, permDecompToFun, Matrix.transpose_apply, Matrix.submatrix_apply,
          finSumFinEquiv_symm_apply_natAdd]
    rw [hsign, hprod]
    push_cast
    ring
  have h1 : ∑ α : Equiv.Perm (Fin p),
      (((Equiv.Perm.sign α : ℤ) : R) * ∏ i : Fin p,
        (M.submatrix (Fin.castAdd q) (W.1.orderEmbOfFin W.2)) i (α i)) =
      (M.submatrix (Fin.castAdd q) (W.1.orderEmbOfFin W.2)).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  have h2 : ∑ β : Equiv.Perm (Fin q),
      (((Equiv.Perm.sign β : ℤ) : R) * ∏ j : Fin q,
        (M.submatrix (Fin.natAdd p) (W.1ᶜ.orderEmbOfFin W.card_compl)) j (β j)) =
      (M.submatrix (Fin.natAdd p) (W.1ᶜ.orderEmbOfFin W.card_compl)).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  calc ∑ α : Equiv.Perm (Fin p), ∑ β : Equiv.Perm (Fin q),
        ((Equiv.Perm.sign (permDecompEquiv p q (W, α, β)) : ℤ) : R) *
          (∏ k : Fin (p + q), M.transpose (permDecompEquiv p q (W, α, β) k) k)
      = ∑ α : Equiv.Perm (Fin p), ∑ β : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign (blockSplitPerm W) : R) *
            (((Equiv.Perm.sign α : ℤ) : R) * ∏ i : Fin p,
              (M.submatrix (Fin.castAdd q) (W.1.orderEmbOfFin W.2)) i (α i))) *
            (((Equiv.Perm.sign β : ℤ) : R) * ∏ j : Fin q,
              (M.submatrix (Fin.natAdd p) (W.1ᶜ.orderEmbOfFin W.card_compl)) j (β j)) :=
          Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ hterm α β
    _ = ∑ α : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign (blockSplitPerm W) : R) *
            (((Equiv.Perm.sign α : ℤ) : R) * ∏ i : Fin p,
              (M.submatrix (Fin.castAdd q) (W.1.orderEmbOfFin W.2)) i (α i))) *
            (∑ β : Equiv.Perm (Fin q),
              (((Equiv.Perm.sign β : ℤ) : R) * ∏ j : Fin q,
                (M.submatrix (Fin.natAdd p) (W.1ᶜ.orderEmbOfFin W.card_compl)) j (β j))) :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ α : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign (blockSplitPerm W) : R) *
            (((Equiv.Perm.sign α : ℤ) : R) * ∏ i : Fin p,
              (M.submatrix (Fin.castAdd q) (W.1.orderEmbOfFin W.2)) i (α i)))) *
          (M.submatrix (Fin.natAdd p) (W.1ᶜ.orderEmbOfFin W.card_compl)).det := by
          rw [h2, ← Finset.sum_mul]
    _ = (Equiv.Perm.sign (blockSplitPerm W) : R) *
          (M.submatrix (Fin.castAdd q) (W.1.orderEmbOfFin W.2)).det *
          (M.submatrix (Fin.natAdd p) (W.1ᶜ.orderEmbOfFin W.card_compl)).det := by
          rw [← Finset.mul_sum, h1]

/-- **Generalized column-block Laplace expansion**: expanding `det M` along the left `p`
columns and right `q` columns. -/
theorem det_laplace_colBlock {R : Type*} [CommRing R] {p q : ℕ}
    (M : Matrix (Fin (p + q)) (Fin (p + q)) R) :
    M.det = ∑ W : BlockSplit p q,
      (Equiv.Perm.sign (blockSplitPerm W) : R) *
        (M.submatrix (W.1.orderEmbOfFin W.2) (Fin.castAdd q)).det *
        (M.submatrix (W.1ᶜ.orderEmbOfFin W.card_compl) (Fin.natAdd p)).det := by
  rw [← Matrix.det_transpose, det_laplace_rowBlock]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [← (M.submatrix (W.1.orderEmbOfFin W.2) (Fin.castAdd q)).det_transpose,
      ← (M.submatrix (W.1ᶜ.orderEmbOfFin W.card_compl) (Fin.natAdd p)).det_transpose]
  rfl

/-! ### Partition manipulation helpers for Garnir straightening -/

/-- Build a `YoungDiagram` from any list of row lengths by filtering positive lengths and
sorting in descending order. -/
@[expose] def youngDiagramOfList (lens : List ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens ((lens.filter (0 < ·)).mergeSort (· ≥ ·))
    List.sortedGE_mergeSort

lemma youngDiagramOfList_eq (lens : List ℕ) :
    youngDiagramOfList lens =
      YoungDiagram.ofRowLens ((lens.filter (0 < ·)).mergeSort (· ≥ ·))
        List.sortedGE_mergeSort := rfl

lemma mem_posFilter_mergeSort {lens : List ℕ} {x : ℕ} :
    x ∈ ((lens.filter (0 < ·)).mergeSort (· ≥ ·)) ↔ 0 < x ∧ x ∈ lens := by
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_filter]
  simp only [decide_eq_true_eq, and_comm]

lemma pos_of_mem_posFilter_mergeSort {lens : List ℕ} {x : ℕ}
    (hx : x ∈ (lens.filter (0 < ·)).mergeSort (· ≥ ·)) : 0 < x :=
  (mem_posFilter_mergeSort.1 hx).1

private lemma sum_filter_pos (lens : List ℕ) : (lens.filter (0 < ·)).sum = lens.sum := by
  induction lens with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    split_ifs with h
    · rw [List.sum_cons, List.sum_cons, ih]
    · have ha : a = 0 := by simpa using h
      rw [List.sum_cons, ha, zero_add, ih]

lemma card_youngDiagramOfList (lens : List ℕ) :
    (youngDiagramOfList lens).card = lens.sum := by
  have hpos : ∀ x ∈ (lens.filter (0 < ·)).mergeSort (· ≥ ·), 0 < x :=
    fun _ hx ↦ pos_of_mem_posFilter_mergeSort hx
  have hrow := YoungDiagram.rowLens_ofRowLens_eq_self (hw := List.sortedGE_mergeSort) hpos
  have hsum : ((youngDiagramOfList lens).rowLens).sum = lens.sum := by
    rw [youngDiagramOfList, hrow, (List.mergeSort_perm _ _).sum_eq, sum_filter_pos]
  rw [← sum_rowLen_eq_card, ← hsum]
  have hlen : (youngDiagramOfList lens).colLen 0 =
      (youngDiagramOfList lens).rowLens.length := by
    simp [YoungDiagram.rowLens]
  rw [hlen, Finset.sum_range]
  have hfn : List.ofFn (fun i : Fin (youngDiagramOfList lens).rowLens.length ↦
      (youngDiagramOfList lens).rowLen i.val) = (youngDiagramOfList lens).rowLens := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp [YoungDiagram.rowLens]
  rw [← List.sum_ofFn]
  exact congrArg List.sum hfn

/-! ### Row/column permutation helpers and block-diagonal determinant lemmas -/

lemma mvPolynomialMinor_permute_rows (R : Type*) [CommRing R] {n m k : ℕ}
    (r : Fin k → Fin n) (c : Fin k → Fin m) (π : Equiv.Perm (Fin k)) :
    Matrix.mvPolynomialMinor R (r ∘ π) c =
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin n × Fin m) R) *
        Matrix.mvPolynomialMinor R r c := by
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.mvPolynomialMinor_eq_det_submatrix]
  have hsub : (Matrix.mvPolynomialX (Fin n) (Fin m) R).submatrix (r ∘ π) c =
      ((Matrix.mvPolynomialX (Fin n) (Fin m) R).submatrix r c).submatrix π id := by
    ext i j; rfl
  rw [hsub, Matrix.det_permute π]

lemma mvPolynomialMinor_permute_cols (R : Type*) [CommRing R] {n m k : ℕ}
    (r : Fin k → Fin n) (c : Fin k → Fin m) (π : Equiv.Perm (Fin k)) :
    Matrix.mvPolynomialMinor R r (c ∘ π) =
      ((Equiv.Perm.sign π : ℤ) : MvPolynomial (Fin n × Fin m) R) *
        Matrix.mvPolynomialMinor R r c := by
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.mvPolynomialMinor_eq_det_submatrix]
  have hsub : (Matrix.mvPolynomialX (Fin n) (Fin m) R).submatrix r (c ∘ π) =
      ((Matrix.mvPolynomialX (Fin n) (Fin m) R).submatrix r c).submatrix id π := by
    ext i j; rfl
  rw [hsub, Matrix.det_permute' π]

/-- Sort an injective function `f : Fin k → Fin n` into a strictly increasing one via a
permutation `π : Equiv.Perm (Fin k)` satisfying `f = f' ∘ π`. -/
lemma exists_strictMono_perm_of_inj {k n : ℕ} {f : Fin k → Fin n} (hinj : Function.Injective f) :
    ∃ (f' : Fin k → Fin n) (π : Equiv.Perm (Fin k)), StrictMono f' ∧ f = f' ∘ π := by
  let S : Finset (Fin n) := Finset.univ.image f
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let f' : Fin k → Fin n := S.orderEmbOfFin hcard
  have hmem : ∀ i : Fin k, f i ∈ S := fun i ↦ Finset.mem_image_of_mem f (Finset.mem_univ i)
  let g : Fin k → Fin k := fun i ↦ (S.orderIsoOfFin hcard).symm ⟨f i, hmem i⟩
  have hginj : Function.Injective g := by
    intro i₁ i₂ h
    have h1 := congrArg Subtype.val ((S.orderIsoOfFin hcard).symm.injective h)
    exact hinj h1
  let π : Equiv.Perm (Fin k) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, rfl⟩)
  refine ⟨f', π, (S.orderEmbOfFin hcard).strictMono, ?_⟩
  funext i
  exact (congrArg Subtype.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨f i, hmem i⟩)).symm

/-- Product over rows of a `Tableau` yields `0` unless every row is injective, in which case it
can be replaced by `±1` times a row-strictly-increasing `Tableau` of the same shape `σ` and the
same row-wise entry sums. -/
lemma bideterminant_to_rowStrict (R : Type*) [CommRing R] {σ : YoungDiagram} {n m : ℕ}
    (S : Tableau σ n) (T : Tableau σ m) :
    (¬ ∀ i, Function.Injective (S.row i)) ∧ bideterminant R S T = 0 ∨
    ∃ (ε : ℤ) (S' : Tableau σ n), (ε = 1 ∨ ε = -1) ∧
      (∀ i, StrictMono (S'.row i)) ∧
      (∀ i, (∑ j : Fin (σ.rowLen i), (S'.row i j).val) =
        ∑ j : Fin (σ.rowLen i), (S.row i j).val) ∧
      bideterminant R S T = ((ε : ℤ) : MvPolynomial (Fin n × Fin m) R) *
        bideterminant R S' T := by
  classical
  by_cases hinj : ∀ i, Function.Injective (S.row i)
  · choose f' π hstrict hcomp using fun i ↦ exists_strictMono_perm_of_inj (hinj i)
    refine Or.inr ⟨∏ i ∈ Finset.range (σ.colLen 0), (Equiv.Perm.sign (π i) : ℤ),
      ⟨f'⟩, ?_, hstrict, ?_, ?_⟩
    · have hprod_eps : ∀ (I : Finset ℕ) (g : ℕ → ℤ), (∀ i ∈ I, g i = 1 ∨ g i = -1) →
          (∏ i ∈ I, g i = 1 ∨ ∏ i ∈ I, g i = -1) := by
        intro I g hg
        induction I using Finset.induction_on with
        | empty => left; simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          rcases hg a (Finset.mem_insert_self a s) with h | h <;>
          rcases ih (fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)) with h' | h' <;>
          simp [h, h']
      refine hprod_eps _ _ fun i _ ↦ ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign (π i)) with h | h <;> simp [h]
    · intro i
      have heq : (∑ j : Fin (σ.rowLen i), (S.row i j).val) =
          ∑ j : Fin (σ.rowLen i), (f' i j).val := by
        conv_lhs => rw [hcomp i]
        exact Equiv.sum_comp (π i) (fun x ↦ (f' i x).val)
      exact heq.symm
    · simp only [bideterminant_eq, Int.cast_prod]
      have hterm : ∀ i ∈ Finset.range (σ.colLen 0),
          Matrix.mvPolynomialMinor R (S.row i) (T.row i) =
            ((Equiv.Perm.sign (π i) : ℤ) : MvPolynomial (Fin n × Fin m) R) *
              Matrix.mvPolynomialMinor R (f' i) (T.row i) := by
        intro i _
        conv_lhs => rw [hcomp i]
        exact mvPolynomialMinor_permute_rows R (f' i) (T.row i) (π i)
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
  · refine Or.inl ⟨hinj, ?_⟩
    push Not at hinj
    obtain ⟨i₀, hi₀⟩ := hinj
    by_cases hi₀_mem : i₀ ∈ Finset.range (σ.colLen 0)
    · rw [bideterminant_eq]
      refine Finset.prod_eq_zero hi₀_mem ?_
      exact Matrix.mvPolynomialMinor_eq_zero_of_not_injective_left (R := R) hi₀ (T.row i₀)
    · exfalso
      rw [Finset.mem_range] at hi₀_mem
      have h0 : σ.rowLen i₀ = 0 := rowLen_eq_zero_of_colLen_le σ (Nat.le_of_not_lt hi₀_mem)
      apply hi₀
      intro a b _
      exact absurd a.isLt (by omega)

lemma bideterminant_rename_swap (R : Type*) [CommRing R] {σ : YoungDiagram} {n m : ℕ}
    (S : Tableau σ n) (T : Tableau σ m) :
    MvPolynomial.rename Prod.swap (bideterminant R S T) = bideterminant R T S := by
  rw [bideterminant_eq, bideterminant_eq, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.mvPolynomialMinor_eq_det_submatrix]
  have heq : ((Matrix.mvPolynomialX (Fin n) (Fin m) R).submatrix (S.row i) (T.row i)).map
      (MvPolynomial.rename Prod.swap) =
      ((Matrix.mvPolynomialX (Fin m) (Fin n) R).submatrix (T.row i) (S.row i)).transpose := by
    ext a b
    simp [Matrix.submatrix_apply, Matrix.mvPolynomialX, MvPolynomial.rename_X]
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, heq, Matrix.det_transpose]

/-- Determinant of a block-diagonal `(k₁ + k₂) × (a₁ + a₂)` matrix (`k₁ + k₂ = a₁ + a₂`):
vanishes if `k₁ ≠ a₁`, and factors into the product of diagonal block determinants if
`k₁ = a₁`. -/
lemma det_blockDiag_zero_of_ne {R : Type*} [CommRing R] {k₁ k₂ a₁ a₂ : ℕ}
    (hsum : k₁ + k₂ = a₁ + a₂) (hne : k₁ ≠ a₁)
    (M : Matrix (Fin (k₁ + k₂)) (Fin (a₁ + a₂)) R)
    (hTR : ∀ (i : Fin k₁) (j : Fin a₂), M (Fin.castAdd k₂ i) (Fin.natAdd a₁ j) = 0)
    (hBL : ∀ (i : Fin k₂) (j : Fin a₁), M (Fin.natAdd k₁ i) (Fin.castAdd a₂ j) = 0) :
    (M.submatrix id (Fin.cast hsum)).det = 0 := by
  rw [det_laplace_rowBlock]
  refine Finset.sum_eq_zero fun W _ ↦ ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have ha2 : a₂ < k₂ := by omega
    have hWc_not_sub : ∃ x ∈ W.1ᶜ, x.val < a₁ := by
      by_contra hnone
      push Not at hnone
      let R₂ : Finset (Fin (k₁ + k₂)) :=
        Finset.univ.image (fun j : Fin a₂ ↦ Fin.cast hsum.symm (Fin.natAdd a₁ j))
      have hsub : W.1ᶜ ⊆ R₂ := by
        intro x hx
        have hge := hnone x hx
        simp only [R₂, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨x.val - a₁, by have := x.isLt; omega⟩, Fin.ext (by simp; omega)⟩
      have hle : W.1ᶜ.card ≤ R₂.card := Finset.card_le_card hsub
      have hR₂ : R₂.card ≤ a₂ := (Finset.card_image_le).trans (by simp)
      rw [W.card_compl] at hle
      omega
    obtain ⟨x, hx, hxlt⟩ := hWc_not_sub
    obtain ⟨j₀, hj₀⟩ := (W.1ᶜ.orderIsoOfFin W.card_compl).surjective ⟨x, hx⟩
    have hj₀_eq : W.1ᶜ.orderEmbOfFin W.card_compl j₀ = x := congrArg Subtype.val hj₀
    have hzero : ((M.submatrix id (Fin.cast hsum)).submatrix
        (Fin.natAdd k₁) (W.1ᶜ.orderEmbOfFin W.card_compl)).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero j₀ fun i ↦ ?_
      simp only [Matrix.submatrix_apply, id_eq, hj₀_eq]
      have hcast : Fin.cast hsum x = Fin.castAdd a₂ ⟨x.val, hxlt⟩ := Fin.ext rfl
      rw [hcast]
      exact hBL i ⟨x.val, hxlt⟩
    rw [hzero, mul_zero]
  · have hW_not_sub : ∃ x ∈ W.1, a₁ ≤ x.val := by
      by_contra hnone
      push Not at hnone
      let R₁ : Finset (Fin (k₁ + k₂)) :=
        Finset.univ.image (fun j : Fin a₁ ↦ Fin.cast hsum.symm (Fin.castAdd a₂ j))
      have hsub : W.1 ⊆ R₁ := by
        intro x hx
        have hlt2 := hnone x hx
        simp only [R₁, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨x.val, hlt2⟩, Fin.ext rfl⟩
      have hle : W.1.card ≤ R₁.card := Finset.card_le_card hsub
      have hR₁ : R₁.card ≤ a₁ := (Finset.card_image_le).trans (by simp)
      rw [W.2] at hle
      omega
    obtain ⟨x, hx, hxge⟩ := hW_not_sub
    obtain ⟨j₀, hj₀⟩ := (W.1.orderIsoOfFin W.2).surjective ⟨x, hx⟩
    have hj₀_eq : W.1.orderEmbOfFin W.2 j₀ = x := congrArg Subtype.val hj₀
    have hzero : ((M.submatrix id (Fin.cast hsum)).submatrix
        (Fin.castAdd k₂) (W.1.orderEmbOfFin W.2)).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero j₀ fun i ↦ ?_
      simp only [Matrix.submatrix_apply, id_eq, hj₀_eq]
      have hcast : Fin.cast hsum x =
          Fin.natAdd a₁ ⟨x.val - a₁, by have := x.isLt; omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hcast]
      exact hTR i ⟨x.val - a₁, by have := x.isLt; omega⟩
    rw [hzero, mul_zero, zero_mul]

private def blockSplitFirst (k₁ k₂ : ℕ) : BlockSplit k₁ k₂ :=
  ⟨Finset.univ.image (Fin.castAdd k₂), by
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective k₁ k₂), Finset.card_fin]⟩

private lemma blockSplit_first_emb {k₁ k₂ : ℕ} :
    (∀ i : Fin k₁, (blockSplitFirst k₁ k₂).1.orderEmbOfFin (blockSplitFirst k₁ k₂).2 i =
      Fin.castAdd k₂ i) ∧
    (∀ j : Fin k₂, (blockSplitFirst k₁ k₂).1ᶜ.orderEmbOfFin
      (blockSplitFirst k₁ k₂).card_compl j = Fin.natAdd k₁ j) := by
  let W₀ := blockSplitFirst k₁ k₂
  constructor
  · have huniq : Fin.castAdd k₂ = W₀.1.orderEmbOfFin W₀.2 :=
      Finset.orderEmbOfFin_unique W₀.2
        (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
        (fun _ _ h ↦ h)
    intro i; exact congrFun huniq.symm i
  · have hset : W₀.1ᶜ = Finset.univ.image (Fin.natAdd k₁) := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, W₀, blockSplitFirst]
      constructor
      · intro h
        have hge : k₁ ≤ x.val := by
          by_contra hlt; push Not at hlt; exact h ⟨⟨x.val, hlt⟩, Fin.ext rfl⟩
        exact ⟨⟨x.val - k₁, by have := x.isLt; omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨j, rfl⟩ ⟨i, hi⟩
        have hv := congrArg Fin.val hi
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
    have huniq : Fin.natAdd k₁ = W₀.1ᶜ.orderEmbOfFin W₀.card_compl :=
      Finset.orderEmbOfFin_unique W₀.card_compl
        (fun j ↦ by rw [hset]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (fun a b h ↦ Nat.add_lt_add_left h k₁)
    intro j; exact congrFun huniq.symm j

lemma det_blockDiag_eq_mul {R : Type*} [CommRing R] {k₁ k₂ : ℕ}
    (M : Matrix (Fin (k₁ + k₂)) (Fin (k₁ + k₂)) R)
    (hTR : ∀ (i : Fin k₁) (j : Fin k₂), M (Fin.castAdd k₂ i) (Fin.natAdd k₁ j) = 0)
    (_hBL : ∀ (i : Fin k₂) (j : Fin k₁), M (Fin.natAdd k₁ i) (Fin.castAdd k₂ j) = 0) :
    M.det = (M.submatrix (Fin.castAdd k₂) (Fin.castAdd k₂)).det *
      (M.submatrix (Fin.natAdd k₁) (Fin.natAdd k₁)).det := by
  let W₀ := blockSplitFirst k₁ k₂
  obtain ⟨hW₀, hW₀c⟩ := @blockSplit_first_emb k₁ k₂
  rw [det_laplace_rowBlock, Finset.sum_eq_single W₀]
  · have hperm : blockSplitPerm W₀ = 1 := by
      ext x
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
      · rw [blockSplitPerm_castAdd, hW₀ i]; rfl
      · rw [blockSplitPerm_natAdd, hW₀c j]; rfl
    have hemb1 : (⇑(W₀.1.orderEmbOfFin W₀.2) : Fin k₁ → Fin (k₁ + k₂)) = Fin.castAdd k₂ :=
      funext hW₀
    have hemb2 : (⇑(W₀.1ᶜ.orderEmbOfFin W₀.card_compl) : Fin k₂ → Fin (k₁ + k₂)) =
        Fin.natAdd k₁ :=
      funext hW₀c
    rw [hperm, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, hemb1, hemb2]
  · intro W _ hW
    have hnot : ∃ x ∈ W.1, k₁ ≤ x.val := by
      by_contra hnone
      push Not at hnone
      have hsub : W.1 ⊆ W₀.1 := by
        intro x hx
        simp only [W₀, blockSplitFirst, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨x.val, hnone x hx⟩, Fin.ext rfl⟩
      have hcard_W0 : W₀.1.card ≤ k₁ := by
        dsimp only [W₀, blockSplitFirst]
        rw [Finset.card_image_of_injective _ (Fin.castAdd_injective k₁ k₂), Finset.card_fin]
      have heq : W.1 = W₀.1 := Finset.eq_of_subset_of_card_le hsub (by rw [W.2]; exact hcard_W0)
      exact hW (Subtype.ext heq)
    obtain ⟨x, hx, hxge⟩ := hnot
    obtain ⟨j₀, hj₀⟩ := (W.1.orderIsoOfFin W.2).surjective ⟨x, hx⟩
    have hj₀_eq : W.1.orderEmbOfFin W.2 j₀ = x := congrArg Subtype.val hj₀
    have hzero : (M.submatrix (Fin.castAdd k₂) (W.1.orderEmbOfFin W.2)).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero j₀ fun i ↦ ?_
      simp only [Matrix.submatrix_apply, hj₀_eq]
      have hx_eq : x = Fin.natAdd k₁ ⟨x.val - k₁, by have := x.isLt; omega⟩ :=
        Fin.ext (by simp; omega)
      rw [hx_eq]
      exact hTR i ⟨x.val - k₁, by have := x.isLt; omega⟩
    rw [hzero, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Two-row Garnir relation (`garnir_two_rows`) -/

/-- Concatenated row index map for the two-row Garnir matrix. -/
def garnirRowFun {n p q : ℕ} (r₁ : Fin p → Fin n) (r₂ : Fin q → Fin n) :
    Fin (p + q) → Fin n :=
  Fin.addCases r₁ r₂

/-- Concatenated column index map for the two-row Garnir matrix. -/
def garnirColFun {m p q : ℕ} (c₁ : Fin p → Fin m) (c₂ : Fin q → Fin m) :
    Fin (p + q) → Fin m :=
  Fin.addCases c₁ c₂

/-- Auxiliary `(p + q) × (p + q)` Garnir matrix with a zero block above pivot `k`. -/
noncomputable def garnirMatrix {n m p q : ℕ} (k : ℕ)
    (r₁ : Fin p → Fin n) (c₁ : Fin p → Fin m) (r₂ : Fin q → Fin n) (c₂ : Fin q → Fin m) :
    Matrix (Fin (p + q)) (Fin (p + q)) (MvPolynomial (Fin n × Fin m) ℤ) :=
  Matrix.of fun row col ↦
    Fin.addCases
      (fun i ↦ Fin.addCases
        (fun a ↦ MvPolynomial.X (r₁ i, c₁ a))
        (fun b ↦ if k ≤ i.val then MvPolynomial.X (r₁ i, c₂ b) else 0)
        col)
      (fun j ↦ Fin.addCases
        (fun a ↦ if j.val ≤ k then MvPolynomial.X (r₂ j, c₁ a) else 0)
        (fun b ↦ MvPolynomial.X (r₂ j, c₂ b))
        col)
      row

private lemma garnirMatrix_castAdd_castAdd {n m p q : ℕ} (k : ℕ)
    (r₁ : Fin p → Fin n) (c₁ : Fin p → Fin m) (r₂ : Fin q → Fin n) (c₂ : Fin q → Fin m)
    (i : Fin p) (a : Fin p) :
    garnirMatrix k r₁ c₁ r₂ c₂ (Fin.castAdd q i) (Fin.castAdd q a) =
      MvPolynomial.X (r₁ i, c₁ a) := by
  simp [garnirMatrix]

private lemma garnirMatrix_castAdd_natAdd {n m p q : ℕ} (k : ℕ)
    (r₁ : Fin p → Fin n) (c₁ : Fin p → Fin m) (r₂ : Fin q → Fin n) (c₂ : Fin q → Fin m)
    (i : Fin p) (b : Fin q) :
    garnirMatrix k r₁ c₁ r₂ c₂ (Fin.castAdd q i) (Fin.natAdd p b) =
      if k ≤ i.val then MvPolynomial.X (r₁ i, c₂ b) else 0 := by
  simp [garnirMatrix]

private lemma garnirMatrix_natAdd_castAdd {n m p q : ℕ} (k : ℕ)
    (r₁ : Fin p → Fin n) (c₁ : Fin p → Fin m) (r₂ : Fin q → Fin n) (c₂ : Fin q → Fin m)
    (j : Fin q) (a : Fin p) :
    garnirMatrix k r₁ c₁ r₂ c₂ (Fin.natAdd p j) (Fin.castAdd q a) =
      if j.val ≤ k then MvPolynomial.X (r₂ j, c₁ a) else 0 := by
  simp [garnirMatrix]

private lemma garnirMatrix_natAdd_natAdd {n m p q : ℕ} (k : ℕ)
    (r₁ : Fin p → Fin n) (c₁ : Fin p → Fin m) (r₂ : Fin q → Fin n) (c₂ : Fin q → Fin m)
    (j : Fin q) (b : Fin q) :
    garnirMatrix k r₁ c₁ r₂ c₂ (Fin.natAdd p j) (Fin.natAdd p b) =
      MvPolynomial.X (r₂ j, c₂ b) := by
  simp [garnirMatrix]

/-- Row-block Laplace expansion data for `garnirMatrix`: a finite sum of products of minors
with row lengths `[p + 1, k, q - 1 - k]`. -/
lemma garnirMatrix_det_eq_largerShapes {n m p q : ℕ} (k : ℕ) (hkq : k < q) (hkp : k ≤ p)
    (r₁ : Fin p → Fin n) (c₁ : Fin p → Fin m) (r₂ : Fin q → Fin n) (c₂ : Fin q → Fin m) :
    ∃ (ι : Type) (_ : Fintype ι) (coeff : ι → ℤ)
      (rM : ι → Fin (p + 1) → Fin n) (cM : ι → Fin (p + 1) → Fin m)
      (rA : ι → Fin k → Fin n) (cA : ι → Fin k → Fin m)
      (rB : ι → Fin (q - 1 - k) → Fin n) (cB : ι → Fin (q - 1 - k) → Fin m),
      (garnirMatrix k r₁ c₁ r₂ c₂).det = ∑ u : ι,
        coeff u * Matrix.mvPolynomialMinor ℤ (rM u) (cM u) *
          Matrix.mvPolynomialMinor ℤ (rA u) (cA u) *
          Matrix.mvPolynomialMinor ℤ (rB u) (cB u) := by
  have hlen : (p + 1) + (q - 1) = p + q := by omega
  let rowFun : Fin ((p + 1) + (q - 1)) → Fin (p + q) := fun idx ↦
    if h1 : idx.val < p - k then Fin.castAdd q ⟨k + idx.val, by omega⟩
    else if h2 : idx.val < p + 1 then Fin.natAdd p ⟨idx.val - (p - k), by omega⟩
    else if h3 : idx.val - (p + 1) < k then Fin.castAdd q ⟨idx.val - (p + 1), by omega⟩
    else Fin.natAdd p ⟨k + 1 + (idx.val - (p + 1) - k), by have := idx.isLt; omega⟩
  have hrow_inj : Function.Injective rowFun := by
    intro a b hab
    dsimp only [rowFun] at hab
    split_ifs at hab with ha1 ha2 ha3 hb1 hb2 hb3 hb1' hb2' hb3' hb1'' hb2'' hb3''
    · exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
    · exact absurd (congrArg Fin.val hab) (by simp; omega)
    · exact absurd (congrArg Fin.val hab) (by simp; omega)
    · exact absurd (congrArg Fin.val hab) (by simp; omega)
    · exact absurd (congrArg Fin.val hab) (by simp; omega)
    · exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
    · exact absurd (congrArg Fin.val hab) (by simp; omega)
    · have := congrArg Fin.val hab; simp at this; omega
    · have := congrArg Fin.val hab; simp at this; omega
    · exact absurd (congrArg Fin.val hab) (by simp; omega)
    · exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
    · exact absurd (congrArg Fin.val hab) (by simp; omega)
    · exact absurd (congrArg Fin.val hab) (by simp; omega)
    · have := congrArg Fin.val hab; simp at this; omega
    · exact absurd (congrArg Fin.val hab) (by simp; omega)
    · exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega)
  let eRow : Fin ((p + 1) + (q - 1)) ≃ Fin (p + q) :=
    Equiv.ofBijective rowFun ((Fintype.bijective_iff_injective_and_card rowFun).2
      ⟨hrow_inj, by simp [hlen]⟩)
  let eCol : Fin ((p + 1) + (q - 1)) ≃ Fin (p + q) := (Fin.castOrderIso hlen).toEquiv
  let σ : Equiv.Perm (Fin (p + q)) := eCol.symm.trans eRow
  let G' : Matrix (Fin ((p + 1) + (q - 1))) (Fin ((p + 1) + (q - 1)))
      (MvPolynomial (Fin n × Fin m) ℤ) :=
    (garnirMatrix k r₁ c₁ r₂ c₂).submatrix eRow eCol
  have hsub_eq : G' = ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix σ id).submatrix eCol eCol := by
    ext i j
    simp [G', σ]
  have hG'_det : G'.det =
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) *
        (garnirMatrix k r₁ c₁ r₂ c₂).det := by
    rw [hsub_eq, Matrix.det_submatrix_equiv_self, Matrix.det_permute]
  have hdet_rel : (garnirMatrix k r₁ c₁ r₂ c₂).det =
      ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) * G'.det := by
    rw [hG'_det, ← mul_assoc]
    have hsq : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) *
        (Equiv.Perm.sign σ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsq, one_mul]
  let dummyM : Fin m := c₂ ⟨0, lt_of_le_of_lt (Nat.zero_le k) hkq⟩
  let ULeft : BlockSplit (p + 1) (q - 1) → Finset (Fin (p + q)) := fun U ↦
    (U.1ᶜ.image eCol).filter (fun x : Fin (p + q) ↦ x.val < p)
  let URight : BlockSplit (p + 1) (q - 1) → Finset (Fin (p + q)) := fun U ↦
    (U.1ᶜ.image eCol).filter (fun x : Fin (p + q) ↦ p ≤ x.val)
  let rMid : Fin (p + 1) → Fin n := fun i ↦
    if h1 : i.val < p - k then r₁ ⟨k + i.val, by omega⟩
    else r₂ ⟨i.val - (p - k), by omega⟩
  let rTop : Fin k → Fin n := fun i ↦ r₁ ⟨i.val, by omega⟩
  let rBot : Fin (q - 1 - k) → Fin n := fun j ↦ r₂ ⟨k + 1 + j.val, by omega⟩
  let cMid : BlockSplit (p + 1) (q - 1) → Fin (p + 1) → Fin m := fun U j ↦
    garnirColFun c₁ c₂ (eCol (U.1.orderEmbOfFin U.2 j))
  let cTop : BlockSplit (p + 1) (q - 1) → Fin k → Fin m := fun U a ↦
    if ha : a.val < (ULeft U).card then
      garnirColFun c₁ c₂ ((ULeft U).orderEmbOfFin rfl ⟨a.val, ha⟩)
    else dummyM
  let cBot : BlockSplit (p + 1) (q - 1) → Fin (q - 1 - k) → Fin m := fun U b ↦
    if hb : b.val < (URight U).card then
      garnirColFun c₁ c₂ ((URight U).orderEmbOfFin rfl ⟨b.val, hb⟩)
    else dummyM
  have hdisj : ∀ U : BlockSplit (p + 1) (q - 1),
      (ULeft U).card + (URight U).card = q - 1 := by
    intro U
    have hu : (ULeft U) ∪ (URight U) = U.1ᶜ.image eCol := by
      ext x
      simp only [Finset.mem_union, ULeft, URight, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hx : x.val < p
        · left; exact ⟨h, hx⟩
        · right; exact ⟨h, Nat.le_of_not_lt hx⟩
    have hdj : Disjoint (ULeft U) (URight U) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [ULeft, URight, Finset.mem_filter] at hx1 hx2
      omega
    rw [← Finset.card_union_of_disjoint hdj, hu,
      Finset.card_image_of_injective _ eCol.injective, U.card_compl]
  have hmid_sub : ∀ U : BlockSplit (p + 1) (q - 1),
      (G'.submatrix (Fin.castAdd (q - 1)) (U.1.orderEmbOfFin U.2)).det =
        Matrix.mvPolynomialMinor ℤ rMid (cMid U) := by
    intro U
    rw [Matrix.mvPolynomialMinor_eq_det_submatrix]
    congr 1
    ext i j
    simp only [G', Matrix.submatrix_apply, Matrix.mvPolynomialX, eRow, Equiv.ofBijective_apply,
      rowFun, Fin.val_castAdd, cMid, garnirColFun]
    have hi_lt : i.val < p + 1 := i.isLt
    by_cases h1 : i.val < p - k
    · simp only [h1, ↓reduceDIte, rMid]
      rcases Nat.lt_or_ge (eCol (U.1.orderEmbOfFin U.2 j)).val p with hj | hj
      · have hcol : eCol (U.1.orderEmbOfFin U.2 j) =
            Fin.castAdd q ⟨(eCol (U.1.orderEmbOfFin U.2 j)).val, hj⟩ := Fin.ext rfl
        rw [hcol, garnirMatrix_castAdd_castAdd, Fin.addCases_left]
        rfl
      · have hcol : eCol (U.1.orderEmbOfFin U.2 j) =
            Fin.natAdd p ⟨(eCol (U.1.orderEmbOfFin U.2 j)).val - p, by
              have := (eCol (U.1.orderEmbOfFin U.2 j)).isLt; omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hcol, garnirMatrix_castAdd_natAdd, Fin.addCases_right]
        simp
    · simp only [h1, ↓reduceDIte, hi_lt, rMid]
      rcases Nat.lt_or_ge (eCol (U.1.orderEmbOfFin U.2 j)).val p with hj | hj
      · have hcol : eCol (U.1.orderEmbOfFin U.2 j) =
            Fin.castAdd q ⟨(eCol (U.1.orderEmbOfFin U.2 j)).val, hj⟩ := Fin.ext rfl
        rw [hcol, garnirMatrix_natAdd_castAdd, Fin.addCases_left]
        have hle : i.val - (p - k) ≤ k := by omega
        simp [hle]
      · have hcol : eCol (U.1.orderEmbOfFin U.2 j) =
            Fin.natAdd p ⟨(eCol (U.1.orderEmbOfFin U.2 j)).val - p, by
              have := (eCol (U.1.orderEmbOfFin U.2 j)).isLt; omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hcol, garnirMatrix_natAdd_natAdd, Fin.addCases_right]
        rfl
  have hout_sub : ∀ U : BlockSplit (p + 1) (q - 1),
      (G'.submatrix (Fin.natAdd (p + 1)) (U.1ᶜ.orderEmbOfFin U.card_compl)).det =
        if (ULeft U).card = k then
          Matrix.mvPolynomialMinor ℤ rTop (cTop U) *
            Matrix.mvPolynomialMinor ℤ rBot (cBot U)
        else 0 := by
    intro U
    let a₁ := (ULeft U).card
    let a₂ := (URight U).card
    have hsplit_len : k + (q - 1 - k) = q - 1 := by omega
    have hcol_len : a₁ + a₂ = q - 1 := hdisj U
    let eR : Fin (k + (q - 1 - k)) ≃ Fin (q - 1) := (Fin.castOrderIso hsplit_len).toEquiv
    let M₁ : Matrix (Fin (k + (q - 1 - k))) (Fin (a₁ + a₂))
        (MvPolynomial (Fin n × Fin m) ℤ) :=
      Matrix.of fun i j ↦
        Fin.addCases
          (fun a ↦ Fin.addCases
            (fun u ↦ MvPolynomial.X (rTop a, garnirColFun c₁ c₂ ((ULeft U).orderEmbOfFin rfl u)))
            (fun _ ↦ 0)
            j)
          (fun b ↦ Fin.addCases
            (fun _ ↦ 0)
            (fun v ↦ MvPolynomial.X (rBot b, garnirColFun c₁ c₂ ((URight U).orderEmbOfFin rfl v)))
            j)
          i
    have hleft_lt : ∀ u : Fin a₁, ((ULeft U).orderEmbOfFin rfl u).val < p := by
      intro u
      have hm := (ULeft U).orderEmbOfFin_mem rfl u
      simp only [ULeft, Finset.mem_filter] at hm
      exact hm.2
    have hright_ge : ∀ v : Fin a₂, p ≤ ((URight U).orderEmbOfFin rfl v).val := by
      intro v
      have hm := (URight U).orderEmbOfFin_mem rfl v
      simp only [URight, Finset.mem_filter] at hm
      exact hm.2
    have hemb_split : ∀ j : Fin (q - 1),
        eCol (U.1ᶜ.orderEmbOfFin U.card_compl j) =
          if hj : j.val < a₁ then (ULeft U).orderEmbOfFin rfl ⟨j.val, hj⟩
          else (URight U).orderEmbOfFin rfl ⟨j.val - a₁, by omega⟩ := by
      let f : Fin (a₁ + a₂) → Fin (p + q) := fun idx ↦
        if hi : idx.val < a₁ then (ULeft U).orderEmbOfFin rfl ⟨idx.val, hi⟩
        else (URight U).orderEmbOfFin rfl ⟨idx.val - a₁, by omega⟩
      have hf_strict : StrictMono f := by
        intro x y hxy
        dsimp only [f]
        split_ifs with hx hy hy
        · exact (ULeft U).orderEmbOfFin rfl |>.strictMono hxy
        · exact Fin.lt_def.2 (lt_of_lt_of_le (hleft_lt ⟨x.val, hx⟩)
            (hright_ge ⟨y.val - a₁, by omega⟩))
        · have : x.val < y.val := hxy; omega
        · have : x.val < y.val := hxy
          exact (URight U).orderEmbOfFin rfl |>.strictMono (Fin.mk_lt_mk.2 (by omega))
      let S_all := U.1ᶜ.image eCol
      have hcard_S : S_all.card = q - 1 := by
        rw [Finset.card_image_of_injective _ eCol.injective, U.card_compl]
      have hS_left_eq : (fun j : Fin (q - 1) ↦ eCol (U.1ᶜ.orderEmbOfFin U.card_compl j)) =
          S_all.orderEmbOfFin hcard_S := by
        apply Finset.orderEmbOfFin_unique hcard_S
        · intro j
          exact Finset.mem_image_of_mem eCol (U.1ᶜ.orderEmbOfFin_mem U.card_compl j)
        · intro a b hab
          change (U.1ᶜ.orderEmbOfFin U.card_compl a).val < (U.1ᶜ.orderEmbOfFin U.card_compl b).val
          exact (U.1ᶜ.orderEmbOfFin U.card_compl).strictMono hab
      have hf_eq : f ∘ (Fin.cast hcol_len.symm) = S_all.orderEmbOfFin hcard_S := by
        apply Finset.orderEmbOfFin_unique hcard_S
        · intro idx
          dsimp only [f, Function.comp_apply]
          split_ifs with hx
          · exact Finset.filter_subset _ _ ((ULeft U).orderEmbOfFin_mem rfl ⟨idx.val, hx⟩)
          · exact Finset.filter_subset _ _
              ((URight U).orderEmbOfFin_mem rfl ⟨idx.val - a₁, by omega⟩)
        · intro a b hab
          exact hf_strict hab
      intro j
      have h1 := congrFun hS_left_eq j
      have h2 := congrFun hf_eq j
      exact Fin.ext (congrArg Fin.val (h1.trans h2.symm))
    have hsum_ka : k + (q - 1 - k) = a₁ + a₂ := by omega
    have hM₁_eq : (G'.submatrix (Fin.natAdd (p + 1))
        (U.1ᶜ.orderEmbOfFin U.card_compl)).submatrix eR eR =
        M₁.submatrix id (Fin.cast hsum_ka) := by
      apply Matrix.ext; intro i j
      simp only [Matrix.submatrix_apply, id_eq]
      have hej := hemb_split (eR j)
      have hjv : (eR j).val = j.val := rfl
      have hiv : (eR i).val = i.val := rfl
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
      · have hrow : eRow (Fin.natAdd (p + 1) (eR (Fin.castAdd (q - 1 - k) a))) =
            Fin.castAdd q ⟨a.val, by omega⟩ := by
          have heva : (eR (Fin.castAdd (q - 1 - k) a)).val = a.val := rfl
          simp only [eRow, Equiv.ofBijective_apply, rowFun, Fin.val_natAdd, heva]
          have h1 : ¬ ((p + 1) + a.val < p - k) := by omega
          have h2 : ¬ ((p + 1) + a.val < p + 1) := by omega
          have h3 : (p + 1) + a.val - (p + 1) < k := by have := a.isLt; omega
          simp only [h1, h2, h3, ↓reduceDIte]
          apply Fin.ext; simp
        simp only [G', Matrix.submatrix_apply, hrow, hej, hjv, M₁, Matrix.of_apply]
        by_cases hj : j.val < a₁
        · simp only [hj, ↓reduceDIte]
          have hcast_j : Fin.cast hsum_ka j = Fin.castAdd a₂ ⟨j.val, hj⟩ := Fin.ext rfl
          have hl := hleft_lt ⟨j.val, hj⟩
          have hcol : (ULeft U).orderEmbOfFin rfl ⟨j.val, hj⟩ =
              Fin.castAdd q ⟨((ULeft U).orderEmbOfFin rfl ⟨j.val, hj⟩).val, hl⟩ := Fin.ext rfl
          rw [hcol, garnirMatrix_castAdd_castAdd, hcast_j, Fin.addCases_left, Fin.addCases_left]
          simp only [rTop, garnirColFun]
          conv_rhs => rw [hcol, Fin.addCases_left]
        · simp only [hj, ↓reduceDIte]
          have hcast_j : Fin.cast hsum_ka j =
              Fin.natAdd a₁ ⟨j.val - a₁, by have := j.isLt; omega⟩ :=
            Fin.ext (by simp; omega)
          have hr := hright_ge ⟨j.val - a₁, by omega⟩
          have hcol : (URight U).orderEmbOfFin rfl ⟨j.val - a₁, by omega⟩ =
              Fin.natAdd p ⟨((URight U).orderEmbOfFin rfl ⟨j.val - a₁, by omega⟩).val - p, by
                have := ((URight U).orderEmbOfFin rfl ⟨j.val - a₁, by omega⟩).isLt; omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hcol, garnirMatrix_castAdd_natAdd]
          have hnle : ¬ (k ≤ a.val) := by have := a.isLt; omega
          simp only [hnle, ↓reduceIte, hcast_j, Fin.addCases_left, Fin.addCases_right]
      · have hrow : eRow (Fin.natAdd (p + 1) (eR (Fin.natAdd k b))) =
            Fin.natAdd p ⟨k + 1 + b.val, by omega⟩ := by
          have hevb : (eR (Fin.natAdd k b)).val = k + b.val := rfl
          simp only [eRow, Equiv.ofBijective_apply, rowFun, Fin.val_natAdd, hevb]
          have h1 : ¬ ((p + 1) + (k + b.val) < p - k) := by omega
          have h2 : ¬ ((p + 1) + (k + b.val) < p + 1) := by omega
          have h3 : ¬ ((p + 1) + (k + b.val) - (p + 1) < k) := by omega
          simp only [h1, h2, h3, ↓reduceDIte]
          apply Fin.ext; simp
        simp only [G', Matrix.submatrix_apply, hrow, hej, hjv, M₁, Matrix.of_apply]
        by_cases hj : j.val < a₁
        · simp only [hj, ↓reduceDIte]
          have hcast_j : Fin.cast hsum_ka j = Fin.castAdd a₂ ⟨j.val, hj⟩ := Fin.ext rfl
          have hl := hleft_lt ⟨j.val, hj⟩
          have hcol : (ULeft U).orderEmbOfFin rfl ⟨j.val, hj⟩ =
              Fin.castAdd q ⟨((ULeft U).orderEmbOfFin rfl ⟨j.val, hj⟩).val, hl⟩ := Fin.ext rfl
          rw [hcol, garnirMatrix_natAdd_castAdd]
          have hnle : ¬ (k + 1 + b.val ≤ k) := by omega
          simp only [hnle, ↓reduceIte, hcast_j, Fin.addCases_right, Fin.addCases_left]
        · simp only [hj, ↓reduceDIte]
          have hcast_j : Fin.cast hsum_ka j =
              Fin.natAdd a₁ ⟨j.val - a₁, by have := j.isLt; omega⟩ :=
            Fin.ext (by simp; omega)
          have hr := hright_ge ⟨j.val - a₁, by omega⟩
          have hcol : (URight U).orderEmbOfFin rfl ⟨j.val - a₁, by omega⟩ =
              Fin.natAdd p ⟨((URight U).orderEmbOfFin rfl ⟨j.val - a₁, by omega⟩).val - p, by
                have := ((URight U).orderEmbOfFin rfl ⟨j.val - a₁, by omega⟩).isLt; omega⟩ :=
            Fin.ext (by simp; omega)
          rw [hcol, garnirMatrix_natAdd_natAdd, hcast_j, Fin.addCases_right, Fin.addCases_right]
          simp only [rBot, garnirColFun]
          conv_rhs => rw [hcol, Fin.addCases_right]
    have hdet_eq : (G'.submatrix (Fin.natAdd (p + 1)) (U.1ᶜ.orderEmbOfFin U.card_compl)).det =
        (M₁.submatrix id (Fin.cast hsum_ka)).det := by
      rw [← Matrix.det_submatrix_equiv_self eR
        (G'.submatrix (Fin.natAdd (p + 1)) (U.1ᶜ.orderEmbOfFin U.card_compl)), hM₁_eq]
    rw [hdet_eq]
    dsimp only [a₁]
    by_cases hk : (ULeft U).card = k
    · simp only [hk, ↓reduceIte]
      have ha1 : a₁ = k := hk
      have ha2 : a₂ = q - 1 - k := by omega
      have hTR : ∀ (i : Fin k) (j : Fin (q - 1 - k)),
          (M₁.submatrix id (Fin.cast hsum_ka))
            (Fin.castAdd (q - 1 - k) i) (Fin.natAdd k j) = 0 := by
        intro i j
        have hcast : Fin.cast hsum_ka (Fin.natAdd k j) = Fin.natAdd a₁ (j.cast ha2.symm) :=
          Fin.ext (by simp [ha1])
        simp only [Matrix.submatrix_apply, id_eq, hcast, M₁, Matrix.of_apply, Fin.addCases_left,
          Fin.addCases_right]
      have hBL : ∀ (i : Fin (q - 1 - k)) (j : Fin k),
          (M₁.submatrix id (Fin.cast hsum_ka))
            (Fin.natAdd k i) (Fin.castAdd (q - 1 - k) j) = 0 := by
        intro i j
        have hcast : Fin.cast hsum_ka (Fin.castAdd (q - 1 - k) j) =
            Fin.castAdd a₂ (j.cast ha1.symm) := Fin.ext (by simp)
        simp only [Matrix.submatrix_apply, id_eq, hcast, M₁, Matrix.of_apply, Fin.addCases_right,
          Fin.addCases_left]
      rw [det_blockDiag_eq_mul _ hTR hBL]
      congr 1
      · rw [Matrix.mvPolynomialMinor_eq_det_submatrix]
        congr 1
        apply Matrix.ext; intro i j
        have hcast : Fin.cast hsum_ka (Fin.castAdd (q - 1 - k) j) =
            Fin.castAdd a₂ (j.cast ha1.symm) := Fin.ext (by simp)
        simp only [Matrix.submatrix_apply, id_eq, hcast, M₁, Matrix.of_apply, Fin.addCases_left,
          Matrix.mvPolynomialX, cTop]
        have hjlt : j.val < (ULeft U).card := hk ▸ j.isLt
        simp only [hjlt, ↓reduceDIte]
        rfl
      · rw [Matrix.mvPolynomialMinor_eq_det_submatrix]
        congr 1
        apply Matrix.ext; intro i j
        have hcast : Fin.cast hsum_ka (Fin.natAdd k j) = Fin.natAdd a₁ (j.cast ha2.symm) :=
          Fin.ext (by simp [ha1])
        simp only [Matrix.submatrix_apply, id_eq, hcast, M₁, Matrix.of_apply, Fin.addCases_right,
          Matrix.mvPolynomialX, cBot]
        have hjlt : j.val < (URight U).card := by
          dsimp only [a₂] at ha2; have := j.isLt; omega
        simp only [hjlt, ↓reduceDIte]
        rfl
    · simp only [hk, ↓reduceIte]
      refine det_blockDiag_zero_of_ne hsum_ka (fun h ↦ hk h.symm) M₁ ?_ ?_
      · intro i j; simp [M₁]
      · intro i j; simp [M₁]
  refine ⟨BlockSplit (p + 1) (q - 1), inferInstance,
    fun U ↦ Equiv.Perm.sign σ * Equiv.Perm.sign (blockSplitPerm U) *
      (if (ULeft U).card = k then 1 else 0),
    fun _ ↦ rMid, cMid, fun _ ↦ rTop, cTop, fun _ ↦ rBot, cBot, ?_⟩
  rw [hdet_rel]
  rw [det_laplace_rowBlock G', Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [hmid_sub U, hout_sub U]
  by_cases hk : (ULeft U).card = k
  · simp only [hk, ↓reduceIte, mul_one, Int.cast_mul]; ring
  · simp only [hk, ↓reduceIte, mul_zero, Int.cast_zero, zero_mul]

/-- Column-block Laplace expansion of `garnirMatrix`: expresses `(det garnirMatrix)` minus
`minor(r₁, c₁) * minor(r₂, c₂)` as a `ℤ`-linear combination of `minor(r₁', c₁) * minor(r₂', c₂)`
with strictly smaller `r₁'` entry sum and conserved total row entry sum `r₁' + r₂'`. -/
lemma garnirMatrix_det_eq_colExpand {n m p q : ℕ} (k : ℕ) (hkq : k < q) (hkp : k < p)
    (r₁ : Fin p → Fin n) (c₁ : Fin p → Fin m) (r₂ : Fin q → Fin n) (c₂ : Fin q → Fin m)
    (hr₁ : StrictMono r₁) (hr₂ : StrictMono r₂) (hviol : r₂ ⟨k, hkq⟩ < r₁ ⟨k, hkp⟩) :
    ∃ (ι : Type) (_ : Fintype ι) (coeff : ι → ℤ)
      (r₁' : ι → Fin p → Fin n) (r₂' : ι → Fin q → Fin n),
      (∀ u : ι,
        (∑ i : Fin p, (r₁' u i).val) < (∑ i : Fin p, (r₁ i).val) ∧
        (∑ i : Fin p, (r₁' u i).val) + (∑ j : Fin q, (r₂' u j).val) =
          (∑ i : Fin p, (r₁ i).val) + (∑ j : Fin q, (r₂ j).val)) ∧
      Matrix.mvPolynomialMinor ℤ r₁ c₁ * Matrix.mvPolynomialMinor ℤ r₂ c₂ =
        (garnirMatrix k r₁ c₁ r₂ c₂).det - ∑ u : ι,
          coeff u * Matrix.mvPolynomialMinor ℤ (r₁' u) c₁ *
            Matrix.mvPolynomialMinor ℤ (r₂' u) c₂ := by
  let W₀ := blockSplitFirst p q
  let IsSurviving : BlockSplit p q → Prop := fun W ↦
    (∀ i : Fin p, i.val < k → Fin.castAdd q i ∈ W.1) ∧
    (∀ j : Fin q, k < j.val → Fin.natAdd p j ∉ W.1)
  obtain ⟨hW₀_e1, hW₀_e2⟩ := @blockSplit_first_emb p q
  have hW₀_emb1 : (⇑(W₀.1.orderEmbOfFin W₀.2) : Fin p → Fin (p + q)) = Fin.castAdd q :=
    funext hW₀_e1
  have hW₀_emb2 : (⇑(W₀.1ᶜ.orderEmbOfFin W₀.card_compl) : Fin q → Fin (p + q)) = Fin.natAdd p :=
    funext hW₀_e2
  have hW₀_perm : blockSplitPerm W₀ = 1 := by
    ext x
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
    · rw [blockSplitPerm_castAdd, hW₀_e1 i]; rfl
    · rw [blockSplitPerm_natAdd, hW₀_e2 j]; rfl
  have hterm_W₀ : (Equiv.Perm.sign (blockSplitPerm W₀) : MvPolynomial (Fin n × Fin m) ℤ) *
      ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W₀.1.orderEmbOfFin W₀.2) (Fin.castAdd q)).det *
      ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W₀.1ᶜ.orderEmbOfFin W₀.card_compl)
        (Fin.natAdd p)).det =
      Matrix.mvPolynomialMinor ℤ r₁ c₁ * Matrix.mvPolynomialMinor ℤ r₂ c₂ := by
    rw [hW₀_perm, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, hW₀_emb1, hW₀_emb2]
    congr 1
    · rw [Matrix.mvPolynomialMinor_eq_det_submatrix]
      congr 1; apply Matrix.ext; intro i a; exact garnirMatrix_castAdd_castAdd k r₁ c₁ r₂ c₂ i a
    · rw [Matrix.mvPolynomialMinor_eq_det_submatrix]
      congr 1; apply Matrix.ext; intro j b; exact garnirMatrix_natAdd_natAdd k r₁ c₁ r₂ c₂ j b
  have hsurv_term : ∀ W : BlockSplit p q, IsSurviving W →
      ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1.orderEmbOfFin W.2) (Fin.castAdd q)).det =
        Matrix.mvPolynomialMinor ℤ (garnirRowFun r₁ r₂ ∘ W.1.orderEmbOfFin W.2) c₁ ∧
      ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1ᶜ.orderEmbOfFin W.card_compl)
          (Fin.natAdd p)).det =
        Matrix.mvPolynomialMinor ℤ (garnirRowFun r₁ r₂ ∘ W.1ᶜ.orderEmbOfFin W.card_compl) c₂ := by
    intro W ⟨h1, h2⟩
    constructor
    · rw [Matrix.mvPolynomialMinor_eq_det_submatrix]
      congr 1
      apply Matrix.ext; intro i a
      simp only [Matrix.submatrix_apply, Matrix.mvPolynomialX, Function.comp_apply, garnirRowFun]
      have hm := W.1.orderEmbOfFin_mem W.2 i
      rcases Nat.lt_or_ge (W.1.orderEmbOfFin W.2 i).val p with hlt | hge
      · have hx : W.1.orderEmbOfFin W.2 i = Fin.castAdd q ⟨_, hlt⟩ := Fin.ext rfl
        rw [hx, garnirMatrix_castAdd_castAdd, Fin.addCases_left]
        rfl
      · let j' : Fin q := ⟨(W.1.orderEmbOfFin W.2 i).val - p, by
          have := (W.1.orderEmbOfFin W.2 i).isLt; omega⟩
        have hx : W.1.orderEmbOfFin W.2 i = Fin.natAdd p j' := Fin.ext (by simp [j']; omega)
        have hle : j'.val ≤ k := by
          by_contra hgt; push Not at hgt; exact h2 j' hgt (hx ▸ hm)
        rw [hx, garnirMatrix_natAdd_castAdd, Fin.addCases_right]
        simp only [hle, ↓reduceIte]
        rfl
    · rw [Matrix.mvPolynomialMinor_eq_det_submatrix]
      congr 1
      apply Matrix.ext; intro j b
      simp only [Matrix.submatrix_apply, Matrix.mvPolynomialX, Function.comp_apply, garnirRowFun]
      have hm := W.1ᶜ.orderEmbOfFin_mem W.card_compl j
      rcases Nat.lt_or_ge (W.1ᶜ.orderEmbOfFin W.card_compl j).val p with hlt | hge
      · let i' : Fin p := ⟨(W.1ᶜ.orderEmbOfFin W.card_compl j).val, hlt⟩
        have hx : W.1ᶜ.orderEmbOfFin W.card_compl j = Fin.castAdd q i' := Fin.ext rfl
        have hle : k ≤ i'.val := by
          by_contra hlt2; push Not at hlt2
          exact Finset.mem_compl.1 hm (hx ▸ h1 i' hlt2)
        rw [hx, garnirMatrix_castAdd_natAdd, Fin.addCases_left]
        simp only [hle, ↓reduceIte]
        rfl
      · let j' : Fin q := ⟨(W.1ᶜ.orderEmbOfFin W.card_compl j).val - p, by
          have := (W.1ᶜ.orderEmbOfFin W.card_compl j).isLt; omega⟩
        have hx : W.1ᶜ.orderEmbOfFin W.card_compl j = Fin.natAdd p j' :=
          Fin.ext (by simp [j']; omega)
        rw [hx, garnirMatrix_natAdd_natAdd, Fin.addCases_right]
        rfl
  have hnonsurv : ∀ W : BlockSplit p q, ¬ IsSurviving W →
      ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1.orderEmbOfFin W.2) (Fin.castAdd q)).det *
        ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1ᶜ.orderEmbOfFin W.card_compl)
          (Fin.natAdd p)).det = 0 := by
    intro W hns
    dsimp only [IsSurviving] at hns
    rw [not_and_or] at hns
    rcases hns with h1 | h2
    · push Not at h1
      obtain ⟨i, hilt, hin⟩ := h1
      have hinc : Fin.castAdd q i ∈ W.1ᶜ := Finset.mem_compl.2 hin
      obtain ⟨j₀, hj₀⟩ := (W.1ᶜ.orderIsoOfFin W.card_compl).surjective ⟨_, hinc⟩
      have hj₀_eq : W.1ᶜ.orderEmbOfFin W.card_compl j₀ = Fin.castAdd q i := congrArg Subtype.val hj₀
      have hzero : ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1ᶜ.orderEmbOfFin W.card_compl)
          (Fin.natAdd p)).det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero j₀ fun b ↦ ?_
        simp only [Matrix.submatrix_apply, hj₀_eq, garnirMatrix_castAdd_natAdd]
        simp [Nat.not_le_of_lt hilt]
      rw [hzero, mul_zero]
    · push Not at h2
      obtain ⟨j, hjgt, hin⟩ := h2
      obtain ⟨i₀, hi₀⟩ := (W.1.orderIsoOfFin W.2).surjective ⟨_, hin⟩
      have hi₀_eq : W.1.orderEmbOfFin W.2 i₀ = Fin.natAdd p j := congrArg Subtype.val hi₀
      have hzero : ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1.orderEmbOfFin W.2)
          (Fin.castAdd q)).det = 0 := by
        refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun a ↦ ?_
        simp only [Matrix.submatrix_apply, hi₀_eq, garnirMatrix_natAdd_castAdd]
        simp [Nat.not_le_of_lt hjgt]
      rw [hzero, zero_mul]
  let SurvOther := {W : BlockSplit p q // IsSurviving W ∧ W ≠ W₀}
  have hsum_bound : ∀ W : SurvOther,
      (∑ i : Fin p, (garnirRowFun r₁ r₂ (W.1.1.orderEmbOfFin W.1.2 i)).val) <
        ∑ i : Fin p, (r₁ i).val ∧
      (∑ i : Fin p, (garnirRowFun r₁ r₂ (W.1.1.orderEmbOfFin W.1.2 i)).val) +
        (∑ j : Fin q, (garnirRowFun r₁ r₂ (W.1.1ᶜ.orderEmbOfFin W.1.card_compl j)).val) =
        (∑ i : Fin p, (r₁ i).val) + (∑ j : Fin q, (r₂ j).val) := by
    rintro ⟨W, ⟨h1, h2⟩, hne⟩
    have heq_sum1 : ∀ S : Finset (Fin (p + q)), ∀ hS : S.card = p,
        ∑ i : Fin p, (garnirRowFun r₁ r₂ (S.orderEmbOfFin hS i)).val =
          ∑ x ∈ S, (garnirRowFun r₁ r₂ x).val := by
      intro S hS
      let eo : Fin p ≃ S := (S.orderIsoOfFin hS).toEquiv
      rw [← Finset.sum_coe_sort S]
      exact eo.sum_comp fun x : S ↦ (garnirRowFun r₁ r₂ x.1).val
    have heq_sum2 : ∀ S : Finset (Fin (p + q)), ∀ hS : S.card = q,
        ∑ j : Fin q, (garnirRowFun r₁ r₂ (S.orderEmbOfFin hS j)).val =
          ∑ x ∈ S, (garnirRowFun r₁ r₂ x).val := by
      intro S hS
      let eo : Fin q ≃ S := (S.orderIsoOfFin hS).toEquiv
      rw [← Finset.sum_coe_sort S]
      exact eo.sum_comp fun x : S ↦ (garnirRowFun r₁ r₂ x.1).val
    rw [heq_sum1 W.1 W.2, heq_sum2 W.1ᶜ W.card_compl]
    have hW₀_sum : ∑ x ∈ W₀.1, (garnirRowFun r₁ r₂ x).val = ∑ i : Fin p, (r₁ i).val := by
      rw [← heq_sum1 W₀.1 W₀.2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hW₀_e1 i]; simp [garnirRowFun]
    have htotal : ∑ x ∈ W.1, (garnirRowFun r₁ r₂ x).val +
        ∑ x ∈ W.1ᶜ, (garnirRowFun r₁ r₂ x).val =
        (∑ i : Fin p, (r₁ i).val) + ∑ j : Fin q, (r₂ j).val := by
      rw [Finset.sum_add_sum_compl, Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by simp [garnirRowFun]
    refine ⟨?_, htotal⟩
    rw [← hW₀_sum]
    let A := W.1 \ W₀.1
    let B := W₀.1 \ W.1
    have hA_card : A.card = B.card := by
      have h1' : (W.1 ∩ W₀.1).card + A.card = W.1.card := Finset.card_inter_add_card_sdiff W.1 W₀.1
      have h2' : (W₀.1 ∩ W.1).card + B.card = W₀.1.card := Finset.card_inter_add_card_sdiff W₀.1 W.1
      rw [Finset.inter_comm] at h2'
      omega
    have hAB_pos : 0 < A.card := by
      rw [Finset.card_pos]
      by_contra hzero
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hzero
      have hcard_le : W₀.1.card ≤ W.1.card := by
        dsimp only [W₀, blockSplitFirst]
        rw [W.2, Finset.card_image_of_injective _ (Fin.castAdd_injective p q), Finset.card_fin]
      exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hzero hcard_le))
    have hdjA : Disjoint (W.1 ∩ W₀.1) A := Finset.disjoint_left.2 fun x hx1 hx2 ↦
      (Finset.mem_sdiff.1 hx2).2 (Finset.mem_inter.1 hx1).2
    have hdjB : Disjoint (W₀.1 ∩ W.1) B := Finset.disjoint_left.2 fun x hx1 hx2 ↦
      (Finset.mem_sdiff.1 hx2).2 (Finset.mem_inter.1 hx1).2
    have huA : W.1 ∩ W₀.1 ∪ A = W.1 := by
      ext x; simp only [A, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have huB : W₀.1 ∩ W.1 ∪ B = W₀.1 := by
      ext x; simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hsum_A : ∑ x ∈ W.1, (garnirRowFun r₁ r₂ x).val =
        ∑ x ∈ W.1 ∩ W₀.1, (garnirRowFun r₁ r₂ x).val + ∑ x ∈ A, (garnirRowFun r₁ r₂ x).val := by
      rw [← Finset.sum_union hdjA, huA]
    have hsum_B : ∑ x ∈ W₀.1, (garnirRowFun r₁ r₂ x).val =
        ∑ x ∈ W.1 ∩ W₀.1, (garnirRowFun r₁ r₂ x).val + ∑ x ∈ B, (garnirRowFun r₁ r₂ x).val := by
      rw [Finset.inter_comm, ← Finset.sum_union hdjB, huB]
    rw [hsum_A, hsum_B]
    have hA_le : ∀ x ∈ A, (garnirRowFun r₁ r₂ x).val ≤ (r₂ ⟨k, hkq⟩).val := by
      intro x hx
      rw [Finset.mem_sdiff] at hx
      rcases Nat.lt_or_ge x.val p with hxlt | hxge
      · have hx_eq : x = Fin.castAdd q ⟨x.val, hxlt⟩ := Fin.ext rfl
        exact absurd (hx_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)) hx.2
      · let j : Fin q := ⟨x.val - p, by have := x.isLt; omega⟩
        have hx_eq : x = Fin.natAdd p j := Fin.ext (by simp [j]; omega)
        have hjle : j.val ≤ k := by
          by_contra hgt; push Not at hgt; exact h2 j hgt (hx_eq ▸ hx.1)
        simp only [hx_eq, garnirRowFun, Fin.addCases_right]
        exact hr₂.monotone (Fin.mk_le_mk.2 hjle)
    have hB_ge : ∀ y ∈ B, (r₁ ⟨k, hkp⟩).val ≤ (garnirRowFun r₁ r₂ y).val := by
      intro y hy
      rw [Finset.mem_sdiff] at hy
      simp only [W₀, blockSplitFirst, Finset.mem_image, Finset.mem_univ, true_and] at hy
      obtain ⟨⟨i, rfl⟩, hnot⟩ := hy
      have hike : k ≤ i.val := by
        by_contra hlt; push Not at hlt; exact hnot (h1 i hlt)
      simp only [garnirRowFun, Fin.addCases_left]
      exact hr₁.monotone (Fin.mk_le_mk.2 hike)
    have hlt_AB : ∑ x ∈ A, (garnirRowFun r₁ r₂ x).val < ∑ y ∈ B, (garnirRowFun r₁ r₂ y).val := by
      calc ∑ x ∈ A, (garnirRowFun r₁ r₂ x).val
          ≤ ∑ _x ∈ A, (r₂ ⟨k, hkq⟩).val := Finset.sum_le_sum hA_le
        _ = A.card * (r₂ ⟨k, hkq⟩).val := by simp
        _ < A.card * (r₁ ⟨k, hkp⟩).val := Nat.mul_lt_mul_of_pos_left hviol hAB_pos
        _ = B.card * (r₁ ⟨k, hkp⟩).val := by rw [hA_card]
        _ = ∑ _y ∈ B, (r₁ ⟨k, hkp⟩).val := by simp
        _ ≤ ∑ y ∈ B, (garnirRowFun r₁ r₂ y).val := Finset.sum_le_sum hB_ge
    exact Nat.add_lt_add_left hlt_AB _
  refine ⟨SurvOther, inferInstance,
    fun W ↦ Equiv.Perm.sign (blockSplitPerm W.1),
    fun W ↦ garnirRowFun r₁ r₂ ∘ W.1.1.orderEmbOfFin W.1.2,
    fun W ↦ garnirRowFun r₁ r₂ ∘ W.1.1ᶜ.orderEmbOfFin W.1.card_compl,
    hsum_bound, ?_⟩
  rw [det_laplace_colBlock]
  have hsplit : ∑ W : BlockSplit p q,
      (Equiv.Perm.sign (blockSplitPerm W) : MvPolynomial (Fin n × Fin m) ℤ) *
        ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1.orderEmbOfFin W.2) (Fin.castAdd q)).det *
        ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1ᶜ.orderEmbOfFin W.card_compl)
          (Fin.natAdd p)).det =
      (Equiv.Perm.sign (blockSplitPerm W₀) : MvPolynomial (Fin n × Fin m) ℤ) *
        ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W₀.1.orderEmbOfFin W₀.2) (Fin.castAdd q)).det *
        ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W₀.1ᶜ.orderEmbOfFin W₀.card_compl)
          (Fin.natAdd p)).det +
      ∑ W ∈ Finset.univ.filter (fun W ↦ IsSurviving W ∧ W ≠ W₀),
        (Equiv.Perm.sign (blockSplitPerm W) : MvPolynomial (Fin n × Fin m) ℤ) *
          ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1.orderEmbOfFin W.2) (Fin.castAdd q)).det *
          ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1ᶜ.orderEmbOfFin W.card_compl)
            (Fin.natAdd p)).det := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun W ↦ IsSurviving W ∧ W ≠ W₀)]
    have hother : ∑ W ∈ Finset.univ.filter (fun W ↦ ¬ (IsSurviving W ∧ W ≠ W₀)),
        (Equiv.Perm.sign (blockSplitPerm W) : MvPolynomial (Fin n × Fin m) ℤ) *
          ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1.orderEmbOfFin W.2) (Fin.castAdd q)).det *
          ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1ᶜ.orderEmbOfFin W.card_compl)
            (Fin.natAdd p)).det =
        (Equiv.Perm.sign (blockSplitPerm W₀) : MvPolynomial (Fin n × Fin m) ℤ) *
          ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W₀.1.orderEmbOfFin W₀.2) (Fin.castAdd q)).det *
          ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W₀.1ᶜ.orderEmbOfFin W₀.card_compl)
            (Fin.natAdd p)).det := by
      refine Finset.sum_eq_single W₀ ?_ ?_
      · intro W hW hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hW
        rcases hW with hns | rfl
        · rw [mul_assoc, hnonsurv W hns, mul_zero]
        · exact absurd rfl hne
      · intro hnot
        exfalso; apply hnot
        simp
    rw [hother, add_comm]
  rw [hsplit, hterm_W₀]
  have hsub_sum : ∑ W : SurvOther,
      ((Equiv.Perm.sign (blockSplitPerm W.1) : ℤ) : MvPolynomial (Fin n × Fin m) ℤ) *
        Matrix.mvPolynomialMinor ℤ (garnirRowFun r₁ r₂ ∘ W.1.1.orderEmbOfFin W.1.2) c₁ *
        Matrix.mvPolynomialMinor ℤ (garnirRowFun r₁ r₂ ∘ W.1.1ᶜ.orderEmbOfFin W.1.card_compl) c₂ =
      ∑ W ∈ Finset.univ.filter (fun W ↦ IsSurviving W ∧ W ≠ W₀),
        (Equiv.Perm.sign (blockSplitPerm W) : MvPolynomial (Fin n × Fin m) ℤ) *
          ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1.orderEmbOfFin W.2) (Fin.castAdd q)).det *
          ((garnirMatrix k r₁ c₁ r₂ c₂).submatrix (W.1ᶜ.orderEmbOfFin W.card_compl)
            (Fin.natAdd p)).det := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun W ↦ IsSurviving W ∧ W ≠ W₀))]
    refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun W ↦ by simp) _ _ fun W ↦ ?_
    obtain ⟨hl, hr⟩ := hsurv_term W.1 W.2.1
    simp only [Equiv.subtypeEquivRight_apply, hl, hr]
  rw [hsub_sum]
  ring

/-! ### Partition comparison lemmas for Garnir straightening -/

/-- Auxiliary descent potential `weightedRowSum S = ∑ i, (colLen 0 - i) * ∑ j, S(i, j)`
used for the inner well-founded induction at fixed partition shape `σ`. -/
@[expose] def weightedRowSum {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n) : ℕ :=
  ∑ i ∈ Finset.range (σ.colLen 0), (σ.colLen 0 - i) * ∑ j : Fin (σ.rowLen i), (S.row i j).val

lemma weightedRowSum_eq {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n) :
    weightedRowSum S = ∑ i ∈ Finset.range (σ.colLen 0),
      (σ.colLen 0 - i) * ∑ j : Fin (σ.rowLen i), (S.row i j).val := rfl

lemma sum_range_replace_two {α : Type*} [CommMonoid α] {L i₁ i₂ : ℕ}
    (h12 : i₁ < i₂) (hi2 : i₂ < L) (f : ℕ → α) :
    ∏ i ∈ Finset.range L, f i =
      f i₁ * f i₂ * ∏ i ∈ (Finset.range L).erase i₁ |>.erase i₂, f i := by
  have hi2_mem : i₂ ∈ (Finset.range L).erase i₁ :=
    Finset.mem_erase.2 ⟨Nat.ne_of_gt h12, Finset.mem_range.2 hi2⟩
  have hi1_mem : i₁ ∈ Finset.range L := Finset.mem_range.2 (lt_trans h12 hi2)
  rw [← Finset.mul_prod_erase (Finset.range L) f hi1_mem,
      ← Finset.mul_prod_erase ((Finset.range L).erase i₁) f hi2_mem, mul_assoc]

private lemma list_perm_filter_not (p : ℕ → Prop) [DecidablePred p] (xs : List ℕ) :
    xs.Perm (xs.filter (fun x ↦ decide (p x)) ++ xs.filter (fun x ↦ decide (¬ p x))) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    by_cases h : p a
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte, not_true_eq_false, decide_false,
        Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons a ih
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte,
        not_false_eq_true, decide_true]
      exact (List.Perm.cons a ih).trans List.perm_middle.symm

/-- Replacing two rows `i₁ < i₂` of shape `σ` (`p = σ.rowLen i₁`, `q = σ.rowLen i₂`) with
three rows `(p + 1, k, q - 1 - k)` (omitting `0`) produces a partition `τ` with `|τ| = |σ|` and
`partitionLexLt σ τ`. -/
lemma partitionLexLt_replace_two (σ : YoungDiagram) {i₁ i₂ k : ℕ}
    (h12 : i₁ < i₂) (hi2 : i₂ < σ.colLen 0) (hkq : k < σ.rowLen i₂) :
    let p := σ.rowLen i₁
    let q := σ.rowLen i₂
    let rest := (((Finset.range (σ.colLen 0)).erase i₁).erase i₂).val.map σ.rowLen
    let lens : List ℕ := (p + 1) :: k :: (q - 1 - k) :: rest.toList
    let τ := youngDiagramOfList lens
    τ.card = σ.card ∧ partitionLexLt σ τ := by
  classical
  intro p q rest lens τ
  have hi1 : i₁ < σ.colLen 0 := lt_trans h12 hi2
  have hsum_rest : rest.sum + (p + q) = σ.card := by
    rw [← sum_rowLen_eq_card σ]
    have hi2_mem : i₂ ∈ (Finset.range (σ.colLen 0)).erase i₁ :=
      Finset.mem_erase.2 ⟨Nat.ne_of_gt h12, Finset.mem_range.2 hi2⟩
    have hi1_mem : i₁ ∈ Finset.range (σ.colLen 0) := Finset.mem_range.2 hi1
    have hsplit : ∑ i ∈ Finset.range (σ.colLen 0), σ.rowLen i =
        p + q + ∑ i ∈ ((Finset.range (σ.colLen 0)).erase i₁).erase i₂, σ.rowLen i := by
      rw [← Finset.add_sum_erase (Finset.range (σ.colLen 0)) σ.rowLen hi1_mem,
          ← Finset.add_sum_erase ((Finset.range (σ.colLen 0)).erase i₁) σ.rowLen hi2_mem]
      dsimp only [p, q]
      omega
    have hms : ∑ i ∈ ((Finset.range (σ.colLen 0)).erase i₁).erase i₂, σ.rowLen i = rest.sum := rfl
    omega
  have hcard : τ.card = σ.card := by
    rw [card_youngDiagramOfList]
    have hlist : rest.toList.sum = rest.sum := Multiset.sum_toList rest
    simp only [lens, List.sum_cons]
    omega
  refine ⟨hcard, ?_⟩
  have hpos_all : ∀ x ∈ (lens.filter (0 < ·)).mergeSort (· ≥ ·), 0 < x :=
    fun _ hx ↦ pos_of_mem_posFilter_mergeSort hx
  have hτ_rowLens : τ.rowLens = (lens.filter (0 < ·)).mergeSort (· ≥ ·) :=
    YoungDiagram.rowLens_ofRowLens_eq_self (hw := List.sortedGE_mergeSort) hpos_all
  let j₀ := Nat.find (⟨i₁, by dsimp only [p]; exact le_rfl⟩ : ∃ j, σ.rowLen j ≤ p)
  have hj₀_le : j₀ ≤ i₁ := Nat.find_min' _ le_rfl
  have hj₀_spec : σ.rowLen j₀ ≤ p := Nat.find_spec (⟨i₁, le_rfl⟩ : ∃ j, σ.rowLen j ≤ p)
  have hj₀_lt : ∀ i < j₀, p < σ.rowLen i := fun i hi ↦
    Nat.lt_of_not_le (Nat.find_min (⟨i₁, le_rfl⟩ : ∃ j, σ.rowLen j ≤ p) hi)
  have hprefix_pos : ∀ i < j₀, 0 < σ.rowLen i := fun i hi ↦ Nat.zero_lt_of_lt (hj₀_lt i hi)
  let L_τ := (lens.filter (0 < ·)).mergeSort (· ≥ ·)
  have hsorted_L : L_τ.SortedGE := List.sortedGE_mergeSort
  have hsorted_pre : ((List.range j₀).map σ.rowLen ++ [p + 1]).SortedGE := by
    rw [List.sortedGE_iff_pairwise]
    refine List.pairwise_append.2 ⟨?_, by simp, ?_⟩
    · rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp fun hab ↦ σ.rowLen_anti _ _ hab.le
    · intro x hx y hy
      simp only [List.mem_map, List.mem_range] at hx
      simp only [List.mem_singleton] at hy
      subst hy
      obtain ⟨i, hi, rfl⟩ := hx
      exact Nat.succ_le_of_lt (hj₀_lt i hi)
  have hfilter_perm : (L_τ.filter (p < ·)).Perm ((List.range j₀).map σ.rowLen ++ [p + 1]) := by
    have h1 : (L_τ.filter (p < ·)).Perm ((lens.filter (0 < ·)).filter (p < ·)) :=
      (List.mergeSort_perm _ _).filter _
    refine h1.trans ?_
    have hhk_le : ¬ (p < k) := by
      have : σ.rowLen i₂ ≤ σ.rowLen i₁ := σ.rowLen_anti i₁ i₂ h12.le
      omega
    have hhq_le : ¬ (p < q - 1 - k) := by
      have : σ.rowLen i₂ ≤ σ.rowLen i₁ := σ.rowLen_anti i₁ i₂ h12.le
      omega
    have hhead : (lens.filter (0 < ·)).filter (p < ·) =
        (p + 1) :: ((rest.toList.filter (0 < ·)).filter (p < ·)) := by
      dsimp only [lens]
      simp only [List.filter_cons, decide_eq_true_eq]
      split_ifs <;> simp_all
    rw [hhead, ← Multiset.coe_eq_coe, List.filter_filter]
    have hj0_eq : (((Finset.range (σ.colLen 0)).erase i₁).erase i₂).filter
        (fun i ↦ decide (p < σ.rowLen i) && decide (0 < σ.rowLen i)) = Finset.range j₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨_, _, _⟩, hp_lt, _⟩
        by_contra hge
        push Not at hge
        have hanti := σ.rowLen_anti j₀ i hge
        omega
      · intro hi
        have hi_col : i < σ.colLen 0 := lt_of_lt_of_le (lt_of_lt_of_le hi hj₀_le) hi1.le
        refine ⟨⟨by omega, by omega, hi_col⟩, hj₀_lt i hi, hprefix_pos i hi⟩
    have hm : ∀ (P : ℕ → Bool) (l : List ℕ), (↑(l.filter fun x ↦ P x) : Multiset ℕ) =
        (↑l : Multiset ℕ).filter fun x ↦ P x := by
      intro P l
      induction l with
      | nil => rfl
      | cons a as ih =>
        rw [List.filter_cons]
        by_cases h : P a = true
        · simp only [h, ↓reduceIte]
          change a ::ₘ ↑(as.filter fun x ↦ P x) = Multiset.filter (fun x ↦ P x) (a ::ₘ ↑as)
          rw [Multiset.filter_cons, ih]
          simp [h]
        · simp only [h]
          change (↑(as.filter fun x ↦ P x) : Multiset ℕ) =
            Multiset.filter (fun x ↦ P x) (a ::ₘ ↑as)
          rw [Multiset.filter_cons, ih]
          simp [h]
    have hms_eq : ((rest.toList.filter (fun x ↦ decide (p < x) && decide (0 < x)) : List ℕ) :
        Multiset ℕ) = ((Finset.range j₀).val).map σ.rowLen := by
      rw [hm (fun x ↦ decide (p < x) && decide (0 < x)) rest.toList, Multiset.coe_toList]
      simp only [rest, Multiset.filter_map]
      rw [← hj0_eq]
      rfl
    have hperm_app : ((p + 1) :: ((List.range j₀).map σ.rowLen)).Perm
        ((List.range j₀).map σ.rowLen ++ [p + 1]) :=
      (List.perm_append_singleton (p + 1) ((List.range j₀).map σ.rowLen)).symm
    rw [← Multiset.coe_eq_coe.2 hperm_app]
    change (p + 1) ::ₘ (↑(rest.toList.filter (fun x ↦ decide (p < x) && decide (0 < x))) :
        Multiset ℕ) = (p + 1) ::ₘ (↑((List.range j₀).map σ.rowLen) : Multiset ℕ)
    have hrange_ms : (Finset.range j₀).val = (↑(List.range j₀) : Multiset ℕ) :=
      Finset.range_val j₀
    rw [hms_eq, hrange_ms]
    rfl
  have hfilter_eq : L_τ.filter (p < ·) = (List.range j₀).map σ.rowLen ++ [p + 1] :=
    hfilter_perm.eq_of_sortedGE
      (List.sortedGE_iff_pairwise.2 ((List.sortedGE_iff_pairwise.1 hsorted_L).filter _))
      hsorted_pre
  have htake_eq : L_τ = L_τ.filter (p < ·) ++ L_τ.filter (fun x ↦ decide (¬ p < x)) := by
    have hp : ∀ a ∈ L_τ.filter (p < ·), ∀ b ∈ L_τ.filter (fun x ↦ decide (¬ p < x)), b ≤ a := by
      intro a ha b hb
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      omega
    exact (list_perm_filter_not (p < ·) L_τ).eq_of_sortedGE hsorted_L
      (by
        rw [List.sortedGE_iff_pairwise, List.pairwise_append]
        refine ⟨(List.sortedGE_iff_pairwise.1 hsorted_L).filter _,
          (List.sortedGE_iff_pairwise.1 hsorted_L).filter _, fun a ha b hb ↦ hp a ha b hb⟩)
  have hj₀_len : j₀ < L_τ.length := by
    have := congrArg List.length hfilter_eq
    have hle : (L_τ.filter (p < ·)).length ≤ L_τ.length := List.length_filter_le _ _
    simp only [List.length_append, List.length_map, List.length_range,
      List.length_singleton] at this
    omega
  have hrow_lt : ∀ i < j₀, σ.rowLen i = τ.rowLen i := by
    intro i hi
    have hiL : i < L_τ.length := lt_trans hi hj₀_len
    have hiτ : i < τ.rowLens.length := by rw [hτ_rowLens]; exact hiL
    have hget : τ.rowLens[i]'hiτ = τ.rowLen i := by simp [YoungDiagram.rowLens]
    have hL : L_τ[i]'hiL = τ.rowLens[i]'hiτ := by simp [hτ_rowLens, L_τ]
    have hfi : i < (L_τ.filter (p < ·)).length := by rw [hfilter_eq]; simp; omega
    have htake : (L_τ.filter (p < ·))[i]'hfi = L_τ[i]'hiL := by
      have happ := congrArg (·[i]?) htake_eq
      rw [List.getElem?_append_left hfi, List.getElem?_eq_getElem hfi,
        List.getElem?_eq_getElem hiL] at happ
      exact Option.some.inj happ.symm
    have hfe : (L_τ.filter (p < ·))[i]'hfi =
        ((List.range j₀).map σ.rowLen ++ [p + 1])[i]'(by rw [← hfilter_eq]; exact hfi) := by
      simp only [hfilter_eq]
    rw [← hget, ← hL, ← htake, hfe, List.getElem_append_left (by simp [hi]),
      List.getElem_map, List.getElem_range]
  have hrow_j0 : τ.rowLen j₀ = p + 1 := by
    have hiτ : j₀ < τ.rowLens.length := by rw [hτ_rowLens]; exact hj₀_len
    have hget : τ.rowLens[j₀]'hiτ = τ.rowLen j₀ := by simp [YoungDiagram.rowLens]
    have hL : L_τ[j₀]'hj₀_len = τ.rowLens[j₀]'hiτ := by simp [hτ_rowLens, L_τ]
    have hfi : j₀ < (L_τ.filter (p < ·)).length := by rw [hfilter_eq]; simp
    have htake : (L_τ.filter (p < ·))[j₀]'hfi = L_τ[j₀]'hj₀_len := by
      have happ := congrArg (·[j₀]?) htake_eq
      rw [List.getElem?_append_left hfi, List.getElem?_eq_getElem hfi,
        List.getElem?_eq_getElem hj₀_len] at happ
      exact Option.some.inj happ.symm
    have hfe : (L_τ.filter (p < ·))[j₀]'hfi =
        ((List.range j₀).map σ.rowLen ++ [p + 1])[j₀]'(by rw [← hfilter_eq]; exact hfi) := by
      simp only [hfilter_eq]
    have hlast : ((List.range j₀).map σ.rowLen ++ [p + 1])[j₀]'
        (by rw [← hfilter_eq]; exact hfi) = p + 1 := by simp [List.getElem_append_right]
    exact hget.symm.trans (hL.symm.trans (htake.symm.trans (hfe.trans hlast)))
  refine ⟨j₀, hrow_lt, ?_⟩
  have hpos_j0 : 0 < σ.rowLen j₀ := by
    have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le k) hkq
    have hp_pos : 0 < p := lt_of_lt_of_le hq_pos (σ.rowLen_anti i₁ i₂ h12.le)
    exact lt_of_lt_of_le hp_pos (σ.rowLen_anti j₀ i₁ hj₀_le)
  have hpos_τ : 0 < τ.rowLen j₀ := hrow_j0 ▸ Nat.succ_pos p
  simp only [rowLenCode_eq, Nat.ne_of_gt hpos_j0, Nat.ne_of_gt hpos_τ, ↓reduceIte]
  exact WithTop.coe_lt_coe.2 (hrow_j0 ▸ Nat.lt_succ_of_le hj₀_spec)
attribute [nolint defsWithUnderscore] BlockSplit blockSplitPerm blockSplitSumEquiv garnirColFun
  garnirMatrix garnirRowFun weightedRowSum youngDiagramOfList
end Papers.lipics_itcs_2026_49
