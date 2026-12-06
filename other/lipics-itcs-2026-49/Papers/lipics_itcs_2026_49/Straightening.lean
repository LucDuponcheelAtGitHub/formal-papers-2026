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

public import Papers.lipics_itcs_2026_49.LaplaceGarnir
import Mathlib.Basic.Finite.Prod
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal

/-!
# The Straightening Law (Theorem 18) and Bideterminant Span

This file formalizes **Theorem 18** (the Straightening Law for bideterminants over any
commutative ring `R`):
* `ShapeOfSize` finiteness and well-foundedness of reverse partition lexicographic order
  (`wellFounded_shapeLexGt`).
* Row-minor reassembly (`prod_map_eq_bideterminant_of_rowList`).
* `theorem_18_straightening_law_int` and `theorem_18_straightening_law`: every bideterminant
  `(S | T)(X)` of shape `σ` (`|σ| = d`) lies in the `R`-span of standard bideterminants of
  shape `τ ≥_lex σ` with `|τ| = d`.
* `stdBideSpanAll_eq_top`: the standard bideterminants span `R[X]`.
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset MvPolynomial

/-! ### Finiteness and well-foundedness of partition lexicographic order at fixed size -/

/-- The type of Young diagrams of fixed cardinality `d`. -/
abbrev ShapeOfSize (d : ℕ) : Type := {σ : YoungDiagram // σ.card = d}

lemma mem_range_card_of_mem_cells {σ : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ σ.cells) :
    x.1 < σ.card ∧ x.2 < σ.card := by
  rw [YoungDiagram.mem_cells] at hx
  have hcol : x.1 < σ.colLen 0 :=
    (YoungDiagram.mem_iff_lt_colLen).1
      (σ.isLowerSet (Prod.mk_le_mk.2 ⟨le_rfl, Nat.zero_le x.2⟩) hx)
  have hrow : x.2 < σ.rowLen x.1 := (YoungDiagram.mem_iff_lt_rowLen).1 hx
  have hanti : σ.rowLen x.1 ≤ σ.rowLen 0 := σ.rowLen_anti 0 x.1 (Nat.zero_le _)
  have hrow_card : σ.rowLen 0 ≤ σ.card := by
    rw [← sum_rowLen_eq_card σ]
    have h0 : 0 < σ.colLen 0 := lt_of_le_of_lt (Nat.zero_le _) hcol
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 h0)
  exact ⟨lt_of_lt_of_le hcol (colLen_zero_le_card σ),
    lt_of_lt_of_le (lt_of_lt_of_le hrow hanti) hrow_card⟩

instance instFiniteShapeOfSize (d : ℕ) : Finite (ShapeOfSize d) := by
  let enc : ShapeOfSize d → Finset (Fin d × Fin d) := fun σ ↦
    Finset.univ.filter fun p : Fin d × Fin d ↦ (p.1.val, p.2.val) ∈ σ.1.cells
  refine Finite.of_injective enc ?_
  intro ⟨σ₁, h1⟩ ⟨σ₂, h2⟩ heq
  apply Subtype.ext
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells]
  by_cases hi : i < d <;> by_cases hj : j < d
  · have hmem : (⟨i, hi⟩, ⟨j, hj⟩) ∈ enc ⟨σ₁, h1⟩ ↔
        (⟨i, hi⟩, ⟨j, hj⟩) ∈ enc ⟨σ₂, h2⟩ := by rw [heq]
    simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and, YoungDiagram.mem_cells] at hmem
    exact hmem
  · have h1n : (i, j) ∉ σ₁.cells := fun h ↦ hj (h1 ▸ (mem_range_card_of_mem_cells h).2)
    have h2n : (i, j) ∉ σ₂.cells := fun h ↦ hj (h2 ▸ (mem_range_card_of_mem_cells h).2)
    simp only [YoungDiagram.mem_cells] at h1n h2n
    exact ⟨fun h ↦ absurd h h1n, fun h ↦ absurd h h2n⟩
  · have h1n : (i, j) ∉ σ₁.cells := fun h ↦ hi (h1 ▸ (mem_range_card_of_mem_cells h).1)
    have h2n : (i, j) ∉ σ₂.cells := fun h ↦ hi (h2 ▸ (mem_range_card_of_mem_cells h).1)
    simp only [YoungDiagram.mem_cells] at h1n h2n
    exact ⟨fun h ↦ absurd h h1n, fun h ↦ absurd h h2n⟩
  · have h1n : (i, j) ∉ σ₁.cells := fun h ↦ hi (h1 ▸ (mem_range_card_of_mem_cells h).1)
    have h2n : (i, j) ∉ σ₂.cells := fun h ↦ hi (h2 ▸ (mem_range_card_of_mem_cells h).1)
    simp only [YoungDiagram.mem_cells] at h1n h2n
    exact ⟨fun h ↦ absurd h h1n, fun h ↦ absurd h h2n⟩

/-- Reverse strict lex relation on `ShapeOfSize d`: `τ` is "smaller" (reached in recursion) when
`σ <_lex τ`. -/
def shapeLexGt (d : ℕ) : ShapeOfSize d → ShapeOfSize d → Prop :=
  fun τ σ ↦ partitionLexLt σ.1 τ.1

lemma wellFounded_shapeLexGt (d : ℕ) : WellFounded (shapeLexGt d) := by
  let : IsTrans (ShapeOfSize d) (shapeLexGt d) :=
    ⟨fun _ _ _ h1 h2 ↦ partitionLexLt_trans h2 h1⟩
  let : Std.Irrefl (shapeLexGt d) :=
    ⟨fun σ ↦ partitionLexLt_irrefl σ.1⟩
  exact Finite.wellFounded_of_trans_of_irrefl (shapeLexGt d)

/-! ### Standard bideterminant span and row-minor reassembly -/

/-- A bundled `len × len` minor specification for reassembly into a bideterminant. -/
abbrev RowMinor (n m : ℕ) : Type := (len : ℕ) × (Fin len → Fin n) × (Fin len → Fin m)

lemma prod_map_eq_bideterminant_of_rowList (R : Type*) [CommRing R] {n m : ℕ}
    (L : List (RowMinor n m)) :
    let τ := youngDiagramOfList (L.map Sigma.fst)
    ∃ (S : Tableau τ n) (T : Tableau τ m),
      (L.map fun x ↦ Matrix.mvPolynomialMinor R x.2.1 x.2.2).prod = bideterminant R S T := by
  intro τ
  let minor : RowMinor n m → MvPolynomial (Fin n × Fin m) R := fun x ↦
    Matrix.mvPolynomialMinor R x.2.1 x.2.2
  have hminor_zero : ∀ x : RowMinor n m, x.1 = 0 → minor x = 1 := by
    intro ⟨len, r, c⟩ hlen
    subst hlen
    simp [minor, Matrix.mvPolynomialMinor_eq_det_submatrix]
  have hprod_filter : ∀ xs : List (RowMinor n m),
      (xs.map minor).prod = ((xs.filter fun x ↦ decide (0 < x.1)).map minor).prod := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a as ih =>
      rw [List.filter_cons]
      by_cases ha : 0 < a.1
      · simp only [ha, decide_true, ↓reduceIte, List.map_cons, List.prod_cons, ih]
      · have ha0 : a.1 = 0 := by omega
        simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.prod_cons, hminor_zero a ha0, one_mul, ih]
  let L' := (L.filter fun x ↦ decide (0 < x.1)).mergeSort (fun x y ↦ decide (y.1 ≤ x.1))
  have hperm_L' : L'.Perm (L.filter fun x ↦ decide (0 < x.1)) :=
    List.mergeSort_perm _ _
  have hprod_eq : (L.map minor).prod = (L'.map minor).prod :=
    (hprod_filter L).trans (hperm_L'.map minor).symm.prod_eq
  have hpw : L'.Pairwise (fun x y ↦ y.1 ≤ x.1) := by
    have h := List.pairwise_mergeSort (α := RowMinor n m)
      (le := fun x y ↦ decide (y.1 ≤ x.1))
      (fun _ _ _ h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b ↦ by
        rcases Nat.le_total a.1 b.1 with hab | hba
        · simp [hab]
        · simp [hba])
      (L.filter fun x ↦ decide (0 < x.1))
    exact h.imp fun {a b} hab ↦ of_decide_eq_true hab
  have hsorted_fst : (L'.map Sigma.fst).SortedGE :=
    List.sortedGE_iff_pairwise.2 (List.pairwise_map.2 hpw)
  have hperm_fst : (L'.map Sigma.fst).Perm ((L.map Sigma.fst).filter (0 < ·)) := by
    refine (hperm_L'.map Sigma.fst).trans ?_
    have hf : ∀ xs : List (RowMinor n m),
        ((xs.filter fun x ↦ decide (0 < x.1)).map Sigma.fst) =
          (xs.map Sigma.fst).filter (0 < ·) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as ih =>
        simp only [List.filter_cons, List.map_cons]
        by_cases ha : 0 < a.1 <;> simp [ha, ih]
    exact (hf L).symm ▸ List.Perm.refl _
  have hpos_all : ∀ k ∈ ((L.map Sigma.fst).filter (0 < ·)).mergeSort (· ≥ ·), 0 < k :=
    fun _ hk ↦ pos_of_mem_posFilter_mergeSort hk
  have hτ_lens : τ.rowLens = ((L.map Sigma.fst).filter (0 < ·)).mergeSort (· ≥ ·) :=
    YoungDiagram.rowLens_ofRowLens_eq_self (hw := List.sortedGE_mergeSort) hpos_all
  have hmap_eq : L'.map Sigma.fst = τ.rowLens := by
    rw [hτ_lens]
    exact (hperm_fst.trans (List.mergeSort_perm _ _).symm).eq_of_sortedGE
      hsorted_fst List.sortedGE_mergeSort
  have hlen_eq : L'.length = τ.colLen 0 := by
    have := congrArg List.length hmap_eq
    simpa [YoungDiagram.rowLens] using this
  have hrow_len : ∀ (i : ℕ) (hi : i < τ.colLen 0), τ.rowLen i = L'[i].1 := by
    intro i hi
    have hhi : i < L'.length := hlen_eq.symm ▸ hi
    have hget := congrArg (·[i]?) hmap_eq
    have hiτ : i < τ.rowLens.length := by simpa [YoungDiagram.rowLens] using hi
    rw [List.getElem?_map, List.getElem?_eq_getElem hhi, List.getElem?_eq_getElem hiτ] at hget
    simpa [YoungDiagram.rowLens] using (Option.some.inj hget).symm
  let S : Tableau τ n := ⟨fun i j ↦
    if hi : i < τ.colLen 0 then L'[i].2.1 (j.cast (hrow_len i hi))
    else Fin.elim0 (j.cast (rowLen_eq_zero_of_colLen_le τ (Nat.le_of_not_lt hi)))⟩
  let T : Tableau τ m := ⟨fun i j ↦
    if hi : i < τ.colLen 0 then L'[i].2.2 (j.cast (hrow_len i hi))
    else Fin.elim0 (j.cast (rowLen_eq_zero_of_colLen_le τ (Nat.le_of_not_lt hi)))⟩
  refine ⟨S, T, ?_⟩
  rw [hprod_eq, bideterminant_eq, ← hlen_eq]
  have hprod_fin : (L'.map minor).prod =
      ∏ i : Fin L'.length, minor (L'[i.val]'i.isLt) := by
    have hofFn : List.ofFn (fun i : Fin L'.length ↦ minor (L'[i.val]'i.isLt)) = L'.map minor := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [← hofFn, List.prod_ofFn]
  have hprod_range : (∏ i : Fin L'.length, minor (L'[i.val]'i.isLt)) =
      ∏ i ∈ Finset.range L'.length, if hi : i < L'.length then minor L'[i] else 1 := by
    rw [← Fin.prod_univ_eq_prod_range _ L'.length]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [i.isLt]
  rw [hprod_fin, hprod_range]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hiL : i < L'.length := Finset.mem_range.1 hi
  have hiτ : i < τ.colLen 0 := hlen_eq ▸ hiL
  simp only [hiL, ↓reduceDIte, minor]
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.mvPolynomialMinor_eq_det_submatrix]
  let e : Fin (τ.rowLen i) ≃ Fin L'[i].1 := finCongr (hrow_len i hiτ)
  have hsub : (Matrix.mvPolynomialX (Fin n) (Fin m) R).submatrix (S.row i) (T.row i) =
      ((Matrix.mvPolynomialX (Fin n) (Fin m) R).submatrix L'[i].2.1 L'[i].2.2).submatrix e e := by
    ext a b
    simp [S, T, hiτ, Matrix.submatrix_apply, e]
  rw [hsub, Matrix.det_submatrix_equiv_self e]

/-- The `R`-submodule of `R[X]` spanned by standard bideterminants of shape `τ` with `|τ| = d`
and `σ ≤_lex τ`. -/
@[expose] noncomputable def stdBideSpan (R : Type*) [CommRing R] (n m d : ℕ) (σ : YoungDiagram) :
    Submodule R (MvPolynomial (Fin n × Fin m) R) :=
  Submodule.span R {f | ∃ (τ : YoungDiagram) (S' : Tableau τ n) (T' : Tableau τ m),
    τ.card = d ∧ partitionLexLe σ τ ∧ (⟨S', T'⟩ : Bitableau τ n m).IsStandard ∧
      bideterminant R S' T' = f}

/-- The `R`-submodule of `R[X]` spanned by all standard bideterminants. -/
@[expose] noncomputable def stdBideSpanAll (R : Type*) [CommRing R] (n m : ℕ) :
    Submodule R (MvPolynomial (Fin n × Fin m) R) :=
  Submodule.span R {f | ∃ (τ : YoungDiagram) (S' : Tableau τ n) (T' : Tableau τ m),
    (⟨S', T'⟩ : Bitableau τ n m).IsStandard ∧ bideterminant R S' T' = f}

lemma stdBideSpanAll_eq (R : Type*) [CommRing R] (n m : ℕ) :
    stdBideSpanAll R n m =
      Submodule.span R {f | ∃ (τ : YoungDiagram) (S' : Tableau τ n) (T' : Tableau τ m),
        (⟨S', T'⟩ : Bitableau τ n m).IsStandard ∧ bideterminant R S' T' = f} := rfl

lemma stdBideSpan_le_stdBideSpanAll (R : Type*) [CommRing R] (n m d : ℕ) (σ : YoungDiagram) :
    stdBideSpan R n m d σ ≤ stdBideSpanAll R n m := by
  refine Submodule.span_mono ?_
  rintro f ⟨τ, S', T', _, _, hstd, rfl⟩
  exact ⟨τ, S', T', hstd, rfl⟩

lemma stdBideSpan_mono {R : Type*} [CommRing R] {n m d : ℕ} {σ τ : YoungDiagram}
    (hle : partitionLexLe σ τ) : stdBideSpan R n m d τ ≤ stdBideSpan R n m d σ := by
  refine Submodule.span_mono ?_
  rintro f ⟨υ, S', T', hcard, hle2, hstd, rfl⟩
  exact ⟨υ, S', T', hcard, partitionLexLe_trans hle hle2, hstd, rfl⟩

lemma rename_swap_mem_stdBideSpan {d : ℕ} {σ : YoungDiagram} :
    ∀ {n m : ℕ} {f : MvPolynomial (Fin m × Fin n) ℤ},
      f ∈ stdBideSpan ℤ m n d σ → MvPolynomial.rename Prod.swap f ∈ stdBideSpan ℤ n m d σ := by
  intro n m f hf
  refine Submodule.span_induction (fun _ h ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ by
      rw [zsmul_eq_mul, map_mul, map_intCast, ← zsmul_eq_mul]
      exact Submodule.smul_mem _ _ hx) hf
  obtain ⟨τ, S', T', hcard, hle, hstd, rfl⟩ := h
  rw [bideterminant_rename_swap]
  exact Submodule.subset_span ⟨τ, T', S', hcard, hle, ⟨hstd.2, hstd.1⟩, rfl⟩

/-! ### Row-strictening and Theorem 18 (Straightening Law) -/

private lemma bideterminant_to_both_rowStrict {σ : YoungDiagram} {n m : ℕ}
    (S : Tableau σ n) (T : Tableau σ m) :
    bideterminant ℤ S T = 0 ∨
    ∃ (ε : ℤ) (S' : Tableau σ n) (T' : Tableau σ m),
      (ε = 1 ∨ ε = -1) ∧
      (∀ i, StrictMono (S'.row i)) ∧ (∀ i, StrictMono (T'.row i)) ∧
      weightedRowSum S' = weightedRowSum S ∧
      weightedRowSum T' = weightedRowSum T ∧
      bideterminant ℤ S T = (ε : MvPolynomial (Fin n × Fin m) ℤ) * bideterminant ℤ S' T' := by
  rcases bideterminant_to_rowStrict ℤ S T with ⟨_, h0⟩ | ⟨ε₁, S', hε₁, hS', hsum₁, heq₁⟩
  · exact Or.inl h0
  · have hswap : bideterminant ℤ S' T = MvPolynomial.rename Prod.swap (bideterminant ℤ T S') := by
      rw [bideterminant_rename_swap]
    rcases bideterminant_to_rowStrict ℤ T S' with ⟨_, h0'⟩ | ⟨ε₂, T', hε₂, hT', hsum₂, heq₂⟩
    · refine Or.inl ?_
      rw [heq₁, hswap, h0', map_zero, mul_zero]
    · refine Or.inr ⟨ε₁ * ε₂, S', T', ?_, hS', hT', ?_, ?_, ?_⟩
      · rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp
      · simp only [weightedRowSum_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsum₁ i]
      · simp only [weightedRowSum_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hsum₂ i]
      · rw [heq₁, hswap, heq₂, map_mul, map_intCast, bideterminant_rename_swap, Int.cast_mul]
        ring

lemma youngDiagramOfList_eq_of_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) :
    youngDiagramOfList l₁ = youngDiagramOfList l₂ := by
  have heq : (l₁.filter (0 < ·)).mergeSort (· ≥ ·) = (l₂.filter (0 < ·)).mergeSort (· ≥ ·) :=
    ((List.mergeSort_perm _ _).trans
      ((h.filter _).trans (List.mergeSort_perm _ _).symm)).eq_of_sortedGE
      List.sortedGE_mergeSort List.sortedGE_mergeSort
  simp only [youngDiagramOfList_eq, heq]

private lemma exists_viol_of_rowStrict_not_conjSemistandard {σ : YoungDiagram} {n : ℕ}
    {S : Tableau σ n} (hstrict : ∀ i, StrictMono (S.row i)) (hnot : ¬ S.IsConjSemistandard) :
    ∃ (i₁ i₂ k : ℕ), i₂ < σ.colLen 0 ∧ i₁ < i₂ ∧ ∃ (hkq : k < σ.rowLen i₂)
      (hkp : k < σ.rowLen i₁), S.row i₂ ⟨k, hkq⟩ < S.row i₁ ⟨k, hkp⟩ := by
  rw [Tableau.isConjSemistandard_iff] at hnot
  push Not at hnot
  obtain ⟨i₁, i₂, k, h₁, h₂, hle, hgt⟩ := hnot hstrict
  have hlt : i₁ < i₂ := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact absurd hgt (lt_irrefl _)
    · exact hlt
  have hi₂_col : i₂ < σ.colLen 0 := by
    have hmem : (i₂, 0) ∈ σ :=
      σ.isLowerSet (Prod.mk_le_mk.2 ⟨le_rfl, Nat.zero_le k⟩) ((YoungDiagram.mem_iff_lt_rowLen).2 h₂)
    exact (YoungDiagram.mem_iff_lt_colLen).1 hmem
  exact ⟨i₁, i₂, k, hi₂_col, hlt, h₂, h₁, hgt⟩

private lemma bideterminant_mem_stdBideSpan_fixed_shape {d : ℕ} (σ : YoungDiagram)
    (hσ : σ.card = d)
    (houter : ∀ (τ : YoungDiagram) (_hτ : τ.card = d), partitionLexLt σ τ →
      ∀ (n' m' : ℕ) (S' : Tableau τ n') (T' : Tableau τ m'),
        bideterminant ℤ S' T' ∈ stdBideSpan ℤ n' m' d τ) :
    ∀ (W : ℕ) (n m : ℕ) (S : Tableau σ n) (T : Tableau σ m),
      weightedRowSum S + weightedRowSum T ≤ W →
      bideterminant ℤ S T ∈ stdBideSpan ℤ n m d σ := by
  intro W
  induction W using Nat.strong_induction_on with
  | ind W ih =>
    intro n m S T hW
    rcases bideterminant_to_both_rowStrict S T with h0 | ⟨ε, S', T', _, hS', hT', hws, hwt, heq⟩
    · rw [h0]; exact Submodule.zero_mem _
    · have hmul : bideterminant ℤ S' T' ∈ stdBideSpan ℤ n m d σ →
          bideterminant ℤ S T ∈ stdBideSpan ℤ n m d σ := by
        intro hmem
        rw [heq, ← zsmul_eq_mul]
        exact Submodule.smul_mem _ _ hmem
      apply hmul
      by_cases hstdS : S'.IsConjSemistandard
      · by_cases hstdT : T'.IsConjSemistandard
        · exact Submodule.subset_span ⟨σ, S', T', hσ, partitionLexLe_refl σ, ⟨hstdS, hstdT⟩, rfl⟩
        · have hmem_swap : bideterminant ℤ T' S' ∈ stdBideSpan ℤ m n d σ := by
            obtain ⟨i₁, i₂, k, hi₂, h12, hkq, hkp, hviol⟩ :=
              exists_viol_of_rowStrict_not_conjSemistandard hT' hstdT
            let p := σ.rowLen i₁
            let q := σ.rowLen i₂
            obtain ⟨ι₂, _, coeff₂, r₁', r₂', hsum_drop, hcol⟩ :=
              garnirMatrix_det_eq_colExpand k hkq hkp (T'.row i₁) (S'.row i₁) (T'.row i₂)
                (S'.row i₂) (hT' i₁) (hT' i₂) hviol
            obtain ⟨ι₁, _, coeff₁, rM, cM, rA, cA, rB, cB, hrow⟩ :=
              garnirMatrix_det_eq_largerShapes k hkq hkp.le (T'.row i₁) (S'.row i₁) (T'.row i₂)
                (S'.row i₂)
            have hi₁ : i₁ < σ.colLen 0 := lt_trans h12 hi₂
            let restIdx := ((Finset.range (σ.colLen 0)).erase i₁).erase i₂
            let restProd : MvPolynomial (Fin m × Fin n) ℤ :=
              ∏ i ∈ restIdx, Matrix.mvPolynomialMinor ℤ (T'.row i) (S'.row i)
            have hdecomp : bideterminant ℤ T' S' =
                (Matrix.mvPolynomialMinor ℤ (T'.row i₁) (S'.row i₁) *
                  Matrix.mvPolynomialMinor ℤ (T'.row i₂) (S'.row i₂)) * restProd := by
              rw [bideterminant_eq, sum_range_replace_two h12 hi₂]
            rw [hdecomp, hcol, hrow, sub_mul, Finset.sum_mul, Finset.sum_mul]
            refine sub_mem (Submodule.sum_mem _ fun u _ ↦ ?_)
              (Submodule.sum_mem _ fun u _ ↦ ?_)
            · let restRows : List (RowMinor m n) :=
                restIdx.val.toList.map fun i ↦ ⟨σ.rowLen i, T'.row i, S'.row i⟩
              let L : List (RowMinor m n) :=
                ⟨p + 1, rM u, cM u⟩ :: ⟨k, rA u, cA u⟩ :: ⟨q - 1 - k, rB u, cB u⟩ :: restRows
              have hperm_eq : (L.map Sigma.fst).Perm
                  ((p + 1) :: k :: (q - 1 - k) ::
                    ((((Finset.range (σ.colLen 0)).erase i₁).erase i₂).val.map
                      σ.rowLen).toList) := by
                simp only [L, restRows, List.map_cons, List.map_map, Function.comp_def]
                refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))
                exact Multiset.coe_eq_coe.1
                  (by rw [← Multiset.map_coe, Multiset.coe_toList, Multiset.coe_toList])
              have hτ_eq : youngDiagramOfList (L.map Sigma.fst) =
                  youngDiagramOfList ((p + 1) :: k :: (q - 1 - k) ::
                    ((((Finset.range (σ.colLen 0)).erase i₁).erase i₂).val.map
                      σ.rowLen).toList) :=
                youngDiagramOfList_eq_of_perm hperm_eq
              have hτ_part := partitionLexLt_replace_two σ h12 hi₂ hkq
              dsimp only at hτ_part
              rw [← hτ_eq] at hτ_part
              obtain ⟨hτ_card, hτ_lt⟩ := hτ_part
              obtain ⟨S'', T'', hprod_L⟩ := prod_map_eq_bideterminant_of_rowList ℤ L
              have hterm_eq :
                  (coeff₁ u : MvPolynomial (Fin m × Fin n) ℤ) *
                    Matrix.mvPolynomialMinor ℤ (rM u) (cM u) *
                    Matrix.mvPolynomialMinor ℤ (rA u) (cA u) *
                    Matrix.mvPolynomialMinor ℤ (rB u) (cB u) * restProd =
                  (coeff₁ u : MvPolynomial (Fin m × Fin n) ℤ) * bideterminant ℤ S'' T'' := by
                have hrest_eq : (restRows.map fun x ↦
                    Matrix.mvPolynomialMinor ℤ x.2.1 x.2.2).prod = restProd := by
                  simp only [restRows, List.map_map, Function.comp_def, restProd]
                  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
                  rfl
                rw [← hprod_L]
                simp only [L, List.map_cons, List.prod_cons, hrest_eq]
                ring
              rw [hterm_eq, ← zsmul_eq_mul]
              refine Submodule.smul_mem _ _ (stdBideSpan_mono (Or.inr hτ_lt) ?_)
              refine houter (youngDiagramOfList (L.map Sigma.fst)) (hτ_card.trans hσ)
                hτ_lt m n S'' T''
            · let T_u : Tableau σ m := ⟨fun i ↦
                if h1 : i = i₁ then h1 ▸ r₁' u else if h2 : i = i₂ then h2 ▸ r₂' u else T'.row i⟩
              have hT_u_eq :
                  Matrix.mvPolynomialMinor ℤ (r₁' u) (S'.row i₁) *
                    Matrix.mvPolynomialMinor ℤ (r₂' u) (S'.row i₂) * restProd =
                  bideterminant ℤ T_u S' := by
                rw [bideterminant_eq, sum_range_replace_two h12 hi₂]
                have h1e : T_u.row i₁ = r₁' u := by simp [T_u]
                have h2e : T_u.row i₂ = r₂' u := by simp [T_u, ne_of_gt h12]
                have hre : ∏ i ∈ restIdx, Matrix.mvPolynomialMinor ℤ (T_u.row i) (S'.row i) =
                    restProd := by
                  refine Finset.prod_congr rfl fun i hi ↦ ?_
                  simp only [restIdx, Finset.mem_erase] at hi
                  have hrow_i : T_u.row i = T'.row i := by simp [T_u, hi.1, hi.2.1]
                  rw [hrow_i]
                rw [h1e, h2e, hre]
              have hterm_eq :
                  (coeff₂ u : MvPolynomial (Fin m × Fin n) ℤ) *
                    Matrix.mvPolynomialMinor ℤ (r₁' u) (S'.row i₁) *
                    Matrix.mvPolynomialMinor ℤ (r₂' u) (S'.row i₂) * restProd =
                  (coeff₂ u : MvPolynomial (Fin m × Fin n) ℤ) * bideterminant ℤ T_u S' := by
                rw [← hT_u_eq]; ring
              rw [hterm_eq, ← zsmul_eq_mul]
              refine Submodule.smul_mem _ _
                (ih (weightedRowSum T_u + weightedRowSum S') ?_ m n T_u S' le_rfl)
              have hlt_wsum : weightedRowSum T_u < weightedRowSum T' := by
                obtain ⟨hdrop, hcons⟩ := hsum_drop u
                let fT : ℕ → ℕ := fun i ↦
                  (σ.colLen 0 - i) * ∑ j : Fin (σ.rowLen i), (T'.row i j).val
                let fTu : ℕ → ℕ := fun i ↦
                  (σ.colLen 0 - i) * ∑ j : Fin (σ.rowLen i), (T_u.row i j).val
                change ∑ i ∈ Finset.range (σ.colLen 0), fTu i <
                  ∑ i ∈ Finset.range (σ.colLen 0), fT i
                have hi₂_m : i₂ ∈ (Finset.range (σ.colLen 0)).erase i₁ :=
                  Finset.mem_erase.2 ⟨ne_of_gt h12, Finset.mem_range.2 hi₂⟩
                have hi₁_m : i₁ ∈ Finset.range (σ.colLen 0) := Finset.mem_range.2 hi₁
                rw [← Finset.add_sum_erase _ fTu hi₁_m,
                    ← Finset.add_sum_erase ((Finset.range (σ.colLen 0)).erase i₁) fTu hi₂_m,
                    ← Finset.add_sum_erase _ fT hi₁_m,
                    ← Finset.add_sum_erase ((Finset.range (σ.colLen 0)).erase i₁) fT hi₂_m]
                have hrest_eq : ∑ i ∈ restIdx, fTu i = ∑ i ∈ restIdx, fT i := by
                  refine Finset.sum_congr rfl fun i hi ↦ ?_
                  simp only [restIdx, Finset.mem_erase] at hi
                  have hrow_i : T_u.row i = T'.row i := by simp [T_u, hi.1, hi.2.1]
                  simp only [fTu, fT, hrow_i]
                change fTu i₁ + (fTu i₂ + ∑ i ∈ restIdx, fTu i) <
                  fT i₁ + (fT i₂ + ∑ i ∈ restIdx, fT i)
                rw [hrest_eq]
                have hTu1 : fTu i₁ = (σ.colLen 0 - i₁) * ∑ j : Fin p, (r₁' u j).val := by
                  simp [fTu, T_u, p]
                have hTu2 : fTu i₂ = (σ.colLen 0 - i₂) * ∑ j : Fin q, (r₂' u j).val := by
                  simp [fTu, T_u, ne_of_gt h12, q]
                have hw : σ.colLen 0 - i₂ < σ.colLen 0 - i₁ := by omega
                rw [hTu1, hTu2]
                dsimp only [fT, p, q] at *
                nlinarith
              omega
          rw [← bideterminant_rename_swap]
          exact rename_swap_mem_stdBideSpan hmem_swap
      · obtain ⟨i₁, i₂, k, hi₂, h12, hkq, hkp, hviol⟩ :=
          exists_viol_of_rowStrict_not_conjSemistandard hS' hstdS
        let p := σ.rowLen i₁
        let q := σ.rowLen i₂
        obtain ⟨ι₂, _, coeff₂, r₁', r₂', hsum_drop, hcol⟩ :=
          garnirMatrix_det_eq_colExpand k hkq hkp (S'.row i₁) (T'.row i₁) (S'.row i₂) (T'.row i₂)
            (hS' i₁) (hS' i₂) hviol
        obtain ⟨ι₁, _, coeff₁, rM, cM, rA, cA, rB, cB, hrow⟩ :=
          garnirMatrix_det_eq_largerShapes k hkq hkp.le (S'.row i₁) (T'.row i₁) (S'.row i₂)
            (T'.row i₂)
        have hi₁ : i₁ < σ.colLen 0 := lt_trans h12 hi₂
        let restIdx := ((Finset.range (σ.colLen 0)).erase i₁).erase i₂
        let restProd : MvPolynomial (Fin n × Fin m) ℤ :=
          ∏ i ∈ restIdx, Matrix.mvPolynomialMinor ℤ (S'.row i) (T'.row i)
        have hdecomp : bideterminant ℤ S' T' =
            (Matrix.mvPolynomialMinor ℤ (S'.row i₁) (T'.row i₁) *
              Matrix.mvPolynomialMinor ℤ (S'.row i₂) (T'.row i₂)) * restProd := by
          rw [bideterminant_eq, sum_range_replace_two h12 hi₂]
        rw [hdecomp, hcol, hrow, sub_mul, Finset.sum_mul, Finset.sum_mul]
        refine sub_mem (Submodule.sum_mem _ fun u _ ↦ ?_)
          (Submodule.sum_mem _ fun u _ ↦ ?_)
        · let restRows : List (RowMinor n m) :=
            restIdx.val.toList.map fun i ↦ ⟨σ.rowLen i, S'.row i, T'.row i⟩
          let L : List (RowMinor n m) :=
            ⟨p + 1, rM u, cM u⟩ :: ⟨k, rA u, cA u⟩ :: ⟨q - 1 - k, rB u, cB u⟩ :: restRows
          have hperm_eq : (L.map Sigma.fst).Perm
              ((p + 1) :: k :: (q - 1 - k) ::
                ((((Finset.range (σ.colLen 0)).erase i₁).erase i₂).val.map σ.rowLen).toList) := by
            simp only [L, restRows, List.map_cons, List.map_map, Function.comp_def]
            refine List.Perm.cons _ (List.Perm.cons _ (List.Perm.cons _ ?_))
            exact Multiset.coe_eq_coe.1
              (by rw [← Multiset.map_coe, Multiset.coe_toList, Multiset.coe_toList])
          have hτ_eq : youngDiagramOfList (L.map Sigma.fst) =
              youngDiagramOfList ((p + 1) :: k :: (q - 1 - k) ::
                ((((Finset.range (σ.colLen 0)).erase i₁).erase i₂).val.map σ.rowLen).toList) :=
            youngDiagramOfList_eq_of_perm hperm_eq
          have hτ_part := partitionLexLt_replace_two σ h12 hi₂ hkq
          dsimp only at hτ_part
          rw [← hτ_eq] at hτ_part
          obtain ⟨hτ_card, hτ_lt⟩ := hτ_part
          obtain ⟨S'', T'', hprod_L⟩ := prod_map_eq_bideterminant_of_rowList ℤ L
          have hterm_eq :
              (coeff₁ u : MvPolynomial (Fin n × Fin m) ℤ) *
                Matrix.mvPolynomialMinor ℤ (rM u) (cM u) *
                Matrix.mvPolynomialMinor ℤ (rA u) (cA u) *
                Matrix.mvPolynomialMinor ℤ (rB u) (cB u) * restProd =
              (coeff₁ u : MvPolynomial (Fin n × Fin m) ℤ) * bideterminant ℤ S'' T'' := by
            have hrest_eq : (restRows.map fun x ↦
                Matrix.mvPolynomialMinor ℤ x.2.1 x.2.2).prod = restProd := by
              simp only [restRows, List.map_map, Function.comp_def, restProd]
              rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
              rfl
            rw [← hprod_L]
            simp only [L, List.map_cons, List.prod_cons, hrest_eq]
            ring
          rw [hterm_eq, ← zsmul_eq_mul]
          refine Submodule.smul_mem _ _ (stdBideSpan_mono (Or.inr hτ_lt) ?_)
          exact houter (youngDiagramOfList (L.map Sigma.fst)) (hτ_card.trans hσ) hτ_lt n m S'' T''
        · let S_u : Tableau σ n := ⟨fun i ↦
            if h1 : i = i₁ then h1 ▸ r₁' u else if h2 : i = i₂ then h2 ▸ r₂' u else S'.row i⟩
          have hS_u_eq :
              Matrix.mvPolynomialMinor ℤ (r₁' u) (T'.row i₁) *
                Matrix.mvPolynomialMinor ℤ (r₂' u) (T'.row i₂) * restProd =
              bideterminant ℤ S_u T' := by
            rw [bideterminant_eq, sum_range_replace_two h12 hi₂]
            have h1e : S_u.row i₁ = r₁' u := by simp [S_u]
            have h2e : S_u.row i₂ = r₂' u := by simp [S_u, ne_of_gt h12]
            have hre : ∏ i ∈ restIdx, Matrix.mvPolynomialMinor ℤ (S_u.row i) (T'.row i) =
                restProd := by
              refine Finset.prod_congr rfl fun i hi ↦ ?_
              simp only [restIdx, Finset.mem_erase] at hi
              have hrow_i : S_u.row i = S'.row i := by simp [S_u, hi.1, hi.2.1]
              rw [hrow_i]
            rw [h1e, h2e, hre]
          have hterm_eq :
              (coeff₂ u : MvPolynomial (Fin n × Fin m) ℤ) *
                Matrix.mvPolynomialMinor ℤ (r₁' u) (T'.row i₁) *
                Matrix.mvPolynomialMinor ℤ (r₂' u) (T'.row i₂) * restProd =
              (coeff₂ u : MvPolynomial (Fin n × Fin m) ℤ) * bideterminant ℤ S_u T' := by
            rw [← hS_u_eq]; ring
          rw [hterm_eq, ← zsmul_eq_mul]
          refine Submodule.smul_mem _ _ (ih (weightedRowSum S_u + weightedRowSum T') ?_ n m S_u T'
            le_rfl)
          have hlt_wsum : weightedRowSum S_u < weightedRowSum S' := by
            obtain ⟨hdrop, hcons⟩ := hsum_drop u
            let fS : ℕ → ℕ := fun i ↦
              (σ.colLen 0 - i) * ∑ j : Fin (σ.rowLen i), (S'.row i j).val
            let fSu : ℕ → ℕ := fun i ↦
              (σ.colLen 0 - i) * ∑ j : Fin (σ.rowLen i), (S_u.row i j).val
            change ∑ i ∈ Finset.range (σ.colLen 0), fSu i <
              ∑ i ∈ Finset.range (σ.colLen 0), fS i
            have hi₂_m : i₂ ∈ (Finset.range (σ.colLen 0)).erase i₁ :=
              Finset.mem_erase.2 ⟨ne_of_gt h12, Finset.mem_range.2 hi₂⟩
            have hi₁_m : i₁ ∈ Finset.range (σ.colLen 0) := Finset.mem_range.2 hi₁
            rw [← Finset.add_sum_erase _ fSu hi₁_m,
                ← Finset.add_sum_erase ((Finset.range (σ.colLen 0)).erase i₁) fSu hi₂_m,
                ← Finset.add_sum_erase _ fS hi₁_m,
                ← Finset.add_sum_erase ((Finset.range (σ.colLen 0)).erase i₁) fS hi₂_m]
            have hrest_eq : ∑ i ∈ restIdx, fSu i = ∑ i ∈ restIdx, fS i := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp only [restIdx, Finset.mem_erase] at hi
              have hrow_i : S_u.row i = S'.row i := by simp [S_u, hi.1, hi.2.1]
              simp only [fSu, fS, hrow_i]
            change fSu i₁ + (fSu i₂ + ∑ i ∈ restIdx, fSu i) <
              fS i₁ + (fS i₂ + ∑ i ∈ restIdx, fS i)
            rw [hrest_eq]
            have hSu1 : fSu i₁ = (σ.colLen 0 - i₁) * ∑ j : Fin p, (r₁' u j).val := by
              simp [fSu, S_u, p]
            have hSu2 : fSu i₂ = (σ.colLen 0 - i₂) * ∑ j : Fin q, (r₂' u j).val := by
              simp [fSu, S_u, ne_of_gt h12, q]
            have hw : σ.colLen 0 - i₂ < σ.colLen 0 - i₁ := by omega
            rw [hSu1, hSu2]
            dsimp only [fS, p, q] at *
            nlinarith
          omega

/-- **Theorem 18 (`ℤ` form)**: every bideterminant `(S | T)(X)` of shape `σ` (`|σ| = d`) lies in
the `ℤ`-span of standard bideterminants of shape `τ ≥_lex σ` with `|τ| = d`. -/
theorem theorem_18_straightening_law_int {n m d : ℕ} (σ : YoungDiagram) (hσ : σ.card = d)
    (S : Tableau σ n) (T : Tableau σ m) :
    bideterminant ℤ S T ∈ stdBideSpan ℤ n m d σ := by
  let P : ShapeOfSize d → Prop := fun s ↦
    ∀ (n' m' : ℕ) (S' : Tableau s.1 n') (T' : Tableau s.1 m'),
      bideterminant ℤ S' T' ∈ stdBideSpan ℤ n' m' d s.1
  have hP : ∀ s : ShapeOfSize d, P s := by
    intro s
    refine (wellFounded_shapeLexGt d).induction s fun s ih ↦ ?_
    intro n' m' S' T'
    exact bideterminant_mem_stdBideSpan_fixed_shape s.1 s.2
      (fun τ hτ hlt ↦ ih ⟨τ, hτ⟩ hlt) _ n' m' S' T' le_rfl
  exact hP ⟨σ, hσ⟩ n m S T

private lemma map_intCast_bideterminant (R : Type*) [CommRing R] {σ : YoungDiagram} {n m : ℕ}
    (S : Tableau σ n) (T : Tableau σ m) :
    MvPolynomial.map (Int.castRingHom R) (bideterminant ℤ S T) = bideterminant R S T := by
  rw [bideterminant_eq, bideterminant_eq, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ Matrix.map_mvPolynomialMinor _ (S.row i) (T.row i)

/-- **Theorem 18 (Straightening Law)**: over any commutative ring `R`, every bideterminant
`(S | T)(X)` of shape `σ` (`|σ| = d`) is an `R`-linear combination of standard bideterminants of
shape `τ ≥_lex σ` with `|τ| = d`. -/
theorem theorem_18_straightening_law (R : Type*) [CommRing R] {n m d : ℕ} (σ : YoungDiagram)
    (hσ : σ.card = d) (S : Tableau σ n) (T : Tableau σ m) :
    bideterminant R S T ∈ stdBideSpan R n m d σ := by
  rw [← map_intCast_bideterminant R S T]
  refine Submodule.span_induction (fun _ h ↦ ?_) (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun c x _ hx ↦ by
      rw [zsmul_eq_mul, map_mul, map_intCast, ← zsmul_eq_mul, ← Int.cast_smul_eq_zsmul R c]
      exact Submodule.smul_mem _ _ hx)
    (theorem_18_straightening_law_int σ hσ S T)
  obtain ⟨τ, S', T', hcard, hle, hstd, rfl⟩ := h
  rw [map_intCast_bideterminant R S' T']
  exact Submodule.subset_span ⟨τ, S', T', hcard, hle, hstd, rfl⟩

/-- Every polynomial in `R[X]` lies in the `R`-span of standard bideterminants. -/
theorem stdBideSpanAll_eq_top (R : Type*) [CommRing R] (n m : ℕ) :
    stdBideSpanAll R n m = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun e _ ↦ ?_
  rw [MvPolynomial.monomial_eq, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ ?_
  let L : List (Fin n × Fin m) :=
    e.support.val.toList.flatMap fun x ↦ List.replicate (e x) x
  have hprod : (∏ x ∈ e.support, (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R) ^ e x) =
      ∏ i : Fin L.length, MvPolynomial.X L[i.val] := by
    have hL : (L.map (fun x ↦ (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R))).prod =
        ∏ x ∈ e.support, (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R) ^ e x := by
      dsimp only [L]
      rw [List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
      simp only [Function.comp_def, List.map_replicate, List.prod_replicate]
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
      rfl
    have hfin : (L.map (fun x ↦ (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R))).prod =
        ∏ i : Fin L.length, MvPolynomial.X L[i.val] := by
      have hof_eq : List.ofFn (fun i : Fin L.length ↦
          (MvPolynomial.X L[i.val] : MvPolynomial (Fin n × Fin m) R)) =
          L.map (fun x ↦ (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R)) := by
        apply List.ext_getElem <;> simp
      rw [← hof_eq, List.prod_ofFn]
    exact hL.symm.trans hfin
  rw [hprod]
  obtain ⟨σ, S, T, hσ, hmono⟩ :=
    lemma_16_monomial_eq_bideterminant R (fun i : Fin L.length ↦ L[i.val].1)
      (fun i : Fin L.length ↦ L[i.val].2)
  rw [← hmono]
  exact stdBideSpan_le_stdBideSpanAll R n m L.length σ
    (theorem_18_straightening_law R σ hσ S T)

attribute [nolint defsWithUnderscore]
  RowMinor ShapeOfSize shapeLexGt stdBideSpan stdBideSpanAll

end Papers.lipics_itcs_2026_49
