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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.lipics_itcs_2026_49.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.DeterminantalIdeal

/-!
# Elementary Matrices, Substitution Operators, and Diagonal Actions on Bideterminants

This file formalizes Section 3's combinatorial and algebraic substitution machinery:
* Elementary transvection matrices `E_{i,j}(λ)` (Definition 9).
* Tableau substitution operators `Sub_{i → j}` and replacement counts `h_i^j(S)` (Definition 28).
* Preservation of conjugate semistandardness and injectivity given `(Sub_{i → j}(S), h_i^j(S))`
  (Lemma 29).
* Lexicographic ordering on pairs `{(i, j) | i < j}` and iterated substitution invariant
  (Definition 30 and Lemmas 31, 32, 33).
* Action of `E_{i,j}(λ)` on bideterminants from the left and right (Lemma 34).
* Diagonal and `v`-weighted diagonal matrix actions on bideterminants (Lemmas 38 and 39).
-/

public section

namespace Papers.lipics_itcs_2026_49

open Finset MvPolynomial Matrix

/-! ### Definition 9: Elementary matrices `E_{i,j}(λ)` -/

/-- **Definition 9**: the `n × n` elementary matrix `E_{i,j}(λ) = I_n + λ · e_{i,j}` with `1`'s
on the diagonal, `λ` at entry `(i, j)`, and `0` elsewhere. -/
@[expose] def elemMatrix {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) (lam : R) :
    Matrix (Fin n) (Fin n) R :=
  1 + Matrix.single i j lam

theorem elemMatrix_eq {R : Type*} [CommRing R] {n : ℕ} (i j : Fin n) (lam : R) :
    elemMatrix i j lam = 1 + Matrix.single i j lam := rfl

theorem elemMatrix_mul_apply {R : Type*} [CommRing R] {n m : ℕ} (i j : Fin n) (lam : R)
    (A : Matrix (Fin n) (Fin m) R) (a : Fin n) (b : Fin m) :
    (elemMatrix i j lam * A) a b = if a = i then A i b + lam * A j b else A a b := by
  rw [elemMatrix, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  by_cases ha : a = i
  · subst ha
    simp only [↓reduceIte, add_right_inj]
    rw [Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro k _ hkj
      simp [Matrix.single, Ne.symm hkj]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  · simp only [ha, ↓reduceIte, add_eq_left]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Matrix.single, Ne.symm ha]

theorem mul_elemMatrix_transpose_apply {R : Type*} [CommRing R] {n m : ℕ} (i j : Fin m) (lam : R)
    (A : Matrix (Fin n) (Fin m) R) (a : Fin n) (b : Fin m) :
    (A * (elemMatrix i j lam)ᵀ) a b = if b = i then A a i + lam * A a j else A a b := by
  have h := elemMatrix_mul_apply i j lam Aᵀ b a
  rw [← Matrix.transpose_apply (A * (elemMatrix i j lam)ᵀ) b a, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  simpa only [Matrix.transpose_apply] using h

/-! ### Definition 28: Substitution operator `Sub_{i → j}` on rows and tableaux -/

/-- The finite set of entries appearing in a row `r : Fin k → Fin n`. -/
@[expose] def rowImage {k n : ℕ} (r : Fin k → Fin n) : Finset (Fin n) :=
  Finset.univ.image r

/-- Whether entry `x` appears in row `r`. -/
@[expose] def rowHasEntry {k n : ℕ} (r : Fin k → Fin n) (x : Fin n) : Prop :=
  x ∈ rowImage r

instance instDecidableRowHasEntry {k n : ℕ} (r : Fin k → Fin n) (x : Fin n) :
    Decidable (rowHasEntry r x) :=
  Finset.decidableMem x (rowImage r)

theorem rowHasEntry_iff {k n : ℕ} {r : Fin k → Fin n} {x : Fin n} :
    rowHasEntry r x ↔ ∃ c : Fin k, r c = x := by
  simp [rowHasEntry, rowImage]

/-- Whether row `r` contains `i` and does not contain `j`. -/
@[expose] def rowReplaces {k n : ℕ} (i j : Fin n) (r : Fin k → Fin n) : Prop :=
  rowHasEntry r i ∧ ¬ rowHasEntry r j

instance instDecidableRowReplaces {k n : ℕ} (i j : Fin n) (r : Fin k → Fin n) :
    Decidable (rowReplaces i j r) :=
  instDecidableAnd

private theorem card_erase_insert_of_strictMono {k n : ℕ} {i j : Fin n} {r : Fin k → Fin n}
    (hr : StrictMono r) (hrep : rowReplaces i j r) :
    (insert j ((rowImage r).erase i)).card = k := by
  have hi : i ∈ rowImage r := hrep.1
  have hj : j ∉ rowImage r := hrep.2
  have hj_er : j ∉ (rowImage r).erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
  have hcard : (rowImage r).card = k := by
    rw [rowImage, Finset.card_image_of_injective _ hr.injective, Finset.card_fin]
  rw [Finset.card_insert_of_notMem hj_er, Finset.card_erase_of_mem hi, hcard]
  have hpos : 0 < k := by
    obtain ⟨c, _⟩ := rowHasEntry_iff.1 hi
    exact Nat.lt_of_le_of_lt (Nat.zero_le c.val) c.isLt
  omega

/-- **Definition 28 (row-level)**: replace `i` by `j` in a strictly increasing row `r` when `i ∈ r`
and `j ∉ r`, and re-sort in strictly increasing order; otherwise leave `r` unchanged. -/
noncomputable def subOpRow {k n : ℕ} (i j : Fin n) (r : Fin k → Fin n) : Fin k → Fin n :=
  if h : StrictMono r ∧ rowReplaces i j r then
    (insert j ((rowImage r).erase i)).orderEmbOfFin (card_erase_insert_of_strictMono h.1 h.2)
  else r

theorem strictMono_subOpRow {k n : ℕ} {i j : Fin n} {r : Fin k → Fin n} (hr : StrictMono r) :
    StrictMono (subOpRow i j r) := by
  unfold subOpRow
  split_ifs with h
  · exact (Finset.orderEmbOfFin _ _).strictMono
  · exact hr

theorem rowImage_subOpRow_of_replaces {k n : ℕ} {i j : Fin n} {r : Fin k → Fin n}
    (hr : StrictMono r) (hrep : rowReplaces i j r) :
    rowImage (subOpRow i j r) = insert j ((rowImage r).erase i) := by
  unfold subOpRow
  rw [dite_eq_left ⟨hr, hrep⟩]
  ext x
  simp only [rowImage, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, rfl⟩
    exact Finset.orderEmbOfFin_mem _ _ c
  · intro hx
    have hrange := Finset.range_orderEmbOfFin (insert j ((rowImage r).erase i))
      (card_erase_insert_of_strictMono hr hrep)
    have hx' : x ∈ Set.range ((insert j ((rowImage r).erase i)).orderEmbOfFin
        (card_erase_insert_of_strictMono hr hrep)) := by
      rw [hrange]; exact hx
    exact hx'

theorem subOpRow_of_not_replaces {k n : ℕ} {i j : Fin n} {r : Fin k → Fin n}
    (hnot : ¬ rowReplaces i j r) : subOpRow i j r = r := by
  unfold subOpRow
  exact dite_eq_right fun h ↦ hnot h.2

/-- Apply `subOpRow i j` selectively to rows `a ∈ U` of a tableau `S`. -/
noncomputable def partialSub {σ : YoungDiagram} {n : ℕ} (i j : Fin n) (U : Finset ℕ)
    (S : Tableau σ n) : Tableau σ n where
  row a := if a ∈ U then subOpRow i j (S.row a) else S.row a

/-- **Definition 28**: the substitution operator `Sub_{i → j}(S)` replacing `i` by `j` and sorting
in every row containing `i` and not `j`. -/
noncomputable def subOp {σ : YoungDiagram} {n : ℕ} (i j : Fin n) (S : Tableau σ n) :
    Tableau σ n where
  row a := subOpRow i j (S.row a)

/-- The set of row indices `< σ.colLen 0` in which `Sub_{i → j}` replaces `i` with `j`. -/
@[expose] def replacedRows {σ : YoungDiagram} {n : ℕ} (i j : Fin n) (S : Tableau σ n) :
    Finset ℕ :=
  (Finset.range (σ.colLen 0)).filter fun a ↦ rowReplaces i j (S.row a)

/-- **Definition 28**: the number `h_i^j(S)` of rows in which `i` is replaced by `j`. -/
@[expose] def subCount {σ : YoungDiagram} {n : ℕ} (i j : Fin n) (S : Tableau σ n) : ℕ :=
  (replacedRows i j S).card

theorem subCount_le_colLen {σ : YoungDiagram} {n : ℕ} (i j : Fin n) (S : Tableau σ n) :
    subCount i j S ≤ σ.colLen 0 := by
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem subCount_le_card {σ : YoungDiagram} {n : ℕ} (i j : Fin n) (S : Tableau σ n) :
    subCount i j S ≤ σ.card :=
  (subCount_le_colLen i j S).trans (colLen_zero_le_card σ)

theorem strictMono_partialSub {σ : YoungDiagram} {n : ℕ} (i j : Fin n) (U : Finset ℕ)
    {S : Tableau σ n} (hS : ∀ a, StrictMono (S.row a)) (a : ℕ) :
    StrictMono ((partialSub i j U S).row a) := by
  simp only [partialSub]
  split_ifs
  · exact strictMono_subOpRow (hS a)
  · exact hS a

theorem partialSub_replacedRows {σ : YoungDiagram} {n : ℕ} (i j : Fin n) (S : Tableau σ n) :
    partialSub i j (replacedRows i j S) S = subOp i j S := by
  apply Tableau.ext_of_lt_colLen
  intro a ha c
  simp only [partialSub, subOp, replacedRows, Finset.mem_filter, Finset.mem_range, ha, true_and]
  split_ifs with hrep
  · rfl
  · rw [subOpRow_of_not_replaces hrep]

/-! ### Lemma 29: Preservation of conjugate semistandardness and injectivity -/

/-- The hypothesis of Lemma 29 for `Sub_{i → j}` on a tableau `S`: if any row contains an entry
`k ≤ i`, then that row contains all entries in `{i, i + 1, ..., j - 1}`. -/
def SubOpHyp {σ : YoungDiagram} {n : ℕ} (i j : Fin n) (S : Tableau σ n) : Prop :=
  ∀ a < σ.colLen 0, (∃ c : Fin (σ.rowLen a), S.row a c ≤ i) →
    ∀ x : Fin n, i ≤ x → x < j → rowHasEntry (S.row a) x

/-- Pointwise shift formula for `subOpRow i j r` when `r` is strictly increasing, contains
`{i, ..., j - 1}`, and omits `j`: entries in `[i, j)` shift up by `+1` and all other entries are
fixed in place. -/
private theorem subOpRow_eq_shift {k n : ℕ} {i j : Fin n} (hij : i < j) {r : Fin k → Fin n}
    (hr : StrictMono r) (hrep : rowReplaces i j r)
    (hblock : ∀ x : Fin n, i ≤ x → x < j → rowHasEntry r x) (c : Fin k) :
    (subOpRow i j r c).val =
      if i ≤ r c ∧ r c < j then (r c).val + 1 else (r c).val := by
  let f : Fin k → Fin n := fun c ↦
    if h : i ≤ r c ∧ r c < j then ⟨(r c).val + 1, lt_of_le_of_lt h.2 j.isLt⟩ else r c
  have hf_strict : StrictMono f := by
    intro a b hab
    have hrab : r a < r b := hr hab
    simp only [f]
    split_ifs with ha hb hb
    · exact Fin.mk_lt_mk.2 (Nat.succ_lt_succ hrab)
    · have hnotlt : ¬ r b < j := fun hlt ↦ hb ⟨le_trans ha.1 hrab.le, hlt⟩
      have hne_j : r b ≠ j := fun heq ↦ hrep.2 (rowHasEntry_iff.2 ⟨b, heq⟩)
      have hgt : j < r b := lt_of_le_of_ne (not_lt.1 hnotlt) hne_j.symm
      exact lt_of_le_of_lt (Fin.mk_le_mk.2 (Nat.succ_le_of_lt ha.2)) hgt
    · exact lt_of_lt_of_le hrab (Nat.le_succ _)
    · exact hrab
  have hf_img : Finset.univ.image f = insert j ((rowImage r).erase i) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
      rowImage]
    constructor
    · rintro ⟨c, rfl⟩
      simp only [f]
      split_ifs with hc
      · by_cases hxj : (r c).val + 1 = j.val
        · exact Or.inl (Fin.ext hxj)
        · right
          refine ⟨?_, ?_⟩
          · intro hEq
            have := congrArg Fin.val hEq
            simp only at this
            have := hc.1
            omega
          · have hlt : (⟨(r c).val + 1, lt_of_le_of_lt hc.2 j.isLt⟩ : Fin n) < j :=
              Fin.mk_lt_mk.2 (by have := hc.2; omega)
            have hge : i ≤ (⟨(r c).val + 1, lt_of_le_of_lt hc.2 j.isLt⟩ : Fin n) :=
              Fin.mk_le_mk.2 (by have := hc.1; omega)
            exact rowHasEntry_iff.1 (hblock _ hge hlt)
      · right
        refine ⟨?_, ⟨c, rfl⟩⟩
        intro hEq
        exact hc ⟨le_of_eq hEq.symm, hEq ▸ hij⟩
    · rintro (hxj | ⟨hxi, ⟨c, rfl⟩⟩)
      · subst x
        have hjm1_lt : j.val - 1 < n := lt_trans (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) hij)
          Nat.one_pos) j.isLt
        let jm1 : Fin n := ⟨j.val - 1, hjm1_lt⟩
        have hjm1_ge : i ≤ jm1 := by simp only [Fin.le_def, jm1]; have : i.val < j.val := hij; omega
        have hjm1_lt_j : jm1 < j := by
          simp only [Fin.lt_def, jm1]; have : i.val < j.val := hij; omega
        obtain ⟨c, hc⟩ := rowHasEntry_iff.1 (hblock jm1 hjm1_ge hjm1_lt_j)
        refine ⟨c, ?_⟩
        simp only [f, hc, hjm1_ge, hjm1_lt_j, and_self, ↓reduceDIte]
        apply Fin.ext
        simp only [jm1]
        have : i.val < j.val := hij
        omega
      · by_cases hx : i ≤ r c ∧ r c < j
        · have hx_gt : i < r c := lt_of_le_of_ne hx.1 (Ne.symm hxi)
          let xm1 : Fin n := ⟨(r c).val - 1, lt_trans (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _)
            hx_gt) Nat.one_pos) (r c).isLt⟩
          have hxm1_ge : i ≤ xm1 := by
            simp only [Fin.le_def, xm1]; have : i.val < (r c).val := hx_gt; omega
          have hxm1_lt : xm1 < j := by
            simp only [Fin.lt_def, xm1]; have : i.val < (r c).val := hx_gt; have := hx.2; omega
          obtain ⟨c', hc'⟩ := rowHasEntry_iff.1 (hblock xm1 hxm1_ge hxm1_lt)
          refine ⟨c', ?_⟩
          simp only [f, hc', hxm1_ge, hxm1_lt, and_self, ↓reduceDIte]
          apply Fin.ext
          simp only [xm1]
          have : i.val < (r c).val := hx_gt
          omega
        · refine ⟨c, ?_⟩
          simp only [f, hx, ↓reduceDIte]
  have hsub_eq : subOpRow i j r = f := by
    have hcard := card_erase_insert_of_strictMono hr hrep
    have hf_emb : f = ((insert j ((rowImage r).erase i)).orderEmbOfFin hcard) := by
      apply Finset.orderEmbOfFin_unique hcard
      · intro c
        have hmem : f c ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ c)
        rwa [hf_img] at hmem
      · exact hf_strict
    unfold subOpRow
    rw [dite_eq_left ⟨hr, hrep⟩]
    exact hf_emb.symm
  rw [hsub_eq]
  simp only [f]
  split_ifs <;> rfl

/-- Helper: in a strictly increasing row containing `{i, ..., x}`, the position of `i` is
`c - (x - i)` where `c` is the position of `x`. -/
private theorem sub_le_of_strictMono {k n : ℕ} {r : Fin k → Fin n} (hr : StrictMono r)
    {a b : Fin k} (hab : a ≤ b) : b.val - a.val ≤ (r b).val - (r a).val := by
  obtain ⟨av, hav⟩ := a
  obtain ⟨bv, hbv⟩ := b
  simp only [Fin.le_def] at hab
  induction bv with
  | zero =>
    have : av = 0 := by omega
    subst this; simp
  | succ m ih =>
    by_cases h : av = m + 1
    · subst h; simp
    · have ham : av ≤ m := by omega
      have hm : m < k := Nat.lt_of_succ_lt hbv
      have hih := ih hm ham
      have hlt : (r ⟨m, hm⟩).val < (r ⟨m + 1, hbv⟩).val :=
        hr (Fin.mk_lt_mk.2 (Nat.lt_succ_self m))
      have hle : (r ⟨av, hav⟩).val ≤ (r ⟨m, hm⟩).val :=
        hr.monotone (Fin.mk_le_mk.2 ham)
      simp only [] at hih hlt hle ⊢
      omega

/-- **Lemma 29 (Part 1)**: under `SubOpHyp i j S`, `Sub_{i → j}(S)` is again conjugate
semistandard. -/
theorem isConjSemistandard_subOp {σ : YoungDiagram} {n : ℕ} {i j : Fin n} (hij : i < j)
    {S : Tableau σ n} (hS : S.IsConjSemistandard) (hhyp : SubOpHyp i j S) :
    (subOp i j S).IsConjSemistandard := by
  refine ⟨fun a ↦ strictMono_subOpRow (hS.1 a), ?_⟩
  intro a₁ a₂ c h₁ h₂ ha
  rcases eq_or_lt_of_le ha with rfl | hlt
  · exact le_rfl
  have ha₂ : a₂ < σ.colLen 0 := by
    have hpos : 0 < σ.rowLen a₂ := Nat.lt_of_le_of_lt (Nat.zero_le c) h₂
    exact (YoungDiagram.mem_iff_lt_colLen).1 ((YoungDiagram.mem_iff_lt_rowLen).2 hpos)
  have ha₁ : a₁ < σ.colLen 0 := lt_trans hlt ha₂
  have hcol_le : S.row a₁ ⟨c, h₁⟩ ≤ S.row a₂ ⟨c, h₂⟩ := hS.2 a₁ a₂ c h₁ h₂ ha
  by_cases hrep₁ : rowReplaces i j (S.row a₁)
  · have hblk₁ : ∀ x : Fin n, i ≤ x → x < j → rowHasEntry (S.row a₁) x :=
      hhyp a₁ ha₁ (by obtain ⟨c₀, hc₀⟩ := rowHasEntry_iff.1 hrep₁.1; exact ⟨c₀, le_of_eq hc₀⟩)
    have hshift₁ := subOpRow_eq_shift hij (hS.1 a₁) hrep₁ hblk₁ ⟨c, h₁⟩
    by_cases hrep₂ : rowReplaces i j (S.row a₂)
    · have hblk₂ : ∀ x : Fin n, i ≤ x → x < j → rowHasEntry (S.row a₂) x :=
        hhyp a₂ ha₂ (by obtain ⟨c₀, hc₀⟩ := rowHasEntry_iff.1 hrep₂.1; exact ⟨c₀, le_of_eq hc₀⟩)
      have hshift₂ := subOpRow_eq_shift hij (hS.1 a₂) hrep₂ hblk₂ ⟨c, h₂⟩
      simp only [subOp, Fin.le_def, hshift₁, hshift₂]
      split_ifs with hA hB hB
      · exact Nat.succ_le_succ hcol_le
      · have hge_j : j ≤ S.row a₂ ⟨c, h₂⟩ := not_lt.1 fun hltj ↦
          hB ⟨le_trans hA.1 hcol_le, hltj⟩
        have hne_j : S.row a₂ ⟨c, h₂⟩ ≠ j := fun heq ↦ hrep₂.2 (rowHasEntry_iff.2 ⟨⟨c, h₂⟩, heq⟩)
        have hgt_j : j < S.row a₂ ⟨c, h₂⟩ := lt_of_le_of_ne hge_j hne_j.symm
        have : (S.row a₁ ⟨c, h₁⟩).val < j.val := hA.2
        have : j.val < (S.row a₂ ⟨c, h₂⟩).val := hgt_j
        omega
      · exact le_trans hcol_le (Nat.le_succ _)
      · exact hcol_le
    · -- Row a₁ is modified, row a₂ is NOT modified.
      simp only [subOp, subOpRow_of_not_replaces hrep₂, Fin.le_def, hshift₁]
      split_ifs with hA
      · -- Need (S.row a₁ ⟨c, h₁⟩).val + 1 ≤ (S.row a₂ ⟨c, h₂⟩).val, i.e., S.row a₁ c ≠ S.row a₂ c.
        by_contra hnot
        have heq_x : S.row a₁ ⟨c, h₁⟩ = S.row a₂ ⟨c, h₂⟩ := Fin.ext (by
          have : (S.row a₁ ⟨c, h₁⟩).val ≤ (S.row a₂ ⟨c, h₂⟩).val := hcol_le
          omega)
        -- Find position c_i of i in row a₁; then c_i ≤ c and c - c_i = x - i.
        obtain ⟨ci, hci⟩ := rowHasEntry_iff.1 hrep₁.1
        have hci_le : ci ≤ ⟨c, h₁⟩ := (hS.1 a₁).le_iff_le.1 (hci ▸ hA.1)
        have hgap₁ : c - ci.val ≤ (S.row a₁ ⟨c, h₁⟩).val - i.val := by
          simpa [hci] using sub_le_of_strictMono (hS.1 a₁) hci_le
        -- In fact, every integer in [i, x] appears in row a₁ between ci and c, so c - ci = x - i.
        -- Even simpler: since S.row a₁ has all of {i, ..., x}, we have (x - i) ≤ c - ci.
        have hgap₁_ge : (S.row a₁ ⟨c, h₁⟩).val - i.val ≤ c - ci.val := by
          -- Row a₁ contains at least (x - i + 1) elements in [i, x], whose indices lie in [ci, c].
          let rng := (Finset.Icc i (S.row a₁ ⟨c, h₁⟩))
          have hsub_img : rng ⊆ (Finset.Icc ci ⟨c, h₁⟩).image (S.row a₁) := by
            intro y hy
            simp only [rng, Finset.mem_Icc] at hy
            obtain ⟨cy, hcy⟩ := rowHasEntry_iff.1 (hblk₁ y hy.1 (lt_of_le_of_lt hy.2 hA.2))
            refine Finset.mem_image.2 ⟨cy, Finset.mem_Icc.2 ⟨?_, ?_⟩, hcy⟩
            · exact (hS.1 a₁).le_iff_le.1 (by rw [hci, hcy]; exact hy.1)
            · exact (hS.1 a₁).le_iff_le.1 (by rw [hcy]; exact hy.2)
          have hcard_le : rng.card ≤ (Finset.Icc ci ⟨c, h₁⟩).card :=
            (Finset.card_le_card hsub_img).trans Finset.card_image_le
          simp only [rng, Fin.card_Icc] at hcard_le
          omega
        have hgap_eq : c - ci.val = (S.row a₁ ⟨c, h₁⟩).val - i.val := le_antisymm hgap₁ hgap₁_ge
        -- Look at column ci in row a₂ (valid since ci ≤ c < rowLen a₂).
        have hci_lt₂ : ci.val < σ.rowLen a₂ := lt_of_le_of_lt hci_le h₂
        have hgap₂ : c - ci.val ≤ (S.row a₂ ⟨c, h₂⟩).val - (S.row a₂ ⟨ci.val, hci_lt₂⟩).val :=
          sub_le_of_strictMono (hS.1 a₂) (Fin.mk_le_mk.2 hci_le)
        have hcol_ci : i.val ≤ (S.row a₂ ⟨ci.val, hci_lt₂⟩).val := by
          have := hS.2 a₁ a₂ ci.val ci.isLt hci_lt₂ ha
          simpa [hci] using this
        have ha₂_ci : S.row a₂ ⟨ci.val, hci_lt₂⟩ = i := by
          apply Fin.ext
          have hv : (S.row a₁ ⟨c, h₁⟩).val = (S.row a₂ ⟨c, h₂⟩).val := congrArg Fin.val heq_x
          have hi_le : i.val ≤ (S.row a₁ ⟨c, h₁⟩).val := hA.1
          have hle₂ : (S.row a₂ ⟨ci.val, hci_lt₂⟩).val ≤ (S.row a₂ ⟨c, h₂⟩).val :=
            (hS.1 a₂).monotone (Fin.mk_le_mk.2 hci_le)
          omega
        -- Thus row a₂ contains i! Since row a₂ is NOT modified, it must contain j!
        have ha₂_j : rowHasEntry (S.row a₂) j := by
          by_contra hnj
          exact hrep₂ ⟨rowHasEntry_iff.2 ⟨⟨ci.val, hci_lt₂⟩, ha₂_ci⟩, hnj⟩
        obtain ⟨cj, hcj⟩ := rowHasEntry_iff.1 ha₂_j
        have hblk₂ : ∀ x : Fin n, i ≤ x → x < j → rowHasEntry (S.row a₂) x :=
          hhyp a₂ ha₂ ⟨⟨ci.val, hci_lt₂⟩, le_of_eq ha₂_ci⟩
        -- In row a₂, all of [i, j] lie in [ci, cj], so cj - ci = j - i.
        have hci_le_cj : (⟨ci.val, hci_lt₂⟩ : Fin (σ.rowLen a₂)) ≤ cj :=
          (hS.1 a₂).le_iff_le.1 (by rw [ha₂_ci, hcj]; exact hij.le)
        have hcj_gap : cj.val - ci.val ≤ j.val - i.val := by
          simpa [ha₂_ci, hcj] using sub_le_of_strictMono (hS.1 a₂) hci_le_cj
        have hcj_ge : j.val - i.val ≤ cj.val - ci.val := by
          let rng₂ := Finset.Icc i j
          have hsub₂ : rng₂ ⊆ (Finset.Icc ⟨ci.val, hci_lt₂⟩ cj).image (S.row a₂) := by
            intro y hy
            simp only [rng₂, Finset.mem_Icc] at hy
            have hy_mem : rowHasEntry (S.row a₂) y := by
              rcases eq_or_lt_of_le hy.2 with rfl | hltj
              · exact ha₂_j
              · exact hblk₂ y hy.1 hltj
            obtain ⟨cy, hcy⟩ := rowHasEntry_iff.1 hy_mem
            refine Finset.mem_image.2 ⟨cy, Finset.mem_Icc.2 ⟨?_, ?_⟩, hcy⟩
            · exact (hS.1 a₂).le_iff_le.1 (by rw [ha₂_ci, hcy]; exact hy.1)
            · exact (hS.1 a₂).le_iff_le.1 (by rw [hcj, hcy]; exact hy.2)
          have hcard₂ : rng₂.card ≤ (Finset.Icc ⟨ci.val, hci_lt₂⟩ cj).card :=
            (Finset.card_le_card hsub₂).trans Finset.card_image_le
          simp only [rng₂, Fin.card_Icc] at hcard₂
          omega
        have hcj_val : cj.val = ci.val + (j.val - i.val) := by
          have : ci.val ≤ cj.val := hci_le_cj
          omega
        -- Column cj is also valid in row a₁ (since rowLen a₂ ≤ rowLen a₁).
        have hcj_lt₁ : cj.val < σ.rowLen a₁ := lt_of_lt_of_le cj.isLt (σ.rowLen_anti a₁ a₂ ha)
        -- By strictMono in row a₁ from ci to cj: S.row a₁ cj ≥ i + (cj - ci) = j.
        have hge_a₁ : j.val ≤ (S.row a₁ ⟨cj.val, hcj_lt₁⟩).val := by
          have hsub₁ := sub_le_of_strictMono (hS.1 a₁) (show ci ≤ ⟨cj.val, hcj_lt₁⟩ from hci_le_cj)
          simp only [hci] at hsub₁
          have : i.val ≤ j.val := hij.le
          omega
        -- By column monotonicity: S.row a₁ cj ≤ S.row a₂ cj = j.
        have hle_a₁ : (S.row a₁ ⟨cj.val, hcj_lt₁⟩).val ≤ j.val := by
          have := hS.2 a₁ a₂ cj.val hcj_lt₁ cj.isLt ha
          simpa [hcj] using this
        have ha₁_j : S.row a₁ ⟨cj.val, hcj_lt₁⟩ = j := Fin.ext (le_antisymm hle_a₁ hge_a₁)
        exact hrep₁.2 (rowHasEntry_iff.2 ⟨⟨cj.val, hcj_lt₁⟩, ha₁_j⟩)
      · exact hcol_le
  · -- Row a₁ is NOT modified.
    simp only [subOp, subOpRow_of_not_replaces hrep₁]
    by_cases hrep₂ : rowReplaces i j (S.row a₂)
    · have hblk₂ : ∀ x : Fin n, i ≤ x → x < j → rowHasEntry (S.row a₂) x :=
        hhyp a₂ ha₂ (by obtain ⟨c₀, hc₀⟩ := rowHasEntry_iff.1 hrep₂.1; exact ⟨c₀, le_of_eq hc₀⟩)
      have hshift₂ := subOpRow_eq_shift hij (hS.1 a₂) hrep₂ hblk₂ ⟨c, h₂⟩
      simp only [Fin.le_def, hshift₂]
      split_ifs
      · exact le_trans hcol_le (Nat.le_succ _)
      · exact hcol_le
    · simp only [subOpRow_of_not_replaces hrep₂]
      exact hcol_le

/-- **Lemma 29 (Part 2)**: under `SubOpHyp i j`, a conjugate semistandard tableau `S` is uniquely
determined by `(Sub_{i → j}(S), h_i^j(S))`. -/
theorem subOp_injective {σ : YoungDiagram} {n : ℕ} {i j : Fin n} (hij : i < j)
    {S₁ S₂ : Tableau σ n} (hS₁ : S₁.IsConjSemistandard) (hS₂ : S₂.IsConjSemistandard)
    (hhyp₁ : SubOpHyp i j S₁) (hhyp₂ : SubOpHyp i j S₂)
    (hsub : subOp i j S₁ = subOp i j S₂) (hcnt : subCount i j S₁ = subCount i j S₂) :
    S₁ = S₂ := by
  -- Every modified row is reversible (contains j and not i) in S' = subOp i j S, and every
  -- modified row lies strictly above every unmodified reversible row.
  let S' := subOp i j S₁
  have hS'₂ : subOp i j S₂ = S' := hsub.symm
  let revRows : Finset ℕ := (Finset.range (σ.colLen 0)).filter fun a ↦
    rowHasEntry (S'.row a) j ∧ ¬ rowHasEntry (S'.row a) i
  have hprefix : ∀ (S : Tableau σ n), S.IsConjSemistandard → SubOpHyp i j S → subOp i j S = S' →
      (replacedRows i j S ⊆ revRows) ∧
      (∀ a ∈ replacedRows i j S, ∀ b ∈ revRows, b < a → b ∈ replacedRows i j S) := by
    intro S hS hhyp heq
    constructor
    · intro a ha
      simp only [replacedRows, Finset.mem_filter, Finset.mem_range] at ha
      simp only [revRows, Finset.mem_filter, Finset.mem_range]
      refine ⟨ha.1, ?_, ?_⟩
      · rw [← heq]
        simp only [subOp, rowHasEntry, rowImage_subOpRow_of_replaces (hS.1 a) ha.2]
        exact Finset.mem_insert_self j _
      · rw [← heq]
        simp only [subOp, rowHasEntry, rowImage_subOpRow_of_replaces (hS.1 a) ha.2,
          Finset.mem_insert, Finset.mem_erase]
        rintro (hji | ⟨hne, _⟩)
        · exact ne_of_lt hij hji
        · exact hne rfl
    · intro a ha b hb hba
      simp only [replacedRows, Finset.mem_filter, Finset.mem_range] at ha ⊢
      simp only [revRows, Finset.mem_filter, Finset.mem_range] at hb
      refine ⟨hb.1, ?_⟩
      by_contra hnot
      -- Row b was NOT modified, so S.row b = S'.row b, hence i ∉ S.row b.
      have hrowb : S.row b = S'.row b := by
        rw [← heq]; exact (subOpRow_of_not_replaces hnot).symm
      -- Row a WAS modified, so i ∈ S.row a at some column c₀ < rowLen a ≤ rowLen b.
      obtain ⟨c₀, hc₀⟩ := rowHasEntry_iff.1 ha.2.1
      have hc₀_b : c₀.val < σ.rowLen b := lt_of_lt_of_le c₀.isLt (σ.rowLen_anti b a hba.le)
      have hle_b : S.row b ⟨c₀.val, hc₀_b⟩ ≤ i := by
        rw [← hc₀]; exact hS.2 b a c₀.val hc₀_b c₀.isLt hba.le
      have hi_b : rowHasEntry (S.row b) i := hhyp b hb.1 ⟨⟨c₀.val, hc₀_b⟩, hle_b⟩ i le_rfl hij
      rw [hrowb] at hi_b
      exact hb.2.2 hi_b
  obtain ⟨hsub₁, hdown₁⟩ := hprefix S₁ hS₁ hhyp₁ rfl
  obtain ⟨hsub₂, hdown₂⟩ := hprefix S₂ hS₂ hhyp₂ hS'₂
  -- Two downward-closed subsets of revRows with the same cardinality must be equal!
  have hrep_eq : replacedRows i j S₁ = replacedRows i j S₂ := by
    by_contra hne
    have hdiff : ¬ (replacedRows i j S₁ ⊆ replacedRows i j S₂) ∨
        ¬ (replacedRows i j S₂ ⊆ replacedRows i j S₁) := by
      by_contra hall
      push Not at hall
      exact hne (Finset.Subset.antisymm hall.1 hall.2)
    have hsub_of_down : ∀ (A B : Finset ℕ), A ⊆ revRows → B ⊆ revRows →
        (∀ a ∈ A, ∀ b ∈ revRows, b < a → b ∈ A) →
        (∀ a ∈ B, ∀ b ∈ revRows, b < a → b ∈ B) →
        A ⊆ B ∨ B ⊆ A := by
      intro A B hA hB hdA hdB
      by_cases h : A ⊆ B
      · exact Or.inl h
      · right
        rw [Finset.not_subset] at h
        obtain ⟨a, haA, haB⟩ := h
        intro b hbB
        rcases lt_trichotomy b a with hlt | rfl | hgt
        · exact hdA a haA b (hB hbB) hlt
        · exact absurd hbB haB
        · exact absurd (hdB b hbB a (hA haA) hgt) haB
    rcases hsub_of_down _ _ hsub₁ hsub₂ hdown₁ hdown₂ with h12 | h21
    · exact hne (Finset.eq_of_subset_of_card_le h12 hcnt.ge)
    · exact hne (Finset.eq_of_subset_of_card_le h21 hcnt.le).symm
  -- Now recover each row a of S₁ and S₂ from S' and whether a ∈ replacedRows!
  apply Tableau.ext_of_lt_colLen
  intro a ha c
  have hrow_img_eq : rowImage (S₁.row a) = rowImage (S₂.row a) := by
    by_cases hmem : a ∈ replacedRows i j S₁
    · have hmem₂ : a ∈ replacedRows i j S₂ := hrep_eq ▸ hmem
      have hrep₁ : rowReplaces i j (S₁.row a) := (Finset.mem_filter.1 hmem).2
      have hrep₂ : rowReplaces i j (S₂.row a) := (Finset.mem_filter.1 hmem₂).2
      have himg : insert j ((rowImage (S₁.row a)).erase i) =
          insert j ((rowImage (S₂.row a)).erase i) := by
        rw [← rowImage_subOpRow_of_replaces (hS₁.1 a) hrep₁,
          ← rowImage_subOpRow_of_replaces (hS₂.1 a) hrep₂]
        have hrow := congrArg (fun T : Tableau σ n ↦ T.row a) hsub
        simpa [subOp] using congrArg rowImage hrow
      -- Erase j and insert i on both sides!
      have her₁ :
          (insert j ((rowImage (S₁.row a)).erase i)).erase j = (rowImage (S₁.row a)).erase i :=
        Finset.erase_insert fun h ↦ hrep₁.2 (Finset.mem_of_mem_erase h)
      have her₂ :
          (insert j ((rowImage (S₂.row a)).erase i)).erase j = (rowImage (S₂.row a)).erase i :=
        Finset.erase_insert fun h ↦ hrep₂.2 (Finset.mem_of_mem_erase h)
      have her_eq : (rowImage (S₁.row a)).erase i = (rowImage (S₂.row a)).erase i := by
        rw [← her₁, ← her₂, himg]
      rw [← Finset.insert_erase hrep₁.1, ← Finset.insert_erase hrep₂.1, her_eq]
    · have hmem₂ : a ∉ replacedRows i j S₂ := hrep_eq ▸ hmem
      have hnot₁ : ¬ rowReplaces i j (S₁.row a) := fun h ↦
        hmem (Finset.mem_filter.2 ⟨Finset.mem_range.2 ha, h⟩)
      have hnot₂ : ¬ rowReplaces i j (S₂.row a) := fun h ↦
        hmem₂ (Finset.mem_filter.2 ⟨Finset.mem_range.2 ha, h⟩)
      have hrow := congrArg (fun T : Tableau σ n ↦ T.row a) hsub
      simp only [subOp, subOpRow_of_not_replaces hnot₁, subOpRow_of_not_replaces hnot₂] at hrow
      exact congrArg rowImage hrow
  -- Two strictly increasing functions Fin k → Fin n with the same image are equal!
  have hcard₁ : (rowImage (S₁.row a)).card = σ.rowLen a := by
    rw [rowImage, Finset.card_image_of_injective _ (hS₁.1 a).injective, Finset.card_fin]
  have hemb₁ : S₁.row a = ((rowImage (S₁.row a)).orderEmbOfFin hcard₁) :=
    Finset.orderEmbOfFin_unique hcard₁
      (fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)) (hS₁.1 a)
  have hemb₂ : S₂.row a = ((rowImage (S₁.row a)).orderEmbOfFin hcard₁) :=
    Finset.orderEmbOfFin_unique hcard₁
      (fun x ↦ hrow_img_eq.symm ▸ (Finset.mem_image_of_mem (S₂.row a) (Finset.mem_univ x) :
        S₂.row a x ∈ rowImage (S₂.row a))) (hS₂.1 a)
  exact congrFun (hemb₁.trans hemb₂.symm) c

/-! ### Definition 30 and Lemmas 31, 32, 33: Iterated substitution in lexicographic order -/

/-- **Definition 30**: strict lexicographic order on ordered pairs `(i, j)` in `Fin n × Fin n`. -/
@[expose] def pairLexLt {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- Non-strict lexicographic order `⪯` on `Fin n × Fin n`. -/
@[expose] def pairLexLe {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p = q ∨ pairLexLt p q

theorem pairLexLt_trans {n : ℕ} {p q r : Fin n × Fin n}
    (h1 : pairLexLt p q) (h2 : pairLexLt q r) : pairLexLt p r := by
  rcases h1 with h1 | ⟨heq1, h1⟩ <;> rcases h2 with h2 | ⟨heq2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (heq2 ▸ h1)
  · exact Or.inl (heq1.symm ▸ h2)
  · exact Or.inr ⟨heq1.trans heq2, lt_trans h1 h2⟩

theorem pairLexLt_irrefl {n : ℕ} (p : Fin n × Fin n) : ¬ pairLexLt p p := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

/-- The ordered list of all pairs `(i, j) ∈ Fin n × Fin n` with `i < j`, in lexicographic order
`(0, 1), (0, 2), ..., (0, n-1), (1, 2), ..., (n-2, n-1)`. -/
@[expose] def orderedPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)

theorem orderedPairs_eq (n : ℕ) :
    orderedPairs n = (List.finRange n).flatMap fun i ↦
      ((List.finRange n).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j) := rfl

theorem mem_orderedPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ orderedPairs n ↔ p.1 < p.2 := by
  obtain ⟨i, j⟩ := p
  simp only [orderedPairs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, hab, heq⟩
    cases heq
    exact hab
  · intro hij
    exact ⟨i, j, hij, rfl⟩

theorem pairwise_orderedPairs (n : ℕ) : (orderedPairs n).Pairwise pairLexLt := by
  rw [orderedPairs, List.pairwise_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · rw [List.pairwise_map]
    refine ((List.pairwise_lt_finRange n).filter _).imp fun {a b} hab ↦ Or.inr ⟨rfl, hab⟩
  · refine (List.pairwise_lt_finRange n).imp fun {i₁ i₂} hi x hx y hy ↦ ?_
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    exact Or.inl hi

theorem nodup_orderedPairs (n : ℕ) : (orderedPairs n).Nodup :=
  (pairwise_orderedPairs n).imp fun {a b} h (heq : a = b) ↦ pairLexLt_irrefl b (heq ▸ h)

theorem length_orderedPairs (n : ℕ) : (orderedPairs n).length = n * (n - 1) / 2 := by
  have hcard : (orderedPairs n).toFinset.card =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card := by
    congr 1; ext p
    simp [mem_orderedPairs]
  rw [List.toFinset_card_of_nodup (nodup_orderedPairs n)] at hcard
  rw [hcard]
  have hsum : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
      ∑ j : Fin n, j.val := by
    have heq : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) =
        Finset.univ.biUnion fun j : Fin n ↦
          (Finset.univ.filter fun i : Fin n ↦ i < j).map
            ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro h; exact ⟨j, i, h, rfl⟩
      · rintro ⟨_, _, h, heq⟩; cases heq; exact h
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.card_map]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ i < j).card = j.val := by
        have hbij : (Finset.univ.filter fun i : Fin n ↦ i < j).image Fin.val =
            Finset.range j.val := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨i, hij, rfl⟩; exact hij
          · intro hk; exact ⟨⟨k, lt_trans hk j.isLt⟩, hk, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      exact hfilt
    · intro j₁ _ j₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, h2⟩ := hp₂
      exact hne (Prod.mk.inj h2).2.symm
  rw [hsum, Fin.sum_univ_eq_sum_range (fun k ↦ k) n, Finset.sum_range_id]

/-- Apply a list of substitution operators sequentially from left to right. -/
@[expose] noncomputable def applySubList {σ : YoungDiagram} {n : ℕ} :
    List (Fin n × Fin n) → Tableau σ n → Tableau σ n
  | [], S => S
  | p :: ps, S => applySubList ps (subOp p.1 p.2 S)

@[simp] theorem applySubList_nil {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n) :
    applySubList [] S = S := rfl

@[simp] theorem applySubList_cons {σ : YoungDiagram} {n : ℕ} (p : Fin n × Fin n)
    (ps : List (Fin n × Fin n)) (S : Tableau σ n) :
    applySubList (p :: ps) S = applySubList ps (subOp p.1 p.2 S) := rfl

/-- Record the sequence of replacement counts `h_{p.1}^{p.2}` along a list of pairs. -/
@[expose] noncomputable def subCountList {σ : YoungDiagram} {n : ℕ} :
    List (Fin n × Fin n) → Tableau σ n → List ℕ
  | [], _ => []
  | p :: ps, S => subCount p.1 p.2 S :: subCountList ps (subOp p.1 p.2 S)

@[simp] theorem subCountList_nil {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n) :
    subCountList ([] : List (Fin n × Fin n)) S = [] := rfl

@[simp] theorem subCountList_cons {σ : YoungDiagram} {n : ℕ} (p : Fin n × Fin n)
    (ps : List (Fin n × Fin n)) (S : Tableau σ n) :
    subCountList (p :: ps) S = subCount p.1 p.2 S :: subCountList ps (subOp p.1 p.2 S) := rfl

theorem length_subCountList {σ : YoungDiagram} {n : ℕ} (ps : List (Fin n × Fin n))
    (S : Tableau σ n) : (subCountList ps S).length = ps.length := by
  induction ps generalizing S with
  | nil => rfl
  | cons p ps ih => simp [subCountList, ih]

/-- Inductive invariant for Lemma 31 and Lemma 33: for every pair `(a, b)` already processed
(in `done`), any row containing `a` also contains `b`. -/
@[expose] def IterSubInv {σ : YoungDiagram} {n : ℕ} (done : List (Fin n × Fin n))
    (T : Tableau σ n) : Prop :=
  ∀ p ∈ done, ∀ r < σ.colLen 0, rowHasEntry (T.row r) p.1 → rowHasEntry (T.row r) p.2

/-- If `done` contains every pair `(a, b) ≺ (i, j)` with `a < b`, then `IterSubInv done T` implies
`SubOpHyp i j T`. -/
theorem subOpHyp_of_iterSubInv {σ : YoungDiagram} {n : ℕ} {done : List (Fin n × Fin n)}
    {i j : Fin n}
    (hdone : ∀ a b : Fin n, a < b → pairLexLt (a, b) (i, j) → (a, b) ∈ done)
    {T : Tableau σ n} (hinv : IterSubInv done T) :
    SubOpHyp i j T := by
  intro r hr ⟨c, hc⟩ x hix hxj
  rcases eq_or_lt_of_le hc with hci | hci
  · rcases eq_or_lt_of_le hix with rfl | hlt
    · exact rowHasEntry_iff.2 ⟨c, hci⟩
    · exact hinv (i, x) (hdone i x hlt (Or.inr ⟨rfl, hxj⟩)) r hr (rowHasEntry_iff.2 ⟨c, hci⟩)
  · have hcx : T.row r c < x := lt_of_lt_of_le hci hix
    exact hinv (T.row r c, x) (hdone _ x hcx (Or.inl hci)) r hr (rowHasEntry_iff.2 ⟨c, rfl⟩)

/-- One step of Lemma 31: applying `Sub_{i → j}` extends `IterSubInv done` to
`IterSubInv ((i, j) :: done)` provided all pairs in `done` precede `(i, j)` and all pairs
`(a, j)` with `a < i` already lie in `done`. -/
theorem iterSubInv_step {σ : YoungDiagram} {n : ℕ} {done : List (Fin n × Fin n)}
    {i j : Fin n} (hij : i < j)
    (hpre : ∀ p ∈ done, pairLexLt p (i, j))
    (hprev : ∀ a : Fin n, a < i → (a, j) ∈ done)
    {T : Tableau σ n} (hT : ∀ r, StrictMono (T.row r)) (hinv : IterSubInv done T) :
    IterSubInv ((i, j) :: done) (subOp i j T) := by
  intro p hp r hr ha
  have hle : pairLexLe p (i, j) := by
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · exact Or.inl rfl
    · exact Or.inr (hpre p hmem)
  by_cases hrep : rowReplaces i j (T.row r)
  · -- Row r WAS modified: its new entries are (rowImage (T.row r)).erase i ∪ {j}.
    have himg : rowImage ((subOp i j T).row r) = insert j ((rowImage (T.row r)).erase i) :=
      rowImage_subOpRow_of_replaces (hT r) hrep
    rw [rowHasEntry, himg, Finset.mem_insert, Finset.mem_erase] at ha
    exfalso
    rcases ha with hEq | ⟨hne_i, hmem_T⟩
    · -- p.1 = j: impossible since p ⪯ (i, j) and i < j
      rcases hle with rfl | (hlt | ⟨heq1, _⟩)
      · exact (ne_of_lt hij) hEq
      · exact not_lt_of_ge hij.le (hEq ▸ hlt)
      · exact (ne_of_lt hij) (heq1.symm.trans hEq)
    · -- p.1 ∈ T.row r and p.1 ≠ i. Since p ⪯ (i, j), we must have p.1 < i.
      have hp1_lt : p.1 < i := by
        rcases hle with rfl | (hlt | ⟨heq1, _⟩)
        · exact absurd rfl hne_i
        · exact hlt
        · exact absurd heq1 hne_i
      have hj_in : rowHasEntry (T.row r) j := hinv (p.1, j) (hprev p.1 hp1_lt) r hr hmem_T
      exact hrep.2 hj_in
  · -- Row r was NOT modified: (subOp i j T).row r = T.row r.
    have hrow : (subOp i j T).row r = T.row r := subOpRow_of_not_replaces hrep
    rw [hrow] at ha ⊢
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hmem
    · by_contra hnj
      exact hrep ⟨ha, hnj⟩
    · exact hinv p hmem r hr ha

/-- General prefix-split helper for `orderedPairs n`: for any prefix `done` and suffix `todo`
with `done ++ todo = orderedPairs n`, applying `todo` preserves `IsConjSemistandard`, satisfies
`SubOpHyp` at every step (Lemma 31), is injective together with `subCountList` (Lemma 32), and
reaches `IterSubInv (orderedPairs n)` (Lemma 33). -/
private theorem iterSub_suffix_properties {σ : YoungDiagram} {n : ℕ} :
    ∀ (todo done : List (Fin n × Fin n)),
      done.reverse ++ todo = orderedPairs n →
      (∀ (S : Tableau σ n), S.IsConjSemistandard → IterSubInv done S →
        (applySubList todo S).IsConjSemistandard ∧
        IterSubInv (orderedPairs n) (applySubList todo S)) ∧
      (∀ (S₁ S₂ : Tableau σ n), S₁.IsConjSemistandard → S₂.IsConjSemistandard →
        IterSubInv done S₁ → IterSubInv done S₂ →
        applySubList todo S₁ = applySubList todo S₂ →
        subCountList todo S₁ = subCountList todo S₂ → S₁ = S₂)
  | [], done, hsplit => by
    have hperm : ∀ p, p ∈ done ↔ p ∈ orderedPairs n := by
      intro p
      rw [← hsplit, List.append_nil, List.mem_reverse]
    refine ⟨fun S hS hinv ↦ ⟨hS, fun p hp ↦ hinv p ((hperm p).2 hp)⟩,
      fun _ _ _ _ _ _ heq _ ↦ heq⟩
  | p :: todo', done, hsplit => by
    have hp_mem : p ∈ orderedPairs n := by
      rw [← hsplit]; exact List.mem_append_right _ List.mem_cons_self
    have hp_lt : p.1 < p.2 := mem_orderedPairs.1 hp_mem
    have hpw : (done.reverse ++ (p :: todo')).Pairwise pairLexLt :=
      hsplit ▸ pairwise_orderedPairs n
    have hpre : ∀ q ∈ done, pairLexLt q p := by
      intro q hq
      have hrel := (List.pairwise_append.1 hpw).2.2 q (List.mem_reverse.2 hq) p List.mem_cons_self
      exact hrel
    have hdone_all : ∀ a b : Fin n, a < b → pairLexLt (a, b) p → (a, b) ∈ done := by
      intro a b hab hlt
      have hmem : (a, b) ∈ done.reverse ++ (p :: todo') := by
        rw [hsplit]; exact mem_orderedPairs.2 hab
      rcases List.mem_append.1 hmem with hL | hR
      · exact List.mem_reverse.1 hL
      · simp only [List.mem_cons] at hR
        rcases hR with rfl | htail
        · exact absurd hlt (pairLexLt_irrefl _)
        · have hgt : pairLexLt p (a, b) :=
            (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 (a, b) htail
          exact absurd (pairLexLt_trans hlt hgt) (pairLexLt_irrefl _)
    have hprev : ∀ a : Fin n, a < p.1 → (a, p.2) ∈ done :=
      fun a ha ↦ hdone_all a p.2 (lt_trans ha hp_lt) (Or.inl ha)
    have hsplit' : (p :: done).reverse ++ todo' = orderedPairs n := by
      simpa [List.reverse_cons, List.append_assoc] using hsplit
    obtain ⟨ih_inv, ih_inj⟩ := iterSub_suffix_properties todo' (p :: done) hsplit'
    refine ⟨?_, ?_⟩
    · intro S hS hinv
      have hhyp : SubOpHyp p.1 p.2 S := subOpHyp_of_iterSubInv hdone_all hinv
      have hS' : (subOp p.1 p.2 S).IsConjSemistandard := isConjSemistandard_subOp hp_lt hS hhyp
      have hinv' : IterSubInv (p :: done) (subOp p.1 p.2 S) :=
        iterSubInv_step hp_lt hpre hprev hS.1 hinv
      exact ih_inv (subOp p.1 p.2 S) hS' hinv'
    · intro S₁ S₂ hS₁ hS₂ hinv₁ hinv₂ heq hcnt
      simp only [applySubList, subCountList, List.cons.injEq] at heq hcnt
      have hhyp₁ : SubOpHyp p.1 p.2 S₁ := subOpHyp_of_iterSubInv hdone_all hinv₁
      have hhyp₂ : SubOpHyp p.1 p.2 S₂ := subOpHyp_of_iterSubInv hdone_all hinv₂
      have hS₁' : (subOp p.1 p.2 S₁).IsConjSemistandard := isConjSemistandard_subOp hp_lt hS₁ hhyp₁
      have hS₂' : (subOp p.1 p.2 S₂).IsConjSemistandard := isConjSemistandard_subOp hp_lt hS₂ hhyp₂
      have hinv₁' : IterSubInv (p :: done) (subOp p.1 p.2 S₁) :=
        iterSubInv_step hp_lt hpre hprev hS₁.1 hinv₁
      have hinv₂' : IterSubInv (p :: done) (subOp p.1 p.2 S₂) :=
        iterSubInv_step hp_lt hpre hprev hS₂.1 hinv₂
      have hsub_eq : subOp p.1 p.2 S₁ = subOp p.1 p.2 S₂ :=
        ih_inj _ _ hS₁' hS₂' hinv₁' hinv₂' heq hcnt.2
      exact subOp_injective hp_lt hS₁ hS₂ hhyp₁ hhyp₂ hsub_eq hcnt.1

/-- **Lemma 31**: applying all substitution operators `Sub_{a → b}` strictly before `(i, j)` in
lexicographic order to a conjugate semistandard tableau `S` yields a conjugate semistandard tableau
satisfying `SubOpHyp i j`. -/
theorem lemma_31_iterSub_hyp {σ : YoungDiagram} {n : ℕ} (S : Tableau σ n)
    (hS : S.IsConjSemistandard) {i j : Fin n}
    {pre suf : List (Fin n × Fin n)} (hsplit : pre ++ (i, j) :: suf = orderedPairs n) :
    (applySubList pre S).IsConjSemistandard ∧ SubOpHyp i j (applySubList pre S) := by
  have haux : ∀ (l₁ l₂ : List (Fin n × Fin n)) (T : Tableau σ n),
      l₁.reverse ++ l₂ = orderedPairs n → T.IsConjSemistandard → IterSubInv l₁ T →
      ∀ (k : List (Fin n × Fin n)) (r : List (Fin n × Fin n)),
        l₂ = k ++ r → (applySubList k T).IsConjSemistandard ∧
          IterSubInv (k.reverse ++ l₁) (applySubList k T) := by
    intro l₁ l₂ T hsp hT hinv k
    induction k generalizing l₁ l₂ T with
    | nil =>
      intro r _; exact ⟨hT, hinv⟩
    | cons p k' ih =>
      intro r hl₂
      subst hl₂
      have hp_mem : p ∈ orderedPairs n := by
        rw [← hsp]; exact List.mem_append_right _ List.mem_cons_self
      have hp_lt : p.1 < p.2 := mem_orderedPairs.1 hp_mem
      have hpw : (l₁.reverse ++ (p :: (k' ++ r))).Pairwise pairLexLt :=
        hsp ▸ pairwise_orderedPairs n
      have hpre : ∀ q ∈ l₁, pairLexLt q p := fun q hq ↦
        (List.pairwise_append.1 hpw).2.2 q (List.mem_reverse.2 hq) p List.mem_cons_self
      have hdone_all : ∀ a b : Fin n, a < b → pairLexLt (a, b) p → (a, b) ∈ l₁ := by
        intro a b hab hlt
        have hmem : (a, b) ∈ l₁.reverse ++ (p :: (k' ++ r)) := by
          rw [← List.cons_append, hsp]; exact mem_orderedPairs.2 hab
        rcases List.mem_append.1 hmem with hL | hR
        · exact List.mem_reverse.1 hL
        · simp only [List.mem_cons] at hR
          rcases hR with rfl | htail
          · exact absurd hlt (pairLexLt_irrefl _)
          · exact absurd (pairLexLt_trans hlt
              ((List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 (a, b) htail))
              (pairLexLt_irrefl _)
      have hhyp : SubOpHyp p.1 p.2 T := subOpHyp_of_iterSubInv hdone_all hinv
      have hT' : (subOp p.1 p.2 T).IsConjSemistandard := isConjSemistandard_subOp hp_lt hT hhyp
      have hinv' : IterSubInv (p :: l₁) (subOp p.1 p.2 T) :=
        iterSubInv_step hp_lt hpre (fun a ha ↦ hdone_all a p.2 (lt_trans ha hp_lt) (Or.inl ha))
          hT.1 hinv
      have hsp' : (p :: l₁).reverse ++ (k' ++ r) = orderedPairs n := by
        simpa [List.reverse_cons, List.append_assoc] using hsp
      simpa [applySubList, List.reverse_cons, List.append_assoc] using
        ih (p :: l₁) (k' ++ r) (subOp p.1 p.2 T) hsp' hT' hinv' r rfl
  obtain ⟨hcs, hinv⟩ := haux [] (orderedPairs n) S rfl hS (fun _ h ↦ absurd h (List.not_mem_nil))
    pre ((i, j) :: suf) hsplit.symm
  refine ⟨hcs, subOpHyp_of_iterSubInv ?_ hinv⟩
  intro a b hab hlt
  have hmem : (a, b) ∈ pre ++ (i, j) :: suf := hsplit ▸ mem_orderedPairs.2 hab
  rcases List.mem_append.1 hmem with hL | hR
  · simp [hL]
  · have hpw : (pre ++ (i, j) :: suf).Pairwise pairLexLt := hsplit ▸ pairwise_orderedPairs n
    simp only [List.mem_cons] at hR
    rcases hR with hEq | htail
    · exact absurd (hEq ▸ hlt) (pairLexLt_irrefl _)
    · exact absurd (pairLexLt_trans hlt
        ((List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 (a, b) htail))
        (pairLexLt_irrefl _)

/-- **Lemma 32 (full lexicographic sequence)**: a conjugate semistandard tableau `S` of shape `σ`
is completely determined by the sequence of replacement counts
`subCountList (orderedPairs n) S`. -/
theorem lemma_32_determined_by_hSeq {σ : YoungDiagram} {n : ℕ}
    {S₁ S₂ : Tableau σ n} (hS₁ : S₁.IsConjSemistandard) (hS₂ : S₂.IsConjSemistandard)
    (hcnt : subCountList (orderedPairs n) S₁ = subCountList (orderedPairs n) S₂) :
    S₁ = S₂ := by
  have hboth := iterSub_suffix_properties (σ := σ) (orderedPairs n) [] rfl
  have hinv₀ : ∀ S : Tableau σ n, IterSubInv [] S := fun _ _ h ↦ absurd h (List.not_mem_nil)
  have h1 := hboth.1 S₁ hS₁ (hinv₀ S₁)
  have h2 := hboth.1 S₂ hS₂ (hinv₀ S₂)
  have hfinal_eq : applySubList (orderedPairs n) S₁ = applySubList (orderedPairs n) S₂ := by
    apply Tableau.ext_of_lt_colLen
    intro r hr c
    have hup : ∀ (T : Tableau σ n), T.IsConjSemistandard → IterSubInv (orderedPairs n) T →
        rowImage (T.row r) = Finset.univ.filter (fun x : Fin n ↦ n - σ.rowLen r ≤ x.val) := by
      intro T hT hinv
      have hcard_T : (rowImage (T.row r)).card = σ.rowLen r := by
        rw [rowImage, Finset.card_image_of_injective _ (hT.1 r).injective, Finset.card_fin]
      have hle_n : σ.rowLen r ≤ n := by
        rw [← hcard_T]
        exact (Finset.card_le_univ _).trans (by simp)
      have hcard_R : (Finset.univ.filter fun x : Fin n ↦ n - σ.rowLen r ≤ x.val).card =
          σ.rowLen r := by
        have hbij : (Finset.univ.filter fun x : Fin n ↦ n - σ.rowLen r ≤ x.val).image Fin.val =
            Finset.Ico (n - σ.rowLen r) n := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.isLt⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, h1, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]
        omega
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hcard_T, hcard_R])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hlt
      push Not at hlt
      have hsub_ge : Finset.univ.filter (fun y : Fin n ↦ x ≤ y) ⊆ rowImage (T.row r) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases eq_or_lt_of_le hy with rfl | hxy
        · exact hx
        · exact hinv (x, y) (mem_orderedPairs.2 hxy) r hr hx
      have hcard_ge : (Finset.univ.filter fun y : Fin n ↦ x ≤ y).card = n - x.val := by
        have hbij : (Finset.univ.filter fun y : Fin n ↦ x ≤ y).image Fin.val =
            Finset.Ico x.val n := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
            Fin.le_def]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.isLt⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨k, h2⟩, h1, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]
      have hle_card := Finset.card_le_card hsub_ge
      rw [hcard_ge, hcard_T] at hle_card
      omega
    have himg₁ := hup _ h1.1 h1.2
    have himg₂ := hup _ h2.1 h2.2
    have himg_eq : rowImage ((applySubList (orderedPairs n) S₁).row r) =
        rowImage ((applySubList (orderedPairs n) S₂).row r) := himg₁.trans himg₂.symm
    have hcard₁ : (rowImage ((applySubList (orderedPairs n) S₁).row r)).card = σ.rowLen r := by
      rw [rowImage, Finset.card_image_of_injective _ (h1.1.1 r).injective, Finset.card_fin]
    have hemb₁ : (applySubList (orderedPairs n) S₁).row r =
        ((rowImage ((applySubList (orderedPairs n) S₁).row r)).orderEmbOfFin hcard₁) :=
      Finset.orderEmbOfFin_unique hcard₁
        (fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)) (h1.1.1 r)
    have hemb₂ : (applySubList (orderedPairs n) S₂).row r =
        ((rowImage ((applySubList (orderedPairs n) S₁).row r)).orderEmbOfFin hcard₁) :=
      Finset.orderEmbOfFin_unique hcard₁
        (fun x ↦ himg_eq.symm ▸ (Finset.mem_image_of_mem _ (Finset.mem_univ x) :
          (applySubList (orderedPairs n) S₂).row r x ∈
            rowImage ((applySubList (orderedPairs n) S₂).row r))) (h2.1.1 r)
    exact congrFun (hemb₁.trans hemb₂.symm) c
  exact hboth.2 S₁ S₂ hS₁ hS₂ (hinv₀ S₁) (hinv₀ S₂) hfinal_eq hcnt

/-- **Lemma 33**: applying the full lexicographic sequence of substitution operators to any
conjugate semistandard tableau `S` of shape `σ` yields the anti-canonical tableau
`\bar K_{σ, n}`. -/
theorem lemma_33_full_iterSub_eq_antiCanonical {σ : YoungDiagram} {n : ℕ}
    (hσ : σ.rowLen 0 ≤ n) {S : Tableau σ n} (hS : S.IsConjSemistandard) :
    applySubList (orderedPairs n) S = antiCanonicalTableau σ n hσ := by
  have hboth := iterSub_suffix_properties (σ := σ) (orderedPairs n) [] rfl
  have h1 := hboth.1 S hS (fun _ h ↦ absurd h (List.not_mem_nil))
  apply Tableau.ext_of_lt_colLen
  intro r hr c
  have hup : rowImage ((applySubList (orderedPairs n) S).row r) =
      rowImage ((antiCanonicalTableau σ n hσ).row r) := by
    have hcard_T : (rowImage ((applySubList (orderedPairs n) S).row r)).card = σ.rowLen r := by
      rw [rowImage, Finset.card_image_of_injective _ (h1.1.1 r).injective, Finset.card_fin]
    have hcard_A : (rowImage ((antiCanonicalTableau σ n hσ).row r)).card = σ.rowLen r := by
      rw [rowImage, Finset.card_image_of_injective _
        ((isConjSemistandard_antiCanonicalTableau σ n hσ).1 r).injective, Finset.card_fin]
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hcard_T, hcard_A])
    have hge : n - σ.rowLen r ≤ x.val := by
      by_contra hlt
      push Not at hlt
      have hsub_ge : Finset.univ.filter (fun y : Fin n ↦ x ≤ y) ⊆
          rowImage ((applySubList (orderedPairs n) S).row r) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        rcases eq_or_lt_of_le hy with rfl | hxy
        · exact hx
        · exact h1.2 (x, y) (mem_orderedPairs.2 hxy) r hr hx
      have hcard_ge : (Finset.univ.filter fun y : Fin n ↦ x ≤ y).card = n - x.val := by
        have hbij : (Finset.univ.filter fun y : Fin n ↦ x ≤ y).image Fin.val =
            Finset.Ico x.val n := by
          ext k
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
            Fin.le_def]
          constructor
          · rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.isLt⟩
          · rintro ⟨h1', h2'⟩; exact ⟨⟨k, h2'⟩, h1', rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]
      have hle_card := Finset.card_le_card hsub_ge
      rw [hcard_ge, hcard_T] at hle_card
      omega
    have hle_r : σ.rowLen r ≤ n := (σ.rowLen_anti 0 r (Nat.zero_le r)).trans hσ
    refine Finset.mem_image.2 ⟨⟨x.val - (n - σ.rowLen r), by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [antiCanonicalTableau_row]
    omega
  have hcard₁ : (rowImage ((applySubList (orderedPairs n) S).row r)).card = σ.rowLen r := by
    rw [rowImage, Finset.card_image_of_injective _ (h1.1.1 r).injective, Finset.card_fin]
  have hemb₁ : (applySubList (orderedPairs n) S).row r =
      ((rowImage ((applySubList (orderedPairs n) S).row r)).orderEmbOfFin hcard₁) :=
    Finset.orderEmbOfFin_unique hcard₁
      (fun x ↦ Finset.mem_image_of_mem _ (Finset.mem_univ x)) (h1.1.1 r)
  have hemb₂ : (antiCanonicalTableau σ n hσ).row r =
      ((rowImage ((applySubList (orderedPairs n) S).row r)).orderEmbOfFin hcard₁) :=
    Finset.orderEmbOfFin_unique hcard₁
      (fun x ↦ hup.symm ▸ (Finset.mem_image_of_mem _ (Finset.mem_univ x) :
        (antiCanonicalTableau σ n hσ).row r x ∈ rowImage ((antiCanonicalTableau σ n hσ).row r)))
      ((isConjSemistandard_antiCanonicalTableau σ n hσ).1 r)
  exact congrFun (hemb₁.trans hemb₂.symm) c

/-! ### Lemma 34: Action of `E_{i,j}(λ)` on bideterminants -/

/-- Sign of the unique sorting permutation sending `r[c₀ ↦ j]` to `subOpRow i j r` when
`StrictMono r` and `rowReplaces i j r`, or `1` otherwise. -/
noncomputable def subOpRowSign {k n : ℕ} (i j : Fin n) (r : Fin k → Fin n) : ℤ :=
  if h : StrictMono r ∧ rowReplaces i j r then
    let r' : Fin k → Fin n := fun c ↦ if r c = i then j else r c
    let e : Fin k ≃ Fin k := Equiv.ofBijective
      (fun c ↦ ((insert j ((rowImage r).erase i)).orderIsoOfFin
        (card_erase_insert_of_strictMono h.1 h.2)).symm ⟨r' c, by
          simp only [r']
          split_ifs with hci
          · exact Finset.mem_insert_self j _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.2
              ⟨hci, Finset.mem_image_of_mem r (Finset.mem_univ c)⟩)⟩)
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
        intro a b hab
        have hval := congrArg (fun x ↦ ((insert j ((rowImage r).erase i)).orderIsoOfFin
          (card_erase_insert_of_strictMono h.1 h.2) x).val) hab
        simp only [OrderIso.apply_symm_apply] at hval
        simp only [r'] at hval
        split_ifs at hval with ha hb hb
        · exact h.1.injective (ha.trans hb.symm)
        · exact absurd (rowHasEntry_iff.2 ⟨b, hval.symm⟩) h.2.2
        · exact absurd (rowHasEntry_iff.2 ⟨a, hval⟩) h.2.2
        · exact h.1.injective hval, rfl⟩)
    Equiv.Perm.sign e
  else 1

theorem subOpRowSign_eq_one_or_neg_one {k n : ℕ} (i j : Fin n) (r : Fin k → Fin n) :
    subOpRowSign i j r = 1 ∨ subOpRowSign i j r = -1 := by
  unfold subOpRowSign
  split_ifs with h
  · exact (Int.units_eq_one_or _).imp (congrArg Units.val) (congrArg Units.val)
  · exact Or.inl rfl

/-- Single-minor action of `E_{i,j}(λ)` from the left. -/
theorem det_submatrix_elemMatrix_mul {R : Type*} [CommRing R] {k n m : ℕ}
    {i j : Fin n} (hij : i ≠ j) (lam : R) (A : Matrix (Fin n) (Fin m) R)
    {r : Fin k → Fin n} (hr : StrictMono r) (t : Fin k → Fin m) :
    ((elemMatrix i j lam * A).submatrix r t).det =
      (A.submatrix r t).det +
        if rowReplaces i j r then
          lam * ((subOpRowSign i j r : R) * (A.submatrix (subOpRow i j r) t).det)
        else 0 := by
  by_cases hi : rowHasEntry r i
  · obtain ⟨c₀, hc₀⟩ := rowHasEntry_iff.1 hi
    have hupd : (elemMatrix i j lam * A).submatrix r t =
        (A.submatrix r t).updateRow c₀ ((A.submatrix r t) c₀ + lam • (fun d ↦ A j (t d))) := by
      apply Matrix.ext
      intro a b
      simp only [Matrix.submatrix_apply, elemMatrix_mul_apply]
      by_cases ha : a = c₀
      · subst ha
        simp [hc₀, Matrix.updateRow_self, smul_eq_mul]
      · have hne : r a ≠ i := fun h ↦ ha (hr.injective (h.trans hc₀.symm))
        simp [Matrix.updateRow_ne ha, hne]
    rw [hupd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
    congr 1
    let r' : Fin k → Fin n := fun c ↦ if r c = i then j else r c
    have hupd_eq : (A.submatrix r t).updateRow c₀ (fun d ↦ A j (t d)) = A.submatrix r' t := by
      apply Matrix.ext
      intro a b
      by_cases ha : a = c₀
      · subst ha; simp [r', hc₀, Matrix.updateRow_self]
      · have hne : r a ≠ i := fun h ↦ ha (hr.injective (h.trans hc₀.symm))
        simp [r', hne, Matrix.updateRow_ne ha]
    rw [hupd_eq]
    by_cases hj : rowHasEntry r j
    · have hnot : ¬ rowReplaces i j r := fun h ↦ h.2 hj
      simp only [hnot, ↓reduceIte]
      obtain ⟨c₁, hc₁⟩ := rowHasEntry_iff.1 hj
      have hne : c₀ ≠ c₁ := fun h ↦ hij (hc₀.symm.trans (h ▸ hc₁))
      have hrow_eq : (A.submatrix r' t) c₀ = (A.submatrix r' t) c₁ := by
        funext d
        simp [r', hc₀, hc₁, hij.symm]
      rw [Matrix.det_zero_of_row_eq hne hrow_eq, mul_zero]
    · have hrep : rowReplaces i j r := ⟨hi, hj⟩
      simp only [hrep, ↓reduceIte]
      congr 1
      have hmem_r' : ∀ c : Fin k, r' c ∈ insert j ((rowImage r).erase i) := by
        intro c
        simp only [r']
        split_ifs with hci
        · exact Finset.mem_insert_self j _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.2
            ⟨hci, Finset.mem_image_of_mem r (Finset.mem_univ c)⟩)
      let e : Fin k ≃ Fin k := Equiv.ofBijective
        (fun c ↦ ((insert j ((rowImage r).erase i)).orderIsoOfFin
          (card_erase_insert_of_strictMono hr hrep)).symm ⟨r' c, hmem_r' c⟩)
        ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
          intro a b hab
          have hval := congrArg (fun x ↦ ((insert j ((rowImage r).erase i)).orderIsoOfFin
            (card_erase_insert_of_strictMono hr hrep) x).val) hab
          simp only [OrderIso.apply_symm_apply] at hval
          simp only [r'] at hval
          split_ifs at hval with ha hb hb
          · exact hr.injective (ha.trans hb.symm)
          · exact absurd (rowHasEntry_iff.2 ⟨b, hval.symm⟩) hj
          · exact absurd (rowHasEntry_iff.2 ⟨a, hval⟩) hj
          · exact hr.injective hval, rfl⟩)
      have hcond : StrictMono r ∧ rowReplaces i j r := ⟨hr, hrep⟩
      have hr'_eq : r' = subOpRow i j r ∘ e := by
        funext c
        simp only [Function.comp_apply, subOpRow, hcond, e, Equiv.ofBijective_apply]
        simp [Finset.orderEmbOfFin]
      have hsub_perm : A.submatrix r' t = (A.submatrix (subOpRow i j r) t).submatrix e id := by
        rw [hr'_eq]; rfl
      have hsign_eq : (subOpRowSign i j r : R) = (Equiv.Perm.sign e : R) := by
        unfold subOpRowSign
        simp only [hcond]
        rfl
      rw [hsub_perm, Matrix.det_permute, hsign_eq]
  · have hnot : ¬ rowReplaces i j r := fun h ↦ hi h.1
    simp only [hnot, ↓reduceIte, add_zero]
    congr 1
    apply Matrix.ext
    intro a b
    have hne : r a ≠ i := fun h ↦ hi (rowHasEntry_iff.2 ⟨a, h⟩)
    simp [Matrix.submatrix_apply, elemMatrix_mul_apply, hne]

/-- Sign of applying `partialSub i j U` to a tableau `S`. -/
noncomputable def partialSubSign {σ : YoungDiagram} {n : ℕ} (i j : Fin n) (U : Finset ℕ)
    (S : Tableau σ n) : ℤ :=
  ∏ a ∈ U, subOpRowSign i j (S.row a)

theorem partialSubSign_eq_one_or_neg_one {σ : YoungDiagram} {n : ℕ} (i j : Fin n) (U : Finset ℕ)
    (S : Tableau σ n) :
    partialSubSign i j U S = 1 ∨ partialSubSign i j U S = -1 := by
  induction U using Finset.induction_on with
  | empty => left; simp [partialSubSign]
  | insert a s ha ih =>
    rw [partialSubSign, Finset.prod_insert ha]
    rcases subOpRowSign_eq_one_or_neg_one i j (S.row a) with h1 | h1 <;>
      rcases ih with h2 | h2 <;> simp [partialSubSign] at h2 ⊢ <;> simp [h1, h2]

/-- **Lemma 34 (Left multiplication)**: for any matrix `A` and any bitableau `(S | T)` whose left
rows are strictly increasing, evaluating `(S | T)` at `E_{i,j}(λ) A` (`i ≠ j`) expands as a sum
over subsets `U ⊆ replacedRows i j S`, with unique highest `λ`-degree term
`± λ^{h_i^j(S)} (Sub_{i → j}(S) | T)(A)` (when `U = replacedRows i j S`) and all remaining terms
of strictly lower `λ`-degree `|U| < h_i^j(S)`. -/
theorem lemma_34_elemMatrix_left {R : Type*} [CommRing R] {σ : YoungDiagram} {n m : ℕ}
    {i j : Fin n} (hij : i ≠ j) (lam : R) (A : Matrix (Fin n) (Fin m) R)
    {S : Tableau σ n} (hS : ∀ a, StrictMono (S.row a)) (T : Tableau σ m) :
    (∏ a ∈ Finset.range (σ.colLen 0),
        ((elemMatrix i j lam * A).submatrix (S.row a) (T.row a)).det) =
      lam ^ (subCount i j S) * ((partialSubSign i j (replacedRows i j S) S : R) *
        ∏ a ∈ Finset.range (σ.colLen 0), (A.submatrix ((subOp i j S).row a) (T.row a)).det) +
      ∑ U ∈ (replacedRows i j S).powerset.erase (replacedRows i j S),
        lam ^ U.card * ((partialSubSign i j U S : R) *
          ∏ a ∈ Finset.range (σ.colLen 0),
            (A.submatrix ((partialSub i j U S).row a) (T.row a)).det) := by
  let Rset := replacedRows i j S
  let Rcompl := (Finset.range (σ.colLen 0)).filter fun a ↦ ¬ rowReplaces i j (S.row a)
  have hsplit : Finset.range (σ.colLen 0) = Rset ∪ Rcompl := by
    ext a
    simp only [Rset, Rcompl, replacedRows, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint Rset Rcompl := by
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Rset, Rcompl, replacedRows, Finset.mem_filter] at ha₁ ha₂
    exact ha₂.2 ha₁.2
  have hcompl_eq : ∀ a ∈ Rcompl,
      ((elemMatrix i j lam * A).submatrix (S.row a) (T.row a)).det =
        (A.submatrix (S.row a) (T.row a)).det := by
    intro a ha
    have hnot : ¬ rowReplaces i j (S.row a) := (Finset.mem_filter.1 ha).2
    rw [det_submatrix_elemMatrix_mul hij lam A (hS a) (T.row a)]
    simp [hnot]
  have hrep_eq : ∀ a ∈ Rset,
      ((elemMatrix i j lam * A).submatrix (S.row a) (T.row a)).det =
        lam * ((subOpRowSign i j (S.row a) : R) *
          (A.submatrix (subOpRow i j (S.row a)) (T.row a)).det) +
        (A.submatrix (S.row a) (T.row a)).det := by
    intro a ha
    have hrep : rowReplaces i j (S.row a) := (Finset.mem_filter.1 ha).2
    rw [det_submatrix_elemMatrix_mul hij lam A (hS a) (T.row a)]
    simp [hrep, add_comm]
  rw [hsplit, Finset.prod_union hdisj, Finset.prod_congr rfl hcompl_eq,
    Finset.prod_congr rfl hrep_eq, Finset.prod_add, Finset.sum_mul]
  have hterm : ∀ U ∈ Rset.powerset,
      (∏ a ∈ U, lam * ((subOpRowSign i j (S.row a) : R) *
          (A.submatrix (subOpRow i j (S.row a)) (T.row a)).det)) *
        (∏ a ∈ Rset \ U, (A.submatrix (S.row a) (T.row a)).det) *
        (∏ a ∈ Rcompl, (A.submatrix (S.row a) (T.row a)).det) =
      lam ^ U.card * ((partialSubSign i j U S : R) *
        ∏ a ∈ Finset.range (σ.colLen 0),
          (A.submatrix ((partialSub i j U S).row a) (T.row a)).det) := by
    intro U hU
    have hUsub : U ⊆ Rset := Finset.mem_powerset.1 hU
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const]
    have hsign : (∏ a ∈ U, (subOpRowSign i j (S.row a) : R)) = (partialSubSign i j U S : R) := by
      simp [partialSubSign]
    rw [hsign]
    have hprod_part :
        (∏ a ∈ U, (A.submatrix (subOpRow i j (S.row a)) (T.row a)).det) *
          (∏ a ∈ Rset \ U, (A.submatrix (S.row a) (T.row a)).det) *
          (∏ a ∈ Rcompl, (A.submatrix (S.row a) (T.row a)).det) =
        ∏ a ∈ Finset.range (σ.colLen 0),
          (A.submatrix ((partialSub i j U S).row a) (T.row a)).det := by
      rw [hsplit, Finset.prod_union hdisj]
      rw [← Finset.prod_sdiff hUsub]
      rw [mul_comm (∏ a ∈ Rset \ U, _)]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun a ha ↦ by simp [partialSub, ha]
        · refine Finset.prod_congr rfl fun a ha ↦ by
            have hna : a ∉ U := (Finset.mem_sdiff.1 ha).2
            simp [partialSub, hna]
      · refine Finset.prod_congr rfl fun a ha ↦ ?_
        have hna : a ∉ U := fun h ↦ Finset.disjoint_left.1 hdisj (hUsub h) ha
        simp [partialSub, hna]
    rw [← hprod_part]
    ring
  rw [Finset.sum_congr rfl hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset.2 (Finset.Subset.refl Rset))]
  rw [partialSub_replacedRows, ← hsplit]
  rfl

/-- **Lemma 34 (Right multiplication)**: symmetric version for `A * (elemMatrix i j lam)ᵀ`,
obtained via transposition. -/
theorem lemma_34_elemMatrix_right {R : Type*} [CommRing R] {σ : YoungDiagram} {n m : ℕ}
    {i j : Fin m} (hij : i ≠ j) (lam : R) (A : Matrix (Fin n) (Fin m) R)
    (S : Tableau σ n) {T : Tableau σ m} (hT : ∀ a, StrictMono (T.row a)) :
    (∏ a ∈ Finset.range (σ.colLen 0),
        ((A * (elemMatrix i j lam)ᵀ).submatrix (S.row a) (T.row a)).det) =
      lam ^ (subCount i j T) * ((partialSubSign i j (replacedRows i j T) T : R) *
        ∏ a ∈ Finset.range (σ.colLen 0), (A.submatrix (S.row a) ((subOp i j T).row a)).det) +
      ∑ U ∈ (replacedRows i j T).powerset.erase (replacedRows i j T),
        lam ^ U.card * ((partialSubSign i j U T : R) *
          ∏ a ∈ Finset.range (σ.colLen 0),
            (A.submatrix (S.row a) ((partialSub i j U T).row a)).det) := by
  have htr : ∀ (B : Matrix (Fin n) (Fin m) R) (T' : Tableau σ m),
      (∏ a ∈ Finset.range (σ.colLen 0), (B.submatrix (S.row a) (T'.row a)).det) =
        (∏ a ∈ Finset.range (σ.colLen 0), (Bᵀ.submatrix (T'.row a) (S.row a)).det) := by
    intro B T'
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
  have hleft := lemma_34_elemMatrix_left hij lam Aᵀ hT S
  have hmul_tr : (A * (elemMatrix i j lam)ᵀ)ᵀ = elemMatrix i j lam * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr (A * (elemMatrix i j lam)ᵀ) T, hmul_tr, hleft]
  congr 1
  · congr 2; exact (htr A (subOp i j T)).symm
  · refine Finset.sum_congr rfl fun U _ ↦ ?_
    congr 2; exact (htr A (partialSub i j U T)).symm

/-! ### Lemmas 38 and 39: Diagonal and weighted diagonal actions on bideterminants -/

/-- **Lemma 38 (algebraic core)**: multiplying a matrix `A` on the left by `diag(y)` and on the
right by `diag(z)` multiplies the product of minors `(S | T)(A)` by
`(∏ i, y_i^{s_i}) * (∏ j, z_j^{t_j})`, where `(s, t)` is the multidegree (content) of `(S, T)`. -/
theorem lemma_38_diag_bideterminant {R : Type*} [CommRing R] {σ : YoungDiagram} {n m : ℕ}
    (y : Fin n → R) (z : Fin m → R) (A : Matrix (Fin n) (Fin m) R)
    (S : Tableau σ n) (T : Tableau σ m) :
    (∏ a ∈ Finset.range (σ.colLen 0),
        ((Matrix.diagonal y * A * Matrix.diagonal z).submatrix (S.row a) (T.row a)).det) =
      (∏ i : Fin n, y i ^ S.content i) * (∏ j : Fin m, z j ^ T.content j) *
        (∏ a ∈ Finset.range (σ.colLen 0), (A.submatrix (S.row a) (T.row a)).det) := by
  have hfactor : ∀ a ∈ Finset.range (σ.colLen 0),
      ((Matrix.diagonal y * A * Matrix.diagonal z).submatrix (S.row a) (T.row a)).det =
        (∏ c : Fin (σ.rowLen a), y (S.row a c)) * (∏ c : Fin (σ.rowLen a), z (T.row a c)) *
          (A.submatrix (S.row a) (T.row a)).det := by
    intro a _
    have hsub : (Matrix.diagonal y * A * Matrix.diagonal z).submatrix (S.row a) (T.row a) =
        Matrix.diagonal (y ∘ S.row a) * (A.submatrix (S.row a) (T.row a)) *
          Matrix.diagonal (z ∘ T.row a) := by
      apply Matrix.ext
      intro p q
      simp [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]
    rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    simp only [Function.comp_apply]
    ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hprod_content : ∀ {p : ℕ} (w : Fin p → R) (U : Tableau σ p),
      (∏ a ∈ Finset.range (σ.colLen 0), ∏ c : Fin (σ.rowLen a), w (U.row a c)) =
        ∏ x : Fin p, w x ^ U.content x := by
    intro p w U
    have hrow : ∀ a ∈ Finset.range (σ.colLen 0),
        (∏ c : Fin (σ.rowLen a), w (U.row a c)) =
          ∏ x : Fin p,
            w x ^ (Finset.univ.filter fun c : Fin (σ.rowLen a) ↦ U.row a c = x).card := by
      intro a _
      rw [← Finset.prod_fiberwise_of_maps_to (g := U.row a) (fun c _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      calc ∏ c ∈ Finset.univ.filter (fun c ↦ U.row a c = x), w (U.row a c)
          = ∏ _c ∈ Finset.univ.filter (fun c ↦ U.row a c = x), w x :=
            Finset.prod_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.1 hc).2]
        _ = w x ^ (Finset.univ.filter fun c ↦ U.row a c = x).card := Finset.prod_const _
    rw [Finset.prod_congr rfl hrow, Finset.prod_comm]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [Tableau.content_eq, Finset.prod_pow_eq_pow_sum]
  rw [hprod_content y S, hprod_content z T]

/-- **Lemma 39 (weighted diagonal action)**: replacing `y_i` by `y_i * v^{i + 1}` and `z_j` by
`z_j * v^{j + 1}` multiplies `(S | T)(A)` by `Y^s Z^t v^{|S| + |T|}`. -/
theorem lemma_39_weightedDiag_bideterminant {R : Type*} [CommRing R] {σ : YoungDiagram} {n m : ℕ}
    (y : Fin n → R) (z : Fin m → R) (v : R) (A : Matrix (Fin n) (Fin m) R)
    (S : Tableau σ n) (T : Tableau σ m) :
    let D_tilde := Matrix.diagonal (fun i : Fin n ↦ y i * v ^ (i.val + 1))
    let D_tilde' := Matrix.diagonal (fun j : Fin m ↦ z j * v ^ (j.val + 1))
    (∏ a ∈ Finset.range (σ.colLen 0),
        ((D_tilde * A * D_tilde').submatrix (S.row a) (T.row a)).det) =
      (∏ i : Fin n, y i ^ S.content i) * (∏ j : Fin m, z j ^ T.content j) *
        v ^ (S.entrySum + T.entrySum) *
        (∏ a ∈ Finset.range (σ.colLen 0), (A.submatrix (S.row a) (T.row a)).det) := by
  intro D_tilde D_tilde'
  rw [lemma_38_diag_bideterminant]
  have hsum_content : ∀ {p : ℕ} (U : Tableau σ p),
      ∑ x : Fin p, (x.val + 1) * U.content x = U.entrySum := by
    intro p U
    simp only [Tableau.content_eq, Tableau.entrySum_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := U.row a) (fun c _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc (x.val + 1) * (Finset.univ.filter fun c ↦ U.row a c = x).card
        = ∑ _c ∈ Finset.univ.filter (fun c ↦ U.row a c = x), (x.val + 1) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ c ∈ Finset.univ.filter (fun c ↦ U.row a c = x), ((U.row a c).val + 1) :=
          Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.1 hc).2]
  have hpow : ∀ {p : ℕ} (w : Fin p → R) (U : Tableau σ p),
      (∏ x : Fin p, (w x * v ^ (x.val + 1)) ^ U.content x) =
        (∏ x : Fin p, w x ^ U.content x) * v ^ U.entrySum := by
    intro p w U
    simp_rw [mul_pow, ← pow_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_content U]
  rw [hpow y S, hpow z T, pow_add]
  ring

attribute [nolint defsWithUnderscore]
  IterSubInv SubOpHyp applySubList elemMatrix instDecidableRowHasEntry instDecidableRowReplaces
  orderedPairs pairLexLe pairLexLt partialSub partialSubSign replacedRows rowHasEntry rowImage
  rowReplaces subCount subCountList subOp subOpRow subOpRowSign

end Papers.lipics_itcs_2026_49
