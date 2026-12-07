module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mayeux, "Formalizing all indexed
   mathematics as a benchmark for general reasoning, with the example of implementing
   dilatations of categories", arXiv:2606.03835 (v2), https://arxiv.org/abs/2606.03835. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03835.Center

/-!
# Prescribed Fractions Associated to a Center

This module formalizes `{[N_i, d_i]}_{i ∈ I}`-fractions (prescribed fractions) from Section 4.5 of
A. Mayeux, *Formalizing all indexed mathematics as a benchmark for general reasoning, with the
example of implementing dilatations of categories* (`arXiv:2606.03835v2`).

## Main declarations

- `Papers.arxiv_2606_03835.Fraction`: syntactic presentation of a prescribed fraction
  $X_0 \xrightarrow{n_0} Y_0 \xrightarrow{l_{d_{i_0}}} X_1 \to \cdots \to X_k \xrightarrow{a}
  X_{k+1}$ with $n_j \in N_{i_j}$.
- `Papers.arxiv_2606_03835.invInPath`, `Papers.arxiv_2606_03835.fractionInPathSingle`,
  `Papers.arxiv_2606_03835.fractionInPathSeq`, `Papers.arxiv_2606_03835.fractionInPathLast`,
  `Papers.arxiv_2606_03835.fractionInPathFull`, and
  `Papers.arxiv_2606_03835.fractionInLocFull`: realization of a `Fraction` as a path in
  `LocQuiver (centerMorphismProperty Z)` and as a morphism in `CenterLocalization Z`.
- `Papers.arxiv_2606_03835.IsPrescribedFraction`: predicate characterizing morphisms in
  `CenterLocalization Z` represented by a `Fraction Z`.
- `Papers.arxiv_2606_03835.isPrescribedFraction_id`,
  `Papers.arxiv_2606_03835.isPrescribedFraction_of_hom`,
  `Papers.arxiv_2606_03835.isPrescribedFraction_elementary`, and
  `Papers.arxiv_2606_03835.isPrescribedFraction_comp`: closure of prescribed fractions under
  identities, images of morphisms in `C`, elementary fractions $d_i^{-1} \circ n$, and
  composition (using the sieve property of $N_i$).

## Source correspondence

- Subsection 4.5: `Fraction`, `invInPath`, `fractionInPathSingle`,
  `fractionInPathSeq`, `fractionInPathLast`, `fractionInPathFull`, `fractionInLocFull`,
  `IsPrescribedFraction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_03835

open CategoryTheory CategoryTheory.Category CategoryTheory.Functor
open CategoryTheory.Localization.Construction

universe w v u

section Fractions

variable {C : Type u} [Category.{v} C]

/-- A syntactic `{[N_i, d_i]}_{i ∈ I}`-fraction of length `k`: a finite chain
`X₀ —n₀→ Y₀ —l_{d_{i₀}}→ X₁ —n₁→ … —l_{d_{i_{k-1}}}→ X_k —a→ X_{k+1}`
where each `n_j` belongs to the sieve `Z.N (i j)` over `Z.cod (i j) = Ys j` and
`Z.dom (i j) = Xs (j + 1)`. -/
structure Fraction (Z : Center.{w} C) where
  /-- Number of denominator inversions in the prescribed fraction. -/
  k : ℕ
  /-- Sequence of intermediate source objects `X_0, …, X_{k+1}`. -/
  Xs : ℕ → C
  /-- Sequence of codomain objects `Y_0, …, Y_{k-1}`. -/
  Ys : ℕ → C
  /-- Sequence of center indices `i_0, …, i_{k-1}`. -/
  i : {j // j < k} → Z.I
  /-- Numerator morphisms `n_j : Xs j ⟶ Ys j` before identifying `Ys j` with `Z.cod (i j)`. -/
  nOrig : ∀ j : {j // j < k}, Xs j ⟶ Ys j
  /-- Domain matching `Z.dom (i j) = Xs (j + 1)`. -/
  nDom : ∀ j : {j // j < k}, Z.dom (i j) = Xs (j + 1)
  /-- Codomain matching `Z.cod (i j) = Ys j`. -/
  nCod : ∀ j : {j // j < k}, Z.cod (i j) = Ys j
  /-- Re-indexed numerator morphisms `n_j : Xs j ⟶ Z.cod (i j)`. -/
  n : ∀ j : {j // j < k}, Xs j ⟶ Z.cod (i j) :=
    fun j => nOrig j ≫ eqToHom (nCod j).symm
  /-- Membership of each numerator morphism `n_j` in the sieve `Z.N (i j)`. -/
  nInN : ∀ j : {j // j < k}, Z.N (i j) (n j)
  /-- Trailing morphism `a : Xs k ⟶ Xs (k + 1)` in `C`. -/
  a : Xs k ⟶ Xs (k + 1)

/-- The formal inverse arrow `l_{d_{i_j}}` in the path category of `CenterQuiver Z`. -/
def invInPath (Z : Center.{w} C) (F : Fraction Z) (j : {j // j < F.k}) :
    ιPaths (centerMorphismProperty Z) (Z.cod (F.i j)) ⟶
      ιPaths (centerMorphismProperty Z) (Z.dom (F.i j)) :=
  ψ₂ (centerMorphismProperty Z) (Z.mor (F.i j)) (centerMorphismProperty_mor Z (F.i j))

/-- The `j`-th elementary fraction step `n_j ≫ l_{d_{i_j}}` in the path category. -/
def fractionInPathSingle (Z : Center.{w} C) (F : Fraction Z) (j : {j // j < F.k}) :
    ιPaths (centerMorphismProperty Z) (F.Xs j) ⟶
      ιPaths (centerMorphismProperty Z) (F.Xs (j + 1)) :=
  ψ₁ (centerMorphismProperty Z) (F.n j) ≫
    invInPath Z F j ≫
    eqToHom (congrArg (ιPaths (centerMorphismProperty Z)) (F.nDom j))

/-- Composite of the first `n + 1` elementary fraction steps in the path category. -/
def fractionInPathSeq (Z : Center.{w} C) (F : Fraction Z) :
    ∀ n : {n // n < F.k},
      ιPaths (centerMorphismProperty Z) (F.Xs 0) ⟶
        ιPaths (centerMorphismProperty Z) (F.Xs (n + 1))
  | ⟨0, h⟩ => fractionInPathSingle Z F ⟨0, h⟩
  | ⟨n + 1, h⟩ =>
    fractionInPathSeq Z F ⟨n, Nat.lt_of_succ_lt h⟩ ≫ fractionInPathSingle Z F ⟨n + 1, h⟩

/-- Composite of all `F.k` elementary fraction steps in the path category. -/
def fractionInPathLast (Z : Center.{w} C) (F : Fraction Z) :
    ιPaths (centerMorphismProperty Z) (F.Xs 0) ⟶
      ιPaths (centerMorphismProperty Z) (F.Xs F.k) :=
  if h : F.k = 0 then
    eqToHom (congrArg (ιPaths (centerMorphismProperty Z)) (by rw [h]))
  else
    have hx : F.k - 1 < F.k := Nat.sub_lt (Nat.pos_of_ne_zero h) (Nat.succ_pos _)
    fractionInPathSeq Z F ⟨F.k - 1, hx⟩ ≫
      eqToHom (congrArg (ιPaths (centerMorphismProperty Z))
        (congrArg F.Xs (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero h))))

/-- Full path in `Paths (CenterQuiver Z)` representing a `Fraction Z`. -/
def fractionInPathFull (Z : Center.{w} C) (F : Fraction Z) :
    ιPaths (centerMorphismProperty Z) (F.Xs 0) ⟶
      ιPaths (centerMorphismProperty Z) (F.Xs (F.k + 1)) :=
  fractionInPathLast Z F ≫ ψ₁ (centerMorphismProperty Z) F.a

/-- The morphism in `CenterLocalization Z` represented by a `Fraction Z`. -/
def fractionInLocFull (Z : Center.{w} C) (F : Fraction Z) :
    (localizationFunctor Z).obj (F.Xs 0) ⟶
      (localizationFunctor Z).obj (F.Xs (F.k + 1)) :=
  (Quotient.functor (relations (centerMorphismProperty Z))).map (fractionInPathFull Z F)

/-- A morphism `f : L(X) ⟶ L(Y)` in `CenterLocalization Z` is a prescribed fraction
(`{[N_i, d_i]}_{i ∈ I}`-fraction) if it is represented by some `Fraction Z` from `X` to `Y`. -/
def IsPrescribedFraction (Z : Center.{w} C) {X Y : C}
    (f : (localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Y) : Prop :=
  ∃ (F : Fraction Z) (h0 : F.Xs 0 = X) (h1 : F.Xs (F.k + 1) = Y),
    eqToHom (congrArg (localizationFunctor Z).obj h0.symm) ≫
      fractionInLocFull Z F ≫
      eqToHom (congrArg (localizationFunctor Z).obj h1) = f

section InternalEvaluation

noncomputable section

private def qMap (Z : Center.{w} C) {A B : C}
    (p : ιPaths (centerMorphismProperty Z) A ⟶ ιPaths (centerMorphismProperty Z) B) :
    (localizationFunctor Z).obj A ⟶ (localizationFunctor Z).obj B :=
  (Quotient.functor (relations (centerMorphismProperty Z))).map p

private lemma qMap_ψ₁ (Z : Center.{w} C) {A B : C} (f : A ⟶ B) :
    qMap Z (ψ₁ (centerMorphismProperty Z) f) = (localizationFunctor Z).map f :=
  rfl

private lemma qMap_ψ₂ (Z : Center.{w} C) {A B : C} (w : A ⟶ B)
    (hw : centerMorphismProperty Z w) :
    qMap Z (ψ₂ (centerMorphismProperty Z) w hw) = wInv w hw :=
  rfl

private lemma qMap_comp (Z : Center.{w} C) {A B D' : C}
    (p₁ : ιPaths (centerMorphismProperty Z) A ⟶ ιPaths (centerMorphismProperty Z) B)
    (p₂ : ιPaths (centerMorphismProperty Z) B ⟶ ιPaths (centerMorphismProperty Z) D') :
    qMap Z (p₁ ≫ p₂) = qMap Z p₁ ≫ qMap Z p₂ :=
  (Quotient.functor (relations (centerMorphismProperty Z))).map_comp p₁ p₂

private lemma qMap_eqToHom (Z : Center.{w} C) {A B : C} (h : A = B) :
    qMap Z (eqToHom (congrArg (ιPaths (centerMorphismProperty Z)) h)) =
      eqToHom (congrArg (localizationFunctor Z).obj h) := by
  subst h
  rfl

private lemma wInv_congr (Z : Center.{w} C) {i₁ i₂ : Z.I} (hi : i₁ = i₂) :
    wInv (Z.mor i₁) (centerMorphismProperty_mor Z i₁) =
      eqToHom (congrArg (fun idx => (localizationFunctor Z).obj (Z.cod idx)) hi) ≫
        wInv (Z.mor i₂) (centerMorphismProperty_mor Z i₂) ≫
        eqToHom (congrArg (fun idx => (localizationFunctor Z).obj (Z.dom idx)) hi.symm) := by
  subst hi
  simp

private def singleInLoc (Z : Center.{w} C) (F : Fraction Z) (j : {j // j < F.k}) :
    (localizationFunctor Z).obj (F.Xs j) ⟶
      (localizationFunctor Z).obj (F.Xs (j + 1)) :=
  (localizationFunctor Z).map (F.n j) ≫
    wInv (Z.mor (F.i j)) (centerMorphismProperty_mor Z (F.i j)) ≫
    eqToHom (congrArg (localizationFunctor Z).obj (F.nDom j))

private lemma singleInLoc_congr (Z : Center.{w} C) (F : Fraction Z) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < F.k) (hj₂ : j₂ < F.k) (h : j₁ = j₂) :
    singleInLoc Z F ⟨j₁, hj₁⟩ =
      eqToHom (congrArg (localizationFunctor Z).obj (congrArg F.Xs h)) ≫
        singleInLoc Z F ⟨j₂, hj₂⟩ ≫
        eqToHom (congrArg (localizationFunctor Z).obj
          (congrArg F.Xs (congrArg (· + 1) h.symm))) := by
  subst h
  simp

private lemma qMap_fractionInPathSingle (Z : Center.{w} C) (F : Fraction Z) (j : {j // j < F.k}) :
    qMap Z (fractionInPathSingle Z F j) = singleInLoc Z F j := by
  dsimp only [fractionInPathSingle, invInPath, singleInLoc]
  rw [qMap_comp, qMap_comp, qMap_ψ₁, qMap_ψ₂, qMap_eqToHom Z (F.nDom j)]

private def seqInLoc (Z : Center.{w} C) (F : Fraction Z) :
    ∀ (n : ℕ) (_ : n < F.k),
      (localizationFunctor Z).obj (F.Xs 0) ⟶
        (localizationFunctor Z).obj (F.Xs (n + 1))
  | 0, h => singleInLoc Z F ⟨0, h⟩
  | n + 1, h =>
    seqInLoc Z F n (Nat.lt_of_succ_lt h) ≫ singleInLoc Z F ⟨n + 1, h⟩

private lemma seqInLoc_congr (Z : Center.{w} C) (F : Fraction Z) {n₁ n₂ : ℕ}
    (hn₁ : n₁ < F.k) (hn₂ : n₂ < F.k) (h : n₁ = n₂) :
    seqInLoc Z F n₁ hn₁ =
      seqInLoc Z F n₂ hn₂ ≫
        eqToHom (congrArg (localizationFunctor Z).obj (congrArg F.Xs (by omega))) := by
  subst h
  simp

private lemma qMap_fractionInPathSeq (Z : Center.{w} C) (F : Fraction Z) (n : ℕ) (hn : n < F.k) :
    qMap Z (fractionInPathSeq Z F ⟨n, hn⟩) = seqInLoc Z F n hn := by
  induction n with
  | zero =>
    simp only [fractionInPathSeq, seqInLoc, qMap_fractionInPathSingle]
  | succ n ih =>
    simp only [fractionInPathSeq, seqInLoc, qMap_comp, ih (Nat.lt_of_succ_lt hn),
      qMap_fractionInPathSingle]

private lemma fractionInLocFull_zero (Z : Center.{w} C) (F : Fraction Z) (hk : F.k = 0) :
    fractionInLocFull Z F =
      eqToHom (congrArg (localizationFunctor Z).obj (by rw [hk])) ≫
        (localizationFunctor Z).map F.a := by
  change qMap Z (fractionInPathLast Z F ≫ ψ₁ (centerMorphismProperty Z) F.a) = _
  rw [qMap_comp, qMap_ψ₁]
  dsimp only [fractionInPathLast]
  simp only [hk, ↓reduceDIte, qMap_eqToHom]

private lemma fractionInLocFull_pos (Z : Center.{w} C) (F : Fraction Z) (hk : F.k ≠ 0) :
    fractionInLocFull Z F =
      seqInLoc Z F (F.k - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hk) (Nat.succ_pos _)) ≫
        eqToHom (congrArg (localizationFunctor Z).obj
          (congrArg F.Xs (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk)))) ≫
        (localizationFunctor Z).map F.a := by
  change qMap Z (fractionInPathLast Z F ≫ ψ₁ (centerMorphismProperty Z) F.a) = _
  rw [qMap_comp, qMap_ψ₁]
  dsimp only [fractionInPathLast]
  simp only [hk, ↓reduceDIte, qMap_comp, qMap_fractionInPathSeq, assoc]
  rw [qMap_eqToHom Z (congrArg F.Xs (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk)))]

private inductive IsGenFraction (Z : Center.{w} C) :
    ∀ {X Y : C}, ((localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Y) → Prop
  | of_hom {X Y : C} (a : X ⟶ Y) :
      IsGenFraction Z ((localizationFunctor Z).map a)
  | snoc_step {X Z' Y : C}
      {g : (localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Z'}
      (hg : IsGenFraction Z g) (i : Z.I) (n : Z' ⟶ Z.cod i) (hn : Z.N i n)
      (a : Z.dom i ⟶ Y) :
      IsGenFraction Z
        (g ≫ (localizationFunctor Z).map n ≫
          wInv (Z.mor i) (centerMorphismProperty_mor Z i) ≫
          (localizationFunctor Z).map a)

private lemma isGenFraction_comp_hom (Z : Center.{w} C) {X Y Z' : C}
    {f : (localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Y}
    (hf : IsGenFraction Z f) (a : Y ⟶ Z') :
    IsGenFraction Z (f ≫ (localizationFunctor Z).map a) := by
  rcases hf with ⟨b⟩ | ⟨hg, i, n, hn, b⟩
  · rw [← (localizationFunctor Z).map_comp]
    exact IsGenFraction.of_hom (b ≫ a)
  · simp only [assoc, ← (localizationFunctor Z).map_comp]
    exact IsGenFraction.snoc_step hg i n hn (b ≫ a)

private lemma isGenFraction_seqInLoc (Z : Center.{w} C) (F : Fraction Z) (n : ℕ) (hn : n < F.k) :
    IsGenFraction Z (seqInLoc Z F n hn) := by
  induction n with
  | zero =>
    dsimp only [seqInLoc, singleInLoc]
    have h1 : (localizationFunctor Z).map (F.n ⟨0, hn⟩) ≫
        wInv (Z.mor (F.i ⟨0, hn⟩)) (centerMorphismProperty_mor Z (F.i ⟨0, hn⟩)) ≫
        eqToHom (congrArg (localizationFunctor Z).obj (F.nDom ⟨0, hn⟩)) =
        (localizationFunctor Z).map (𝟙 (F.Xs 0)) ≫
        (localizationFunctor Z).map (F.n ⟨0, hn⟩) ≫
        wInv (Z.mor (F.i ⟨0, hn⟩)) (centerMorphismProperty_mor Z (F.i ⟨0, hn⟩)) ≫
        (localizationFunctor Z).map (eqToHom (F.nDom ⟨0, hn⟩)) := by
      simp [eqToHom_map]
    rw [h1]
    exact IsGenFraction.snoc_step (IsGenFraction.of_hom (𝟙 (F.Xs 0)))
      (F.i ⟨0, hn⟩) (F.n ⟨0, hn⟩) (F.nInN ⟨0, hn⟩) (eqToHom (F.nDom ⟨0, hn⟩))
  | succ n ih =>
    dsimp only [seqInLoc, singleInLoc]
    have h1 : seqInLoc Z F n (Nat.lt_of_succ_lt hn) ≫
        (localizationFunctor Z).map (F.n ⟨n + 1, hn⟩) ≫
        wInv (Z.mor (F.i ⟨n + 1, hn⟩)) (centerMorphismProperty_mor Z (F.i ⟨n + 1, hn⟩)) ≫
        eqToHom (congrArg (localizationFunctor Z).obj (F.nDom ⟨n + 1, hn⟩)) =
        seqInLoc Z F n (Nat.lt_of_succ_lt hn) ≫
        (localizationFunctor Z).map (F.n ⟨n + 1, hn⟩) ≫
        wInv (Z.mor (F.i ⟨n + 1, hn⟩)) (centerMorphismProperty_mor Z (F.i ⟨n + 1, hn⟩)) ≫
        (localizationFunctor Z).map (eqToHom (F.nDom ⟨n + 1, hn⟩)) := by
      simp [eqToHom_map]
    rw [h1]
    exact IsGenFraction.snoc_step (ih (Nat.lt_of_succ_lt hn))
      (F.i ⟨n + 1, hn⟩) (F.n ⟨n + 1, hn⟩) (F.nInN ⟨n + 1, hn⟩) (eqToHom (F.nDom ⟨n + 1, hn⟩))

private lemma isGenFraction_of_isPrescribedFraction (Z : Center.{w} C) {X Y : C}
    {f : (localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Y}
    (hf : IsPrescribedFraction Z f) : IsGenFraction Z f := by
  obtain ⟨F, rfl, rfl, rfl⟩ := hf
  simp only [eqToHom_refl, id_comp, comp_id]
  by_cases hk : F.k = 0
  · rw [fractionInLocFull_zero Z F hk]
    have h1 : eqToHom (congrArg (localizationFunctor Z).obj (show F.Xs 0 = F.Xs F.k by rw [hk])) ≫
        (localizationFunctor Z).map F.a =
        (localizationFunctor Z).map (eqToHom (show F.Xs 0 = F.Xs F.k by rw [hk]) ≫ F.a) := by
      simp [eqToHom_map]
    rw [h1]
    exact IsGenFraction.of_hom _
  · rw [fractionInLocFull_pos Z F hk]
    have h2 : eqToHom (congrArg (localizationFunctor Z).obj
          (congrArg F.Xs (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk)))) ≫
        (localizationFunctor Z).map F.a =
        (localizationFunctor Z).map (eqToHom
          (congrArg F.Xs (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk))) ≫ F.a) := by
      simp [eqToHom_map]
    rw [h2]
    exact isGenFraction_comp_hom Z
      (isGenFraction_seqInLoc Z F (F.k - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hk) (Nat.succ_pos _)))
      _

private def homFraction (Z : Center.{w} C) {X Y : C} (a : X ⟶ Y) : Fraction Z where
  k := 0
  Xs := fun r => match r with
    | 0 => X
    | _ + 1 => Y
  Ys := fun _ => Y
  i := fun j => False.elim (Nat.not_lt_zero _ j.2)
  nOrig := fun j => False.elim (Nat.not_lt_zero _ j.2)
  nDom := fun j => False.elim (Nat.not_lt_zero _ j.2)
  nCod := fun j => False.elim (Nat.not_lt_zero _ j.2)
  n := fun j => False.elim (Nat.not_lt_zero _ j.2)
  nInN := fun j => False.elim (Nat.not_lt_zero _ j.2)
  a := a

private def snocObj {Z : Center.{w} C} (F : Fraction Z) (X' Y : C) (r : ℕ) : C :=
  if r ≤ F.k then F.Xs r else if r = F.k + 1 then X' else Y

private lemma snocObj_le {Z : Center.{w} C} (F : Fraction Z) (X' Y : C) {r : ℕ} (hr : r ≤ F.k) :
    snocObj F X' Y r = F.Xs r := by
  simp [snocObj, hr]

private lemma snocObj_succ {Z : Center.{w} C} (F : Fraction Z) (X' Y : C) :
    snocObj F X' Y (F.k + 1) = X' := by
  simp [snocObj]

private lemma snocObj_succ_succ {Z : Center.{w} C} (F : Fraction Z) (X' Y : C) :
    snocObj F X' Y (F.k + 2) = Y := by
  simp [snocObj]

private def snocIdx {Z : Center.{w} C} (F : Fraction Z) (i0 : Z.I) (j : {j // j < F.k + 1}) : Z.I :=
  if hj : j.1 < F.k then F.i ⟨j.1, hj⟩ else i0

private lemma snocIdx_lt {Z : Center.{w} C} (F : Fraction Z) (i0 : Z.I) {j : {j // j < F.k + 1}}
    (hj : j.1 < F.k) : snocIdx F i0 j = F.i ⟨j.1, hj⟩ := by
  simp [snocIdx, hj]

private lemma snocIdx_ge {Z : Center.{w} C} (F : Fraction Z) (i0 : Z.I) {j : {j // j < F.k + 1}}
    (hj : ¬ j.1 < F.k) : snocIdx F i0 j = i0 := by
  simp [snocIdx, hj]

private lemma sieve_mem_congr (Z : Center.{w} C) {i₁ i₂ : Z.I} (hi : i₁ = i₂) {X : C}
    {f : X ⟶ Z.cod i₁} (hf : Z.N i₁ f) :
    Z.N i₂ (f ≫ eqToHom (congrArg Z.cod hi)) := by
  subst hi
  simpa using hf

private abbrev snocFraction (Z : Center.{w} C) (F : Fraction Z) {Z' Y : C}
    (h1 : F.Xs (F.k + 1) = Z') (i0 : Z.I) (n0 : Z' ⟶ Z.cod i0) (hn0 : Z.N i0 n0)
    (a0 : Z.dom i0 ⟶ Y) : Fraction Z where
  k := F.k + 1
  Xs := snocObj F (Z.dom i0) Y
  Ys := fun r => if r < F.k then F.Ys r else Z.cod i0
  i := snocIdx F i0
  nOrig := fun j =>
    if hj : j.1 < F.k then
      eqToHom (snocObj_le F (Z.dom i0) Y (Nat.le_of_lt hj)) ≫ F.nOrig ⟨j.1, hj⟩ ≫
        eqToHom (by simp [hj])
    else
      eqToHom (snocObj_le F (Z.dom i0) Y (Nat.le_of_lt_succ j.2)) ≫
        eqToHom (congrArg F.Xs (by have := j.2; omega)) ≫
        F.a ≫ eqToHom h1 ≫ n0 ≫ eqToHom (by simp [hj])
  nDom := fun j => by
    by_cases hj : j.1 < F.k
    · rw [snocIdx_lt F i0 hj, snocObj_le F (Z.dom i0) Y (Nat.succ_le_of_lt hj)]
      exact F.nDom ⟨j.1, hj⟩
    · have hj_eq : j.1 + 1 = F.k + 1 := by have := j.2; omega
      rw [snocIdx_ge F i0 hj, hj_eq, snocObj_succ]
  nCod := fun j => by
    by_cases hj : j.1 < F.k
    · rw [snocIdx_lt F i0 hj]
      simp [hj, F.nCod ⟨j.1, hj⟩]
    · rw [snocIdx_ge F i0 hj]
      simp [hj]
  n := fun j =>
    if hj : j.1 < F.k then
      (eqToHom (snocObj_le F (Z.dom i0) Y (Nat.le_of_lt hj)) ≫ F.n ⟨j.1, hj⟩) ≫
        eqToHom (congrArg Z.cod (snocIdx_lt F i0 hj).symm)
    else
      ((eqToHom (snocObj_le F (Z.dom i0) Y (Nat.le_of_lt_succ j.2)) ≫
        eqToHom (congrArg F.Xs (by have := j.2; omega)) ≫
        F.a ≫ eqToHom h1) ≫ n0) ≫
        eqToHom (congrArg Z.cod (snocIdx_ge F i0 hj).symm)
  nInN := fun j => by
    by_cases hj : j.1 < F.k
    · simp only [hj, ↓reduceDIte]
      exact sieve_mem_congr Z (snocIdx_lt F i0 hj).symm
        ((Z.N (F.i ⟨j.1, hj⟩)).downward_closed (F.nInN ⟨j.1, hj⟩) _)
    · simp only [hj, ↓reduceDIte]
      exact sieve_mem_congr Z (snocIdx_ge F i0 hj).symm
        ((Z.N i0).downward_closed hn0 _)
  a := eqToHom (snocObj_succ F (Z.dom i0) Y) ≫ a0 ≫
    eqToHom (snocObj_succ_succ F (Z.dom i0) Y).symm

private lemma snocFraction_singleInLoc_lt (Z : Center.{w} C) (F : Fraction Z) {Z' Y : C}
    (h1 : F.Xs (F.k + 1) = Z') (i0 : Z.I) (n0 : Z' ⟶ Z.cod i0) (hn0 : Z.N i0 n0)
    (a0 : Z.dom i0 ⟶ Y) (r : ℕ) (hr : r < F.k) :
    singleInLoc Z (snocFraction Z F h1 i0 n0 hn0 a0) ⟨r, Nat.lt_succ_of_lt hr⟩ =
      eqToHom (congrArg (localizationFunctor Z).obj
          (snocObj_le F (Z.dom i0) Y (Nat.le_of_lt hr))) ≫
        singleInLoc Z F ⟨r, hr⟩ ≫
        eqToHom (congrArg (localizationFunctor Z).obj
          (snocObj_le F (Z.dom i0) Y (Nat.succ_le_of_lt hr))).symm := by
  dsimp only [singleInLoc, snocFraction]
  simp only [hr, ↓reduceDIte]
  rw [wInv_congr Z (snocIdx_lt F i0 hr)]
  simp only [Functor.map_comp, eqToHom_map, assoc]
  aesop_cat

private lemma snocFraction_seqInLoc_lt (Z : Center.{w} C) (F : Fraction Z) {Z' Y : C}
    (h1 : F.Xs (F.k + 1) = Z') (i0 : Z.I) (n0 : Z' ⟶ Z.cod i0) (hn0 : Z.N i0 n0)
    (a0 : Z.dom i0 ⟶ Y) (r : ℕ) (hr : r < F.k) :
    seqInLoc Z (snocFraction Z F h1 i0 n0 hn0 a0) r (Nat.lt_succ_of_lt hr) =
      eqToHom (congrArg (localizationFunctor Z).obj
          (snocObj_le F (Z.dom i0) Y (Nat.zero_le _))) ≫
        seqInLoc Z F r hr ≫
        eqToHom (congrArg (localizationFunctor Z).obj
          (snocObj_le F (Z.dom i0) Y (Nat.succ_le_of_lt hr))).symm := by
  induction r with
  | zero => exact snocFraction_singleInLoc_lt Z F h1 i0 n0 hn0 a0 0 hr
  | succ r ih =>
    dsimp only [seqInLoc]
    rw [ih (Nat.lt_of_succ_lt hr),
      snocFraction_singleInLoc_lt Z F h1 i0 n0 hn0 a0 (r + 1) hr]
    aesop_cat

private lemma fractionInLocFull_succ (Z : Center.{w} C) (F : Fraction Z)
    (m : ℕ) (hk : F.k = m + 1) :
    fractionInLocFull Z F =
      seqInLoc Z F m (by omega) ≫
        eqToHom (congrArg (localizationFunctor Z).obj (congrArg F.Xs hk.symm)) ≫
        (localizationFunctor Z).map F.a := by
  rw [fractionInLocFull_pos Z F (by omega),
    seqInLoc_congr Z F _ (by omega) (show F.k - 1 = m by omega)]
  simp only [assoc, eqToHom_trans_assoc]

private lemma singleInLoc_last {Z : Center.{w} C} {F : Fraction Z} {Z' Y : C}
    {h1 : F.Xs (F.k + 1) = Z'} {i0 : Z.I} {n0 : Z' ⟶ Z.cod i0} {hn0 : Z.N i0 n0}
    {a0 : Z.dom i0 ⟶ Y} {hk : F.k < (snocFraction Z F h1 i0 n0 hn0 a0).k} :
    singleInLoc Z (snocFraction Z F h1 i0 n0 hn0 a0) ⟨F.k, hk⟩ =
      eqToHom (congrArg (localizationFunctor Z).obj
          (snocObj_le F (Z.dom i0) Y (Nat.le_refl F.k))) ≫
        (localizationFunctor Z).map F.a ≫
        eqToHom (congrArg (localizationFunctor Z).obj h1) ≫
        (localizationFunctor Z).map n0 ≫
        wInv (Z.mor i0) (centerMorphismProperty_mor Z i0) ≫
        eqToHom (congrArg (localizationFunctor Z).obj
          (snocObj_succ F (Z.dom i0) Y).symm) := by
  dsimp only [singleInLoc, snocFraction]
  simp only [Nat.lt_irrefl, ↓reduceDIte]
  rw [wInv_congr Z (snocIdx_ge F i0 (Nat.lt_irrefl F.k))]
  simp only [Functor.map_comp, eqToHom_map, assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, id_comp]

private lemma eqToHom_snoc_end (Z : Center.{w} C) (F : Fraction Z) {Z' Y : C}
    (h1 : F.Xs (F.k + 1) = Z') (i0 : Z.I) (n0 : Z' ⟶ Z.cod i0) (hn0 : Z.N i0 n0)
    (a0 : Z.dom i0 ⟶ Y)
    (h : (localizationFunctor Z).obj ((snocFraction Z F h1 i0 n0 hn0 a0).Xs (F.k + 1)) =
      (localizationFunctor Z).obj
        ((snocFraction Z F h1 i0 n0 hn0 a0).Xs (snocFraction Z F h1 i0 n0 hn0 a0).k)) :
    eqToHom h ≫ (localizationFunctor Z).map (snocFraction Z F h1 i0 n0 hn0 a0).a =
      eqToHom (congrArg (localizationFunctor Z).obj
          (snocObj_succ F (Z.dom i0) Y)) ≫
        (localizationFunctor Z).map a0 ≫
        eqToHom (congrArg (localizationFunctor Z).obj
          (snocObj_succ_succ F (Z.dom i0) Y).symm) := by
  dsimp only [snocFraction] at h ⊢
  simp only [eqToHom_refl, id_comp, Functor.map_comp, eqToHom_map]

private lemma isPrescribedFraction_snoc_helper (Z : Center.{w} C) {X Z' Y : C}
    {g : (localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Z'}
    (hg : IsPrescribedFraction Z g) (i0 : Z.I) (n0 : Z' ⟶ Z.cod i0) (hn0 : Z.N i0 n0)
    (a0 : Z.dom i0 ⟶ Y) :
    IsPrescribedFraction Z
      (g ≫ (localizationFunctor Z).map n0 ≫
        wInv (Z.mor i0) (centerMorphismProperty_mor Z i0) ≫
        (localizationFunctor Z).map a0) := by
  obtain ⟨F, rfl, h1, rfl⟩ := hg
  refine ⟨snocFraction Z F h1 i0 n0 hn0 a0,
    snocObj_le F (Z.dom i0) Y (Nat.zero_le _),
    snocObj_succ_succ F (Z.dom i0) Y, ?_⟩
  rw [fractionInLocFull_succ Z (snocFraction Z F h1 i0 n0 hn0 a0) F.k rfl]
  simp only [eqToHom_refl, id_comp]
  have hlast := singleInLoc_last (Z := Z) (F := F) (h1 := h1) (i0 := i0)
    (n0 := n0) (hn0 := hn0) (a0 := a0) (hk := Nat.lt_succ_self F.k)
  by_cases hk0 : F.k = 0
  · rw [fractionInLocFull_zero Z F hk0,
      seqInLoc_congr Z (snocFraction Z F h1 i0 n0 hn0 a0)
        (Nat.lt_succ_self F.k) (Nat.succ_pos F.k) hk0]
    dsimp only [seqInLoc]
    rw [singleInLoc_congr Z (snocFraction Z F h1 i0 n0 hn0 a0)
        (Nat.succ_pos F.k) (Nat.lt_succ_self F.k) hk0.symm]
    simp only [hlast, Functor.map_comp, eqToHom_map]
    aesop_cat
  · have hm : F.k = F.k - 1 + 1 :=
      (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hk0)).symm
    rw [fractionInLocFull_succ Z F (F.k - 1) hm,
      seqInLoc_congr Z (snocFraction Z F h1 i0 n0 hn0 a0)
        (Nat.lt_succ_self F.k) (by dsimp only [snocFraction]; omega) hm]
    dsimp only [seqInLoc]
    rw [snocFraction_seqInLoc_lt Z F h1 i0 n0 hn0 a0 (F.k - 1)
        (Nat.sub_lt (Nat.pos_of_ne_zero hk0) (Nat.succ_pos _)),
      singleInLoc_congr Z (snocFraction Z F h1 i0 n0 hn0 a0) _ (Nat.lt_succ_self F.k) hm.symm]
    simp only [hlast, Functor.map_comp, eqToHom_map]
    aesop_cat

private lemma isPrescribedFraction_of_isGenFraction (Z : Center.{w} C) {X Y : C}
    {f : (localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Y}
    (hf : IsGenFraction Z f) : IsPrescribedFraction Z f := by
  have aux : ∀ {A B : C} (g : (localizationFunctor Z).obj A ⟶ (localizationFunctor Z).obj B),
      IsGenFraction Z g → IsPrescribedFraction Z g := by
    intro A B g hg
    induction hg with
    | of_hom a =>
      refine ⟨homFraction Z a, rfl, rfl, ?_⟩
      rw [fractionInLocFull_zero Z (homFraction Z a) rfl]
      aesop_cat
    | snoc_step _ i n hn a ih =>
      exact isPrescribedFraction_snoc_helper Z ih i n hn a
  exact aux f hf

private lemma isGenFraction_comp (Z : Center.{w} C) {X Y Z' : C}
    {f : (localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Y}
    {g : (localizationFunctor Z).obj Y ⟶ (localizationFunctor Z).obj Z'}
    (hf : IsGenFraction Z f) (hg : IsGenFraction Z g) :
    IsGenFraction Z (f ≫ g) := by
  induction hg with
  | of_hom a => exact isGenFraction_comp_hom Z hf a
  | snoc_step _ i n hn a ih =>
    rw [← assoc]
    exact IsGenFraction.snoc_step ih i n hn a

end

end InternalEvaluation

/-- Every morphism in `C` defines a prescribed fraction of length `0`. -/
theorem isPrescribedFraction_of_hom (Z : Center.{w} C) {X Y : C} (a : X ⟶ Y) :
    IsPrescribedFraction Z ((localizationFunctor Z).map a) :=
  isPrescribedFraction_of_isGenFraction Z (IsGenFraction.of_hom a)

/-- Every identity morphism in `CenterLocalization Z` is a prescribed fraction. -/
theorem isPrescribedFraction_id (Z : Center.{w} C) (X : C) :
    IsPrescribedFraction Z (𝟙 ((localizationFunctor Z).obj X)) := by
  rw [← (localizationFunctor Z).map_id X]
  exact isPrescribedFraction_of_hom Z (𝟙 X)

/-- Every elementary fraction `L(n) ≫ wInv (Z.mor i)` for `n ∈ Z.N i` is a prescribed
fraction. -/
theorem isPrescribedFraction_elementary (Z : Center.{w} C) (i : Z.I) {X : C}
    (n : X ⟶ Z.cod i) (hn : Z.N i n) :
    IsPrescribedFraction Z
      ((localizationFunctor Z).map n ≫
        wInv (Z.mor i) (centerMorphismProperty_mor Z i)) := by
  have h := isPrescribedFraction_snoc_helper Z (isPrescribedFraction_id Z X) i n hn
    (𝟙 (Z.dom i))
  simpa using h

/-- Prescribed fractions are closed under composition in `CenterLocalization Z`, because each
numerator collection `Z.N i` is a sieve and hence closed under precomposition. -/
theorem isPrescribedFraction_comp (Z : Center.{w} C) {X Y Z' : C}
    {f : (localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Y}
    {g : (localizationFunctor Z).obj Y ⟶ (localizationFunctor Z).obj Z'}
    (hf : IsPrescribedFraction Z f) (hg : IsPrescribedFraction Z g) :
    IsPrescribedFraction Z (f ≫ g) :=
  isPrescribedFraction_of_isGenFraction Z
    (isGenFraction_comp Z
      (isGenFraction_of_isPrescribedFraction Z hf)
      (isGenFraction_of_isPrescribedFraction Z hg))

/-- Induction principle for prescribed fractions: `IsPrescribedFraction Z` is generated by
images `L(a)` of morphisms in `C` and elementary fractions `L(n) ≫ wInv (Z.mor i)` for
`n ∈ Z.N i` under composition. -/
theorem isPrescribedFraction_induction (Z : Center.{w} C)
    {P : ∀ {X Y : C}, ((localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Y) → Prop}
    (hof_hom : ∀ {X Y : C} (a : X ⟶ Y), P ((localizationFunctor Z).map a))
    (helem : ∀ (i : Z.I) {X : C} (n : X ⟶ Z.cod i) (_ : Z.N i n),
      P ((localizationFunctor Z).map n ≫
        wInv (Z.mor i) (centerMorphismProperty_mor Z i)))
    (hcomp : ∀ {X Y Z' : C}
      {f : (localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Y}
      {g : (localizationFunctor Z).obj Y ⟶ (localizationFunctor Z).obj Z'},
      P f → P g → P (f ≫ g))
    {X Y : C} {f : (localizationFunctor Z).obj X ⟶ (localizationFunctor Z).obj Y}
    (hf : IsPrescribedFraction Z f) : P f := by
  have aux : ∀ {A B : C} (g : (localizationFunctor Z).obj A ⟶ (localizationFunctor Z).obj B),
      IsGenFraction Z g → P g := by
    intro A B g hg
    induction hg with
    | of_hom a => exact hof_hom a
    | snoc_step _ i n hn a ih =>
      simpa only [assoc] using hcomp (hcomp ih (helem i n hn)) (hof_hom a)
  exact aux f (isGenFraction_of_isPrescribedFraction Z hf)

end Fractions

end Papers.arxiv_2606_03835
