module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alistair Folster, "Counting Reachable
   Positions in a Simplified Model of Connect Four", arXiv:2609.33068 (v1),
   https://arxiv.org/abs/2609.33068, DOI: https://doi.org/10.61091/jcmcc131-04. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simplified Connect Four Positions and Reachability

Core definitions and basic structural properties for the infinitely-tall, win-condition-free
Connect Four state space studied in Alistair Folster, *Counting Reachable Positions in a
Simplified Model of Connect Four* (`arXiv:2609.33068v1`).

## Main declarations

- `Papers.«arxiv-2609.33068».TokenColor`: the two token colors (`red` and `yellow`).
- `Papers.«arxiv-2609.33068».Position`: an `n`-column board position as an element of the `n`-fold
  direct power `(FreeMonoid TokenColor)^n` under column-wise stacking.
- `Papers.«arxiv-2609.33068».size`, `Papers.«arxiv-2609.33068».redCount`,
  `Papers.«arxiv-2609.33068».yellowCount`: token counts on a position.
- `Papers.«arxiv-2609.33068».IsColorBalanced`: predicate asserting `redCount P = (size P + 1) / 2`.
- `Papers.«arxiv-2609.33068».colorInvertPos`: involutive color-inversion automorphism on
  `Position n`.
- `Papers.«arxiv-2609.33068».applyMoves`, `Papers.«arxiv-2609.33068».Reachable`: execution of
  color-alternating move sequences starting with red and the resulting reachability predicate.
- `Papers.«arxiv-2609.33068».F`, `Papers.«arxiv-2609.33068».T`: counts of reachable positions of
  size `k` on `n` columns (`F n k`) and on `i` columns with all columns nonempty (`T k i`).
- `Papers.«arxiv-2609.33068».growthRate`: exponential growth rate `λ_n = inf_{k ≥ 1} F(n, k)^{1/k}`.

## Source correspondence

- Section 1 (`Counting_Reachable_Positions_in_a_Simplified_Model_of_Connect_Four.tex`, lines 42–45):
  `TokenColor`, `Position`, `applyMoves`, `Reachable`, `F`.
- Section 2 (`sec:upper-bound`, lines 52–55): `size`, `IsColorBalanced`.
- Section 3 (line 64): `T`.
- Section 4 (lines 152–154): direct power monoid structure on `Position n` and `colorInvertPos`.
-/

public section

namespace Papers.arxiv_2609_33068

/-- The two token colors in Connect Four: red and yellow. -/
inductive TokenColor : Type where
  | red : TokenColor
  | yellow : TokenColor
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore]
  instDecidableEqTokenColor instReprTokenColor instReprTokenColor.repr

namespace TokenColor

/-- Equivalence between `TokenColor` and `Bool` (`red ↦ true`, `yellow ↦ false`). -/
@[expose, nolint defsWithUnderscore]
def equivBool : TokenColor ≃ Bool where
  toFun
    | .red => true
    | .yellow => false
  invFun
    | true => .red
    | false => .yellow
  left_inv c := by cases c <;> rfl
  right_inv b := by cases b <;> rfl

@[nolint defsWithUnderscore]
instance : Fintype TokenColor :=
  Fintype.ofEquiv Bool equivBool.symm

@[simp]
theorem card_eq_two : Fintype.card TokenColor = 2 := by
  rw [Fintype.card_congr equivBool, Fintype.card_bool]

/-- Color inversion swapping `red` and `yellow`. -/
@[expose, nolint defsWithUnderscore]
def invert : TokenColor ≃ TokenColor where
  toFun
    | .red => .yellow
    | .yellow => .red
  invFun
    | .red => .yellow
    | .yellow => .red
  left_inv c := by cases c <;> rfl
  right_inv c := by cases c <;> rfl

@[simp]
theorem invert_red : invert .red = .yellow := rfl

@[simp]
theorem invert_yellow : invert .yellow = .red := rfl

@[simp]
theorem invert_invert (c : TokenColor) : invert (invert c) = c := by
  cases c <;> rfl

@[simp]
theorem invert_symm : invert.symm = invert := rfl

end TokenColor

private instance instDecidableEqFreeMonoidTokenColor : DecidableEq (FreeMonoid TokenColor) :=
  Equiv.decidableEq FreeMonoid.toListEquiv

/-- A position on an `n`-column infinitely-tall board, modeled as an element of the `n`-fold
direct power `(FreeMonoid TokenColor)^n` under column-wise concatenation (bottom-to-top stacking).
-/
@[nolint defsWithUnderscore]
abbrev Position (n : ℕ) : Type :=
  Fin n → FreeMonoid TokenColor

/-- Total number of tokens (size) in a position `P`. -/
@[expose, nolint defsWithUnderscore]
def size {n : ℕ} (P : Position n) : ℕ :=
  ∑ j : Fin n, (P j).toList.length

theorem size_def {n : ℕ} : (size (n := n)) = fun P ↦ ∑ j : Fin n, (P j).toList.length :=
  rfl

theorem size_apply {n : ℕ} (P : Position n) : size P = ∑ j : Fin n, (P j).toList.length :=
  rfl

@[simp]
theorem size_one (n : ℕ) : size (1 : Position n) = 0 := by
  simp [size_apply]

@[simp]
theorem size_mul {n : ℕ} (P₁ P₂ : Position n) : size (P₁ * P₂) = size P₁ + size P₂ := by
  simp [size_apply, FreeMonoid.toList_mul, List.length_append, Finset.sum_add_distrib]

@[simp]
theorem size_mulSingle {n : ℕ} (j : Fin n) (w : FreeMonoid TokenColor) :
    size (Pi.mulSingle j w) = w.toList.length := by
  classical
  simp [size_apply, Pi.mulSingle_apply, apply_ite (fun x : FreeMonoid TokenColor ↦ x.toList.length)]

theorem size_eq_zero_iff {n : ℕ} {P : Position n} : size P = 0 ↔ P = 1 := by
  simp only [size_apply, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    List.length_eq_zero_iff, funext_iff, Pi.one_apply]
  refine ⟨fun h j ↦ FreeMonoid.toListEquiv.injective ?_, fun h j ↦ ?_⟩
  · change (P j).toList = (1 : FreeMonoid TokenColor).toList
    rw [FreeMonoid.toList_one]
    exact h j
  · simp [h j]

/-- Number of red tokens in a position `P`. -/
@[expose, nolint defsWithUnderscore]
def redCount {n : ℕ} (P : Position n) : ℕ :=
  ∑ j : Fin n, (P j).toList.count .red

theorem redCount_def {n : ℕ} :
    (redCount (n := n)) = fun P ↦ ∑ j : Fin n, (P j).toList.count .red :=
  rfl

theorem redCount_apply {n : ℕ} (P : Position n) :
    redCount P = ∑ j : Fin n, (P j).toList.count .red :=
  rfl

@[simp]
theorem redCount_one (n : ℕ) : redCount (1 : Position n) = 0 := by
  simp [redCount_apply]

@[simp]
theorem redCount_mul {n : ℕ} (P₁ P₂ : Position n) :
    redCount (P₁ * P₂) = redCount P₁ + redCount P₂ := by
  simp [redCount_apply, FreeMonoid.toList_mul, List.count_append, Finset.sum_add_distrib]

@[simp]
theorem redCount_mulSingle {n : ℕ} (j : Fin n) (w : FreeMonoid TokenColor) :
    redCount (Pi.mulSingle j w) = w.toList.count .red := by
  classical
  simp [redCount_apply, Pi.mulSingle_apply,
    apply_ite (fun x : FreeMonoid TokenColor ↦ x.toList.count .red)]

/-- Number of yellow tokens in a position `P`. -/
@[expose, nolint defsWithUnderscore]
def yellowCount {n : ℕ} (P : Position n) : ℕ :=
  ∑ j : Fin n, (P j).toList.count .yellow

theorem yellowCount_def {n : ℕ} :
    (yellowCount (n := n)) = fun P ↦ ∑ j : Fin n, (P j).toList.count .yellow :=
  rfl

theorem yellowCount_apply {n : ℕ} (P : Position n) :
    yellowCount P = ∑ j : Fin n, (P j).toList.count .yellow :=
  rfl

@[simp]
theorem yellowCount_one (n : ℕ) : yellowCount (1 : Position n) = 0 := by
  simp [yellowCount_apply]

@[simp]
theorem yellowCount_mul {n : ℕ} (P₁ P₂ : Position n) :
    yellowCount (P₁ * P₂) = yellowCount P₁ + yellowCount P₂ := by
  simp [yellowCount_apply, FreeMonoid.toList_mul, List.count_append, Finset.sum_add_distrib]

private lemma list_count_red_add_yellow (l : List TokenColor) :
    l.count .red + l.count .yellow = l.length := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp <;> omega

theorem redCount_add_yellowCount {n : ℕ} (P : Position n) :
    redCount P + yellowCount P = size P := by
  simp only [redCount_apply, yellowCount_apply, size_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact list_count_red_add_yellow (P j).toList

/-- A position of size `k` is color-balanced when it contains `⌈k / 2⌉ = (k + 1) / 2` red
tokens. -/
@[expose, nolint defsWithUnderscore]
def IsColorBalanced {n : ℕ} (P : Position n) : Prop :=
  redCount P = (size P + 1) / 2

theorem isColorBalanced_def {n : ℕ} :
    (IsColorBalanced (n := n)) = fun P ↦ redCount P = (size P + 1) / 2 :=
  rfl

theorem isColorBalanced_iff {n : ℕ} (P : Position n) :
    IsColorBalanced P ↔ redCount P = (size P + 1) / 2 :=
  Iff.rfl

@[simp]
theorem isColorBalanced_one (n : ℕ) : IsColorBalanced (1 : Position n) := by
  simp [IsColorBalanced]

theorem IsColorBalanced.yellowCount_eq {n : ℕ} {P : Position n} (h : IsColorBalanced P) :
    yellowCount P = size P / 2 := by
  have hsum := redCount_add_yellowCount P
  have hred : redCount P = (size P + 1) / 2 := h
  omega

/-- Color inversion `P ↦ P̄` swapping red and yellow on every token in every column. -/
@[expose, nolint defsWithUnderscore]
def colorInvertPos {n : ℕ} : Position n ≃* Position n where
  toFun P j := FreeMonoid.map TokenColor.invert (P j)
  invFun P j := FreeMonoid.map TokenColor.invert (P j)
  left_inv P := by
    funext j
    exact FreeMonoid.map_symm_apply_map_eq TokenColor.invert
  right_inv P := by
    funext j
    exact FreeMonoid.map_apply_map_symm_eq TokenColor.invert
  map_mul' P₁ P₂ := by
    funext j
    simp

@[simp]
theorem colorInvertPos_apply {n : ℕ} (P : Position n) (j : Fin n) :
    colorInvertPos P j = FreeMonoid.map TokenColor.invert (P j) :=
  rfl

@[simp]
theorem colorInvertPos_symm {n : ℕ} :
    (colorInvertPos (n := n)).symm = colorInvertPos :=
  rfl

@[simp]
theorem colorInvertPos_involutive {n : ℕ} (P : Position n) :
    colorInvertPos (colorInvertPos P) = P :=
  colorInvertPos.left_inv P

@[simp]
theorem size_colorInvertPos {n : ℕ} (P : Position n) :
    size (colorInvertPos P) = size P := by
  simp [size_apply, FreeMonoid.toList_map]

private lemma list_count_invert_red (l : List TokenColor) :
    (l.map TokenColor.invert).count .red = l.count .yellow := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [ih]

private lemma list_count_invert_yellow (l : List TokenColor) :
    (l.map TokenColor.invert).count .yellow = l.count .red := by
  induction l with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [ih]

@[simp]
theorem redCount_colorInvertPos {n : ℕ} (P : Position n) :
    redCount (colorInvertPos P) = yellowCount P := by
  simp [redCount_apply, yellowCount_apply, FreeMonoid.toList_map, list_count_invert_red]

@[simp]
theorem yellowCount_colorInvertPos {n : ℕ} (P : Position n) :
    yellowCount (colorInvertPos P) = redCount P := by
  simp [redCount_apply, yellowCount_apply, FreeMonoid.toList_map, list_count_invert_yellow]

/-- Color placed on the `t`-th move (0-indexed: red on even `t`, yellow on odd `t`). -/
@[expose, nolint defsWithUnderscore]
def moveColor (t : ℕ) : TokenColor :=
  if Even t then .red else .yellow

theorem moveColor_def : moveColor = fun t ↦ if Even t then .red else .yellow :=
  rfl

@[simp]
theorem moveColor_zero : moveColor 0 = .red := rfl

@[simp]
theorem moveColor_one : moveColor 1 = .yellow := by
  simp [moveColor]

theorem moveColor_even {t : ℕ} (ht : Even t) : moveColor t = .red := by
  simp [moveColor, ht]

theorem moveColor_odd {t : ℕ} (ht : Odd t) : moveColor t = .yellow := by
  have hne : ¬ Even t := Nat.not_even_iff_odd.mpr ht
  simp [moveColor, hne]

@[simp]
theorem invert_moveColor (t : ℕ) :
    TokenColor.invert (moveColor t) = moveColor (t + 1) := by
  by_cases ht : Even t
  · have hodd : Odd (t + 1) := ht.add_one
    rw [moveColor_even ht, moveColor_odd hodd, TokenColor.invert_red]
  · have hodd : Odd t := Nat.not_even_iff_odd.mp ht
    have hev : Even (t + 1) := hodd.add_one
    rw [moveColor_odd hodd, moveColor_even hev, TokenColor.invert_yellow]

/-- Position obtained from the empty board by playing column choices `moves` in order,
inserting `moveColor t` into the lowest empty cell of column `moves[t]` at step `t`. -/
@[expose, nolint defsWithUnderscore]
def applyMovesAux (n : ℕ) : ℕ → List (Fin n) → Position n
  | _, [] => 1
  | t, j :: js => Pi.mulSingle j (FreeMonoid.of (moveColor t)) * applyMovesAux n (t + 1) js

/-- Position reached from the empty board after playing the column sequence `moves`. -/
@[expose, nolint defsWithUnderscore]
def applyMoves (n : ℕ) (moves : List (Fin n)) : Position n :=
  applyMovesAux n 0 moves

theorem applyMoves_def (n : ℕ) : applyMoves n = applyMovesAux n 0 :=
  rfl

@[simp]
theorem applyMoves_nil (n : ℕ) : applyMoves n [] = 1 :=
  rfl

private lemma applyMovesAux_eq_mul (n t : ℕ) (moves : List (Fin n)) :
    applyMovesAux n t moves =
      if Even t then applyMoves n moves else colorInvertPos (applyMoves n moves) := by
  induction moves generalizing t with
  | nil =>
    split_ifs <;> simp [applyMovesAux, applyMoves]
  | cons j js ih =>
    simp only [applyMovesAux, applyMoves]
    rw [ih (t + 1), ih 1]
    by_cases ht : Even t
    · have hodd1 : ¬ Even (t + 1) := Nat.not_even_iff_odd.mpr ht.add_one
      have hodd0 : ¬ Even (1 : ℕ) := by decide
      simp [ht, hodd1, hodd0, moveColor_even ht]
    · have hodd : Odd t := Nat.not_even_iff_odd.mp ht
      have hev1 : Even (t + 1) := hodd.add_one
      have hodd0 : ¬ Even (1 : ℕ) := by decide
      simp only [ht, ↓reduceIte, moveColor_odd hodd, hev1, hodd0, map_mul,
        colorInvertPos_involutive]
      congr 1
      funext l
      by_cases hlj : l = j
      · subst hlj
        simp [FreeMonoid.map_of]
      · simp [hlj]

theorem applyMoves_cons (n : ℕ) (j : Fin n) (moves : List (Fin n)) :
    applyMoves n (j :: moves) =
      Pi.mulSingle j (FreeMonoid.of .red) * colorInvertPos (applyMoves n moves) := by
  simp only [applyMoves, applyMovesAux, moveColor_zero]
  rw [applyMovesAux_eq_mul]
  have hodd : ¬ Even (1 : ℕ) := by decide
  simp [hodd, applyMoves]

theorem applyMoves_append (n : ℕ) (moves₁ moves₂ : List (Fin n)) :
    applyMoves n (moves₁ ++ moves₂) =
      applyMoves n moves₁ *
        if Even moves₁.length then applyMoves n moves₂
        else colorInvertPos (applyMoves n moves₂) := by
  induction moves₁ with
  | nil => simp
  | cons j js ih =>
    simp only [List.cons_append, applyMoves_cons, ih, mul_assoc, List.length_cons,
      Nat.even_add_one]
    congr 1
    by_cases hjs : Even js.length
    · simp [hjs]
    · simp [hjs]

theorem applyMoves_concat (n : ℕ) (moves : List (Fin n)) (j : Fin n) :
    applyMoves n (moves ++ [j]) =
      applyMoves n moves * Pi.mulSingle j (FreeMonoid.of (moveColor moves.length)) := by
  rw [applyMoves_append]
  have hsingle : applyMoves n [j] = Pi.mulSingle j (FreeMonoid.of .red) := by
    rw [applyMoves_cons]
    simp
  rw [hsingle]
  by_cases hlen : Even moves.length
  · simp [hlen, moveColor_even hlen]
  · have hodd : Odd moves.length := Nat.not_even_iff_odd.mp hlen
    simp only [hlen, ↓reduceIte, moveColor_odd hodd]
    congr 1
    funext l
    by_cases hlj : l = j
    · subst hlj
      simp [FreeMonoid.map_of]
    · simp [hlj]

@[simp]
theorem size_applyMoves (n : ℕ) (moves : List (Fin n)) :
    size (applyMoves n moves) = moves.length := by
  induction moves with
  | nil => simp
  | cons j js ih =>
    rw [applyMoves_cons, size_mul, size_mulSingle, FreeMonoid.toList_of, List.length_singleton,
      size_colorInvertPos, ih, List.length_cons]
    omega

@[simp]
theorem redCount_applyMoves (n : ℕ) (moves : List (Fin n)) :
    redCount (applyMoves n moves) = (moves.length + 1) / 2 := by
  induction moves with
  | nil => simp
  | cons j js ih =>
    rw [applyMoves_cons, redCount_mul, redCount_mulSingle, FreeMonoid.toList_of,
      List.count_singleton, redCount_colorInvertPos]
    have hsum := redCount_add_yellowCount (applyMoves n js)
    rw [ih, size_applyMoves] at hsum
    simp only [beq_self_eq_true, ↓reduceIte, List.length_cons]
    omega

/-- A position `P` is reachable if it can be realized from the empty board by a finite
color-alternating move sequence starting with a red token. -/
@[expose, nolint defsWithUnderscore]
def Reachable {n : ℕ} (P : Position n) : Prop :=
  ∃ moves : List (Fin n), applyMoves n moves = P

theorem reachable_def {n : ℕ} :
    (Reachable (n := n)) = fun P ↦ ∃ moves : List (Fin n), applyMoves n moves = P :=
  rfl

theorem reachable_iff {n : ℕ} (P : Position n) :
    Reachable P ↔ ∃ moves : List (Fin n), applyMoves n moves = P :=
  Iff.rfl

@[simp]
theorem reachable_one (n : ℕ) : Reachable (1 : Position n) :=
  ⟨[], rfl⟩

theorem Reachable.isColorBalanced {n : ℕ} {P : Position n} (h : Reachable P) :
    IsColorBalanced P := by
  rcases h with ⟨moves, rfl⟩
  rw [isColorBalanced_iff, redCount_applyMoves, size_applyMoves]

theorem reachable_mul_single_of_reachable {n : ℕ} {P : Position n} (hP : Reachable P)
    (j : Fin n) :
    Reachable (P * Pi.mulSingle j (FreeMonoid.of (moveColor (size P)))) := by
  rcases hP with ⟨moves, rfl⟩
  refine ⟨moves ++ [j], ?_⟩
  rw [applyMoves_concat, size_applyMoves]

/-- Set of nonempty column indices of a position `P`. -/
@[expose, nolint defsWithUnderscore]
def supportCols {n : ℕ} (P : Position n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ !(P j).toList.isEmpty

theorem supportCols_def {n : ℕ} :
    (supportCols (n := n)) = fun P ↦ Finset.univ.filter fun j ↦ !(P j).toList.isEmpty :=
  rfl

@[simp]
theorem mem_supportCols {n : ℕ} {P : Position n} {j : Fin n} :
    j ∈ supportCols P ↔ P j ≠ 1 := by
  simp only [supportCols, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, ne_eq]
  refine ⟨fun h h1 ↦ h (by simp [h1]), fun h hnil ↦ h (FreeMonoid.toListEquiv.injective ?_)⟩
  change (P j).toList = (1 : FreeMonoid TokenColor).toList
  simpa [FreeMonoid.toList_one] using hnil

@[simp]
theorem supportCols_one (n : ℕ) : supportCols (1 : Position n) = ∅ := by
  refine Finset.ext fun j ↦ ?_
  simp

private def boundedWordEncode (k : ℕ)
    (w : {x : FreeMonoid TokenColor // x.toList.length ≤ k}) :
    Fin (k + 1) → Option TokenColor :=
  fun idx ↦ w.1.toList[idx.1]?

private lemma boundedWordEncode_injective (k : ℕ) :
    Function.Injective (boundedWordEncode k) := by
  intro w₁ w₂ h
  have hlist : w₁.1.toList = w₂.1.toList := by
    refine List.ext_getElem? fun m ↦ ?_
    by_cases hm : m < k + 1
    · exact congrFun h ⟨m, hm⟩
    · have h1 : w₁.1.toList.length ≤ m := by have := w₁.2; omega
      have h2 : w₂.1.toList.length ≤ m := by have := w₂.2; omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  ext1
  exact FreeMonoid.toListEquiv.injective hlist

private instance instFiniteBoundedWord (k : ℕ) :
    Finite {x : FreeMonoid TokenColor // x.toList.length ≤ k} :=
  Finite.of_injective (boundedWordEncode k) (boundedWordEncode_injective k)

private def positionOfSizeEmbed (n k : ℕ)
    (P : {P : Position n // size P = k}) :
    Fin n → {x : FreeMonoid TokenColor // x.toList.length ≤ k} :=
  fun j ↦ ⟨P.1 j, by
    have hle : (P.1 j).toList.length ≤ ∑ l : Fin n, (P.1 l).toList.length :=
      Finset.single_le_sum (f := fun l : Fin n ↦ (P.1 l).toList.length)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [← size_apply, P.2] at hle
    exact hle⟩

private lemma positionOfSizeEmbed_injective (n k : ℕ) :
    Function.Injective (positionOfSizeEmbed n k) := by
  intro P₁ P₂ h
  ext1
  funext j
  exact congrArg Subtype.val (congrFun h j)

instance instFinitePositionOfSize (n k : ℕ) :
    Finite {P : Position n // size P = k} :=
  Finite.of_injective (positionOfSizeEmbed n k) (positionOfSizeEmbed_injective n k)

/-- `F n k` is the number of reachable positions of size `k` on an `n`-column board. -/
@[expose, nolint defsWithUnderscore]
noncomputable def F (n k : ℕ) : ℕ :=
  Nat.card {P : Position n // size P = k ∧ Reachable P}

theorem F_def : F = fun n k ↦ Nat.card {P : Position n // size P = k ∧ Reachable P} :=
  rfl

/-- `T k i` is the number of reachable positions of size `k` on an `i`-column board in which
every column is nonempty. -/
@[expose, nolint defsWithUnderscore]
noncomputable def T (k i : ℕ) : ℕ :=
  Nat.card {P : Position i // size P = k ∧ Reachable P ∧ ∀ j : Fin i, P j ≠ 1}

theorem T_def :
    T = fun k i ↦ Nat.card {P : Position i // size P = k ∧ Reachable P ∧ ∀ j : Fin i, P j ≠ 1} :=
  rfl

/-- Exponential growth rate `λ_n = inf_{k ≥ 1} F(n, k)^{1/k}` (proved equal to
`lim_{k → ∞} F(n, k)^{1/k}` in `GrowthRate.lean`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def growthRate (n : ℕ) : ℝ :=
  ⨅ k : {k : ℕ // 0 < k}, (F n k.1 : ℝ) ^ ((k.1 : ℝ)⁻¹)

theorem growthRate_def :
    growthRate = fun n ↦ ⨅ k : {k : ℕ // 0 < k}, (F n k.1 : ℝ) ^ ((k.1 : ℝ)⁻¹) :=
  rfl

theorem growthRate_le_rpow (n : ℕ) {k : ℕ} (hk : 0 < k) :
    growthRate n ≤ (F n k : ℝ) ^ ((k : ℝ)⁻¹) := by
  have hbdd : BddBelow (Set.range fun m : {m : ℕ // 0 < m} ↦ (F n m.1 : ℝ) ^ ((m.1 : ℝ)⁻¹)) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; positivity⟩
  exact ciInf_le hbdd ⟨k, hk⟩

end Papers.arxiv_2609_33068
