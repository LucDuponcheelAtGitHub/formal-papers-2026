module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Lauerbach, Konstanty
   Junosza-Szaniawski, Marie Diana Sieper, Alexander Wolff, "The Parameterized Complexity of
   Coloring Mixed Graphs", arXiv:2604.15274, https://arxiv.org/abs/2604.15274. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.GetD

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LSB-to-MSB Bit-Carry Dynamic Program for `0/1` Linear Systems (`arXiv:2604.15274`)

This module implements the standalone bit-carry dynamic program `bitCarrySolve` deciding whether
a `0/1`-coefficient linear system `A y = rhs` over `ℕ` admits a solution `y ∈ {0, ..., 2^B - 1}^N`,
used in the megatheorem-free proof of **Theorem 23** (`\label{thm:fpt-ndm}`) under standard Lean
axioms.

## Main definitions

* `Papers.«arxiv-2604.15274».vecAddBool`, `dedupVecs`, `bitCarryVarStep`: single-variable bit-round
  carry transitions.
* `Papers.«arxiv-2604.15274».rhsBitsAt`, `vecParityEq`, `bitCarryRound`, `bitCarrySolve`:
  LSB-to-MSB bit-carry dynamic program.

## Main results

* `Papers.«arxiv-2604.15274».dedupVecs_mem_iff`, `dedupVecs_nodup`: deduplication invariants.
* `Papers.«arxiv-2604.15274».bitCarrySolve_eq_true_iff`: exact solvability characterization in the
  zero-truncation regime `(2 * cols.length + 1) ^ rhs.length ≤ P`.
-/

public section

namespace Papers.arxiv_2604_15274

/-- Adds a `0/1` column `col : List Bool` componentwise to a carry vector `c : List ℕ`. -/
@[expose]
def vecAddBool (c : List ℕ) (col : List Bool) : List ℕ :=
  List.zipWith (fun a b ↦ if b then a + 1 else a) c col

theorem vecAddBool_eq_zipWith (c : List ℕ) (col : List Bool) :
    vecAddBool c col = List.zipWith (fun a b ↦ if b then a + 1 else a) c col := rfl

@[simp]
theorem length_vecAddBool (c : List ℕ) (col : List Bool) :
    (vecAddBool c col).length = min c.length col.length := List.length_zipWith

theorem getElem_vecAddBool (c : List ℕ) (col : List Bool) (i : ℕ)
    (hi : i < (vecAddBool c col).length) :
    (vecAddBool c col)[i] =
      if col[i]'(Nat.lt_of_lt_of_le (length_vecAddBool c col ▸ hi) (Nat.min_le_right _ _)) then
        c[i]'(Nat.lt_of_lt_of_le (length_vecAddBool c col ▸ hi) (Nat.min_le_left _ _)) + 1
      else c[i]'(Nat.lt_of_lt_of_le (length_vecAddBool c col ▸ hi) (Nat.min_le_left _ _)) :=
  List.getElem_zipWith

/-- Deduplicates a list of carry vectors preserving order. -/
@[expose]
def dedupVecs (l : List (List ℕ)) : List (List ℕ) :=
  l.reverse.foldl (fun acc v ↦ if decide (v ∈ acc) then acc else v :: acc) []

/-- One variable transition in a single bit round: either add `0` or add `col`, deduplicate and
cap at `P`. -/
@[expose]
def bitCarryVarStep (P : ℕ) (cur : List (List ℕ)) (col : List Bool) : List (List ℕ) :=
  (dedupVecs (cur.flatMap fun c ↦ [c, vecAddBool c col])).take P

/-- Extracts bit `r` of every entry of `rhs`. -/
@[expose]
def rhsBitsAt (rhs : List ℕ) (r : ℕ) : List Bool :=
  rhs.map fun b ↦ decide ((b / 2 ^ r) % 2 = 1)

theorem rhsBitsAt_eq (rhs : List ℕ) (r : ℕ) :
    rhsBitsAt rhs r = rhs.map fun b ↦ decide ((b / 2 ^ r) % 2 = 1) := rfl

/-- Tests whether `c` matches `bits` modulo `2` at every coordinate. -/
@[expose]
def vecParityEq (c : List ℕ) (bits : List Bool) : Bool :=
  (List.zipWith (fun a b ↦ decide (a % 2 = 1) == b) c bits).all id

theorem vecParityEq_eq_zipWith (c : List ℕ) (bits : List Bool) :
    vecParityEq c bits = (List.zipWith (fun a b ↦ decide (a % 2 = 1) == b) c bits).all id := rfl

/-- One full bit round at bit position `r` over all columns `cols`. -/
@[expose]
def bitCarryRound (cols : List (List Bool)) (rhs : List ℕ) (P : ℕ)
    (carries : List (List ℕ)) (r : ℕ) : List (List ℕ) :=
  let expanded := cols.foldl (bitCarryVarStep P) carries
  let bits := rhsBitsAt rhs r
  let matched := expanded.filter fun c ↦ vecParityEq c bits
  (dedupVecs (matched.map fun c ↦ c.map (· / 2))).take P

theorem bitCarryRound_eq (cols : List (List Bool)) (rhs : List ℕ) (P : ℕ)
    (carries : List (List ℕ)) (r : ℕ) :
    bitCarryRound cols rhs P carries r =
      (dedupVecs (((cols.foldl (bitCarryVarStep P) carries).filter
        fun c ↦ vecParityEq c (rhsBitsAt rhs r)).map fun c ↦ c.map (· / 2))).take P := rfl

/-- Full LSB-to-MSB bit-carry DP over `B` bit rounds testing solvability of `A y = rhs` in
`{0, ..., 2 ^ B - 1} ^ cols.length`. -/
@[expose]
def bitCarrySolve (cols : List (List Bool)) (rhs : List ℕ) (B P : ℕ) : Bool :=
  let init := [List.replicate rhs.length 0]
  let final := (List.range B).foldl (bitCarryRound cols rhs P) init
  decide (List.replicate rhs.length 0 ∈ final)

theorem dedupVecs_mem_iff (l : List (List ℕ)) (v : List ℕ) :
    v ∈ dedupVecs l ↔ v ∈ l := by
  have hgen : ∀ (m acc : List (List ℕ)),
      v ∈ m.foldl (fun a x ↦ if decide (x ∈ a) then a else x :: a) acc ↔ v ∈ acc ∨ v ∈ m := by
    intro m; induction m with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      split_ifs with h
      · simp only [decide_eq_true_eq] at h
        constructor
        · rintro (h1 | h2)
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        · rintro (h1 | rfl | h2)
          · exact Or.inl h1
          · exact Or.inl h
          · exact Or.inr h2
      · simp only [List.mem_cons]; tauto
  unfold dedupVecs
  rw [hgen l.reverse [], List.mem_reverse]
  simp

theorem dedupVecs_nodup (l : List (List ℕ)) : (dedupVecs l).Nodup := by
  have hgen : ∀ (m acc : List (List ℕ)), acc.Nodup →
      (m.foldl (fun a x ↦ if decide (x ∈ a) then a else x :: a) acc).Nodup := by
    intro m; induction m with
    | nil => intro _ h; exact h
    | cons x xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      split_ifs with h
      · exact ih acc hacc
      · simp only [decide_eq_true_eq] at h
        exact ih (x :: acc) (List.nodup_cons.mpr ⟨h, hacc⟩)
  exact hgen l.reverse [] List.nodup_nil

private theorem vecAddBool_length {c : List ℕ} {col : List Bool} (h : col.length = c.length) :
    (vecAddBool c col).length = c.length := by
  simp [vecAddBool, h]

private theorem vecAddBool_getElem {c : List ℕ} {col : List Bool} {i : ℕ}
    (hi : i < c.length) (hcol : i < col.length) :
    (vecAddBool c col)[i]'(by simp [vecAddBool]; omega) =
      c[i] + if col[i] then 1 else 0 := by
  simp only [vecAddBool, List.getElem_zipWith]
  split_ifs <;> rfl

private theorem card_bounded_vecs_le (R M : ℕ) (l : List (List ℕ)) (hnd : l.Nodup)
    (hlen : ∀ c ∈ l, c.length = R ∧ ∀ a ∈ c, a ≤ M) :
    l.length ≤ (M + 1) ^ R := by
  let enc (c : List ℕ) : Fin R → Fin (M + 1) := fun i ↦
    if hi : i.1 < c.length then ⟨min c[i.1] M, Nat.lt_succ_of_le (min_le_right _ _)⟩
    else ⟨0, Nat.succ_pos M⟩
  have hinj : Set.InjOn enc l.toFinset := by
    intro c₁ h1 c₂ h2 heq
    obtain ⟨hl1, hb1⟩ := hlen c₁ (List.mem_toFinset.mp h1)
    obtain ⟨hl2, hb2⟩ := hlen c₂ (List.mem_toFinset.mp h2)
    refine List.ext_getElem (hl1.trans hl2.symm) fun i hi1 hi2 ↦ ?_
    have h := congrFun heq ⟨i, hl1 ▸ hi1⟩
    simp only [enc, hi1, hi2, ↓reduceDIte, Fin.mk.injEq] at h
    have ha1 := hb1 _ (List.getElem_mem hi1)
    have ha2 := hb2 _ (List.getElem_mem hi2)
    omega
  have hc := Finset.card_le_card_of_injOn enc (fun _ _ ↦ Finset.mem_univ _) hinj
  rw [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at hc
  exact hc

private theorem bitCarryVarStep_fold_spec {R P : ℕ} (cols : List (List Bool))
    (hcols : ∀ col ∈ cols, col.length = R)
    (init : List (List ℕ))
    (hinit : ∀ c ∈ init, c.length = R ∧ ∀ a ∈ c, a ≤ cols.length)
    (hP : (2 * cols.length + 1) ^ R ≤ P) :
    ∀ t ≤ cols.length,
      let cur := (cols.take t).foldl (bitCarryVarStep P) init
      (∀ c ∈ cur, c.length = R ∧ ∀ a ∈ c, a ≤ cols.length + t) ∧
      ∀ c : List ℕ, c ∈ cur ↔
        ∃ (c₀ : List ℕ) (hc₀ : c₀ ∈ init) (bits : List Bool),
          bits.length = t ∧ ∃ (hcl : c.length = R),
          ∀ (i : ℕ) (hi : i < R),
            c[i]'(hcl.symm ▸ hi) = c₀[i]'((hinit c₀ hc₀).1.symm ▸ hi) +
              ((List.range t).map fun j ↦
                if bits.getD j false && (cols.getD j []).getD i false then 1 else 0).sum := by
  intro t ht
  induction t with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    refine ⟨fun c hc ↦ hinit c hc, fun c ↦ ?_⟩
    constructor
    · intro hc
      exact ⟨c, hc, [], rfl, (hinit c hc).1, fun i hi ↦ by simp⟩
    · rintro ⟨c₀, hc₀, bits, _, hcl, hget⟩
      have heq : c = c₀ := List.ext_getElem (hcl.trans (hinit c₀ hc₀).1.symm) fun i hi1 hi2 ↦ by
        simpa using hget i (hcl ▸ hi1)
      rwa [heq]
  | succ t ih =>
    obtain ⟨hinv, hiff⟩ := ih (by omega)
    dsimp only
    rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    set cur := (cols.take t).foldl (bitCarryVarStep P) init
    set col := cols[t]'(by omega)
    have hcol_len : col.length = R := hcols col (List.getElem_mem (by omega))
    unfold bitCarryVarStep
    set raw := dedupVecs (cur.flatMap fun c ↦ [c, vecAddBool c col])
    have hraw_inv : ∀ c ∈ raw, c.length = R ∧ ∀ a ∈ c, a ≤ cols.length + (t + 1) := by
      intro c hc
      rw [dedupVecs_mem_iff, List.mem_flatMap] at hc
      obtain ⟨c', hc', hmem⟩ := hc
      obtain ⟨hcl, hcb⟩ := hinv c' hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨hcl, fun a ha ↦ (hcb a ha).trans (Nat.le_succ _)⟩
      · refine ⟨vecAddBool_length (hcol_len.trans hcl.symm) |>.trans hcl, fun a ha ↦ ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
        have hiR : i < R := by
          rw [vecAddBool_length (hcol_len.trans hcl.symm), hcl] at hi; exact hi
        rw [vecAddBool_getElem (hcl.symm ▸ hiR) (hcol_len.symm ▸ hiR)]
        have := hcb _ (List.getElem_mem (hcl.symm ▸ hiR))
        split_ifs <;> omega
    have hraw_len : raw.length ≤ P := by
      have h1 := card_bounded_vecs_le R (2 * cols.length) raw (dedupVecs_nodup _) fun c hc ↦
        ⟨(hraw_inv c hc).1, fun a ha ↦ ((hraw_inv c hc).2 a ha).trans (by omega)⟩
      exact h1.trans hP
    rw [List.take_of_length_le hraw_len]
    refine ⟨hraw_inv, fun c ↦ ?_⟩
    rw [dedupVecs_mem_iff, List.mem_flatMap]
    constructor
    · rintro ⟨c', hc', hmem⟩
      obtain ⟨c₀, hc₀, bits, hbl, hc'l, hc'g⟩ := (hiff c').mp hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨c₀, hc₀, bits ++ [false], by simp [hbl], hc'l, fun i hi ↦ ?_⟩
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have hlast : (bits ++ [false]).getD t false = false := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hbl, Nat.sub_self]
          rfl
        have hpref : ∀ j ∈ List.range t, (bits ++ [false]).getD j false = bits.getD j false := by
          intro j hj
          have hj_lt : j < t := List.mem_range.mp hj
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        rw [hlast, Bool.false_and, show (if false = true then 1 else 0) = 0 from rfl, Nat.add_zero]
        rw [hc'g i hi]
        congr 1
        exact congrArg List.sum (List.map_congr_left fun j hj ↦ by rw [hpref j hj]).symm
      · refine ⟨c₀, hc₀, bits ++ [true], by simp [hbl],
            (vecAddBool_length (hcol_len.trans hc'l.symm)).trans hc'l, fun i hi ↦ ?_⟩
        rw [vecAddBool_getElem (hc'l.symm ▸ hi) (hcol_len.symm ▸ hi), hc'g i hi,
          List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        have hlast : (bits ++ [true]).getD t false = true := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hbl, Nat.sub_self]
          rfl
        have hcol_t : cols.getD t [] = col := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : t < cols.length),
            Option.getD_some]
        have hcol_get : (cols.getD t []).getD i false = col[i]'(hcol_len.symm ▸ hi) := by
          rw [hcol_t, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcol_len.symm ▸ hi),
            Option.getD_some]
        have hpref : ∀ j ∈ List.range t, (bits ++ [true]).getD j false = bits.getD j false := by
          intro j hj
          have hj_lt : j < t := List.mem_range.mp hj
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
        rw [hlast, Bool.true_and, hcol_get, ← Nat.add_assoc]
        congr 2
        exact congrArg List.sum (List.map_congr_left fun j hj ↦ by rw [hpref j hj]).symm
    · rintro ⟨c₀, hc₀, bits, hbl, hcl, hcg⟩
      have hne : bits ≠ [] := fun h ↦ by simp [h] at hbl
      let b0 := bits.dropLast
      let bt := bits.getLast hne
      have hsplit : b0 ++ [bt] = bits := List.dropLast_append_getLast hne
      have hb0_len : b0.length = t := by simp [b0, hbl]
      let c' : List ℕ := (List.range R).map fun i ↦
        c₀.getD i 0 + ((List.range t).map fun j ↦
          if b0.getD j false && (cols.getD j []).getD i false then 1 else 0).sum
      have hc'_mem : c' ∈ cur :=
        (hiff c').mpr ⟨c₀, hc₀, b0, hb0_len, by simp [c'], fun i hi ↦ by
          simp only [c', List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem ((hinit c₀ hc₀).1.symm ▸ hi), Option.getD_some]⟩
      refine ⟨c', hc'_mem, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      have hpref : ∀ j ∈ List.range t, bits.getD j false = b0.getD j false := by
        intro j hj
        have hj_lt : j < t := List.mem_range.mp hj
        rw [← hsplit, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      have hbt_get : bits.getD t false = bt := by
        rw [← hsplit, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hb0_len,
          Nat.sub_self]; rfl
      cases hbt : bt with
      | false =>
        left
        refine List.ext_getElem (hcl.trans (by simp [c'])) fun i hi1 hi2 ↦ ?_
        have hiR : i < R := hcl ▸ hi1
        rw [hcg i hiR, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, hbt_get, hbt, Bool.false_and]
        have hc₀g : c₀.getD i 0 = c₀[i]'((hinit c₀ hc₀).1.symm ▸ hiR) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem ((hinit c₀ hc₀).1.symm ▸ hiR), Option.getD_some]
        simp only [c', List.getElem_map, List.getElem_range, hc₀g,
          Bool.false_eq_true, ↓reduceIte, add_zero]
        congr 1
        exact congrArg List.sum (List.map_congr_left fun j hj ↦ by rw [hpref j hj])
      | true =>
        right
        have hc'l : c'.length = R := by simp [c']
        refine List.ext_getElem
          (hcl.trans (by rw [vecAddBool_length (hcol_len.trans hc'l.symm), hc'l]))
          fun i hi1 hi2 ↦ ?_
        have hiR : i < R := hcl ▸ hi1
        rw [hcg i hiR, vecAddBool_getElem (hc'l.symm ▸ hiR) (hcol_len.symm ▸ hiR),
          List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, hbt_get, hbt, Bool.true_and]
        have hcol_t : cols.getD t [] = col := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : t < cols.length),
            Option.getD_some]
        have hcol_get : (cols.getD t []).getD i false = col[i]'(hcol_len.symm ▸ hiR) := by
          rw [hcol_t, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hcol_len.symm ▸ hiR),
            Option.getD_some]
        have hc₀g : c₀.getD i 0 = c₀[i]'((hinit c₀ hc₀).1.symm ▸ hiR) := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem ((hinit c₀ hc₀).1.symm ▸ hiR), Option.getD_some]
        rw [hcol_get]
        simp only [c', List.getElem_map, List.getElem_range, hc₀g, ← Nat.add_assoc]
        congr 2
        exact congrArg List.sum (List.map_congr_left fun j hj ↦ by rw [hpref j hj])

private theorem vecParityEq_iff {c : List ℕ} {rhs : List ℕ} {r : ℕ} (hl : c.length = rhs.length) :
    vecParityEq c (rhsBitsAt rhs r) = true ↔
      ∀ (i : ℕ) (hi : i < rhs.length),
        c[i]'(hl.symm ▸ hi) % 2 = (rhs[i] / 2 ^ r) % 2 := by
  unfold vecParityEq rhsBitsAt
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have hlen : (List.zipWith (fun a b ↦ decide (a % 2 = 1) == b) c
        (rhs.map fun b ↦ decide ((b / 2 ^ r) % 2 = 1))).length = rhs.length := by
      simp [hl]
    have hm := h _ (List.getElem_mem (hlen.symm ▸ hi))
    simp only [List.getElem_zipWith, List.getElem_map, id_eq, beq_iff_eq] at hm
    have h1 : c[i]'(hl.symm ▸ hi) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h2 : (rhs[i] / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hiff : c[i]'(hl.symm ▸ hi) % 2 = 1 ↔ (rhs[i] / 2 ^ r) % 2 = 1 := by
      simpa only [decide_eq_decide] using hm
    omega
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < rhs.length := by simpa [hl] using hi
    simp only [List.getElem_zipWith, List.getElem_map, id_eq, beq_iff_eq]
    rw [h i hi']

/-- Exactness of `bitCarrySolve`: in the zero-truncation regime `P ≥ (2 * cols.length + 1) ^ R`,
`bitCarrySolve cols rhs B P = true` iff there exists `y : List ℕ` of length `cols.length` with
`∀ j, y[j] < 2 ^ B` solving `A y = rhs` (assuming `∀ r, rhs[r] < 2 ^ B`). -/
theorem bitCarrySolve_eq_true_iff {cols : List (List Bool)} {rhs : List ℕ} {B P : ℕ}
    (hcols : ∀ col ∈ cols, col.length = rhs.length)
    (hrhs : ∀ b ∈ rhs, b < 2 ^ B)
    (hP : (2 * cols.length + 1) ^ rhs.length ≤ P) :
    bitCarrySolve cols rhs B P = true ↔
      ∃ y : List ℕ, y.length = cols.length ∧ (∀ a ∈ y, a < 2 ^ B) ∧
        ∀ (i : ℕ) (hi : i < rhs.length),
          ((List.range cols.length).map fun j ↦
            if (cols.getD j []).getD i false then y.getD j 0 else 0).sum = rhs[i] := by
  set R := rhs.length
  have hinv : ∀ r,
      let carries := (List.range r).foldl (bitCarryRound cols rhs P) [List.replicate R 0]
      (∀ c ∈ carries, c.length = R ∧ ∀ a ∈ c, a ≤ cols.length) ∧
      ∀ c : List ℕ, c ∈ carries ↔
        ∃ (hcl : c.length = R) (y : List ℕ), y.length = cols.length ∧ (∀ a ∈ y, a < 2 ^ r) ∧
          ∀ (i : ℕ) (hi : i < R),
            ((List.range cols.length).map fun j ↦
              if (cols.getD j []).getD i false then y.getD j 0 else 0).sum =
              rhs[i] % 2 ^ r + 2 ^ r * c[i]'(hcl.symm ▸ hi) := by
    intro r
    induction r with
    | zero =>
      simp only [List.range_zero, List.foldl_nil, pow_zero, Nat.mod_one, zero_add, one_mul]
      refine ⟨fun c hc ↦ by
        rw [List.mem_singleton.mp hc]
        exact ⟨List.length_replicate, fun a ha ↦ by
          rw [(List.mem_replicate.mp ha).2]; exact Nat.zero_le _⟩, fun c ↦ ?_⟩
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨List.length_replicate, List.replicate cols.length 0, List.length_replicate,
          fun a ha ↦ by rw [(List.mem_replicate.mp ha).2]; decide, fun i hi ↦ ?_⟩
        simp only [List.getElem_replicate]
        have hzero : ∀ l : List ℕ, (l.map fun j ↦
            if (cols.getD j []).getD i false then (List.replicate cols.length 0).getD j 0
            else 0).sum = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons j js ih =>
            simp only [List.map_cons, List.sum_cons, ih, add_zero]
            have hget0 : (List.replicate cols.length 0).getD j 0 = 0 := by
              rw [List.getD_eq_getElem?_getD]
              by_cases hj : j < cols.length
              · rw [List.getElem?_eq_getElem (by simp [hj])]; simp
              · rw [List.getElem?_eq_none (by simp; omega)]; rfl
            rw [hget0]; simp
        exact hzero _
      · rintro ⟨hcl, y, hyl, hy0, hsum⟩
        refine List.ext_getElem (hcl.trans List.length_replicate.symm) fun i hi1 _ ↦ ?_
        have hiR : i < R := hcl ▸ hi1
        rw [List.getElem_replicate, ← hsum i hiR]
        have hzero : ∀ l : List ℕ, (l.map fun j ↦
            if (cols.getD j []).getD i false then y.getD j 0 else 0).sum = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons j js ih =>
            simp only [List.map_cons, List.sum_cons, ih, add_zero]
            have hget0 : y.getD j 0 = 0 := by
              rw [List.getD_eq_getElem?_getD]
              by_cases hj : j < y.length
              · rw [List.getElem?_eq_getElem hj, Option.getD_some]
                have := hy0 y[j] (List.getElem_mem hj); omega
              · rw [List.getElem?_eq_none (by omega)]; rfl
            rw [hget0]; simp
        exact hzero _
    | succ r ih =>
      obtain ⟨hprev_inv, hprev_iff⟩ := ih
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set prev := (List.range r).foldl (bitCarryRound cols rhs P) [List.replicate R 0]
      unfold bitCarryRound
      obtain ⟨hexp_inv, hexp_iff⟩ := bitCarryVarStep_fold_spec cols hcols prev hprev_inv hP
        cols.length le_rfl
      rw [List.take_length] at hexp_inv hexp_iff
      set expanded := cols.foldl (bitCarryVarStep P) prev
      set matched := expanded.filter fun c ↦ vecParityEq c (rhsBitsAt rhs r)
      set nextRaw := dedupVecs (matched.map fun c ↦ c.map (· / 2))
      have hnext_inv : ∀ c ∈ nextRaw, c.length = R ∧ ∀ a ∈ c, a ≤ cols.length := by
        intro c hc
        rw [dedupVecs_mem_iff, List.mem_map] at hc
        obtain ⟨s, hs, rfl⟩ := hc
        obtain ⟨hsl, hsb⟩ := hexp_inv s (List.mem_of_mem_filter hs)
        refine ⟨by simp [hsl], fun a ha ↦ ?_⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        have := hsb b hb; omega
      have hnext_len : nextRaw.length ≤ P := by
        have h1 := card_bounded_vecs_le R (2 * cols.length) nextRaw (dedupVecs_nodup _) fun c hc ↦
          ⟨(hnext_inv c hc).1, fun a ha ↦ ((hnext_inv c hc).2 a ha).trans (by omega)⟩
        exact h1.trans hP
      rw [List.take_of_length_le hnext_len]
      refine ⟨hnext_inv, fun c ↦ ?_⟩
      rw [dedupVecs_mem_iff, List.mem_map]
      constructor
      · rintro ⟨s, hs, rfl⟩
        obtain ⟨hs_exp, hs_par⟩ := List.mem_filter.mp hs
        obtain ⟨hsl, _⟩ := hexp_inv s hs_exp
        have hpar := (vecParityEq_iff hsl).mp hs_par
        obtain ⟨c₀, hc₀, bits, hbl, _, hs_get⟩ := (hexp_iff s).mp hs_exp
        obtain ⟨hc₀l, y₀, hy₀l, hy₀b, hy₀_sum⟩ := (hprev_iff c₀).mp hc₀
        let y : List ℕ := (List.range cols.length).map fun j ↦
          y₀.getD j 0 + if bits.getD j false then 2 ^ r else 0
        have hyl_y : y.length = cols.length := by simp [y]
        refine ⟨by simp [hsl], y, hyl_y, fun a ha ↦ ?_, fun i hi ↦ ?_⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
          have hj_lt : j < cols.length := List.mem_range.mp hj
          have hyj : y₀.getD j 0 < 2 ^ r := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hy₀l.symm ▸ hj_lt),
              Option.getD_some]
            exact hy₀b _ (List.getElem_mem _)
          rw [pow_succ']
          split_ifs <;> omega
        · have hsplit_sum : ((List.range cols.length).map fun j ↦
              if (cols.getD j []).getD i false then y.getD j 0 else 0).sum =
              ((List.range cols.length).map fun j ↦
                if (cols.getD j []).getD i false then y₀.getD j 0 else 0).sum +
              2 ^ r * ((List.range cols.length).map fun j ↦
                if bits.getD j false && (cols.getD j []).getD i false then 1 else 0).sum := by
            have hmul_sum : ∀ l : List ℕ, (∀ j ∈ l, j < cols.length) →
                (l.map fun j ↦ if (cols.getD j []).getD i false then y.getD j 0 else 0).sum =
                (l.map fun j ↦ if (cols.getD j []).getD i false then y₀.getD j 0 else 0).sum +
                2 ^ r * (l.map fun j ↦
                  if bits.getD j false && (cols.getD j []).getD i false then 1 else 0).sum := by
              intro l; induction l with
              | nil => intro _; simp
              | cons j js ih_l =>
                intro hlt
                have hj := hlt j List.mem_cons_self
                have hyj_eq :
                    y.getD j 0 = y₀.getD j 0 + if bits.getD j false then 2 ^ r else 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hyl_y.symm ▸ hj),
                    Option.getD_some]
                  simp only [y, List.getElem_map, List.getElem_range]
                simp only [List.map_cons, List.sum_cons, hyj_eq,
                  ih_l (fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu))]
                cases (cols.getD j []).getD i false <;> cases bits.getD j false <;> simp <;> ring
            exact hmul_sum (List.range cols.length) fun j hj ↦ List.mem_range.mp hj
          rw [hsplit_sum, hy₀_sum i hi, List.getElem_map]
          have hsi := hs_get i hi
          have hpi := hpar i hi
          have hdiv_mod :
              rhs[i] % 2 ^ (r + 1) = rhs[i] % 2 ^ r + 2 ^ r * ((rhs[i] / 2 ^ r) % 2) := by
            have h1 := Nat.div_add_mod (rhs[i] / 2 ^ r) 2
            have h2 := Nat.div_add_mod rhs[i] (2 ^ r)
            have h3 : rhs[i] / 2 ^ (r + 1) = rhs[i] / 2 ^ r / 2 := by
              rw [pow_succ, Nat.div_div_eq_div_mul]
            have h4 := Nat.div_add_mod rhs[i] (2 ^ (r + 1))
            have hm := congrArg (2 ^ r * ·) h1
            rw [h3] at h4
            rw [pow_succ] at h4 ⊢
            linarith
          have hsdm := Nat.div_add_mod (s[i]'(hsl.symm ▸ hi)) 2
          have hmul : 2 ^ r * s[i]'(hsl.symm ▸ hi) =
              2 ^ r * (2 * (s[i]'(hsl.symm ▸ hi) / 2) + s[i]'(hsl.symm ▸ hi) % 2) :=
            congrArg (2 ^ r * ·) hsdm.symm
          rw [hpi] at hmul
          have hmul' := (congrArg (2 ^ r * ·) hsi).symm.trans hmul
          rw [hdiv_mod, pow_succ]
          linarith
      · rintro ⟨hcl, y, hyl, hyb, hsum⟩
        let y₀ : List ℕ := y.map (· % 2 ^ r)
        let bits : List Bool := y.map fun a ↦ decide ((a / 2 ^ r) % 2 = 1)
        let c₀ : List ℕ := (List.range R).map fun i ↦
          (((List.range cols.length).map fun j ↦
            if (cols.getD j []).getD i false then y₀.getD j 0 else 0).sum -
              rhs.getD i 0 % 2 ^ r) / 2 ^ r
        have hy₀_len : y₀.length = y.length := List.length_map _
        have hbits_len : bits.length = y.length := List.length_map _
        have hc₀_len : c₀.length = R := by simp [c₀]
        have hy_decomp : ∀ j < cols.length,
            y.getD j 0 = y₀.getD j 0 + if bits.getD j false then 2 ^ r else 0 := by
          intro j hj
          have hjy : j < y.length := hyl.symm ▸ hj
          have hyj_lt : y[j]'hjy < 2 ^ (r + 1) := hyb _ (List.getElem_mem hjy)
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hjy, List.getElem?_eq_getElem (hy₀_len.symm ▸ hjy),
            List.getElem?_eq_getElem (hbits_len.symm ▸ hjy), Option.getD_some, Option.getD_some,
            Option.getD_some]
          simp only [y₀, bits, List.getElem_map]
          have hdm := Nat.div_add_mod (y[j]'hjy) (2 ^ r)
          have hq_lt : y[j]'hjy / 2 ^ r < 2 := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← pow_succ']; exact hyj_lt
          have hq_mod : y[j]'hjy / 2 ^ r % 2 = y[j]'hjy / 2 ^ r := Nat.mod_eq_of_lt hq_lt
          rw [hq_mod]
          split_ifs with h1
          · simp only [decide_eq_true_eq] at h1
            rw [h1, mul_one] at hdm; omega
          · simp only [decide_eq_true_eq] at h1
            have h0 : y[j]'hjy / 2 ^ r = 0 := by omega
            rw [h0, mul_zero, zero_add] at hdm; omega
        have hsum_split : ∀ (i : ℕ) (hi : i < R),
            ((List.range cols.length).map fun j ↦
              if (cols.getD j []).getD i false then y.getD j 0 else 0).sum =
            ((List.range cols.length).map fun j ↦
              if (cols.getD j []).getD i false then y₀.getD j 0 else 0).sum +
            2 ^ r * ((List.range cols.length).map fun j ↦
              if bits.getD j false && (cols.getD j []).getD i false then 1 else 0).sum := by
          intro i hi
          have hmul_sum : ∀ l : List ℕ, (∀ j ∈ l, j < cols.length) →
              (l.map fun j ↦ if (cols.getD j []).getD i false then y.getD j 0 else 0).sum =
              (l.map fun j ↦ if (cols.getD j []).getD i false then y₀.getD j 0 else 0).sum +
              2 ^ r * (l.map fun j ↦
                if bits.getD j false && (cols.getD j []).getD i false then 1 else 0).sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons j js ih_l =>
              intro hlt
              have hj := hlt j List.mem_cons_self
              simp only [List.map_cons, List.sum_cons, hy_decomp j hj,
                ih_l (fun u hu ↦ hlt u (List.mem_cons_of_mem _ hu))]
              cases (cols.getD j []).getD i false <;> cases bits.getD j false <;> simp <;> ring
          exact hmul_sum (List.range cols.length) fun j hj ↦ List.mem_range.mp hj
        have hc₀_eq : ∀ (i : ℕ) (hi : i < R),
            ((List.range cols.length).map fun j ↦
              if (cols.getD j []).getD i false then y₀.getD j 0 else 0).sum =
              rhs[i] % 2 ^ r + 2 ^ r * c₀[i]'(hc₀_len.symm ▸ hi) := by
          intro i hi
          set S₀ := ((List.range cols.length).map fun j ↦
            if (cols.getD j []).getD i false then y₀.getD j 0 else 0).sum
          set Bsum := ((List.range cols.length).map fun j ↦
            if bits.getD j false && (cols.getD j []).getD i false then 1 else 0).sum
          have htot := hsum i hi
          rw [hsum_split i hi] at htot
          have hmod_eq : S₀ % 2 ^ r = rhs[i] % 2 ^ r := by
            have h1 : (S₀ + 2 ^ r * Bsum) % 2 ^ r = S₀ % 2 ^ r := by
              rw [Nat.add_mul_mod_self_left]
            have h2 : (rhs[i] % 2 ^ (r + 1) + 2 ^ (r + 1) * c[i]'(hcl.symm ▸ hi)) % 2 ^ r =
                rhs[i] % 2 ^ r := by
              rw [pow_succ, Nat.mul_assoc, Nat.add_mul_mod_self_left,
                Nat.mod_mod_of_dvd rhs[i] ⟨2, rfl⟩]
            rw [← h1, htot, h2]
          have hdm := Nat.div_add_mod S₀ (2 ^ r)
          have hsub_div : (S₀ - rhs[i] % 2 ^ r) / 2 ^ r = S₀ / 2 ^ r := by
            rw [← hmod_eq]
            have : S₀ - S₀ % 2 ^ r = 2 ^ r * (S₀ / 2 ^ r) := by omega
            rw [this, Nat.mul_div_cancel_left _ (Nat.two_pow_pos r)]
          have hrhs_g : rhs.getD i 0 = rhs[i] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          simp only [c₀, List.getElem_map, List.getElem_range]
          rw [hrhs_g, hsub_div]; omega
        have hc₀_mem : c₀ ∈ prev := (hprev_iff c₀).mpr ⟨hc₀_len, y₀, by simp [y₀, hyl],
          fun a ha ↦ by
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
            exact Nat.mod_lt b (Nat.two_pow_pos r), hc₀_eq⟩
        let s : List ℕ := (List.range R).map fun i ↦
          c₀.getD i 0 + ((List.range cols.length).map fun j ↦
            if bits.getD j false && (cols.getD j []).getD i false then 1 else 0).sum
        have hs_len : s.length = R := by simp [s]
        have hs_mem : s ∈ expanded := (hexp_iff s).mpr ⟨c₀, hc₀_mem, bits, by simp [bits, hyl],
          hs_len, fun i hi ↦ by
            simp only [s, List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hc₀_len.symm ▸ hi),
              Option.getD_some]⟩
        have hs_val : ∀ (i : ℕ) (hi : i < R),
            s[i]'(hs_len.symm ▸ hi) = (rhs[i] / 2 ^ r) % 2 + 2 * c[i]'(hcl.symm ▸ hi) := by
          intro i hi
          have htot := hsum i hi
          rw [hsum_split i hi, hc₀_eq i hi] at htot
          have hdiv_mod :
              rhs[i] % 2 ^ (r + 1) = rhs[i] % 2 ^ r + 2 ^ r * ((rhs[i] / 2 ^ r) % 2) := by
            have h1 := Nat.div_add_mod (rhs[i] / 2 ^ r) 2
            have h2 := Nat.div_add_mod rhs[i] (2 ^ r)
            have h3 : rhs[i] / 2 ^ (r + 1) = rhs[i] / 2 ^ r / 2 := by
              rw [pow_succ, Nat.div_div_eq_div_mul]
            have h4 := Nat.div_add_mod rhs[i] (2 ^ (r + 1))
            have hm := congrArg (2 ^ r * ·) h1
            rw [h3] at h4
            rw [pow_succ] at h4 ⊢
            linarith
          have hsi : s[i]'(hs_len.symm ▸ hi) = c₀[i]'(hc₀_len.symm ▸ hi) +
              ((List.range cols.length).map fun j ↦
                if bits.getD j false && (cols.getD j []).getD i false then 1 else 0).sum := by
            simp only [s, List.getElem_map, List.getElem_range]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hc₀_len.symm ▸ hi),
              Option.getD_some]
          rw [hdiv_mod, pow_succ] at htot
          have hmul_eq : 2 ^ r * s[i]'(hs_len.symm ▸ hi) =
              2 ^ r * ((rhs[i] / 2 ^ r) % 2 + 2 * c[i]'(hcl.symm ▸ hi)) := by
            rw [hsi]; linarith
          exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos r) hmul_eq
        refine ⟨s, List.mem_filter.mpr ⟨hs_mem,
          (vecParityEq_iff hs_len).mpr fun i hi ↦ ?_⟩, ?_⟩
        · rw [hs_val i hi, Nat.add_mul_mod_self_left, Nat.mod_mod]
        · refine List.ext_getElem (by simp [s, hcl]) fun i hi1 hi2 ↦ ?_
          have hiR : i < R := hcl ▸ hi2
          rw [List.getElem_map, hs_val i hiR]
          have hlt2 : (rhs[i] / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
          omega
  unfold bitCarrySolve
  rw [decide_eq_true_eq]
  change List.replicate R 0 ∈
    (List.range B).foldl (bitCarryRound cols rhs P) [List.replicate R 0] ↔ _
  rw [(hinv B).2]
  constructor
  · rintro ⟨_, y, hyl, hyb, hsum⟩
    refine ⟨y, hyl, hyb, fun i hi ↦ ?_⟩
    have h1 := hsum i hi
    rw [List.getElem_replicate, mul_zero, add_zero,
      Nat.mod_eq_of_lt (hrhs rhs[i] (List.getElem_mem hi))] at h1
    exact h1
  · rintro ⟨y, hyl, hyb, hsum⟩
    refine ⟨List.length_replicate, y, hyl, hyb, fun i hi ↦ ?_⟩
    rw [List.getElem_replicate, mul_zero, add_zero,
      Nat.mod_eq_of_lt (hrhs rhs[i] (List.getElem_mem hi))]
    exact hsum i hi

end Papers.arxiv_2604_15274
