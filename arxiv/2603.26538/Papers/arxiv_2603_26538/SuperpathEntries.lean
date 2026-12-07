module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Vogl, Markus Siegle, "Finding
   Minimal Clusters in st-DAGs", arXiv:2603.26538, https://arxiv.org/abs/2603.26538. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Papers.arxiv_2603_26538.VertexPaths

import Mathlib.Tactic.Ring

/-!
# Section 4.3: Separator-Annotated Lists and Pointer Index Construction

This module defines the Section 4.3 data structures (`PathsEntry`, `SuperpathIndex`), horizontal
separator scanning (`scanBlock`, `scanBlockTimed`), and timed topological construction
(`computeSuperpathIndexTimed`) for `arXiv:2603.26538` (`main.tex:523-648`). Correctness,
worst-case `O(N · 2^N)` build complexity, and superpath deletion (`deleteSuperpathsTimed`) are
proved in `Papers.arxiv_2603_26538.Superpaths`.
-/

public section

namespace Papers.arxiv_2603_26538

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.DFS

/-! ### Pointer and separator entries (`main.tex:527-536`) -/

/-- Entry in an annotated `PathsTo[v]` list (`main.tex:527-534`): either a vertex-path node
`.path p` or a sublist separator `.sep n` (`|_{n}`). -/
inductive PathsEntry (W : Type*)
  | path (p : List W)
  | sep (n : ℕ)
  deriving DecidableEq

/-- Full Section 4.3 pointer/separator index built during Algorithm 5 (`main.tex:527-536`). -/
structure SuperpathIndex (W : Type*) where
  /-- Plain vertex-path lists `PathsTo[v]`. -/
  pathsTo : W → List (List W)
  /-- Separator-annotated `PathsTo[v]` lists. -/
  lists : W → List (PathsEntry W)
  /-- Downward pointers from a path `p` in `PathsTo[u]` to `p ++ [v]` in `PathsTo[v]`. -/
  downPtrs : List W → List (List W)
  /-- Direct pointer from each path `p` to the tail of `lists (p.getLast)` starting at `p`. -/
  suffixMap : List W → List (PathsEntry W)

section Entries

variable {W : Type*}

/-- Extract the underlying list of paths from a `List (PathsEntry W)`. -/
def entriesPaths : List (PathsEntry W) → List (List W)
  | [] => []
  | .path p :: rest => p :: entriesPaths rest
  | .sep _ :: rest => entriesPaths rest

@[simp]
theorem entriesPaths_nil : entriesPaths ([] : List (PathsEntry W)) = [] := by rw [entriesPaths]

@[simp]
theorem entriesPaths_cons_path (p : List W) (rest : List (PathsEntry W)) :
    entriesPaths (.path p :: rest) = p :: entriesPaths rest := by rw [entriesPaths]

@[simp]
theorem entriesPaths_cons_sep (n : ℕ) (rest : List (PathsEntry W)) :
    entriesPaths (.sep n :: rest) = entriesPaths rest := by rw [entriesPaths]

theorem entriesPaths_append (l₁ l₂ : List (PathsEntry W)) :
    entriesPaths (l₁ ++ l₂) = entriesPaths l₁ ++ entriesPaths l₂ := by
  induction l₁ with
  | nil => simp
  | cons x _ ih => cases x <;> simp [ih]

theorem mem_entriesPaths_iff_mem_path {p : List W} {l : List (PathsEntry W)} :
    p ∈ entriesPaths l ↔ .path p ∈ l := by
  induction l with
  | nil => simp
  | cons x _ ih => cases x <;> simp [ih]

/-- Predicate testing whether a `PathsEntry` is a separator. -/
def isSepEntry : PathsEntry W → Bool
  | .path _ => false
  | .sep _ => true

/-- Operation cost of processing one `PathsEntry` during edge extension. -/
def entryExtendCost : PathsEntry W → ℕ
  | .path p => p.length
  | .sep _ => 1

/-- Extend a single `PathsEntry` along edge `(_ → v)` (`main.tex:528-532`). -/
def extendEntry (v : W) : PathsEntry W → PathsEntry W
  | .path p => .path (p ++ [v])
  | .sep n => .sep (n + 1)

theorem entriesPaths_map_extendEntry (v : W) (l : List (PathsEntry W)) :
    entriesPaths (l.map (extendEntry v)) = (entriesPaths l).map (fun p ↦ p ++ [v]) := by
  induction l with
  | nil => simp
  | cons x _ ih => cases x <;> simp [extendEntry, ih]

/-- List starts with a `.path` entry. -/
def StartsWithPath : List (PathsEntry W) → Prop
  | .path _ :: _ => True
  | _ => False

/-- List ends with a `.path` entry. -/
def EndsWithPath : List (PathsEntry W) → Prop
  | [] => False
  | [.path _] => True
  | [.sep _] => False
  | _ :: x :: xs => EndsWithPath (x :: xs)

/-- List contains no two adjacent `.sep` entries. -/
def NoAdjSeps : List (PathsEntry W) → Prop
  | [] => True
  | [_] => True
  | .sep _ :: .sep _ :: _ => False
  | .path _ :: x :: xs => NoAdjSeps (x :: xs)
  | .sep _ :: .path p :: xs => NoAdjSeps (.path p :: xs)

/-- Structural validity of an annotated `PathsTo` list: starts and ends with `.path`
and has no two consecutive separators. -/
structure ValidEntryList (l : List (PathsEntry W)) : Prop where
  starts : StartsWithPath l
  ends : EndsWithPath l
  noAdj : NoAdjSeps l

theorem endsWithPath_cons_cons (x y : PathsEntry W) (zs : List (PathsEntry W)) :
    EndsWithPath (x :: y :: zs) ↔ EndsWithPath (y :: zs) := by
  cases x <;> cases y <;> simp [EndsWithPath]

theorem noAdjSeps_tail {x : PathsEntry W} {xs : List (PathsEntry W)}
    (h : NoAdjSeps (x :: xs)) : NoAdjSeps xs := by
  cases x with
  | path _ => cases xs with | nil => trivial | cons _ _ => simpa [NoAdjSeps] using h
  | sep _ =>
    cases xs with
    | nil => trivial
    | cons y _ =>
      cases y with
      | path _ => simpa [NoAdjSeps] using h
      | sep _ => simp [NoAdjSeps] at h

theorem noAdjSeps_of_append_right {l₁ l₂ : List (PathsEntry W)}
    (h : NoAdjSeps (l₁ ++ l₂)) : NoAdjSeps l₂ := by
  induction l₁ with
  | nil => exact h
  | cons _ _ ih => exact ih (noAdjSeps_tail h)

theorem startsWithPath_append {l₁ l₂ : List (PathsEntry W)} (h₁ : StartsWithPath l₁) :
    StartsWithPath (l₁ ++ l₂) := by
  cases l₁ with
  | nil => simp [StartsWithPath] at h₁
  | cons x _ => cases x <;> simp_all [StartsWithPath]

theorem endsWithPath_append {l₁ l₂ : List (PathsEntry W)} (h₂ : EndsWithPath l₂) :
    EndsWithPath (l₁ ++ l₂) := by
  induction l₁ with
  | nil => exact h₂
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => simp [EndsWithPath] at h₂
      | cons y ys => exact (endsWithPath_cons_cons x y ys).2 h₂
    | cons y ys => exact (endsWithPath_cons_cons x y (ys ++ l₂)).2 ih

theorem noAdjSeps_append_sep_cons {l₁ l₂ : List (PathsEntry W)} {n : ℕ}
    (h1e : EndsWithPath l₁) (h1n : NoAdjSeps l₁)
    (h2s : StartsWithPath l₂) (h2n : NoAdjSeps l₂) :
    NoAdjSeps (l₁ ++ .sep n :: l₂) := by
  induction l₁ with
  | nil => simp [EndsWithPath] at h1e
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x with
      | path _ => cases l₂ with
        | nil => simp [StartsWithPath] at h2s
        | cons y _ => cases y with
          | path _ => simpa [NoAdjSeps] using h2n
          | sep _ => simp [StartsWithPath] at h2s
      | sep _ => simp [EndsWithPath] at h1e
    | cons y _ =>
      rw [endsWithPath_cons_cons] at h1e
      have ih' := ih h1e (noAdjSeps_tail h1n)
      cases x with
      | path _ => simpa [NoAdjSeps] using ih'
      | sep _ => cases y with
        | path _ => simpa [NoAdjSeps] using ih'
        | sep _ => simp [NoAdjSeps] at h1n

theorem validEntryList_singleton (p : List W) : ValidEntryList [.path p] :=
  ⟨trivial, trivial, trivial⟩

theorem validEntryList_map_extendEntry (v : W) {l : List (PathsEntry W)} (hl : ValidEntryList l) :
    ValidEntryList (l.map (extendEntry v)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hs := hl.starts
    cases l with
    | nil => exact False.elim hs
    | cons x _ => cases x <;> simp_all [StartsWithPath, extendEntry]
  · have he := hl.ends; have hn := hl.noAdj
    clear hl
    induction l with
    | nil => exact False.elim he
    | cons x xs ih =>
      cases xs with
      | nil => cases x <;> simp_all [EndsWithPath, extendEntry]
      | cons _ _ =>
        rw [endsWithPath_cons_cons] at he
        have ih' := ih he (noAdjSeps_tail hn)
        rw [List.map_cons, List.map_cons, endsWithPath_cons_cons]
        exact ih'
  · have hn := hl.noAdj
    clear hl
    induction l with
    | nil => exact trivial
    | cons x xs ih =>
      cases xs with
      | nil => cases x <;> simp [NoAdjSeps, extendEntry]
      | cons y _ =>
        have ih' := ih (noAdjSeps_tail hn)
        cases x <;> cases y <;> simp_all [extendEntry, NoAdjSeps]

theorem validEntryList_append_sep {l₁ l₂ : List (PathsEntry W)} {n : ℕ}
    (h₁ : ValidEntryList l₁) (h₂ : ValidEntryList l₂) :
    ValidEntryList (l₁ ++ .sep n :: l₂) :=
  ⟨startsWithPath_append h₁.starts,
   endsWithPath_append (by cases l₂ with
     | nil => exact False.elim h₂.ends
     | cons _ _ => rw [endsWithPath_cons_cons]; exact h₂.ends),
   noAdjSeps_append_sep_cons h₁.ends h₁.noAdj h₂.starts h₂.noAdj⟩

/-- Number of separators in a valid entry list is strictly less than the number of paths. -/
theorem countP_isSep_succ_le_entriesPaths_length :
    ∀ {l : List (PathsEntry W)}, ValidEntryList l →
      l.countP isSepEntry + 1 ≤ (entriesPaths l).length
  | [], hl => False.elim hl.starts
  | .sep _ :: _, hl => False.elim hl.starts
  | [.path _], _ => by simp [isSepEntry]
  | .path _ :: .path p :: xs, hl => by
    have hsub := countP_isSep_succ_le_entriesPaths_length
      (⟨trivial, (endsWithPath_cons_cons _ _ _).1 hl.ends, noAdjSeps_tail hl.noAdj⟩ :
        ValidEntryList (.path p :: xs))
    simp only [List.countP_cons, isSepEntry, Bool.false_eq_true, ↓reduceIte, add_zero,
      entriesPaths_cons_path, List.length_cons] at hsub ⊢
    omega
  | [.path _, .sep _], hl => False.elim ((endsWithPath_cons_cons _ _ _).1 hl.ends)
  | .path _ :: .sep _ :: .sep _ :: _, hl => False.elim (noAdjSeps_tail hl.noAdj)
  | .path _ :: .sep _ :: .path p :: xs, hl => by
    have he : EndsWithPath (.path p :: xs) :=
      (endsWithPath_cons_cons _ _ _).1 ((endsWithPath_cons_cons _ _ _).1 hl.ends)
    have hn : NoAdjSeps (.path p :: xs) := noAdjSeps_tail (noAdjSeps_tail hl.noAdj)
    have hsub := countP_isSep_succ_le_entriesPaths_length
      (⟨trivial, he, hn⟩ : ValidEntryList (.path p :: xs))
    simp only [List.countP_cons, isSepEntry, Bool.false_eq_true, ↓reduceIte,
      add_zero, entriesPaths_cons_path, entriesPaths_cons_sep, List.length_cons] at hsub ⊢
    omega

theorem sum_entryExtendCost_eq {l : List (PathsEntry W)} :
    (l.map entryExtendCost).sum =
      l.countP isSepEntry + ((entriesPaths l).map List.length).sum := by
  induction l with
  | nil => simp
  | cons x _ ih =>
    cases x with
    | path _ =>
      simp only [List.map_cons, entryExtendCost, List.sum_cons, List.countP_cons, isSepEntry,
        Bool.false_eq_true, ↓reduceIte, add_zero, entriesPaths_cons_path, ih]
      omega
    | sep _ =>
      simp only [List.map_cons, entryExtendCost, List.sum_cons, List.countP_cons, isSepEntry,
        ↓reduceIte, entriesPaths_cons_sep, ih]
      omega

theorem length_eq_countP_add_entriesPaths (l : List (PathsEntry W)) :
    l.length = l.countP isSepEntry + (entriesPaths l).length := by
  induction l with
  | nil => simp
  | cons x _ ih =>
    cases x with
    | path _ =>
      simp only [List.length_cons, List.countP_cons, isSepEntry, Bool.false_eq_true,
        ↓reduceIte, add_zero, entriesPaths_cons_path, ih]
      omega
    | sep _ =>
      simp only [List.length_cons, List.countP_cons, isSepEntry, ↓reduceIte,
        entriesPaths_cons_sep, ih]
      omega

/-! ### Horizontal separator scan (`main.tex:532-536`) -/

/-- Scan horizontally from a `.path p` suffix in `PathsTo[v]`, collecting all `.path q`
until hitting a separator `.sep n` with `n < pLen` (`main.tex:533-535`). -/
def scanBlock (pLen : ℕ) : List (PathsEntry W) → List (List W)
  | [] => []
  | .path q :: rest => q :: scanBlock pLen rest
  | .sep n :: rest => if n < pLen then [] else scanBlock pLen rest

/-- Timed horizontal scan charging `1` tick per entry visited. -/
def scanBlockTimed (pLen : ℕ) : List (PathsEntry W) → TimeM ℕ (List (List W))
  | [] => pure []
  | .path q :: rest => do
    TimeM.tick 1
    let tl ← scanBlockTimed pLen rest
    pure (q :: tl)
  | .sep n :: rest => do
    TimeM.tick 1
    if n < pLen then pure [] else scanBlockTimed pLen rest

theorem scanBlockTimed_ret (pLen : ℕ) (l : List (PathsEntry W)) :
    (scanBlockTimed pLen l).ret = scanBlock pLen l := by
  induction l with
  | nil => simp [scanBlockTimed, scanBlock]
  | cons x _ ih =>
    cases x with
    | path _ => simp [scanBlockTimed, scanBlock, ih]
    | sep _ => unfold scanBlockTimed scanBlock; split_ifs <;> simp [ih]

theorem scanBlockTimed_time_le {pLen : ℕ} :
    ∀ {l : List (PathsEntry W)}, NoAdjSeps l →
      (scanBlockTimed pLen l).time ≤ 2 * (scanBlock pLen l).length + 1
  | [], _ => by simp [scanBlockTimed, scanBlock]
  | .path _ :: rest, hn => by
    have ih := scanBlockTimed_time_le (pLen := pLen) (noAdjSeps_tail hn)
    simp only [scanBlockTimed, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
      scanBlock, List.length_cons]
    omega
  | .sep n :: rest, hn => by
    unfold scanBlockTimed scanBlock
    split_ifs with hlt
    · simp
    · cases rest with
      | nil => simp [scanBlockTimed, scanBlock]
      | cons y _ =>
        cases y with
        | sep _ => simp [NoAdjSeps] at hn
        | path _ =>
          have ih := scanBlockTimed_time_le (pLen := pLen) (noAdjSeps_tail (noAdjSeps_tail hn))
          simp only [scanBlockTimed, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
            scanBlock, List.length_cons] at ih ⊢
          omega

theorem scanBlock_map_extendEntry (pLen : ℕ) (v : W) (l : List (PathsEntry W)) :
    scanBlock (pLen + 1) (l.map (extendEntry v)) =
      (scanBlock pLen l).map (fun q ↦ q ++ [v]) := by
  induction l with
  | nil => simp [scanBlock]
  | cons x _ ih =>
    cases x with
    | path _ => simp [extendEntry, scanBlock, ih]
    | sep n =>
      simp only [List.map_cons, extendEntry, scanBlock]
      have hlt : n + 1 < pLen + 1 ↔ n < pLen := Nat.succ_lt_succ_iff
      by_cases h : n < pLen <;> simp [hlt, h, ih]

theorem scanBlock_eq_entriesPaths_of_all_le {pLen : ℕ} {l : List (PathsEntry W)}
    (hseps : ∀ n, .sep n ∈ l → pLen ≤ n) :
    scanBlock pLen l = entriesPaths l := by
  induction l with
  | nil => simp [scanBlock]
  | cons x _ ih =>
    cases x with
    | path _ => simp [scanBlock, ih (fun n hn ↦ hseps n (List.mem_cons_of_mem _ hn))]
    | sep n =>
      have hn : pLen ≤ n := hseps n List.mem_cons_self
      have hnot : ¬ n < pLen := by omega
      simp [scanBlock, hnot, ih (fun m hm ↦ hseps m (List.mem_cons_of_mem _ hm))]

theorem scanBlock_append_sep_of_lt {pLen n : ℕ} (hlt : n < pLen)
    (l₁ l₂ : List (PathsEntry W)) :
    scanBlock pLen (l₁ ++ .sep n :: l₂) = scanBlock pLen l₁ := by
  induction l₁ with
  | nil => simp [scanBlock, hlt]
  | cons x _ ih =>
    cases x with
    | path _ => simp [scanBlock, ih]
    | sep _ => simp only [List.cons_append, scanBlock]; split_ifs <;> simp_all

theorem mem_scanBlock_mem_entriesPaths (pLen : ℕ) :
    ∀ (zs : List (PathsEntry W)) (z : List W), z ∈ scanBlock pLen zs → z ∈ entriesPaths zs
  | [], _, h => by simp [scanBlock] at h
  | .path _ :: zs, z, h => by
    simp only [scanBlock, List.mem_cons] at h
    rcases h with rfl | hz
    · simp
    · exact List.mem_cons_of_mem _ (mem_scanBlock_mem_entriesPaths pLen zs z hz)
  | .sep _ :: zs, z, h => by
    simp only [scanBlock] at h
    split_ifs at h
    · simp at h
    · exact mem_scanBlock_mem_entriesPaths pLen zs z h

theorem nodup_scanBlock_of_nodup_entriesPaths (pLen : ℕ) :
    ∀ (l : List (PathsEntry W)), (entriesPaths l).Nodup → (scanBlock pLen l).Nodup
  | [], _ => by simp [scanBlock]
  | .path _ :: xs, hnd => by
    rw [entriesPaths_cons_path, List.nodup_cons] at hnd
    simp only [scanBlock, List.nodup_cons]
    exact ⟨fun ha ↦ hnd.1 (mem_scanBlock_mem_entriesPaths pLen xs _ ha),
      nodup_scanBlock_of_nodup_entriesPaths pLen xs hnd.2⟩
  | .sep _ :: xs, hnd => by
    simp only [scanBlock]
    split_ifs
    · exact List.nodup_nil
    · exact nodup_scanBlock_of_nodup_entriesPaths pLen xs hnd

/-- Invariant: scanning right from any `.path p` in `l` up to the first separator `< p.length`
returns exactly the paths `q ∈ entriesPaths l` having `p` as a suffix (`p <:+ q`). -/
def SuffixScanExact (l : List (PathsEntry W)) : Prop :=
  ∀ (pref suf : List (PathsEntry W)) (p : List W),
    l = pref ++ .path p :: suf →
    ∀ q, q ∈ scanBlock p.length (.path p :: suf) ↔ q ∈ entriesPaths l ∧ p <:+ q

theorem mem_scanBlock_of_suffixScanExact {l pref suf : List (PathsEntry W)} {p : List W}
    (h : SuffixScanExact l) (heq : l = pref ++ .path p :: suf) (q : List W) :
    q ∈ scanBlock p.length (.path p :: suf) ↔ q ∈ entriesPaths l ∧ p <:+ q :=
  h pref suf p heq q

theorem suffixScanExact_singleton (p : List W) : SuffixScanExact [.path p] := by
  intro pref suf p' heq q
  cases pref with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, PathsEntry.path.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    simp only [scanBlock, List.mem_singleton, entriesPaths_cons_path, entriesPaths_nil]
    exact ⟨by rintro rfl; exact ⟨rfl, List.suffix_rfl⟩, by rintro ⟨rfl, _⟩; rfl⟩
  | cons _ xs => cases xs <;> simp_all

theorem suffixScanExact_map_extendEntry (v : W) {l : List (PathsEntry W)}
    (hsuf : SuffixScanExact l) :
    SuffixScanExact (l.map (extendEntry v)) := by
  intro pref' suf' p' heq q'
  have hsplit : ∃ pref suf p, l = pref ++ .path p :: suf ∧
      pref' = pref.map (extendEntry v) ∧ p' = p ++ [v] ∧
      suf' = suf.map (extendEntry v) := by
    clear hsuf
    induction l generalizing pref' with
    | nil => cases pref' <;> simp at heq
    | cons x xs ih =>
      cases pref' with
      | nil =>
        simp only [List.map_cons, List.nil_append, List.cons.injEq] at heq
        cases x with
        | sep _ => simp [extendEntry] at heq
        | path p =>
          simp only [extendEntry, PathsEntry.path.injEq] at heq
          exact ⟨[], xs, p, rfl, rfl, heq.1.symm, heq.2.symm⟩
      | cons _ _ =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq] at heq
        rcases ih _ heq.2 with ⟨pref, suf, p, h1, h2, h3, h4⟩
        exact ⟨x :: pref, suf, p, by simp [h1], by simp [heq.1, h2], h3, h4⟩
  rcases hsplit with ⟨pref, suf, p, rfl, rfl, rfl, rfl⟩
  have hlen : (p ++ [v]).length = p.length + 1 := by simp
  have hmap_cons : (.path (p ++ [v]) :: suf.map (extendEntry v)) =
      (.path p :: suf).map (extendEntry v) := by simp [extendEntry]
  rw [hlen, hmap_cons, scanBlock_map_extendEntry, entriesPaths_map_extendEntry, List.mem_map,
    List.mem_map]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' := (hsuf pref suf p rfl q).1 hq
    rcases hq'.2 with ⟨t, ht⟩
    exact ⟨⟨q, hq'.1, rfl⟩, ⟨t, by simpa [List.append_assoc] using congrArg (· ++ [v]) ht⟩⟩
  · rintro ⟨⟨q, hq, rfl⟩, ⟨t, ht⟩⟩
    have : t ++ p ++ [v] = q ++ [v] := by simpa [List.append_assoc] using ht
    exact ⟨q, (hsuf pref suf p rfl q).2 ⟨hq, ⟨t, List.append_inj_left' this rfl⟩⟩, rfl⟩

private theorem list_append_sep_split {l₁ l₂ pref suf : List (PathsEntry W)} {n : ℕ}
    {p : List W} (heq : l₁ ++ .sep n :: l₂ = pref ++ .path p :: suf) :
    (∃ pref₁ suf₁, l₁ = pref₁ ++ .path p :: suf₁ ∧ suf = suf₁ ++ .sep n :: l₂) ∨
    (∃ pref₂ suf₂, l₂ = pref₂ ++ .path p :: suf₂ ∧ suf = suf₂) := by
  induction l₁ generalizing pref with
  | nil => cases pref with
    | nil => simp at heq
    | cons _ xs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact Or.inr ⟨xs, suf, heq.2, rfl⟩
  | cons x _ ih => cases pref with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; exact Or.inl ⟨[], _, rfl, rfl⟩
    | cons _ _ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases ih heq.2 with ⟨pref₁, suf₁, h1, h2⟩ | ⟨pref₂, suf₂, h1, h2⟩
      · exact Or.inl ⟨x :: pref₁, suf₁, by simp [heq.1, h1], h2⟩
      · exact Or.inr ⟨pref₂, suf₂, h1, h2⟩

theorem suffixScanExact_append_sep_block
    {l₁ l₂ : List (PathsEntry W)} {w u : W}
    (h1 : SuffixScanExact l₁) (h2 : SuffixScanExact l₂)
    (hs1 : ∀ n, .sep n ∈ l₁ → 1 ≤ n) (hs2 : ∀ n, .sep n ∈ l₂ → 1 ≤ n)
    (hend2 : ∀ q ∈ entriesPaths l₂, q.getLast? = some w)
    (hp1 : ∀ q ∈ entriesPaths l₁, q = [w] ∨ (2 ≤ q.length ∧ q.dropLast.getLast? ≠ some u))
    (hp2 : ∀ q ∈ entriesPaths l₂, 2 ≤ q.length ∧ q.dropLast.getLast? = some u) :
    SuffixScanExact (l₁ ++ .sep 1 :: l₂) := by
  have hsuf_w : ∀ q : List W, q.getLast? = some w → [w] <:+ q := by
    intro q hq
    cases q with
    | nil => simp at hq
    | cons a as =>
      have hne : (a :: as) ≠ [] := List.cons_ne_nil _ _
      have hgl : (a :: as).getLast hne = w := by
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hq; exact hq
      exact ⟨(a :: as).dropLast, by conv_rhs => rw [← List.dropLast_append_getLast hne, hgl]⟩
  have hnot_suf : ∀ {p q : List W},
      2 ≤ p.length → p.dropLast.getLast? ≠ q.dropLast.getLast? → ¬ (p <:+ q) := by
    intro p q hp_len hp_ne ⟨t, ht⟩
    have hne_p : p ≠ [] := by intro h; simp [h] at hp_len
    have hne_q : q ≠ [] := by
      intro h; rw [h, List.append_eq_nil_iff] at ht; exact hne_p ht.2
    have hsplit : p = p.dropLast ++ [p.getLast hne_p] :=
      (List.dropLast_append_getLast hne_p).symm
    have hgl : q.getLast hne_q = p.getLast hne_p := by
      have h1 := congrArg List.getLast? ht
      rw [List.getLast?_eq_some_getLast hne_q,
        List.getLast?_append_of_ne_nil t hne_p, List.getLast?_eq_some_getLast hne_p] at h1
      exact Option.some.inj h1.symm
    have hdl : q.dropLast = t ++ p.dropLast := by
      have h1 : q.dropLast ++ [p.getLast hne_p] = (t ++ p.dropLast) ++ [p.getLast hne_p] := by
        conv_lhs => rw [← hgl, List.dropLast_append_getLast hne_q]
        rw [List.append_assoc, ← hsplit, ht]
      exact List.append_inj_left' h1 rfl
    have hne_dl : p.dropLast ≠ [] := by
      intro h0; have := congrArg List.length h0; simp at this; omega
    exact hp_ne (by rw [hdl, List.getLast?_append_of_ne_nil _ hne_dl])
  intro pref suf p heq q
  rw [entriesPaths_append, entriesPaths_cons_sep, List.mem_append]
  rcases list_append_sep_split heq with ⟨pref₁, suf₁, hl₁, rfl⟩ | ⟨pref₂, suf₂, hl₂, rfl⟩
  · have hp_in : p ∈ entriesPaths l₁ := by
      rw [hl₁, entriesPaths_append, entriesPaths_cons_path]; simp
    have hcons : (.path p :: (suf₁ ++ .sep 1 :: l₂)) = (.path p :: suf₁) ++ .sep 1 :: l₂ := rfl
    rw [hcons]
    rcases hp1 p hp_in with rfl | hp1_ne
    · have hseps_all : ∀ n, .sep n ∈ (.path [w] :: suf₁) ++ .sep 1 :: l₂ → [w].length ≤ n := by
        intro n hn
        rcases List.mem_append.1 hn with hn1 | hn2
        · exact hs1 n (hl₁ ▸ List.mem_append_right pref₁ hn1)
        · rcases List.mem_cons.1 hn2 with h | hn2'
          · cases h; exact le_rfl
          · exact hs2 n hn2'
      rw [scanBlock_eq_entriesPaths_of_all_le hseps_all, entriesPaths_append,
        entriesPaths_cons_sep, List.mem_append]
      have hl1_eq : entriesPaths (.path [w] :: suf₁) =
          scanBlock [w].length (.path [w] :: suf₁) :=
        (scanBlock_eq_entriesPaths_of_all_le fun n hn ↦
          by simpa using hs1 n (hl₁ ▸ List.mem_append_right pref₁ hn)).symm
      constructor
      · rintro (hq1 | hq2)
        · rw [hl1_eq] at hq1
          have h1' := (h1 pref₁ suf₁ [w] hl₁ q).1 hq1
          exact ⟨Or.inl h1'.1, h1'.2⟩
        · exact ⟨Or.inr hq2, hsuf_w q (hend2 q hq2)⟩
      · rintro ⟨hq1 | hq2, hsuf⟩
        · left; rw [hl1_eq]; exact (h1 pref₁ suf₁ [w] hl₁ q).2 ⟨hq1, hsuf⟩
        · exact Or.inr hq2
    · rw [scanBlock_append_sep_of_lt (by omega : 1 < p.length)]
      refine ⟨fun hq ↦ let h := (h1 pref₁ suf₁ p hl₁ q).1 hq; ⟨Or.inl h.1, h.2⟩, ?_⟩
      rintro ⟨hq1 | hq2, hsuf⟩
      · exact (h1 pref₁ suf₁ p hl₁ q).2 ⟨hq1, hsuf⟩
      · exact absurd hsuf (hnot_suf hp1_ne.1 (by rw [(hp2 q hq2).2]; exact hp1_ne.2))
  · have hp_in : p ∈ entriesPaths l₂ := by
      rw [hl₂, entriesPaths_append, entriesPaths_cons_path]; simp
    have hp2_p := hp2 p hp_in
    refine ⟨fun hq ↦ let h := (h2 pref₂ suf p hl₂ q).1 hq; ⟨Or.inr h.1, h.2⟩, ?_⟩
    rintro ⟨hq1 | hq2, hsuf⟩
    · rcases hp1 q hq1 with rfl | hq1_ne
      · exfalso; rcases hsuf with ⟨t, ht⟩
        have : p.length ≤ [w].length := by
          have := congrArg List.length ht; rw [List.length_append] at this; omega
        simp at this; omega
      · exact absurd hsuf (hnot_suf hp2_p.1 (by rw [hp2_p.2]; exact hq1_ne.2.symm))
    · exact (h2 pref₂ suf p hl₂ q).2 ⟨hq2, hsuf⟩

end Entries

/-! ### Timed construction of `SuperpathIndex` -/

section Construction

variable {W : Type*}

/-- Intermediate state during Algorithm 5 with pointer/separator construction. -/
structure SuperpathBuildState (W : Type*) where
  /-- Current `PathsTo` plain lists. -/
  pathsTo : W → List (List W)
  /-- Current separator-annotated `PathsTo` lists. -/
  lists : W → List (PathsEntry W)
  /-- Current downward pointers. -/
  downPtrs : List W → List (List W)

/-- Initialize `pathsTo`, `lists`, and `downPtrs` over `vs` (`TimeM.tick 1` per vertex). -/
def initBuildStateLoop [DecidableEq W] :
    List W → SuperpathBuildState W → TimeM ℕ (SuperpathBuildState W)
  | [], st => pure st
  | v :: vs, st => do
    TimeM.tick 1
    initBuildStateLoop vs
      { pathsTo := fun w ↦ if w = v then [[v]] else st.pathsTo w
        lists := fun w ↦ if w = v then [.path [v]] else st.lists w
        downPtrs := st.downPtrs }

theorem initBuildStateLoop_ret [DecidableEq W] (vs : List W) (st : SuperpathBuildState W) :
    (initBuildStateLoop vs st).ret =
      { pathsTo := fun w ↦ if w ∈ vs then [[w]] else st.pathsTo w
        lists := fun w ↦ if w ∈ vs then [.path [w]] else st.lists w
        downPtrs := st.downPtrs } := by
  induction vs generalizing st with
  | nil => simp [initBuildStateLoop]
  | cons v vs ih =>
    simp only [initBuildStateLoop, TimeM.ret_bind]
    rw [ih]
    congr 1 <;> funext w <;> by_cases hw : w ∈ vs <;> by_cases hwv : w = v <;> simp [hw, hwv]

theorem initBuildStateLoop_time [DecidableEq W] (vs : List W) (st : SuperpathBuildState W) :
    (initBuildStateLoop vs st).time = vs.length := by
  induction vs generalizing st with
  | nil => simp [initBuildStateLoop]
  | cons _ _ ih =>
    simp only [initBuildStateLoop, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    rw [ih]; ring

/-- Single edge extension step: maps `lists u` with `extendEntry v` and appends `p ++ [v]`
to `downPtrs p` for each `.path p` in `lists u`. -/
def extendEntriesStep [DecidableEq W] (v : W) :
    List (PathsEntry W) → (List W → List (List W)) →
      TimeM ℕ (List (PathsEntry W) × (List W → List (List W)))
  | [], ptrs => pure ([], ptrs)
  | .path p :: rest, ptrs => do
    TimeM.tick p.length
    let ptrs' := fun q ↦ if q = p then ptrs q ++ [p ++ [v]] else ptrs q
    let (tail, ptrs'') ← extendEntriesStep v rest ptrs'
    pure (.path (p ++ [v]) :: tail, ptrs'')
  | .sep n :: rest, ptrs => do
    TimeM.tick 1
    let (tail, ptrs') ← extendEntriesStep v rest ptrs
    pure (.sep (n + 1) :: tail, ptrs')

theorem extendEntriesStep_fst [DecidableEq W] (v : W) (l : List (PathsEntry W))
    (ptrs : List W → List (List W)) :
    (extendEntriesStep v l ptrs).ret.1 = l.map (extendEntry v) := by
  induction l generalizing ptrs with
  | nil => simp [extendEntriesStep]
  | cons x _ ih => cases x <;> simp [extendEntriesStep, extendEntry, ih]

theorem extendEntriesStep_snd [DecidableEq W] (v : W) (l : List (PathsEntry W))
    (ptrs : List W → List (List W)) (q : List W) :
    (extendEntriesStep v l ptrs).ret.2 q =
      ptrs q ++ ((entriesPaths l).filter (fun p ↦ p == q)).map (fun p ↦ p ++ [v]) := by
  induction l generalizing ptrs with
  | nil => simp [extendEntriesStep]
  | cons x _ ih =>
    cases x with
    | path p =>
      simp only [extendEntriesStep, TimeM.ret_bind, TimeM.ret_pure, entriesPaths_cons_path,
        List.filter_cons, beq_iff_eq]
      rw [ih]
      by_cases hpq : p = q
      · subst hpq; simp [List.append_assoc]
      · simp [hpq, Ne.symm hpq]
    | sep _ =>
      simp only [extendEntriesStep, TimeM.ret_bind, TimeM.ret_pure, entriesPaths_cons_sep]; rw [ih]

theorem extendEntriesStep_time [DecidableEq W] (v : W) (l : List (PathsEntry W))
    (ptrs : List W → List (List W)) :
    (extendEntriesStep v l ptrs).time = (l.map entryExtendCost).sum := by
  induction l generalizing ptrs with
  | nil => simp [extendEntriesStep]
  | cons x _ ih => cases x <;> simp [extendEntriesStep, entryExtendCost, ih]

/-- Process one outgoing edge `(u, v)` on `SuperpathBuildState W`. -/
def extendAlongEdgeWithPtrs [DecidableEq W] (u v : W) (st : SuperpathBuildState W) :
    TimeM ℕ (SuperpathBuildState W) := do
  let (entriesUV, ptrs') ← extendEntriesStep v (st.lists u) st.downPtrs
  TimeM.tick 1
  pure
    { pathsTo := fun w ↦
        if w = v then st.pathsTo v ++ (st.pathsTo u).map (· ++ [v]) else st.pathsTo w
      lists := fun w ↦ if w = v then st.lists v ++ (.sep 1 :: entriesUV) else st.lists w
      downPtrs := ptrs' }

/-- Process all outgoing edges of `u` across `succs`. -/
def processSuccessorsWithPtrs [DecidableEq W] (u : W) :
    List W → SuperpathBuildState W → TimeM ℕ (SuperpathBuildState W)
  | [], st => pure st
  | v :: vs, st => do
    let st' ← extendAlongEdgeWithPtrs u v st
    processSuccessorsWithPtrs u vs st'

/-- Process all vertices in topological order (`main.tex:527-537`). -/
noncomputable def processTopoOrderWithPtrs [Fintype W] [DecidableEq W] (D : Digraph W)
    [DecidableRel D.Adj] :
    List W → SuperpathBuildState W → TimeM ℕ (SuperpathBuildState W)
  | [], st => pure st
  | u :: us, st => do
    let st' ← processSuccessorsWithPtrs u (digraphAdjList D u) st
    processTopoOrderWithPtrs D us st'

/-- Scan `l` from left to right recording the tail starting at each `.path p`. -/
def scanEntryTails [DecidableEq W] :
    List (PathsEntry W) → (List W → List (PathsEntry W)) →
      TimeM ℕ (List W → List (PathsEntry W))
  | [], m => pure m
  | .path p :: rest, m => do
    TimeM.tick 1
    scanEntryTails rest (fun q ↦ if q = p then .path p :: rest else m q)
  | .sep _ :: rest, m => do
    TimeM.tick 1
    scanEntryTails rest m

theorem scanEntryTails_time [DecidableEq W] (l : List (PathsEntry W))
    (m : List W → List (PathsEntry W)) :
    (scanEntryTails l m).time = l.length := by
  induction l generalizing m with
  | nil => simp [scanEntryTails]
  | cons x _ ih => cases x <;> simp [scanEntryTails, ih] <;> omega

theorem scanEntryTails_ret_of_mem [DecidableEq W] {l : List (PathsEntry W)}
    (hnd : (entriesPaths l).Nodup) {p : List W} (hp : .path p ∈ l)
    (m : List W → List (PathsEntry W)) :
    ∃ pref suf, l = pref ++ suf ∧ suf.head? = some (.path p) ∧
      (scanEntryTails l m).ret p = suf := by
  induction l generalizing m with
  | nil => simp at hp
  | cons x xs ih =>
    cases x with
    | sep n =>
      rcases List.mem_cons.1 hp with h | h
      · cases h
      · rcases ih hnd h m with ⟨pref, suf, heq, hhead, hret⟩
        exact ⟨.sep n :: pref, suf, by simp [heq], hhead, by simpa [scanEntryTails] using hret⟩
    | path q =>
      rw [entriesPaths_cons_path, List.nodup_cons] at hnd
      rcases List.mem_cons.1 hp with h | h
      · cases h
        have hstay : ∀ (ys : List (PathsEntry W)) (m0 : List W → List (PathsEntry W)),
            p ∉ entriesPaths ys → (scanEntryTails ys m0).ret p = m0 p := by
          intro ys
          induction ys with
          | nil => intro m0 _; simp [scanEntryTails]
          | cons y _ ihy =>
            intro m0 hny
            cases y with
            | sep _ => exact ihy m0 hny
            | path _ =>
              simp only [entriesPaths_cons_path, List.mem_cons, not_or] at hny
              simp only [scanEntryTails, TimeM.ret_bind]
              rw [ihy _ hny.2]; simp [hny.1]
        refine ⟨[], .path p :: xs, rfl, rfl, ?_⟩
        simp only [scanEntryTails, TimeM.ret_bind]
        rw [hstay xs _ hnd.1]; simp
      · rcases ih hnd.2 h (fun r ↦ if r = q then .path q :: xs else m r) with
          ⟨pref, suf, heq, hhead, hret⟩
        exact ⟨.path q :: pref, suf, by simp [heq], hhead, by simpa [scanEntryTails] using hret⟩

theorem scanEntryTails_ret_of_notMem [DecidableEq W] {l : List (PathsEntry W)} {p : List W}
    (hp : .path p ∉ l) (m : List W → List (PathsEntry W)) :
    (scanEntryTails l m).ret p = m p := by
  induction l generalizing m with
  | nil => simp [scanEntryTails]
  | cons x _ ih =>
    cases x with
    | sep _ => exact ih (fun h ↦ hp (List.mem_cons_of_mem _ h)) m
    | path q =>
      simp only [List.mem_cons, not_or] at hp
      have hne : p ≠ q := fun h ↦ hp.1 (h ▸ rfl)
      simp only [scanEntryTails, TimeM.ret_bind]
      rw [ih hp.2]; simp [hne]

/-- Build `suffixMap` across all vertices in `vs`. -/
def buildSuffixMapLoop [DecidableEq W] (lists : W → List (PathsEntry W)) :
    List W → (List W → List (PathsEntry W)) → TimeM ℕ (List W → List (PathsEntry W))
  | [], m => pure m
  | v :: vs, m => do
    let m' ← scanEntryTails (lists v) m
    buildSuffixMapLoop lists vs m'

theorem buildSuffixMapLoop_time [DecidableEq W] (lists : W → List (PathsEntry W))
    (vs : List W) (m : List W → List (PathsEntry W)) :
    (buildSuffixMapLoop lists vs m).time = (vs.map (fun v ↦ (lists v).length)).sum := by
  induction vs generalizing m with
  | nil => simp [buildSuffixMapLoop]
  | cons _ _ ih =>
    simp only [buildSuffixMapLoop, TimeM.time_bind, scanEntryTails_time, List.map_cons,
      List.sum_cons]
    rw [ih]

theorem buildSuffixMapLoop_ret_of_mem [DecidableEq W] {lists : W → List (PathsEntry W)}
    (hdisj : ∀ u v, u ≠ v → ∀ p, .path p ∈ lists u → .path p ∉ lists v)
    (hnd : ∀ u, (entriesPaths (lists u)).Nodup)
    {vs : List W} (hnd_vs : vs.Nodup) {u : W} (hu_vs : u ∈ vs) {p : List W}
    (hp : .path p ∈ lists u) (m : List W → List (PathsEntry W)) :
    ∃ pref suf, lists u = pref ++ suf ∧ suf.head? = some (.path p) ∧
      (buildSuffixMapLoop lists vs m).ret p = suf := by
  have hstay : ∀ (ws : List W) (m0 : List W → List (PathsEntry W)),
      (∀ w ∈ ws, .path p ∉ lists w) →
      (buildSuffixMapLoop lists ws m0).ret p = m0 p := by
    intro ws
    induction ws with
    | nil => intro m0 _; simp [buildSuffixMapLoop]
    | cons w _ ihw =>
      intro m0 hnw
      simp only [buildSuffixMapLoop, TimeM.ret_bind]
      rw [ihw _ (fun z hz ↦ hnw z (List.mem_cons_of_mem w hz)),
        scanEntryTails_ret_of_notMem (hnw w List.mem_cons_self)]
  induction vs generalizing m with
  | nil => exact absurd hu_vs (by simp)
  | cons v vs ih =>
    rw [List.nodup_cons] at hnd_vs
    simp only [buildSuffixMapLoop, TimeM.ret_bind]
    rcases List.mem_cons.1 hu_vs with rfl | hu_tl
    · rcases scanEntryTails_ret_of_mem (hnd u) hp m with ⟨pref, suf, heq, hhead, hret⟩
      refine ⟨pref, suf, heq, hhead, ?_⟩
      rw [hstay vs _ (fun w hw ↦ hdisj u w (fun h ↦ hnd_vs.1 (h ▸ hw)) p hp), hret]
    · exact ih hnd_vs.2 hu_tl (scanEntryTails (lists v) m).ret

theorem extendEntry_path (v : W) (p : List W) :
    extendEntry v (.path p) = .path (p ++ [v]) := by
  simp [extendEntry]

theorem extendEntry_sep (v : W) (n : ℕ) :
    extendEntry v (.sep n) = .sep (n + 1) := by
  simp [extendEntry]

theorem extendAlongEdgeWithPtrs_ret [DecidableEq W] (u v : W) (st : SuperpathBuildState W) :
    (extendAlongEdgeWithPtrs u v st).ret =
      { pathsTo := fun w ↦
          if w = v then st.pathsTo v ++ (st.pathsTo u).map (· ++ [v]) else st.pathsTo w
        lists := fun w ↦
          if w = v then st.lists v ++ (.sep 1 :: (st.lists u).map (extendEntry v)) else st.lists w
        downPtrs := (extendEntriesStep v (st.lists u) st.downPtrs).ret.2 } := by
  simp [extendAlongEdgeWithPtrs, extendEntriesStep_fst]

theorem extendAlongEdgeWithPtrs_time [DecidableEq W] (u v : W) (st : SuperpathBuildState W) :
    (extendAlongEdgeWithPtrs u v st).time =
      (extendEntriesStep v (st.lists u) st.downPtrs).time + 1 := by
  cases st
  simp [extendAlongEdgeWithPtrs]

theorem processSuccessorsWithPtrs_nil [DecidableEq W] (u : W) (st : SuperpathBuildState W) :
    processSuccessorsWithPtrs u [] st = pure st := by rfl

theorem processSuccessorsWithPtrs_cons [DecidableEq W] (u v : W) (vs : List W)
    (st : SuperpathBuildState W) :
    processSuccessorsWithPtrs u (v :: vs) st = do {
      let st' ← extendAlongEdgeWithPtrs u v st;
      processSuccessorsWithPtrs u vs st' } := by rfl

theorem processTopoOrderWithPtrs_nil [Fintype W] [DecidableEq W] (D : Digraph W)
    [DecidableRel D.Adj] (st : SuperpathBuildState W) :
    processTopoOrderWithPtrs D [] st = pure st := by rfl

theorem processTopoOrderWithPtrs_cons [Fintype W] [DecidableEq W] (D : Digraph W)
    [DecidableRel D.Adj] (u : W) (us : List W) (st : SuperpathBuildState W) :
    processTopoOrderWithPtrs D (u :: us) st = do {
      let st' ← processSuccessorsWithPtrs u (digraphAdjList D u) st;
      processTopoOrderWithPtrs D us st' } := by rfl

/-- Complete Algorithm 5 augmented with Section 4.3 pointers and separators (`main.tex:527-537`),
explicitly charging `N + M` for `dagTopoOrder D`. -/
noncomputable def computeSuperpathIndexTimed [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] :
    TimeM ℕ (SuperpathIndex W) := do
  let mEdges := (Finset.univ.filter (fun e : W × W ↦ D.Adj e.1 e.2)).card
  let topo := dagTopoOrder D
  TimeM.tick (Fintype.card W + mEdges)
  let init ← initBuildStateLoop Finset.univ.toList
    { pathsTo := fun _ ↦ [], lists := fun _ ↦ [], downPtrs := fun _ ↦ [] }
  let built ← processTopoOrderWithPtrs D topo init
  let sufMap ← buildSuffixMapLoop built.lists Finset.univ.toList (fun _ ↦ [])
  pure
    { pathsTo := built.pathsTo
      lists := built.lists
      downPtrs := built.downPtrs
      suffixMap := sufMap }

theorem computeSuperpathIndexTimed_ret [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] :
    let built := (processTopoOrderWithPtrs D (dagTopoOrder D)
      (initBuildStateLoop Finset.univ.toList
        { pathsTo := fun _ ↦ [], lists := fun _ ↦ [], downPtrs := fun _ ↦ [] }).ret).ret
    (computeSuperpathIndexTimed D).ret =
      { pathsTo := built.pathsTo
        lists := built.lists
        downPtrs := built.downPtrs
        suffixMap := (buildSuffixMapLoop built.lists Finset.univ.toList (fun _ ↦ [])).ret } := by
  simp [computeSuperpathIndexTimed]

theorem computeSuperpathIndexTimed_time [Fintype W] [DecidableEq W]
    (D : Digraph W) [DecidableRel D.Adj] :
    (computeSuperpathIndexTimed D).time =
      (Fintype.card W + (Finset.univ.filter (fun e : W × W ↦ D.Adj e.1 e.2)).card) +
      (initBuildStateLoop (Finset.univ : Finset W).toList
        { pathsTo := fun _ ↦ [], lists := fun _ ↦ [], downPtrs := fun _ ↦ [] }).time +
      (processTopoOrderWithPtrs D (dagTopoOrder D)
        (initBuildStateLoop (Finset.univ : Finset W).toList
          { pathsTo := fun _ ↦ [], lists := fun _ ↦ [], downPtrs := fun _ ↦ [] }).ret).time +
      (buildSuffixMapLoop
        (processTopoOrderWithPtrs D (dagTopoOrder D)
          (initBuildStateLoop (Finset.univ : Finset W).toList
            { pathsTo := fun _ ↦ [], lists := fun _ ↦ [], downPtrs := fun _ ↦ [] }).ret).ret.lists
        (Finset.univ : Finset W).toList (fun _ ↦ [])).time := by
  simp [computeSuperpathIndexTimed, Nat.add_assoc]

end Construction

/-! ### Timed bucket sort (`main.tex:425-427, 1099`) -/

section BucketSort

/-- Insert paths into length-indexed buckets, charging `1` op per path. -/
def bucketInsertLoop {α : Type*} :
    List (List α) → (ℕ → List (List α)) → TimeM ℕ (ℕ → List (List α))
  | [], buckets => pure buckets
  | p :: ps, buckets => do
    TimeM.tick 1
    let buckets' := fun len ↦ if len = p.length then buckets len ++ [p] else buckets len
    bucketInsertLoop ps buckets'

/-- Collect buckets in order of bucket length, charging `1 + |(buckets len)|` ops per bucket. -/
def bucketCollectLoop {α : Type*} (buckets : ℕ → List (List α)) :
    List ℕ → TimeM ℕ (List (List α))
  | [] => pure []
  | len :: lens => do
    TimeM.tick (1 + (buckets len).length)
    let rest ← bucketCollectLoop buckets lens
    pure (buckets len ++ rest)

/-- Concrete timed bucket sort across lengths `0 .. maxLen` (`main.tex:425-427, 1099`). -/
def sortByLengthUpToTimed {α : Type*} (maxLen : ℕ) (ps : List (List α)) :
    TimeM ℕ (List (List α)) := do
  let buckets ← bucketInsertLoop ps (fun _ ↦ [])
  bucketCollectLoop buckets (List.range (maxLen + 1))

private theorem bucketInsertLoop_spec {α : Type*} (ps : List (List α))
    (buckets : ℕ → List (List α)) :
    (∀ len, (bucketInsertLoop ps buckets).ret len =
      buckets len ++ ps.filter (fun p ↦ p.length == len)) ∧
    (bucketInsertLoop ps buckets).time = ps.length := by
  induction ps generalizing buckets with
  | nil => simp [bucketInsertLoop]
  | cons p ps ih =>
    simp only [bucketInsertLoop, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
      List.length_cons]
    have hrec := ih (fun len ↦ if len = p.length then buckets len ++ [p] else buckets len)
    constructor
    · intro len
      rw [hrec.1 len, List.filter_cons]
      by_cases hlen : p.length = len
      · simp [hlen]
      · simp [hlen, Ne.symm hlen]
    · rw [hrec.2]; omega

private theorem bucketCollectLoop_spec {α : Type*} (buckets : ℕ → List (List α))
    (lens : List ℕ) :
    (bucketCollectLoop buckets lens).ret = lens.flatMap buckets ∧
    (bucketCollectLoop buckets lens).time = lens.length + (lens.flatMap buckets).length := by
  induction lens with
  | nil => simp [bucketCollectLoop]
  | cons len lens ih =>
    simp only [bucketCollectLoop, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero, List.flatMap_cons, List.length_cons, List.length_append]
    exact ⟨by rw [ih.1], by rw [ih.2]; omega⟩

theorem sortByLengthUpToTimed_ret {α : Type*} (maxLen : ℕ) (ps : List (List α)) :
    (sortByLengthUpToTimed maxLen ps).ret =
      (List.range (maxLen + 1)).flatMap (fun len ↦ ps.filter (fun p ↦ p.length == len)) := by
  have hins := bucketInsertLoop_spec ps (fun _ ↦ [])
  have hcol := bucketCollectLoop_spec (bucketInsertLoop ps (fun _ ↦ [])).ret
    (List.range (maxLen + 1))
  have hf : (bucketInsertLoop ps (fun _ ↦ [])).ret =
      fun len ↦ ps.filter (fun p ↦ p.length == len) :=
    funext fun len ↦ by simpa using hins.1 len
  simp only [sortByLengthUpToTimed, TimeM.ret_bind]
  rw [hcol.1, hf]

theorem sortByLengthUpToTimed_spec {α : Type*} (maxLen : ℕ) (ps : List (List α))
    (hbound : ∀ p ∈ ps, p.length ≤ maxLen) :
    let r := sortByLengthUpToTimed maxLen ps
    (∀ p, p ∈ r.ret ↔ p ∈ ps) ∧
    r.ret.length = ps.length ∧
    (ps.Nodup → r.ret.Nodup) ∧
    r.time = 2 * ps.length + maxLen + 1 := by
  have hret := sortByLengthUpToTimed_ret maxLen ps
  have hlen_ret : (sortByLengthUpToTimed maxLen ps).ret.length = ps.length := by
    rw [hret]
    clear hret
    induction ps with
    | nil => simp
    | cons a rest ih =>
      have hba : a.length ≤ maxLen := hbound a List.mem_cons_self
      have hih := ih (fun p hp ↦ hbound p (List.mem_cons_of_mem a hp))
      simp only [List.length_flatMap, List.length_cons] at hih ⊢
      have hmap : ((List.range (maxLen + 1)).map
          (fun len ↦ ((a :: rest).filter (fun p ↦ p.length == len)).length)).sum =
          ((List.range (maxLen + 1)).map
            (fun len ↦ (if a.length = len then 1 else 0) +
              (rest.filter (fun p ↦ p.length == len)).length)).sum := by
        congr 1
        refine List.map_congr_left fun len _ ↦ ?_
        simp only [List.filter_cons, beq_iff_eq]
        split_ifs <;> simp [Nat.add_comm]
      have hsplit : ∀ (ls : List ℕ),
          (ls.map (fun len ↦ (if a.length = len then 1 else 0) +
            (rest.filter (fun p ↦ p.length == len)).length)).sum =
          (ls.map (fun len ↦ if a.length = len then 1 else 0)).sum +
          (ls.map (fun len ↦ (rest.filter (fun p ↦ p.length == len)).length)).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons x xs ihx => simp [ihx]; omega
      have hone : ((List.range (maxLen + 1)).map (fun len ↦ if a.length = len then 1 else 0)).sum =
          1 := by
        rw [← List.sum_toFinset _ List.nodup_range]
        have hmem : a.length ∈ (List.range (maxLen + 1)).toFinset := by
          simp [Nat.lt_succ_of_le hba]
        rw [Finset.sum_ite_eq _ a.length (fun _ ↦ 1)]
        simp [hmem]
      rw [hmap, hsplit, hone, hih]
      omega
  refine ⟨fun p ↦ ?_, hlen_ret, fun hnd ↦ ?_, ?_⟩
  · rw [hret]
    simp only [List.mem_flatMap, List.mem_range, List.mem_filter, beq_iff_eq]
    exact ⟨fun ⟨_, _, hp, _⟩ ↦ hp,
      fun hp ↦ ⟨p.length, Nat.lt_succ_of_le (hbound p hp), hp, rfl⟩⟩
  · rw [hret, List.nodup_flatMap]
    refine ⟨fun len _ ↦ hnd.filter _, ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun l₁ _ l₂ _ hne p hp₁ hp₂ ↦ ?_
    simp only [List.mem_filter, beq_iff_eq] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)
  · have hins := bucketInsertLoop_spec ps (fun _ ↦ [])
    have hcol := bucketCollectLoop_spec (bucketInsertLoop ps (fun _ ↦ [])).ret
      (List.range (maxLen + 1))
    rw [sortByLengthUpToTimed, TimeM.time_bind, hins.2, hcol.2, List.length_range]
    have hret_len : ((List.range (maxLen + 1)).flatMap
        (bucketInsertLoop ps (fun _ ↦ [])).ret).length = ps.length := by
      rw [← hcol.1]
      exact hlen_ret
    rw [hret_len]
    omega

end BucketSort

end Papers.arxiv_2603_26538
