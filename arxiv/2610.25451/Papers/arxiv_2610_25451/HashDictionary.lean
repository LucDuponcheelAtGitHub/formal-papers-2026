module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Mullhaupt, "An A-B-C Coordinate
   Encoding for Exact Boundary-Cycle Extraction on Hexagonal Lattices", arXiv:2610.25451,
   https://arxiv.org/abs/2610.25451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Executable Chained Hash Dictionary and Universal-Hashing Expected Complexity

Computable chained hash-bucket dictionary (`BucketMap`) with exact primitive operation and live
memory counters, universal-hashing expected $O(1)$ bucket-length bounds, and an explicit
Carter--Wegman universal hash family construction over prime fields.

## Main declarations

- `BucketMap`, `BucketMap.empty`, `BucketMap.bucket`, `BucketMap.setBucket`, `BucketMap.entries`,
  `BucketMap.entryCount`, `BucketMap.keyFinset`, `BucketMap.WellFormed`: executable chained hash
  table backed by `Array (List (K × V))` of fixed bucket count `m`.
- `BucketMap.memCost`, `BucketMap.lookupCost`, `BucketMap.toggleCost`, `BucketMap.insertUnitCost`,
  `BucketMap.pushListCost`, `BucketMap.totalListSize`: computable dictionary lookup,
  symmetric-difference toggle, insertion, and incidence-list append operations returning exact
  step counts and live entry counts.
- `expectedNat`, `IsUniversalOn`, `expected_filter_hash_card_le`: finite-probability expectation
  operator and $O(1 + |S|/m)$ expected bucket-collision bound for any universal hash family.
- `CWSeed`, `cwHash`, `cwHash_isUniversalOn`, `exists_cwHash_isUniversalOn`: explicit computable
  Carter--Wegman universal hash family over a prime `p`.

## Source correspondence

- `hexagones_boundary.tex` (`arXiv:2610.25451`), Section "Indexed extraction and complexity"
  (Theorem "Indexed extraction"): executable dictionary model and expected constant-time universal
  hashing foundation.
-/

public section

namespace Papers.arxiv_2610_25451

section ChainedHashTable

/-- Executable chained hash table with `m` buckets storing `(K, V)` pairs. -/
structure BucketMap (K V : Type) (m : ℕ) where
  /-- Bucket array of length `m`. -/
  buckets : Array (List (K × V))
  /-- Exact bucket count invariant. -/
  size_eq : buckets.size = m

namespace BucketMap

/-- Empty chained hash table with `m` empty buckets. -/
@[expose]
def empty {K V : Type} (m : ℕ) : BucketMap K V m :=
  ⟨Array.replicate m [], Array.size_replicate⟩

/-- Read bucket `i : Fin m`. -/
@[expose]
def bucket {K V : Type} {m : ℕ} (tbl : BucketMap K V m) (i : Fin m) : List (K × V) :=
  tbl.buckets[i.1]'(Nat.lt_of_lt_of_eq i.2 tbl.size_eq.symm)

/-- Replace bucket `i : Fin m`. -/
@[expose]
def setBucket {K V : Type} {m : ℕ} (tbl : BucketMap K V m) (i : Fin m)
    (b : List (K × V)) : BucketMap K V m :=
  ⟨tbl.buckets.set i.1 b (Nat.lt_of_lt_of_eq i.2 tbl.size_eq.symm), by simp [tbl.size_eq]⟩

theorem bucket_empty {K V : Type} (m : ℕ) (i : Fin m) :
    (empty (K := K) (V := V) m).bucket i = [] := by
  simp [bucket, empty]

theorem bucket_setBucket_self {K V : Type} {m : ℕ} (tbl : BucketMap K V m) (i : Fin m)
    (b : List (K × V)) : (tbl.setBucket i b).bucket i = b := by
  rcases tbl with ⟨buckets, size_eq⟩
  simp [bucket, setBucket]

theorem bucket_setBucket_ne {K V : Type} {m : ℕ} (tbl : BucketMap K V m) {i j : Fin m}
    (hij : j ≠ i) (b : List (K × V)) :
    (tbl.setBucket i b).bucket j = tbl.bucket j := by
  rcases tbl with ⟨buckets, size_eq⟩
  have hij' : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h.symm)
  simp only [bucket, setBucket]
  rw [Array.getElem_set_ne]
  exact hij'

/-- Flatten all bucket entries in bucket order `0, ..., m - 1`. -/
@[expose]
def entries {K V : Type} {m : ℕ} (tbl : BucketMap K V m) : List (K × V) :=
  (List.finRange m).flatMap tbl.bucket

/-- Total number of `(K, V)` entries currently stored across all buckets. -/
@[expose]
def entryCount {K V : Type} {m : ℕ} (tbl : BucketMap K V m) : ℕ :=
  (List.finRange m).foldl (fun acc i ↦ acc + (tbl.bucket i).length) 0

private lemma foldl_add_init {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc a ↦ acc + f a) init = init + l.foldl (fun acc a ↦ acc + f a) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

private lemma list_map_sum_eq_toFinset {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (g : α → ℕ) :
    (l.map g).sum = ∑ i ∈ l.toFinset, g i := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

private lemma foldl_add_finRange {m : ℕ} (g : Fin m → ℕ) :
    (List.finRange m).foldl (fun acc i ↦ acc + g i) 0 = ∑ i : Fin m, g i := by
  have hgen : ∀ l : List (Fin m), l.foldl (fun acc i ↦ acc + g i) 0 = (l.map g).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add, List.map_cons, List.sum_cons]
      rw [foldl_add_init, ih]
  rw [hgen, list_map_sum_eq_toFinset (List.nodup_finRange m)]
  have hfin : (List.finRange m).toFinset = Finset.univ := by ext i; simp
  rw [hfin]

theorem entryCount_eq_sum {K V : Type} {m : ℕ} (tbl : BucketMap K V m) :
    tbl.entryCount = ∑ i : Fin m, (tbl.bucket i).length :=
  foldl_add_finRange (fun i ↦ (tbl.bucket i).length)

theorem entries_length_eq_entryCount {K V : Type} {m : ℕ} (tbl : BucketMap K V m) :
    tbl.entries.length = tbl.entryCount := by
  rw [entryCount_eq_sum tbl, entries, List.length_flatMap,
    list_map_sum_eq_toFinset (List.nodup_finRange m)]
  have hfin : (List.finRange m).toFinset = Finset.univ := by ext i; simp
  rw [hfin]

theorem entryCount_empty {K V : Type} (m : ℕ) :
    (empty (K := K) (V := V) m).entryCount = 0 := by
  simp [entryCount_eq_sum, bucket_empty]

theorem mem_entries_iff {K V : Type} {m : ℕ} (tbl : BucketMap K V m) (p : K × V) :
    p ∈ tbl.entries ↔ ∃ i : Fin m, p ∈ tbl.bucket i := by
  rcases tbl with ⟨buckets, size_eq⟩
  simp [entries, List.mem_flatMap, List.mem_finRange]

/-- Well-formedness invariant of a chained hash table wrt hash function `h`: each bucket has
duplicate-free keys and all entries in bucket `i` hash to `i`. -/
def WellFormed {K V : Type} {m : ℕ} (h : K → Fin m) (tbl : BucketMap K V m) : Prop :=
  ∀ i : Fin m, ((tbl.bucket i).map Prod.fst).Nodup ∧ ∀ p ∈ tbl.bucket i, h p.1 = i

theorem wellFormed_empty {K V : Type} {m : ℕ} (h : K → Fin m) :
    WellFormed h (empty (K := K) (V := V) m) := by
  intro i
  simp [bucket_empty]

/-- Finite set of keys currently stored in `tbl`. -/
def keyFinset {K V : Type} [DecidableEq K] {m : ℕ} (tbl : BucketMap K V m) : Finset K :=
  (tbl.entries.map Prod.fst).toFinset

theorem keyFinset_def {K V : Type} [DecidableEq K] {m : ℕ} (tbl : BucketMap K V m) :
    tbl.keyFinset = (tbl.entries.map Prod.fst).toFinset := by rfl

theorem keyFinset_empty {K V : Type} [DecidableEq K] (m : ℕ) :
    (empty (K := K) (V := V) m).keyFinset = ∅ := by
  ext k
  simp [keyFinset, mem_entries_iff, bucket_empty]

theorem mem_keyFinset_iff {K V : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    {tbl : BucketMap K V m} (hwf : WellFormed h tbl) (k : K) :
    k ∈ tbl.keyFinset ↔ ∃ v : V, (k, v) ∈ tbl.bucket (h k) := by
  simp only [keyFinset, List.mem_toFinset, List.mem_map, mem_entries_iff, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨i, hi⟩, hab⟩
    subst hab
    have hhi : h a = i := (hwf i).2 (a, b) hi
    subst hhi
    exact ⟨b, hi⟩
  · rintro ⟨v, hv⟩
    exact ⟨k, v, ⟨h k, hv⟩, rfl⟩

theorem entries_keys_nodup {K V : Type} {m : ℕ} {h : K → Fin m} {tbl : BucketMap K V m}
    (hwf : WellFormed h tbl) : (tbl.entries.map Prod.fst).Nodup := by
  rw [entries, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun i _ ↦ (hwf i).1, ?_⟩
  refine (List.nodup_finRange m).imp fun {i j} hij ↦ ?_
  intro k hki hkj
  rw [List.mem_map] at hki hkj
  rcases hki with ⟨p₁, hp₁, rfl⟩
  rcases hkj with ⟨p₂, hp₂, heq⟩
  have hi := (hwf i).2 p₁ hp₁
  have hj := (hwf j).2 p₂ hp₂
  rw [heq] at hj
  exact hij (hi.symm.trans hj)

theorem entryCount_eq_keyFinset_card {K V : Type} [DecidableEq K] {m : ℕ} {h : K → Fin m}
    {tbl : BucketMap K V m} (hwf : WellFormed h tbl) :
    tbl.entryCount = tbl.keyFinset.card := by
  rw [← entries_length_eq_entryCount, keyFinset,
    List.toFinset_card_of_nodup (entries_keys_nodup hwf), List.length_map]

theorem bucket_length_eq_filter_card {K V : Type} [DecidableEq K] {m : ℕ} {h : K → Fin m}
    {tbl : BucketMap K V m} (hwf : WellFormed h tbl) (i : Fin m) :
    (tbl.bucket i).length = (tbl.keyFinset.filter fun k ↦ h k = i).card := by
  have hnd : ((tbl.bucket i).map Prod.fst).Nodup := (hwf i).1
  rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, mem_keyFinset_iff h hwf]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    have hi : h a = i := (hwf i).2 (a, b) hab
    exact ⟨⟨b, hi ▸ hab⟩, hi⟩
  · rintro ⟨⟨b, hb⟩, hki⟩
    exact ⟨(k, b), hki ▸ hb, rfl⟩

/-- Total number of stored list elements across all entries of a `List E`-valued `BucketMap`. -/
@[expose]
def totalListSize {K E : Type} {m : ℕ} (tbl : BucketMap K (List E) m) : ℕ :=
  (List.finRange m).foldl (fun acc i ↦ acc + ((tbl.bucket i).map (fun p ↦ p.2.length)).sum) 0

theorem totalListSize_eq_sum {K E : Type} {m : ℕ} (tbl : BucketMap K (List E) m) :
    tbl.totalListSize =
      ∑ i : Fin m, ((tbl.bucket i).map (fun p ↦ p.2.length)).sum := by
  unfold totalListSize
  exact foldl_add_finRange (fun i ↦ ((tbl.bucket i).map (fun p ↦ p.2.length)).sum)

theorem totalListSize_empty {K E : Type} (m : ℕ) :
    (empty (K := K) (V := List E) m).totalListSize = 0 := by
  simp [totalListSize_eq_sum, bucket_empty]

end BucketMap

end ChainedHashTable

section AssociationListOps

/-- Computable association-list lookup returning `(value?, comparisonSteps)`. -/
@[expose]
def assocLookup {K V : Type} [DecidableEq K] (k : K) : List (K × V) → Option V × ℕ
  | [] => (none, 1)
  | (k', v) :: rest =>
    if k' = k then (some v, 1)
    else
      let res := assocLookup k rest
      (res.1, res.2 + 1)

theorem assocLookup_cost_le {K V : Type} [DecidableEq K] (k : K) (l : List (K × V)) :
    (assocLookup k l).2 ≤ l.length + 1 := by
  induction l with
  | nil => simp [assocLookup]
  | cons p rest ih =>
    dsimp [assocLookup]
    split_ifs <;> simp only <;> omega

theorem assocLookup_eq_some_iff {K V : Type} [DecidableEq K] {k : K} {l : List (K × V)}
    (hnd : (l.map Prod.fst).Nodup) (v : V) :
    (assocLookup k l).1 = some v ↔ (k, v) ∈ l := by
  induction l with
  | nil => simp [assocLookup]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    dsimp [assocLookup]
    split_ifs with hkk
    · subst hkk
      simp only [Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · intro h; left; exact h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd ⟨(k', v), h, rfl⟩ hnd.1
    · rw [ih hnd.2]
      simp [List.mem_cons, Ne.symm hkk]

theorem assocLookup_eq_none_iff {K V : Type} [DecidableEq K] (k : K) (l : List (K × V)) :
    (assocLookup k l).1 = none ↔ ∀ v : V, (k, v) ∉ l := by
  induction l with
  | nil => simp [assocLookup]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    dsimp [assocLookup]
    split_ifs with hkk
    · subst hkk
      simp only [false_iff, not_forall, not_not]
      exact ⟨v', List.mem_cons_self⟩
    · rw [ih]
      simp only [List.mem_cons, Prod.mk.injEq, not_or]
      constructor
      · intro h v; exact ⟨fun h1 ↦ hkk h1.1.symm, h v⟩
      · intro h v; exact (h v).2

/-- Computable symmetric-difference toggle on a `Unit`-valued association bucket. -/
@[expose]
def assocToggle {K : Type} [DecidableEq K] (k : K) : List (K × Unit) → List (K × Unit) × ℕ
  | [] => ([(k, ())], 1)
  | (k', v) :: rest =>
    if k' = k then (rest, 1)
    else
      let res := assocToggle k rest
      ((k', v) :: res.1, res.2 + 1)

theorem assocToggle_cost_le {K : Type} [DecidableEq K] (k : K) (l : List (K × Unit)) :
    (assocToggle k l).2 ≤ l.length + 1 := by
  induction l with
  | nil => simp [assocToggle]
  | cons p rest ih =>
    dsimp [assocToggle]
    split_ifs <;> simp only <;> omega

theorem assocToggle_mem_iff {K : Type} [DecidableEq K] {k : K} {l : List (K × Unit)}
    (hnd : (l.map Prod.fst).Nodup) (x : K) :
    (x, ()) ∈ (assocToggle k l).1 ↔ ((x, ()) ∈ l ↔ x ≠ k) := by
  induction l with
  | nil =>
    simp [assocToggle, eq_comm]
  | cons p rest ih =>
    rcases p with ⟨k', ⟨⟩⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    dsimp [assocToggle]
    split_ifs with hkk
    · subst hkk
      simp only [List.mem_cons, Prod.mk.injEq, and_true]
      constructor
      · intro hx
        have hne : x ≠ k' := fun h ↦ by subst h; exact hnd.1 ⟨(x, ()), hx, rfl⟩
        exact ⟨fun _ ↦ hne, fun _ ↦ Or.inr hx⟩
      · intro h
        have hne : x ≠ k' := by
          intro hxeq
          subst hxeq
          exact (h.1 (Or.inl rfl)) rfl
        rcases h.2 hne with rfl | hx
        · exact absurd rfl hne
        · exact hx
    · rw [List.mem_cons, ih hnd.2]
      simp only [List.mem_cons, Prod.mk.injEq, and_true]
      by_cases hxk' : x = k'
      · subst hxk'
        simp [hkk]
      · simp [hxk']

theorem assocToggle_nodup {K : Type} [DecidableEq K] (k : K) {l : List (K × Unit)}
    (hnd : (l.map Prod.fst).Nodup) :
    (((assocToggle k l).1).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [assocToggle]
  | cons p rest ih =>
    rcases p with ⟨k', ⟨⟩⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp [assocToggle]
    split_ifs with hkk
    · exact hnd.2
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨⟨x, ⟨⟩⟩, hx, rfl⟩
      rw [assocToggle_mem_iff hnd.2 x] at hx
      have hx' : (x, ()) ∈ rest := hx.2 hkk
      exact hnd.1 (List.mem_map.mpr ⟨(x, ()), hx', rfl⟩)

theorem assocToggle_sub_keys {K : Type} [DecidableEq K] (k : K) {l : List (K × Unit)}
    (hnd : (l.map Prod.fst).Nodup) {p : K × Unit} (hp : p ∈ (assocToggle k l).1) :
    p.1 = k ∨ p ∈ l := by
  rcases p with ⟨x, ⟨⟩⟩
  rw [assocToggle_mem_iff hnd x] at hp
  by_cases hxk : x = k
  · exact Or.inl hxk
  · exact Or.inr (hp.2 hxk)

/-- Computable idempotent insertion on a `Unit`-valued association bucket. -/
@[expose]
def assocInsertUnit {K : Type} [DecidableEq K] (k : K) : List (K × Unit) → List (K × Unit) × ℕ
  | [] => ([(k, ())], 1)
  | (k', v) :: rest =>
    if k' = k then ((k', v) :: rest, 1)
    else
      let res := assocInsertUnit k rest
      ((k', v) :: res.1, res.2 + 1)

theorem assocInsertUnit_cost_le {K : Type} [DecidableEq K] (k : K) (l : List (K × Unit)) :
    (assocInsertUnit k l).2 ≤ l.length + 1 := by
  induction l with
  | nil => simp [assocInsertUnit]
  | cons p rest ih =>
    dsimp [assocInsertUnit]
    split_ifs <;> simp only <;> omega

theorem assocInsertUnit_mem_iff {K : Type} [DecidableEq K] (k : K) (l : List (K × Unit)) (x : K) :
    (x, ()) ∈ (assocInsertUnit k l).1 ↔ x = k ∨ (x, ()) ∈ l := by
  induction l with
  | nil => simp [assocInsertUnit]
  | cons p rest ih =>
    rcases p with ⟨k', ⟨⟩⟩
    dsimp [assocInsertUnit]
    split_ifs with hkk
    · subst hkk
      simp only [List.mem_cons, Prod.mk.injEq, and_true]
      tauto
    · simp only [List.mem_cons, Prod.mk.injEq, and_true, ih]
      tauto

theorem assocInsertUnit_nodup {K : Type} [DecidableEq K] (k : K) {l : List (K × Unit)}
    (hnd : (l.map Prod.fst).Nodup) :
    (((assocInsertUnit k l).1).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [assocInsertUnit]
  | cons p rest ih =>
    rcases p with ⟨k', ⟨⟩⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp [assocInsertUnit]
    split_ifs with hkk
    · simpa [List.map_cons, List.nodup_cons] using hnd
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨⟨x, ⟨⟩⟩, hx, rfl⟩
      rw [assocInsertUnit_mem_iff] at hx
      rcases hx with rfl | hx'
      · exact hkk rfl
      · exact hnd.1 (List.mem_map.mpr ⟨(x, ()), hx', rfl⟩)

/-- Computable incidence-list append on a `List E`-valued association bucket. -/
@[expose]
def assocPushList {K E : Type} [DecidableEq K] (k : K) (e : E) :
    List (K × List E) → List (K × List E) × ℕ
  | [] => ([(k, [e])], 1)
  | (k', es) :: rest =>
    if k' = k then ((k', e :: es) :: rest, 1)
    else
      let res := assocPushList k e rest
      ((k', es) :: res.1, res.2 + 1)

theorem assocPushList_cost_le {K E : Type} [DecidableEq K] (k : K) (e : E)
    (l : List (K × List E)) : (assocPushList k e l).2 ≤ l.length + 1 := by
  induction l with
  | nil => simp [assocPushList]
  | cons p rest ih =>
    dsimp [assocPushList]
    split_ifs <;> simp only <;> omega

theorem assocPushList_keys {K E : Type} [DecidableEq K] (k : K) (e : E)
    (l : List (K × List E)) (x : K) :
    x ∈ ((assocPushList k e l).1.map Prod.fst) ↔ x = k ∨ x ∈ l.map Prod.fst := by
  induction l with
  | nil => simp [assocPushList]
  | cons p rest ih =>
    rcases p with ⟨k', es⟩
    dsimp [assocPushList]
    split_ifs with hkk
    · subst hkk
      simp only [List.map_cons, List.mem_cons]
      tauto
    · simp only [List.map_cons, List.mem_cons, ih]
      tauto

theorem assocPushList_nodup {K E : Type} [DecidableEq K] (k : K) (e : E)
    {l : List (K × List E)} (hnd : (l.map Prod.fst).Nodup) :
    (((assocPushList k e l).1).map Prod.fst).Nodup := by
  induction l with
  | nil => simp [assocPushList]
  | cons p rest ih =>
    rcases p with ⟨k', es⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp [assocPushList]
    split_ifs with hkk
    · simpa [List.map_cons, List.nodup_cons] using hnd
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hnd.2⟩
      rw [assocPushList_keys]
      rintro (rfl | hmem)
      · exact hkk rfl
      · exact hnd.1 hmem

theorem assocPushList_lookup_self {K E : Type} [DecidableEq K] (k : K) (e : E)
    {l : List (K × List E)} (hnd : (l.map Prod.fst).Nodup) :
    ∃ es, (assocLookup k (assocPushList k e l).1).1 = some (e :: es) ∧
      ((assocLookup k l).1 = none ∧ es = [] ∨ (assocLookup k l).1 = some es) := by
  induction l with
  | nil =>
    exact ⟨[], by simp [assocPushList, assocLookup]⟩
  | cons p rest ih =>
    rcases p with ⟨k', es'⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    dsimp [assocPushList]
    split_ifs with hkk
    · subst hkk
      refine ⟨es', ?_, Or.inr ?_⟩ <;> simp [assocLookup]
    · obtain ⟨es, h1, h2⟩ := ih hnd.2
      refine ⟨es, ?_, ?_⟩
      · simpa [assocLookup, hkk] using h1
      · simpa [assocLookup, hkk] using h2

theorem assocPushList_lookup_ne {K E : Type} [DecidableEq K] {k x : K} (e : E)
    (hxk : x ≠ k) (l : List (K × List E)) :
    (assocLookup x (assocPushList k e l).1).1 = (assocLookup x l).1 := by
  induction l with
  | nil =>
    simp [assocPushList, assocLookup, Ne.symm hxk]
  | cons p rest ih =>
    rcases p with ⟨k', es'⟩
    dsimp [assocPushList]
    split_ifs with hkk
    · subst hkk
      simp [assocLookup, Ne.symm hxk]
    · dsimp [assocLookup]
      split_ifs with hkx
      · rfl
      · exact ih

theorem assocPushList_sum_length {K E : Type} [DecidableEq K] (k : K) (e : E)
    (l : List (K × List E)) :
    ((assocPushList k e l).1.map (fun p ↦ p.2.length)).sum =
      (l.map (fun p ↦ p.2.length)).sum + 1 := by
  induction l with
  | nil => simp [assocPushList]
  | cons p rest ih =>
    rcases p with ⟨k', es'⟩
    dsimp [assocPushList]
    split_ifs with hkk
    · simp [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons, ih]; omega

end AssociationListOps

namespace BucketMap

/-- Lookup `k` in `tbl`, returning `(Option V, executedStepCost)`. -/
@[expose]
def lookupCost {K V : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    (tbl : BucketMap K V m) (k : K) : Option V × ℕ :=
  let res := assocLookup k (tbl.bucket (h k))
  (res.1, res.2 + 1)

/-- Membership test for `k` in a `Unit`-valued `BucketMap`, returning `(Bool, executedStepCost)`. -/
@[expose]
def memCost {K : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    (tbl : BucketMap K Unit m) (k : K) : Bool × ℕ :=
  let res := tbl.lookupCost h k
  (res.1.isSome, res.2)

theorem lookupCost_le {K V : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    (tbl : BucketMap K V m) (k : K) :
    (tbl.lookupCost h k).2 ≤ (tbl.bucket (h k)).length + 2 := by
  have := assocLookup_cost_le k (tbl.bucket (h k))
  simp only [lookupCost]
  omega

@[simp]
theorem lookupCost_empty {K V : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m) (k : K) :
    ((empty (K := K) (V := V) m).lookupCost h k).1 = none := by
  simp [lookupCost, bucket_empty, assocLookup]

theorem memCost_fst_iff {K : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    {tbl : BucketMap K Unit m} (hwf : WellFormed h tbl) (k : K) :
    (tbl.memCost h k).1 = true ↔ k ∈ tbl.keyFinset := by
  simp only [memCost, lookupCost, Option.isSome_iff_exists, mem_keyFinset_iff h hwf]
  constructor
  · rintro ⟨⟨⟩, hv⟩
    exact ⟨(), (assocLookup_eq_some_iff (hwf (h k)).1 ()).mp hv⟩
  · rintro ⟨⟨⟩, hv⟩
    exact ⟨(), (assocLookup_eq_some_iff (hwf (h k)).1 ()).mpr hv⟩

theorem memCost_le {K : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    (tbl : BucketMap K Unit m) (k : K) :
    (tbl.memCost h k).2 ≤ (tbl.bucket (h k)).length + 2 :=
  tbl.lookupCost_le h k

/-- Toggle `k` in a `Unit`-valued `BucketMap`, returning `(updatedTable, executedStepCost)`. -/
@[expose]
def toggleCost {K : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    (tbl : BucketMap K Unit m) (k : K) : BucketMap K Unit m × ℕ :=
  let i := h k
  let res := assocToggle k (tbl.bucket i)
  (tbl.setBucket i res.1, res.2 + 1)

theorem toggleCost_le {K : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    (tbl : BucketMap K Unit m) (k : K) :
    (tbl.toggleCost h k).2 ≤ (tbl.bucket (h k)).length + 2 := by
  have := assocToggle_cost_le k (tbl.bucket (h k))
  simp only [toggleCost]
  omega

theorem toggleCost_wellFormed {K : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    {tbl : BucketMap K Unit m} (hwf : WellFormed h tbl) (k : K) :
    WellFormed h (tbl.toggleCost h k).1 := by
  intro j
  dsimp [toggleCost]
  by_cases hj : j = h k
  · subst hj
    rw [bucket_setBucket_self]
    refine ⟨assocToggle_nodup k (hwf (h k)).1, ?_⟩
    intro p hp
    rcases assocToggle_sub_keys k (hwf (h k)).1 hp with hpk | hmem
    · exact hpk ▸ rfl
    · exact (hwf (h k)).2 p hmem
  · rw [bucket_setBucket_ne _ hj]
    exact hwf j

theorem toggleCost_keyFinset {K : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    {tbl : BucketMap K Unit m} (hwf : WellFormed h tbl) (k : K) :
    (tbl.toggleCost h k).1.keyFinset =
      if k ∈ tbl.keyFinset then tbl.keyFinset.erase k else insert k tbl.keyFinset := by
  have hwf' := toggleCost_wellFormed h hwf k
  ext x
  rw [mem_keyFinset_iff h hwf', toggleCost]
  dsimp only
  by_cases hxk : h x = h k
  · rw [hxk, bucket_setBucket_self]
    have hunit_iff : ∀ l : List (K × Unit), (∃ v : Unit, (x, v) ∈ l) ↔ (x, ()) ∈ l :=
      fun l ↦ ⟨fun ⟨⟨⟩, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩
    rw [hunit_iff, assocToggle_mem_iff (hwf (h k)).1 x]
    have hmem_x : (x, ()) ∈ tbl.bucket (h k) ↔ x ∈ tbl.keyFinset := by
      rw [← hxk, mem_keyFinset_iff h hwf]
      exact (hunit_iff _).symm
    rw [hmem_x]
    by_cases hk : k ∈ tbl.keyFinset
    · simp only [hk, ↓reduceIte, Finset.mem_erase, ne_eq]
      by_cases hxeq : x = k
      · subst hxeq; simp [hk]
      · simp [hxeq]
    · simp only [hk, ↓reduceIte, Finset.mem_insert]
      constructor
      · intro hx
        by_cases hxeq : x = k
        · exact Or.inl hxeq
        · exact Or.inr (hx.2 hxeq)
      · rintro (rfl | hx)
        · exact ⟨fun h1 ↦ absurd h1 hk, fun h1 ↦ absurd rfl h1⟩
        · have hxne : x ≠ k := fun h1 ↦ by subst h1; exact hk hx
          exact ⟨fun _ ↦ hxne, fun _ ↦ hx⟩
  · rw [bucket_setBucket_ne _ hxk, ← mem_keyFinset_iff h hwf]
    have hxne : x ≠ k := fun h1 ↦ hxk (congrArg h h1)
    by_cases hk : k ∈ tbl.keyFinset <;> simp [hk, hxne]

/-- Idempotently insert `k` into a `Unit`-valued `BucketMap`. -/
@[expose]
def insertUnitCost {K : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    (tbl : BucketMap K Unit m) (k : K) : BucketMap K Unit m × ℕ :=
  let i := h k
  let res := assocInsertUnit k (tbl.bucket i)
  (tbl.setBucket i res.1, res.2 + 1)

theorem insertUnitCost_le {K : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    (tbl : BucketMap K Unit m) (k : K) :
    (tbl.insertUnitCost h k).2 ≤ (tbl.bucket (h k)).length + 2 := by
  have := assocInsertUnit_cost_le k (tbl.bucket (h k))
  simp only [insertUnitCost]
  omega

theorem insertUnitCost_wellFormed {K : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    {tbl : BucketMap K Unit m} (hwf : WellFormed h tbl) (k : K) :
    WellFormed h (tbl.insertUnitCost h k).1 := by
  intro j
  dsimp [insertUnitCost]
  by_cases hj : j = h k
  · subst hj
    rw [bucket_setBucket_self]
    refine ⟨assocInsertUnit_nodup k (hwf (h k)).1, ?_⟩
    intro p hp
    rcases p with ⟨x, ⟨⟩⟩
    rw [assocInsertUnit_mem_iff] at hp
    rcases hp with rfl | hmem
    · rfl
    · exact (hwf (h k)).2 (x, ()) hmem
  · rw [bucket_setBucket_ne _ hj]
    exact hwf j

theorem insertUnitCost_keyFinset {K : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    {tbl : BucketMap K Unit m} (hwf : WellFormed h tbl) (k : K) :
    (tbl.insertUnitCost h k).1.keyFinset = insert k tbl.keyFinset := by
  have hwf' := insertUnitCost_wellFormed h hwf k
  ext x
  rw [mem_keyFinset_iff h hwf', insertUnitCost]
  dsimp only
  by_cases hxk : h x = h k
  · rw [hxk, bucket_setBucket_self]
    have hunit_iff : ∀ l : List (K × Unit), (∃ v : Unit, (x, v) ∈ l) ↔ (x, ()) ∈ l :=
      fun l ↦ ⟨fun ⟨⟨⟩, h⟩ ↦ h, fun h ↦ ⟨(), h⟩⟩
    rw [hunit_iff, assocInsertUnit_mem_iff, Finset.mem_insert, ← hxk, mem_keyFinset_iff h hwf,
      hunit_iff]
  · rw [bucket_setBucket_ne _ hxk, ← mem_keyFinset_iff h hwf, Finset.mem_insert]
    have hxne : x ≠ k := fun h1 ↦ hxk (congrArg h h1)
    simp [hxne]

/-- Append `e` to the `List E` associated with key `k` in `tbl`. -/
@[expose]
def pushListCost {K E : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    (tbl : BucketMap K (List E) m) (k : K) (e : E) : BucketMap K (List E) m × ℕ :=
  let i := h k
  let res := assocPushList k e (tbl.bucket i)
  (tbl.setBucket i res.1, res.2 + 1)

theorem pushListCost_le {K E : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    (tbl : BucketMap K (List E) m) (k : K) (e : E) :
    (tbl.pushListCost h k e).2 ≤ (tbl.bucket (h k)).length + 2 := by
  have := assocPushList_cost_le k e (tbl.bucket (h k))
  simp only [pushListCost]
  omega

theorem pushListCost_wellFormed {K E : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    {tbl : BucketMap K (List E) m} (hwf : WellFormed h tbl) (k : K) (e : E) :
    WellFormed h (tbl.pushListCost h k e).1 := by
  intro j
  dsimp [pushListCost]
  by_cases hj : j = h k
  · subst hj
    rw [bucket_setBucket_self]
    refine ⟨assocPushList_nodup k e (hwf (h k)).1, ?_⟩
    intro p hp
    have hpkey : p.1 ∈ ((assocPushList k e (tbl.bucket (h k))).1.map Prod.fst) :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [assocPushList_keys] at hpkey
    rcases hpkey with hpk | hmem
    · exact hpk ▸ rfl
    · rw [List.mem_map] at hmem
      rcases hmem with ⟨q, hq, hqeq⟩
      rw [← hqeq]
      exact (hwf (h k)).2 q hq
  · rw [bucket_setBucket_ne _ hj]
    exact hwf j

theorem pushListCost_keyFinset {K E : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    {tbl : BucketMap K (List E) m} (hwf : WellFormed h tbl) (k : K) (e : E) :
    (tbl.pushListCost h k e).1.keyFinset = insert k tbl.keyFinset := by
  have hwf' := pushListCost_wellFormed h hwf k e
  ext x
  rw [mem_keyFinset_iff h hwf', pushListCost]
  dsimp only
  by_cases hxk : h x = h k
  · rw [hxk, bucket_setBucket_self]
    constructor
    · rintro ⟨es, hes⟩
      have hxmem : x ∈ ((assocPushList k e (tbl.bucket (h k))).1.map Prod.fst) :=
        List.mem_map.mpr ⟨(x, es), hes, rfl⟩
      rw [assocPushList_keys] at hxmem
      rcases hxmem with rfl | hxold
      · exact Finset.mem_insert_self _ _
      · rw [List.mem_map] at hxold
        rcases hxold with ⟨⟨a, b⟩, hab, rfl⟩
        exact Finset.mem_insert_of_mem ((mem_keyFinset_iff h hwf a).mpr ⟨b, hxk ▸ hab⟩)
    · rw [Finset.mem_insert]
      rintro (rfl | hxold)
      · obtain ⟨es, hes, _⟩ := assocPushList_lookup_self x e (hwf (h x)).1
        exact ⟨e :: es, (assocLookup_eq_some_iff (assocPushList_nodup x e (hwf (h x)).1)
          (e :: es)).mp hes⟩
      · rw [mem_keyFinset_iff h hwf] at hxold
        obtain ⟨es, hes⟩ := hxold
        by_cases hxkeq : x = k
        · subst hxkeq
          obtain ⟨es', hes', _⟩ := assocPushList_lookup_self x e (hwf (h x)).1
          exact ⟨e :: es', (assocLookup_eq_some_iff (assocPushList_nodup x e (hwf (h x)).1)
            (e :: es')).mp hes'⟩
        · have hne_lk := assocPushList_lookup_ne e hxkeq (tbl.bucket (h k))
          have hsome : (assocLookup x (tbl.bucket (h k))).1 = some es :=
            (assocLookup_eq_some_iff (hwf (h k)).1 es).mpr (hxk ▸ hes)
          rw [hsome] at hne_lk
          exact ⟨es, (assocLookup_eq_some_iff (assocPushList_nodup k e (hwf (h k)).1) es).mp
            hne_lk⟩
  · rw [bucket_setBucket_ne _ hxk, ← mem_keyFinset_iff h hwf, Finset.mem_insert]
    have hxne : x ≠ k := fun h1 ↦ hxk (congrArg h h1)
    simp [hxne]

theorem pushListCost_totalListSize {K E : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    (tbl : BucketMap K (List E) m) (k : K) (e : E) :
    (tbl.pushListCost h k e).1.totalListSize = tbl.totalListSize + 1 := by
  rw [totalListSize_eq_sum, totalListSize_eq_sum, pushListCost]
  dsimp only
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (h k)),
    ← Finset.add_sum_erase _ (fun i ↦ ((tbl.bucket i).map (fun p ↦ p.2.length)).sum)
      (Finset.mem_univ (h k))]
  rw [bucket_setBucket_self, assocPushList_sum_length]
  have hrest :
      ∑ i ∈ Finset.univ.erase (h k),
        (((tbl.setBucket (h k) (assocPushList k e (tbl.bucket (h k))).1).bucket i).map
          (fun p ↦ p.2.length)).sum =
      ∑ i ∈ Finset.univ.erase (h k),
        ((tbl.bucket i).map (fun p ↦ p.2.length)).sum := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [bucket_setBucket_ne _ (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  omega

theorem lookupCost_pushList_self {K E : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    {tbl : BucketMap K (List E) m} (hwf : WellFormed h tbl) (k : K) (e : E) :
    ((tbl.pushListCost h k e).1.lookupCost h k).1 =
      some (e :: ((tbl.lookupCost h k).1.getD [])) := by
  simp only [lookupCost, pushListCost, bucket_setBucket_self]
  obtain ⟨es, hes1, hes2⟩ := assocPushList_lookup_self k e (hwf (h k)).1
  rw [hes1]
  rcases hes2 with ⟨hnone, rfl⟩ | hsome
  · rw [hnone]; rfl
  · rw [hsome]; rfl

theorem lookupCost_pushList_ne {K E : Type} [DecidableEq K] {m : ℕ} (h : K → Fin m)
    (tbl : BucketMap K (List E) m) {k x : K} (hxk : x ≠ k) (e : E) :
    ((tbl.pushListCost h k e).1.lookupCost h x).1 = (tbl.lookupCost h x).1 := by
  simp only [lookupCost, pushListCost]
  by_cases hhash : h x = h k
  · rw [hhash, bucket_setBucket_self, assocPushList_lookup_ne e hxk]
  · rw [bucket_setBucket_ne tbl hhash]

private lemma bucket_eq_nil_or_singleton_of_injOn {K V : Type} [DecidableEq K] {m : ℕ}
    {h : K → Fin m} {tbl : BucketMap K V m} {S : Finset K}
    (hwf : WellFormed h tbl) (hsub : tbl.keyFinset ⊆ S) (hinj : Set.InjOn h S)
    {k : K} (hk : k ∈ S) :
    tbl.bucket (h k) = [] ∨ ∃ v : V, tbl.bucket (h k) = [(k, v)] := by
  have hkey : ∀ p ∈ tbl.bucket (h k), p.1 = k := by
    intro p hp
    have hp_key : p.1 ∈ tbl.keyFinset := by
      rw [keyFinset_def, List.mem_toFinset, List.mem_map]
      exact ⟨p, (mem_entries_iff tbl p).mpr ⟨h k, hp⟩, rfl⟩
    exact hinj (hsub hp_key) hk ((hwf (h k)).2 p hp)
  have hnd : ((tbl.bucket (h k)).map Prod.fst).Nodup := (hwf (h k)).1
  cases hb : tbl.bucket (h k) with
  | nil => exact Or.inl rfl
  | cons p rest =>
    have hp1 : p.1 = k := hkey p (hb ▸ List.mem_cons_self)
    cases rest with
    | nil =>
      refine Or.inr ⟨p.2, ?_⟩
      rcases p with ⟨k', v⟩
      dsimp only at hp1
      subst hp1
      rfl
    | cons q rest' =>
      exfalso
      have hq1 : q.1 = k := hkey q (hb ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hb, List.map_cons, List.map_cons, List.nodup_cons] at hnd
      exact hnd.1 (hp1 ▸ hq1 ▸ List.mem_cons_self)

theorem toggleCost_eq_two_of_injOn {K : Type} [DecidableEq K] {m : ℕ}
    {h : K → Fin m} {tbl : BucketMap K Unit m} {S : Finset K}
    (hwf : WellFormed h tbl) (hsub : tbl.keyFinset ⊆ S) (hinj : Set.InjOn h S)
    {k : K} (hk : k ∈ S) :
    (tbl.toggleCost h k).2 = 2 := by
  rcases bucket_eq_nil_or_singleton_of_injOn hwf hsub hinj hk with hnil | ⟨⟨⟩, hsing⟩
  · simp [toggleCost, hnil, assocToggle]
  · simp [toggleCost, hsing, assocToggle]

theorem memCost_eq_two_of_injOn {K : Type} [DecidableEq K] {m : ℕ}
    {h : K → Fin m} {tbl : BucketMap K Unit m} {S : Finset K}
    (hwf : WellFormed h tbl) (hsub : tbl.keyFinset ⊆ S) (hinj : Set.InjOn h S)
    {k : K} (hk : k ∈ S) :
    (tbl.memCost h k).2 = 2 := by
  rcases bucket_eq_nil_or_singleton_of_injOn hwf hsub hinj hk with hnil | ⟨⟨⟩, hsing⟩
  · simp [memCost, lookupCost, hnil, assocLookup]
  · simp [memCost, lookupCost, hsing, assocLookup]

theorem insertUnitCost_eq_two_of_injOn {K : Type} [DecidableEq K] {m : ℕ}
    {h : K → Fin m} {tbl : BucketMap K Unit m} {S : Finset K}
    (hwf : WellFormed h tbl) (hsub : tbl.keyFinset ⊆ S) (hinj : Set.InjOn h S)
    {k : K} (hk : k ∈ S) :
    (tbl.insertUnitCost h k).2 = 2 := by
  rcases bucket_eq_nil_or_singleton_of_injOn hwf hsub hinj hk with hnil | ⟨⟨⟩, hsing⟩
  · simp [insertUnitCost, hnil, assocInsertUnit]
  · simp [insertUnitCost, hsing, assocInsertUnit]

theorem pushListCost_eq_two_of_injOn {K E : Type} [DecidableEq K] {m : ℕ}
    {h : K → Fin m} {tbl : BucketMap K (List E) m} {S : Finset K}
    (hwf : WellFormed h tbl) (hsub : tbl.keyFinset ⊆ S) (hinj : Set.InjOn h S)
    {k : K} (hk : k ∈ S) (e : E) :
    (tbl.pushListCost h k e).2 = 2 := by
  rcases bucket_eq_nil_or_singleton_of_injOn hwf hsub hinj hk with hnil | ⟨es, hsing⟩
  · simp [pushListCost, hnil, assocPushList]
  · simp [pushListCost, hsing, assocPushList]

theorem lookupCost_eq_two_of_injOn {K V : Type} [DecidableEq K] {m : ℕ}
    {h : K → Fin m} {tbl : BucketMap K V m} {S : Finset K}
    (hwf : WellFormed h tbl) (hsub : tbl.keyFinset ⊆ S) (hinj : Set.InjOn h S)
    {k : K} (hk : k ∈ S) :
    (tbl.lookupCost h k).2 = 2 := by
  rcases bucket_eq_nil_or_singleton_of_injOn hwf hsub hinj hk with hnil | ⟨v, hsing⟩
  · simp [lookupCost, hnil, assocLookup]
  · simp [lookupCost, hsing, assocLookup]

end BucketMap

section UniversalHashingExpectation

/-- Expected value of a `ℕ`-valued function under the uniform distribution on a finite probability
space `Ω`. -/
noncomputable def expectedNat {Ω : Type*} [Fintype Ω] (f : Ω → ℕ) : ℝ :=
  (∑ ω : Ω, (f ω : ℝ)) / (Fintype.card Ω : ℝ)

theorem expectedNat_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℕ) :
    expectedNat (fun _ : Ω ↦ c) = c := by
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [expectedNat, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

theorem expectedNat_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℕ) :
    expectedNat (fun ω ↦ f ω + g ω) = expectedNat f + expectedNat g := by
  simp [expectedNat, Finset.sum_add_distrib, add_div]

theorem expectedNat_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℕ) :
    expectedNat (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, expectedNat (f i) := by
  simp only [expectedNat, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

theorem expectedNat_le_of_le {Ω : Type*} [Fintype Ω] {f : Ω → ℕ} {B : ℝ}
    (h : ∀ ω : Ω, (f ω : ℝ) ≤ B) (hΩ : Nonempty Ω) :
    expectedNat f ≤ B := by
  have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  rw [expectedNat, div_le_iff₀ hpos]
  calc
    ∑ ω : Ω, (f ω : ℝ) ≤ ∑ _ω : Ω, B := Finset.sum_le_sum fun ω _ ↦ h ω
    _ = B * Fintype.card Ω := by simp [mul_comm]

theorem expectedNat_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℕ} (h : ∀ ω, f ω ≤ g ω) :
    expectedNat f ≤ expectedNat g := by
  unfold expectedNat
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun ω _ ↦ Nat.cast_le.mpr (h ω)) (Nat.cast_nonneg _)

theorem expectedNat_prod_left {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (f : Ω₁ → ℕ) :
    expectedNat (fun ω : Ω₁ × Ω₂ ↦ f ω.1) = expectedNat f := by
  have h2 : (Fintype.card Ω₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [expectedNat, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_comm (Fintype.card Ω₁ : ℝ), mul_div_mul_left _ _ h2]

theorem expectedNat_prod_right {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁]
    (g : Ω₂ → ℕ) :
    expectedNat (fun ω : Ω₁ × Ω₂ ↦ g ω.2) = expectedNat g := by
  have h1 : (Fintype.card Ω₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [expectedNat, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ h1]

/-- Universal-hashing collision bound on a finite key universe `U`: for all distinct `x, y ∈ U`,
`Pr[h ω x = h ω y] ≤ 1 / m`. -/
def IsUniversalOn {K Ω : Type*} [Fintype Ω] (U : Finset K) (m : ℕ) (h : Ω → K → Fin m) :
    Prop :=
  Nonempty Ω ∧
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (Finset.univ.filter fun ω : Ω ↦ h ω x = h ω y).card * m ≤
      Fintype.card Ω

theorem IsUniversalOn.nonempty {K Ω : Type*} [Fintype Ω] {U : Finset K} {m : ℕ}
    {h : Ω → K → Fin m} (hu : IsUniversalOn U m h) : Nonempty Ω :=
  hu.1

theorem IsUniversalOn.of_bound {K Ω : Type*} [Fintype Ω] {U : Finset K} {m : ℕ}
    {h : Ω → K → Fin m} (hne : Nonempty Ω)
    (hcoll : ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      (Finset.univ.filter fun ω : Ω ↦ h ω x = h ω y).card * m ≤ Fintype.card Ω) :
    IsUniversalOn U m h :=
  ⟨hne, hcoll⟩

theorem IsUniversalOn.card_filter_le {K Ω : Type*} [Fintype Ω] {U : Finset K} {m : ℕ}
    {h : Ω → K → Fin m} (hu : IsUniversalOn U m h) {x y : K} (hx : x ∈ U) (hy : y ∈ U)
    (hne : x ≠ y) :
    (Finset.univ.filter fun ω : Ω ↦ h ω x = h ω y).card * m ≤ Fintype.card Ω :=
  hu.2 x hx y hy hne

/-- For any universal hash family on `U`, any subset `S ⊆ U`, and any query key `k ∈ U`, the
expected number of keys in `S` colliding with `k` is at most `1 + |S| / m`. -/
theorem expected_filter_hash_card_le {K Ω : Type*} [Fintype Ω]
    {U S : Finset K} {m : ℕ} (hm : 0 < m) {h : Ω → K → Fin m}
    (huniv : IsUniversalOn U m h) (hSU : S ⊆ U) {k : K} (hk : k ∈ U) :
    expectedNat (fun ω ↦ (S.filter fun k' ↦ h ω k' = h ω k).card) ≤ 1 + (S.card : ℝ) / m := by
  classical
  obtain ⟨hΩ, hcoll⟩ := huniv
  have hΩpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsum_eq :
      ∑ ω : Ω, ((S.filter fun k' ↦ h ω k' = h ω k).card : ℝ) =
        ∑ k' ∈ S, ((Finset.univ.filter fun ω : Ω ↦ h ω k' = h ω k).card : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
  have hterm : ∀ k' ∈ S,
      ((Finset.univ.filter fun ω : Ω ↦ h ω k' = h ω k).card : ℝ) ≤
        (if k' = k then (Fintype.card Ω : ℝ) else (Fintype.card Ω : ℝ) / m) := by
    intro k' hk'
    split_ifs with heq
    · subst heq
      simp
    · rw [le_div_iff₀ hmpos]
      exact_mod_cast hcoll k' (hSU hk') k hk heq
  have hsum_le :
      ∑ ω : Ω, ((S.filter fun k' ↦ h ω k' = h ω k).card : ℝ) ≤
        (Fintype.card Ω : ℝ) + (S.card : ℝ) * ((Fintype.card Ω : ℝ) / m) := by
    rw [hsum_eq]
    calc
      ∑ k' ∈ S, ((Finset.univ.filter fun ω : Ω ↦ h ω k' = h ω k).card : ℝ)
        ≤ ∑ k' ∈ S, (if k' = k then (Fintype.card Ω : ℝ) else (Fintype.card Ω : ℝ) / m) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k' ∈ S, ((if k' = k then (Fintype.card Ω : ℝ) else 0) + (Fintype.card Ω : ℝ) / m) := by
          refine Finset.sum_le_sum fun k' _ ↦ ?_
          have hnonneg : (0 : ℝ) ≤ (Fintype.card Ω : ℝ) / m :=
            div_nonneg (Nat.cast_nonneg _) hmpos.le
          split_ifs <;> linarith
      _ = (∑ k' ∈ S, if k' = k then (Fintype.card Ω : ℝ) else 0) +
            (S.card : ℝ) * ((Fintype.card Ω : ℝ) / m) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card Ω : ℝ) + (S.card : ℝ) * ((Fintype.card Ω : ℝ) / m) := by
          gcongr
          by_cases hkS : k ∈ S
          · simp [Finset.sum_ite_eq', hkS]
          · simp [Finset.sum_ite_eq', hkS, Nat.cast_nonneg]
  rw [expectedNat, div_le_iff₀ hΩpos]
  calc
    ∑ ω : Ω, ((S.filter fun k' ↦ h ω k' = h ω k).card : ℝ)
      ≤ (Fintype.card Ω : ℝ) + (S.card : ℝ) * ((Fintype.card Ω : ℝ) / m) := hsum_le
    _ = (1 + (S.card : ℝ) / m) * (Fintype.card Ω : ℝ) := by ring

end UniversalHashingExpectation

section CarterWegmanFamily

/-- Seed space `{a ∈ Fin p | a ≠ 0} × Fin p` for a Carter--Wegman linear hash family mod prime
`p`. -/
abbrev CWSeed (p : ℕ) := {a : Fin p // a.1 ≠ 0} × Fin p

/-- Computable Carter--Wegman hash function `(a * x + b) mod p mod m` for `0 < m`. -/
@[expose]
def cwHash (p m : ℕ) (hm : 0 < m) (ω : CWSeed p) (x : ℕ) : Fin m :=
  ⟨((ω.1.1.1 * x + ω.2.1) % p) % m, Nat.mod_lt _ hm⟩

private lemma card_cwSeed {p : ℕ} (hp : 1 < p) :
    Fintype.card (CWSeed p) = (p - 1) * p := by
  have hpos : 0 < p := by omega
  have hne : Fintype.card {a : Fin p // a.1 ≠ 0} = p - 1 := by
    have hsub : {a : Fin p // a.1 ≠ 0} ≃ {a : Fin p // a ≠ ⟨0, hpos⟩} :=
      Equiv.subtypeEquivRight fun a ↦ by simp [Fin.ext_iff]
    rw [Fintype.card_congr hsub, Fintype.card_subtype_compl, Fintype.card_fin]
    simp
  rw [Fintype.card_prod, hne, Fintype.card_fin]

private lemma card_mod_collision_le (p m : ℕ) (hm : 0 < m) (r : Fin p) :
    (Finset.univ.filter fun s : Fin p ↦ s ≠ r ∧ s.1 % m = r.1 % m).card ≤ (p - 1) / m := by
  classical
  let k := r.1 % m
  let Q := (p - 1 - k) / m
  have hinj : Set.InjOn (fun s : Fin p ↦ s.1 / m)
      (Finset.univ.filter fun s : Fin p ↦ s ≠ r ∧ s.1 % m = k) := by
    intro s₁ hs₁ s₂ hs₂ hdiv
    rw [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
    apply Fin.ext
    have h1 := Nat.div_add_mod s₁.1 m
    have h2 := Nat.div_add_mod s₂.1 m
    have hm1 : s₁.1 % m = k := hs₁.2.2
    have hm2 : s₂.1 % m = k := hs₂.2.2
    have hdiv' : s₁.1 / m = s₂.1 / m := hdiv
    rw [← h1, ← h2, hm1, hm2, hdiv']
  have hsub :
      (Finset.univ.filter fun s : Fin p ↦ s ≠ r ∧ s.1 % m = k).image (fun s : Fin p ↦ s.1 / m) ⊆
        (Finset.range (Q + 1)).erase (r.1 / m) := by
    intro q hq
    rw [Finset.mem_image] at hq
    rcases hq with ⟨s, hs, rfl⟩
    rw [Finset.mem_filter] at hs
    have hslt : s.1 < p := s.2
    have hsdecomp : m * (s.1 / m) + k = s.1 := by
      rw [← hs.2.2]
      exact Nat.div_add_mod s.1 m
    have hqle : s.1 / m ≤ Q := by
      rw [Nat.le_div_iff_mul_le hm, mul_comm]
      omega
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.lt_succ_of_le hqle)⟩
    intro heq
    apply hs.2.1
    apply Fin.ext
    have h1 := Nat.div_add_mod s.1 m
    have h2 := Nat.div_add_mod r.1 m
    have hms : s.1 % m = k := hs.2.2
    have heq' : s.1 / m = r.1 / m := heq
    rw [heq', hms] at h1
    rw [← h1, h2]
  have hr_in : r.1 / m ∈ Finset.range (Q + 1) := by
    rw [Finset.mem_range]
    have hrlt : r.1 < p := r.2
    have hrdecomp : m * (r.1 / m) + k = r.1 := Nat.div_add_mod r.1 m
    have hqle : r.1 / m ≤ Q := by
      rw [Nat.le_div_iff_mul_le hm, mul_comm]
      omega
    exact Nat.lt_succ_of_le hqle
  calc
    (Finset.univ.filter fun s : Fin p ↦ s ≠ r ∧ s.1 % m = r.1 % m).card
      = ((Finset.univ.filter fun s : Fin p ↦ s ≠ r ∧ s.1 % m = k).image
          (fun s : Fin p ↦ s.1 / m)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range (Q + 1)).erase (r.1 / m)).card := Finset.card_le_card hsub
    _ = Q := by rw [Finset.card_erase_of_mem hr_in, Finset.card_range, Nat.add_sub_cancel]
    _ ≤ (p - 1) / m := Nat.div_le_div_right (Nat.sub_le _ _)

/-- Explicit Carter--Wegman universal hashing proof over `ZMod p` for any prime `p` strictly
exceeding all encoded keys in `U`. -/
theorem cwHash_isUniversalOn {K : Type*} {U : Finset K} (code : K → ℕ)
    (hcode_inj : Set.InjOn code U) {p m : ℕ} (hp : Nat.Prime p) (hm : 0 < m)
    (hbound : ∀ k ∈ U, code k < p) :
    IsUniversalOn U m (fun ω : CWSeed p ↦ fun k ↦ cwHash p m hm ω (code k)) := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hp1 : 1 < p := hp.one_lt
  have hpos : 0 < p := hp.pos
  refine ⟨⟨(⟨⟨1, hp1⟩, Nat.one_ne_zero⟩, ⟨0, hpos⟩)⟩, ?_⟩
  intro x hx y hy hxy
  have hcodene : code x ≠ code y := fun heq ↦ hxy (hcode_inj hx hy heq)
  have hxlt : code x < p := hbound x hx
  have hylt : code y < p := hbound y hy
  have hzmod_ne : (code x : ZMod p) ≠ (code y : ZMod p) := by
    intro heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at hv
    exact hcodene hv
  let toZ (a : Fin p) : ZMod p := (a.1 : ZMod p)
  have toZ_inj : Function.Injective toZ := by
    intro a b hab
    apply Fin.ext
    have hv := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at hv
  let φ : CWSeed p → Fin p × Fin p := fun ω ↦
    (⟨(ω.1.1.1 * code x + ω.2.1) % p, Nat.mod_lt _ hpos⟩,
     ⟨(ω.1.1.1 * code y + ω.2.1) % p, Nat.mod_lt _ hpos⟩)
  have hφ_inj : Function.Injective φ := by
    intro ω₁ ω₂ hω
    have h1 := congrArg (fun q ↦ (q.1.1 : ZMod p)) hω
    have h2 := congrArg (fun q ↦ (q.2.1 : ZMod p)) hω
    dsimp [φ] at h1 h2
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul] at h1 h2
    have hdiff :
        ((ω₁.1.1.1 : ZMod p) - (ω₂.1.1.1 : ZMod p)) * ((code x : ZMod p) - (code y : ZMod p)) =
          0 := by
      linear_combination h1 - h2
    have ha_eq : (ω₁.1.1.1 : ZMod p) = (ω₂.1.1.1 : ZMod p) := by
      rcases mul_eq_zero.mp hdiff with h0 | hxy0
      · exact sub_eq_zero.mp h0
      · exact absurd (sub_eq_zero.mp hxy0) hzmod_ne
    have hb_eq : (ω₁.2.1 : ZMod p) = (ω₂.2.1 : ZMod p) := by
      linear_combination h1 - (code x : ZMod p) * ha_eq
    exact Prod.ext (Subtype.ext (toZ_inj ha_eq)) (toZ_inj hb_eq)
  have hφ_mem : ∀ ω : CWSeed p,
      cwHash p m hm ω (code x) = cwHash p m hm ω (code y) →
        φ ω ∈ Finset.univ.filter fun rs : Fin p × Fin p ↦
          rs.2 ≠ rs.1 ∧ rs.2.1 % m = rs.1.1 % m := by
    intro ω hcoll
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro heq
      have h12 : (φ ω).2.1 = (φ ω).1.1 := congrArg Fin.val heq
      have hz : ((ω.1.1.1 : ZMod p) * ((code y : ZMod p) - (code x : ZMod p))) = 0 := by
        have hval := congrArg (fun t : ℕ ↦ (t : ZMod p)) h12
        dsimp [φ] at hval
        simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul] at hval
        linear_combination hval
      rcases mul_eq_zero.mp hz with ha0 | hxy0
      · apply ω.1.2
        have hv := congrArg ZMod.val ha0
        rw [ZMod.val_natCast_of_lt ω.1.1.2, ZMod.val_zero] at hv
        exact hv
      · exact hzmod_ne (sub_eq_zero.mp hxy0).symm
    · have hv := congrArg Fin.val hcoll
      dsimp [cwHash, φ] at hv ⊢
      exact hv.symm
  have hcard_target :
      (Finset.univ.filter fun rs : Fin p × Fin p ↦
          rs.2 ≠ rs.1 ∧ rs.2.1 % m = rs.1.1 % m).card ≤ p * ((p - 1) / m) := by
    have hsplit :
        (Finset.univ.filter fun rs : Fin p × Fin p ↦
            rs.2 ≠ rs.1 ∧ rs.2.1 % m = rs.1.1 % m).card =
          ∑ r : Fin p,
            (Finset.univ.filter fun s : Fin p ↦ s ≠ r ∧ s.1 % m = r.1 % m).card := by
      simp_rw [Finset.card_filter, Fintype.sum_prod_type]
    rw [hsplit]
    calc
      ∑ r : Fin p, (Finset.univ.filter fun s : Fin p ↦ s ≠ r ∧ s.1 % m = r.1 % m).card
        ≤ ∑ _r : Fin p, ((p - 1) / m) :=
          Finset.sum_le_sum fun r _ ↦ card_mod_collision_le p m hm r
      _ = p * ((p - 1) / m) := by simp
  have hcard_filter :
      (Finset.univ.filter fun ω : CWSeed p ↦
          cwHash p m hm ω (code x) = cwHash p m hm ω (code y)).card ≤ p * ((p - 1) / m) := by
    calc
      (Finset.univ.filter fun ω : CWSeed p ↦
          cwHash p m hm ω (code x) = cwHash p m hm ω (code y)).card
        = ((Finset.univ.filter fun ω : CWSeed p ↦
              cwHash p m hm ω (code x) = cwHash p m hm ω (code y)).image φ).card :=
            (Finset.card_image_of_injective _ hφ_inj).symm
      _ ≤ (Finset.univ.filter fun rs : Fin p × Fin p ↦
            rs.2 ≠ rs.1 ∧ rs.2.1 % m = rs.1.1 % m).card := by
          refine Finset.card_le_card fun rs hrs ↦ ?_
          rw [Finset.mem_image] at hrs
          rcases hrs with ⟨ω, hω, rfl⟩
          exact hφ_mem ω (Finset.mem_filter.mp hω).2
      _ ≤ p * ((p - 1) / m) := hcard_target
  rw [card_cwSeed hp1]
  calc
    (Finset.univ.filter fun ω : CWSeed p ↦
        cwHash p m hm ω (code x) = cwHash p m hm ω (code y)).card * m
      ≤ p * ((p - 1) / m) * m := Nat.mul_le_mul_right m hcard_filter
    _ = p * (((p - 1) / m) * m) := Nat.mul_assoc _ _ _
    _ ≤ p * (p - 1) := Nat.mul_le_mul_left p (Nat.div_mul_le_self (p - 1) m)
    _ = (p - 1) * p := Nat.mul_comm _ _

/-- Existence of an explicit Carter--Wegman universal hash family for any finite key set `U`
embedded injectively into `ℕ`. -/
theorem exists_cwHash_isUniversalOn {K : Type*} (U : Finset K) (code : K → ℕ)
    (hcode_inj : Set.InjOn code U) {m : ℕ} (hm : 0 < m) :
    ∃ (p : ℕ) (_ : Nat.Prime p),
      IsUniversalOn U m (fun ω : CWSeed p ↦ fun k ↦ cwHash p m hm ω (code k)) := by
  let B := U.sup code + 1
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max 2 B)
  refine ⟨p, hp, cwHash_isUniversalOn code hcode_inj hp hm fun k hk ↦ ?_⟩
  have hkle : code k ≤ U.sup code := Finset.le_sup hk
  omega

end CarterWegmanFamily

end Papers.arxiv_2610_25451
