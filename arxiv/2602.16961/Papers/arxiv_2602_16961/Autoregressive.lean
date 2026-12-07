module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Thomas, David Hidary, Arka Pal,
   "Greedy Multi-Path Block Verification for Faster Decoding in Speculative Sampling",
   arXiv:2602.16961 (v1), https://arxiv.org/abs/2602.16961. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Autoregressive Sequence Spaces and Prefix Antichains

This module formalizes finite-horizon token sequence spaces, the prefix partial order, prefix
antichains, parent and minimal sets, autoregressive token-block distributions, and independent
multi-path draft distributions.

## Main declarations

* `BoundedSeq`, `NonemptySeq`: sequences of tokens in `V` of length at most `L` and nonempty
  sequences of tokens in `V` of length at most `L + 1`.
* `emptyBoundedSeq`, `castSuccBounded`, `succBounded`, `initNonempty`, `lastNonempty`,
  `mkNonempty`, `pathPrefix`, `fullPathPrefixNonempty`, `fullPathSuffix`, `extendNonempty`,
  `nonemptySeqEquivProd`, `boundedSeqSuccEquivOption`: constructors, projections, concatenation,
  and equivalences on bounded and nonempty token sequences.
* `IsPrefix`, `instPartialOrderBoundedSeq`: prefix partial order on `BoundedSeq V L`.
* `IsPrefixAntichain`, `parentSet`, `minimalSet`, `properExtensions`,
  `minimalSet_parentSet_properExtensions`: prefix antichains, parent and minimal sets, proper
  extensions, and recovery of an antichain as the minimal elements of its proper-extension
  parents.
* `prefixList`, `arDist`, `arDist_extendNonempty`, `sum_toReal_arDist_prefix`,
  `sum_toReal_arDist_antichain`: conditional factorization of autoregressive `k`-token
  distributions, block concatenation factorization, prefix marginalization, and antichain mass
  identities.
* `FullSupportOn`, `FullSupport`, `arDist_pos`, `toReal_arDist_pos`: positivity under full
  next-token support.
* `iidPaths`, `sum_toReal_iidPaths_exists_mem`: distribution of `K` independent length-`L` draft
  paths and the hitting-probability identity for finite sets of paths.

## Source correspondence

Formalizes the sequence spaces, autoregressive distributions, prefix antichains, parent and
minimal sets, and independent multi-path identities from the background, multi-path linear
program, and bipartite transport appendix of Thomas, Hidary, and Pal, "Greedy Multi-Path Block
Verification for Faster Decoding in Speculative Sampling" (`arXiv:2602.16961v2`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_16961

open scoped BigOperators ENNReal

section SequenceSpaces

/-- Sequences of tokens in `V` of length at most `L`. -/
abbrev BoundedSeq (V : Type*) (L : ℕ) := (i : Fin (L + 1)) × (Fin i.1 → V)

/-- Nonempty sequences of tokens in `V` of length at least `1` and at most `L + 1`. -/
abbrev NonemptySeq (V : Type*) (L : ℕ) := (i : Fin (L + 1)) × (Fin (i.1 + 1) → V)

/-- Extensionality characterization for `BoundedSeq V L`. -/
theorem boundedSeq_eq_iff {V : Type*} {L : ℕ} {u v : BoundedSeq V L} :
    u = v ↔ ∃ h : u.1.1 = v.1.1, ∀ j : Fin u.1.1, u.2 j = v.2 ⟨j.1, h ▸ j.2⟩ := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ ↦ rfl⟩
  · rintro ⟨h, hj⟩
    cases u with
    | mk i a =>
      cases v with
      | mk i' b =>
        have hi : i = i' := Fin.ext h
        cases hi
        congr 1
        ext j
        exact hj j

/-- Extensionality characterization for `NonemptySeq V L`. -/
theorem nonemptySeq_eq_iff {V : Type*} {L : ℕ} {u v : NonemptySeq V L} :
    u = v ↔
      ∃ h : u.1.1 = v.1.1, ∀ j : Fin (u.1.1 + 1), u.2 j = v.2 ⟨j.1, by omega⟩ := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ ↦ rfl⟩
  · rintro ⟨h, hj⟩
    cases u with
    | mk i a =>
      cases v with
      | mk i' b =>
        have hi : i = i' := Fin.ext h
        cases hi
        congr 1
        ext j
        exact hj j

/-- The empty token sequence in `BoundedSeq V L`. -/
def emptyBoundedSeq (V : Type*) (L : ℕ) : BoundedSeq V L :=
  ⟨0, Fin.elim0⟩

theorem emptyBoundedSeq_def (V : Type*) (L : ℕ) :
    emptyBoundedSeq V L = ⟨0, Fin.elim0⟩ := rfl

@[simp, grind =]
theorem emptyBoundedSeq_fst (V : Type*) (L : ℕ) :
    (emptyBoundedSeq V L).1 = 0 := rfl

@[simp, grind =]
theorem emptyBoundedSeq_snd (V : Type*) (L : ℕ) :
    (emptyBoundedSeq V L).2 = Fin.elim0 := rfl

/-- Inclusion of `BoundedSeq V L` into `BoundedSeq V (L + 1)` preserving length. -/
def castSuccBounded {V : Type*} {L : ℕ} (u : BoundedSeq V L) : BoundedSeq V (L + 1) :=
  ⟨u.1.castSucc, u.2⟩

theorem castSuccBounded_def {V : Type*} {L : ℕ} (u : BoundedSeq V L) :
    castSuccBounded u = ⟨u.1.castSucc, u.2⟩ := rfl

@[simp, grind =]
theorem castSuccBounded_fst {V : Type*} {L : ℕ} (u : BoundedSeq V L) :
    (castSuccBounded u).1 = u.1.castSucc := rfl

@[simp, grind =]
theorem castSuccBounded_snd {V : Type*} {L : ℕ} (u : BoundedSeq V L) :
    (castSuccBounded u).2 = u.2 := rfl

/-- Injectivity of `castSuccBounded`. -/
theorem castSuccBounded_injective {V : Type*} {L : ℕ} :
    Function.Injective (@castSuccBounded V L) := by
  intro u v h
  rw [boundedSeq_eq_iff] at h ⊢
  exact h

@[simp, grind =]
theorem castSuccBounded_inj {V : Type*} {L : ℕ} {u v : BoundedSeq V L} :
    castSuccBounded u = castSuccBounded v ↔ u = v :=
  castSuccBounded_injective.eq_iff

/-- Inclusion of `NonemptySeq V L` into `BoundedSeq V (L + 1)` as positive-length sequences. -/
def succBounded {V : Type*} {L : ℕ} (u : NonemptySeq V L) : BoundedSeq V (L + 1) :=
  ⟨u.1.succ, u.2⟩

theorem succBounded_def {V : Type*} {L : ℕ} (u : NonemptySeq V L) :
    succBounded u = ⟨u.1.succ, u.2⟩ := rfl

@[simp, grind =]
theorem succBounded_fst {V : Type*} {L : ℕ} (u : NonemptySeq V L) :
    (succBounded u).1 = u.1.succ := rfl

@[simp, grind =]
theorem succBounded_snd {V : Type*} {L : ℕ} (u : NonemptySeq V L) :
    (succBounded u).2 = u.2 := rfl

/-- Injectivity of `succBounded`. -/
theorem succBounded_injective {V : Type*} {L : ℕ} :
    Function.Injective (@succBounded V L) := by
  intro u v h
  rw [boundedSeq_eq_iff] at h
  rw [nonemptySeq_eq_iff]
  obtain ⟨hlen, hj⟩ := h
  exact ⟨Nat.succ.inj hlen, hj⟩

@[simp, grind =]
theorem succBounded_inj {V : Type*} {L : ℕ} {u v : NonemptySeq V L} :
    succBounded u = succBounded v ↔ u = v :=
  succBounded_injective.eq_iff

@[simp]
theorem emptyBoundedSeq_ne_succBounded {V : Type*} {L : ℕ} (u : NonemptySeq V L) :
    emptyBoundedSeq V (L + 1) ≠ succBounded u := by
  intro h
  have hlen : (emptyBoundedSeq V (L + 1)).1.1 = (succBounded u).1.1 :=
    congrArg (fun w : BoundedSeq V (L + 1) ↦ w.1.1) h
  simp at hlen

/-- All tokens of a nonempty sequence except its final token. -/
def initNonempty {V : Type*} {L : ℕ} (u : NonemptySeq V L) : BoundedSeq V L :=
  ⟨u.1, Fin.init u.2⟩

theorem initNonempty_def {V : Type*} {L : ℕ} (u : NonemptySeq V L) :
    initNonempty u = ⟨u.1, Fin.init u.2⟩ := rfl

@[simp, grind =]
theorem initNonempty_fst {V : Type*} {L : ℕ} (u : NonemptySeq V L) :
    (initNonempty u).1 = u.1 := rfl

@[simp, grind =]
theorem initNonempty_snd {V : Type*} {L : ℕ} (u : NonemptySeq V L) :
    (initNonempty u).2 = Fin.init u.2 := rfl

/-- The final token of a nonempty sequence. -/
def lastNonempty {V : Type*} {L : ℕ} (u : NonemptySeq V L) : V :=
  u.2 (Fin.last u.1.1)

theorem lastNonempty_def {V : Type*} {L : ℕ} (u : NonemptySeq V L) :
    lastNonempty u = u.2 (Fin.last u.1.1) := rfl

/-- Append one token `x` to a bounded sequence `u` to form a nonempty sequence. -/
def mkNonempty {V : Type*} {L : ℕ} (u : BoundedSeq V L) (x : V) : NonemptySeq V L :=
  ⟨u.1, Fin.snoc u.2 x⟩

theorem mkNonempty_def {V : Type*} {L : ℕ} (u : BoundedSeq V L) (x : V) :
    mkNonempty u x = ⟨u.1, Fin.snoc u.2 x⟩ := rfl

@[simp, grind =]
theorem mkNonempty_fst {V : Type*} {L : ℕ} (u : BoundedSeq V L) (x : V) :
    (mkNonempty u x).1 = u.1 := rfl

@[simp, grind =]
theorem mkNonempty_snd {V : Type*} {L : ℕ} (u : BoundedSeq V L) (x : V) :
    (mkNonempty u x).2 = Fin.snoc u.2 x := rfl

@[simp, grind =]
theorem initNonempty_mkNonempty {V : Type*} {L : ℕ} (u : BoundedSeq V L) (x : V) :
    initNonempty (mkNonempty u x) = u := by
  cases u
  simp [initNonempty, mkNonempty]

@[simp, grind =]
theorem lastNonempty_mkNonempty {V : Type*} {L : ℕ} (u : BoundedSeq V L) (x : V) :
    lastNonempty (mkNonempty u x) = x := by
  cases u
  simp [lastNonempty, mkNonempty]

@[simp, grind =]
theorem mkNonempty_init_last {V : Type*} {L : ℕ} (u : NonemptySeq V L) :
    mkNonempty (initNonempty u) (lastNonempty u) = u := by
  cases u
  simp [initNonempty, lastNonempty, mkNonempty]

@[simp, grind =]
theorem mkNonempty_inj {V : Type*} {L : ℕ} {u v : BoundedSeq V L} {x y : V} :
    mkNonempty u x = mkNonempty v y ↔ u = v ∧ x = y := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hi := congrArg initNonempty h
      simpa using hi
    · have hl := congrArg lastNonempty h
      simpa using hl
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Equivalence decomposing a nonempty sequence into its initial prefix and final token. -/
def nonemptySeqEquivProd (V : Type*) (L : ℕ) : NonemptySeq V L ≃ BoundedSeq V L × V where
  toFun u := (initNonempty u, lastNonempty u)
  invFun p := mkNonempty p.1 p.2
  left_inv := mkNonempty_init_last
  right_inv p := Prod.ext (initNonempty_mkNonempty p.1 p.2) (lastNonempty_mkNonempty p.1 p.2)

theorem nonemptySeqEquivProd_def (V : Type*) (L : ℕ) :
    nonemptySeqEquivProd V L =
      { toFun := fun u ↦ (initNonempty u, lastNonempty u)
        invFun := fun p ↦ mkNonempty p.1 p.2
        left_inv := mkNonempty_init_last
        right_inv := fun p ↦
          Prod.ext (initNonempty_mkNonempty p.1 p.2) (lastNonempty_mkNonempty p.1 p.2) } := rfl

@[simp, grind =]
theorem nonemptySeqEquivProd_apply (V : Type*) (L : ℕ) (u : NonemptySeq V L) :
    nonemptySeqEquivProd V L u = (initNonempty u, lastNonempty u) := rfl

@[simp, grind =]
theorem nonemptySeqEquivProd_symm_apply (V : Type*) (L : ℕ) (p : BoundedSeq V L × V) :
    (nonemptySeqEquivProd V L).symm p = mkNonempty p.1 p.2 := rfl

/-- Equivalence partitioning `BoundedSeq V (L + 1)` into the empty sequence and
`NonemptySeq V L`. -/
def boundedSeqSuccEquivOption (V : Type*) (L : ℕ) :
    BoundedSeq V (L + 1) ≃ Option (NonemptySeq V L) where
  toFun
    | ⟨⟨0, _⟩, _⟩ => none
    | ⟨⟨i + 1, hi⟩, a⟩ => some ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, a⟩
  invFun
    | none => emptyBoundedSeq V (L + 1)
    | some u => succBounded u
  left_inv
    | ⟨⟨0, _⟩, a⟩ => by
        rw [boundedSeq_eq_iff]
        exact ⟨rfl, fun j ↦ Fin.elim0 j⟩
    | ⟨⟨_ + 1, _⟩, _⟩ => rfl
  right_inv
    | none => rfl
    | some ⟨⟨_, _⟩, _⟩ => rfl

theorem boundedSeqSuccEquivOption_def (V : Type*) (L : ℕ) :
    boundedSeqSuccEquivOption V L =
      { toFun := fun
          | ⟨⟨0, _⟩, _⟩ => none
          | ⟨⟨i + 1, hi⟩, a⟩ => some ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩, a⟩
        invFun := fun
          | none => emptyBoundedSeq V (L + 1)
          | some u => succBounded u
        left_inv := fun
          | ⟨⟨0, _⟩, a⟩ => by
              rw [boundedSeq_eq_iff]
              exact ⟨rfl, fun j ↦ Fin.elim0 j⟩
          | ⟨⟨_ + 1, _⟩, _⟩ => rfl
        right_inv := fun
          | none => rfl
          | some ⟨⟨_, _⟩, _⟩ => rfl } := rfl

@[simp, grind =]
theorem boundedSeqSuccEquivOption_empty (V : Type*) (L : ℕ) :
    boundedSeqSuccEquivOption V L (emptyBoundedSeq V (L + 1)) = none := rfl

@[simp, grind =]
theorem boundedSeqSuccEquivOption_succBounded (V : Type*) (L : ℕ) (u : NonemptySeq V L) :
    boundedSeqSuccEquivOption V L (succBounded u) = some u := rfl

@[simp, grind =]
theorem boundedSeqSuccEquivOption_symm_none (V : Type*) (L : ℕ) :
    (boundedSeqSuccEquivOption V L).symm none = emptyBoundedSeq V (L + 1) := rfl

@[simp, grind =]
theorem boundedSeqSuccEquivOption_symm_some (V : Type*) (L : ℕ) (u : NonemptySeq V L) :
    (boundedSeqSuccEquivOption V L).symm (some u) = succBounded u := rfl

/-- The length-`i` prefix of a length-`L` path `a : Fin L → V`, as a `BoundedSeq V L`. -/
def pathPrefix {V : Type*} {L : ℕ} (a : Fin L → V) (i : Fin (L + 1)) : BoundedSeq V L :=
  ⟨i, fun j ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le i)⟩⟩

theorem pathPrefix_def {V : Type*} {L : ℕ} (a : Fin L → V) (i : Fin (L + 1)) :
    pathPrefix a i = ⟨i, fun j ↦ a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le i)⟩⟩ := rfl

@[simp, grind =]
theorem pathPrefix_fst {V : Type*} {L : ℕ} (a : Fin L → V) (i : Fin (L + 1)) :
    (pathPrefix a i).1 = i := rfl

@[simp, grind =]
theorem pathPrefix_snd {V : Type*} {L : ℕ} (a : Fin L → V) (i : Fin (L + 1)) (j : Fin i.1) :
    (pathPrefix a i).2 j = a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le i)⟩ := rfl

@[simp, grind =]
theorem pathPrefix_zero {V : Type*} {L : ℕ} (a : Fin L → V) :
    pathPrefix a 0 = emptyBoundedSeq V L := by
  rw [boundedSeq_eq_iff]
  exact ⟨rfl, fun j ↦ Fin.elim0 j⟩

@[simp, grind =]
theorem pathPrefix_last_inj {V : Type*} {L : ℕ} {a b : Fin L → V} :
    pathPrefix a (Fin.last L) = pathPrefix b (Fin.last L) ↔ a = b := by
  rw [boundedSeq_eq_iff]
  constructor
  · rintro ⟨_, hj⟩
    ext j
    exact hj j
  · rintro rfl
    exact ⟨rfl, fun _ ↦ rfl⟩

/-- The nonempty prefix of length `i + 1` of a length-`(L + 1)` path `a`. -/
def fullPathPrefixNonempty {V : Type*} {L : ℕ}
    (a : Fin (L + 1) → V) (i : Fin (L + 1)) : NonemptySeq V L :=
  ⟨i, fun j : Fin (i.1 + 1) ↦ a ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ (Fin.is_le i))⟩⟩

theorem fullPathPrefixNonempty_def {V : Type*} {L : ℕ}
    (a : Fin (L + 1) → V) (i : Fin (L + 1)) :
    fullPathPrefixNonempty a i =
      ⟨i, fun j : Fin (i.1 + 1) ↦
        a ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ (Fin.is_le i))⟩⟩ := rfl

@[simp, grind =]
theorem fullPathPrefixNonempty_fst {V : Type*} {L : ℕ}
    (a : Fin (L + 1) → V) (i : Fin (L + 1)) :
    (fullPathPrefixNonempty a i).1 = i := rfl

@[simp, grind =]
theorem fullPathPrefixNonempty_snd {V : Type*} {L : ℕ}
    (a : Fin (L + 1) → V) (i : Fin (L + 1)) (j : Fin (i.1 + 1)) :
    (fullPathPrefixNonempty a i).2 j =
      a ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_succ (Fin.is_le i))⟩ := rfl

/-- The length-`(L - i)` suffix of a length-`(L + 1)` path `a` after position `i`. -/
def fullPathSuffix {V : Type*} {L : ℕ}
    (a : Fin (L + 1) → V) (i : Fin (L + 1)) : Fin (L - i.1) → V :=
  fun j ↦ a ⟨i.1 + 1 + j.1, by omega⟩

theorem fullPathSuffix_def {V : Type*} {L : ℕ}
    (a : Fin (L + 1) → V) (i : Fin (L + 1)) :
    fullPathSuffix a i = fun j ↦ a ⟨i.1 + 1 + j.1, by omega⟩ := rfl

@[simp, grind =]
theorem fullPathSuffix_apply {V : Type*} {L : ℕ}
    (a : Fin (L + 1) → V) (i : Fin (L + 1)) (j : Fin (L - i.1)) :
    fullPathSuffix a i j = a ⟨i.1 + 1 + j.1, by omega⟩ := rfl

/-- Concatenate a nonempty prefix `u : NonemptySeq V L` with a suffix
`z : Fin (L - u.1.1) → V` to obtain a full path in `Fin (L + 1) → V`. -/
def extendNonempty {V : Type*} {L : ℕ} (u : NonemptySeq V L)
    (z : Fin (L - u.1.1) → V) : Fin (L + 1) → V :=
  fun j ↦
    if h : j.1 < u.1.1 + 1 then u.2 ⟨j.1, h⟩
    else z ⟨j.1 - (u.1.1 + 1), by omega⟩

theorem extendNonempty_def {V : Type*} {L : ℕ} (u : NonemptySeq V L)
    (z : Fin (L - u.1.1) → V) :
    extendNonempty u z =
      fun j ↦
        if h : j.1 < u.1.1 + 1 then u.2 ⟨j.1, h⟩
        else z ⟨j.1 - (u.1.1 + 1), by omega⟩ := rfl

/-- Indexing `extendNonempty u z` on the initial prefix `u`. -/
theorem extendNonempty_left {V : Type*} {L : ℕ} (u : NonemptySeq V L)
    (z : Fin (L - u.1.1) → V) (k : Fin (u.1.1 + 1)) :
    extendNonempty u z ⟨k.1, by omega⟩ = u.2 k :=
  dite_eq_left k.2

/-- Indexing `extendNonempty u z` on the trailing suffix `z`. -/
theorem extendNonempty_right {V : Type*} {L : ℕ} (u : NonemptySeq V L)
    (z : Fin (L - u.1.1) → V) (k : Fin (L - u.1.1)) :
    extendNonempty u z ⟨u.1.1 + 1 + k.1, by omega⟩ = z k := by
  have h : ¬ (u.1.1 + 1 + k.1 < u.1.1 + 1) := by omega
  change (if h' : u.1.1 + 1 + k.1 < u.1.1 + 1 then u.2 ⟨u.1.1 + 1 + k.1, h'⟩
    else z ⟨u.1.1 + 1 + k.1 - (u.1.1 + 1), by omega⟩) = z k
  rw [dite_eq_right h]
  congr 1
  exact Fin.ext (by dsimp; omega)

@[simp, grind =]
theorem fullPathPrefixNonempty_extendNonempty {V : Type*} {L : ℕ} (u : NonemptySeq V L)
    (z : Fin (L - u.1.1) → V) :
    fullPathPrefixNonempty (extendNonempty u z) u.1 = u := by
  rw [nonemptySeq_eq_iff]
  refine ⟨rfl, fun j ↦ ?_⟩
  exact extendNonempty_left u z j

@[simp, grind =]
theorem fullPathSuffix_extendNonempty {V : Type*} {L : ℕ} (u : NonemptySeq V L)
    (z : Fin (L - u.1.1) → V) :
    fullPathSuffix (extendNonempty u z) u.1 = z := by
  ext j
  exact extendNonempty_right u z j

@[simp, grind =]
theorem extendNonempty_fullPathPrefix_fullPathSuffix {V : Type*} {L : ℕ}
    (a : Fin (L + 1) → V) (i : Fin (L + 1)) :
    extendNonempty (fullPathPrefixNonempty a i) (fullPathSuffix a i) = a := by
  ext j
  by_cases h : j.1 < i.1 + 1
  · have hj : j = ⟨j.1, by omega⟩ := rfl
    rw [hj]
    exact extendNonempty_left (fullPathPrefixNonempty a i) (fullPathSuffix a i) ⟨j.1, h⟩
  · have hj : j = ⟨(fullPathPrefixNonempty a i).1.1 + 1 +
        (j.1 - ((fullPathPrefixNonempty a i).1.1 + 1)),
        by simp only [fullPathPrefixNonempty_fst]; omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hj]
    exact extendNonempty_right (fullPathPrefixNonempty a i) (fullPathSuffix a i)
      ⟨j.1 - ((fullPathPrefixNonempty a i).1.1 + 1),
        by simp only [fullPathPrefixNonempty_fst]; omega⟩

@[simp]
theorem extendNonempty_eq_iff {V : Type*} {L : ℕ} (u : NonemptySeq V L)
    (z : Fin (L - u.1.1) → V) (a : Fin (L + 1) → V) :
    extendNonempty u z = a ↔
      u = fullPathPrefixNonempty a u.1 ∧ z = fullPathSuffix a u.1 := by
  constructor
  · rintro rfl
    exact ⟨(fullPathPrefixNonempty_extendNonempty u z).symm,
      (fullPathSuffix_extendNonempty u z).symm⟩
  · rintro ⟨hu, hz⟩
    ext j
    by_cases h : j.1 < u.1.1 + 1
    · have hj : j = ⟨j.1, by omega⟩ := rfl
      rw [hj, extendNonempty_left u z ⟨j.1, h⟩]
      obtain ⟨_, hu'⟩ := nonemptySeq_eq_iff.mp hu
      exact hu' ⟨j.1, h⟩
    · have hj : j = ⟨u.1.1 + 1 + (j.1 - (u.1.1 + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj, extendNonempty_right u z ⟨j.1 - (u.1.1 + 1), by omega⟩, hz]
      rfl

end SequenceSpaces

section PrefixOrder

/-- Prefix relation on bounded token sequences `BoundedSeq V L`: `u` is a prefix of `v` when
`u` is no longer than `v` and agrees with `v` on all positions of `u`. -/
def IsPrefix {V : Type*} {L : ℕ} (u v : BoundedSeq V L) : Prop :=
  ∃ h : u.1.1 ≤ v.1.1, ∀ j : Fin u.1.1, u.2 j = v.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩

theorem isPrefix_def {V : Type*} {L : ℕ} (u v : BoundedSeq V L) :
    IsPrefix u v ↔
      ∃ h : u.1.1 ≤ v.1.1, ∀ j : Fin u.1.1, u.2 j = v.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩ :=
  Iff.rfl

/-- Decidable prefix relation when token equality is decidable. -/
instance instDecidableRelIsPrefix {V : Type*} {L : ℕ} [DecidableEq V] :
    DecidableRel (@IsPrefix V L) := fun u v ↦
  if h : u.1.1 ≤ v.1.1 then
    if hj : ∀ j : Fin u.1.1, u.2 j = v.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 h⟩ then
      isTrue ⟨h, hj⟩
    else
      isFalse (fun ⟨_, hj'⟩ ↦ hj hj')
  else
    isFalse (fun ⟨h', _⟩ ↦ h h')

/-- Prefix partial order on `BoundedSeq V L`. -/
scoped instance instPartialOrderBoundedSeq (V : Type*) (L : ℕ) :
    PartialOrder (BoundedSeq V L) where
  le := IsPrefix
  le_refl u := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans u v w huv hvw :=
    ⟨le_trans huv.1 hvw.1,
      fun j ↦ (huv.2 j).trans (hvw.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 huv.1⟩)⟩
  le_antisymm u v huv hvu := by
    rw [boundedSeq_eq_iff]
    exact ⟨le_antisymm huv.1 hvu.1, huv.2⟩

@[simp, grind =]
theorem isPrefix_iff_le {V : Type*} {L : ℕ} (u v : BoundedSeq V L) :
    IsPrefix u v ↔ u ≤ v :=
  Iff.rfl

/-- Characterization of strict prefix order `<` on `BoundedSeq V L`. -/
@[grind =]
theorem isProperPrefix_iff_lt {V : Type*} {L : ℕ} (u v : BoundedSeq V L) :
    (∃ h : u.1.1 < v.1.1, ∀ j : Fin u.1.1, u.2 j = v.2 ⟨j.1, Nat.lt_trans j.2 h⟩) ↔ u < v := by
  rw [lt_iff_le_and_ne (a := u) (b := v)]
  constructor
  · rintro ⟨h, hj⟩
    refine ⟨⟨le_of_lt h, hj⟩, ?_⟩
    intro heq
    subst heq
    exact lt_irrefl _ h
  · rintro ⟨⟨hle, hj⟩, hne⟩
    have hlt : u.1.1 < v.1.1 := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      exact hne (boundedSeq_eq_iff.mpr ⟨heq, hj⟩)
    exact ⟨hlt, hj⟩

/-- Length monotonicity under the prefix partial order. -/
theorem length_le_of_le {V : Type*} {L : ℕ} {u v : BoundedSeq V L} (h : u ≤ v) :
    u.1.1 ≤ v.1.1 :=
  h.1

/-- Strict length monotonicity under strict prefix comparison. -/
theorem length_lt_of_lt {V : Type*} {L : ℕ} {u v : BoundedSeq V L} (h : u < v) :
    u.1.1 < v.1.1 :=
  ((isProperPrefix_iff_lt u v).mpr h).1

/-- `castSuccBounded` reflects and preserves the prefix order. -/
@[simp, grind =]
theorem castSuccBounded_le_castSuccBounded_iff {V : Type*} {L : ℕ} (u v : BoundedSeq V L) :
    castSuccBounded u ≤ castSuccBounded v ↔ u ≤ v :=
  Iff.rfl

/-- Characterization of when `castSuccBounded v` is a proper prefix of `succBounded u`. -/
theorem castSuccBounded_lt_succBounded_iff {V : Type*} {L : ℕ}
    (v : BoundedSeq V L) (u : NonemptySeq V L) :
    castSuccBounded v < succBounded u ↔
      ∃ h : v.1.1 ≤ u.1.1,
        ∀ k : Fin v.1.1, v.2 k = u.2 ⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.2 h)⟩ := by
  rw [← isProperPrefix_iff_lt]
  constructor
  · rintro ⟨h, hk⟩
    exact ⟨Nat.lt_succ_iff.mp h, hk⟩
  · rintro ⟨h, hk⟩
    exact ⟨Nat.lt_succ_of_le h, hk⟩

/-- Characterization of when `castSuccBounded v < succBounded (mkNonempty w x)`. -/
theorem castSuccBounded_lt_succBounded_mkNonempty_iff {V : Type*} {L : ℕ}
    (v w : BoundedSeq V L) (x : V) :
    castSuccBounded v < succBounded (mkNonempty w x) ↔ v ≤ w := by
  rw [castSuccBounded_lt_succBounded_iff]
  dsimp [mkNonempty]
  constructor
  · rintro ⟨h, hk⟩
    refine ⟨h, fun k ↦ ?_⟩
    have hk' := hk k
    have hidx : (⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.2 h)⟩ : Fin (w.1.1 + 1)) =
        Fin.castSucc ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ := rfl
    rw [hidx, Fin.snoc_castSucc] at hk'
    exact hk'
  · rintro ⟨h, hk⟩
    refine ⟨h, fun k ↦ ?_⟩
    have hidx : (⟨k.1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le k.2 h)⟩ : Fin (w.1.1 + 1)) =
        Fin.castSucc ⟨k.1, Nat.lt_of_lt_of_le k.2 h⟩ := rfl
    rw [hidx, Fin.snoc_castSucc]
    exact hk k

/-- Characterization of `u ≤ pathPrefix a (Fin.last L)` in terms of token coordinates. -/
theorem le_pathPrefix_last_iff {V : Type*} {L : ℕ} (u : BoundedSeq V L) (a : Fin L → V) :
    u ≤ pathPrefix a (Fin.last L) ↔
      ∀ j : Fin u.1.1, u.2 j = a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le u.1)⟩ := by
  constructor
  · rintro ⟨_, hj⟩ j
    exact hj j
  · intro hj
    exact ⟨Fin.is_le u.1, hj⟩

/-- The empty sequence is a prefix of every bounded sequence. -/
@[simp]
theorem emptyBoundedSeq_le {V : Type*} {L : ℕ} (u : BoundedSeq V L) :
    emptyBoundedSeq V L ≤ u :=
  ⟨Nat.zero_le _, fun j ↦ Fin.elim0 j⟩

/-- Two prefixes of the same path `a` compare by their lengths. -/
@[simp, grind =]
theorem pathPrefix_le_pathPrefix_iff {V : Type*} {L : ℕ}
    (a : Fin L → V) (i j : Fin (L + 1)) :
    pathPrefix a i ≤ pathPrefix a j ↔ i ≤ j := by
  constructor
  · exact length_le_of_le
  · intro hij
    exact ⟨hij, fun _ ↦ rfl⟩

/-- `castSuccBounded v` is a proper prefix of `succBounded u` if and only if `v` is a prefix of
`initNonempty u`. -/
@[simp, grind =]
theorem castSuccBounded_lt_succBounded_iff_le_initNonempty {V : Type*} {L : ℕ}
    (v : BoundedSeq V L) (u : NonemptySeq V L) :
    castSuccBounded v < succBounded u ↔ v ≤ initNonempty u := by
  conv_lhs => rw [← mkNonempty_init_last u]
  exact castSuccBounded_lt_succBounded_mkNonempty_iff v (initNonempty u) (lastNonempty u)

end PrefixOrder

section AntichainsAndMinimalSets

/-- A finite set `T` of bounded sequences is a prefix antichain if no element of `T` is a
prefix of another distinct element of `T`. -/
def IsPrefixAntichain {V : Type*} {L : ℕ} (T : Finset (BoundedSeq V L)) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, IsPrefix u v → u = v

theorem isPrefixAntichain_def {V : Type*} {L : ℕ} (T : Finset (BoundedSeq V L)) :
    IsPrefixAntichain T ↔ ∀ u ∈ T, ∀ v ∈ T, IsPrefix u v → u = v :=
  Iff.rfl

@[simp, grind =]
theorem isPrefixAntichain_iff {V : Type*} {L : ℕ} (T : Finset (BoundedSeq V L)) :
    IsPrefixAntichain T ↔ ∀ u ∈ T, ∀ v ∈ T, u ≤ v → u = v :=
  Iff.rfl

/-- Equivalence between `IsPrefixAntichain` and Mathlib's `IsAntichain (· ≤ ·)`. -/
theorem isPrefixAntichain_iff_isAntichain {V : Type*} {L : ℕ} (T : Finset (BoundedSeq V L)) :
    IsPrefixAntichain T ↔ IsAntichain (· ≤ ·) (T : Set (BoundedSeq V L)) := by
  rw [isPrefixAntichain_iff, IsAntichain]
  constructor
  · intro h u hu v hv hne hle
    exact hne (h u hu v hv hle)
  · intro h u hu v hv hle
    by_contra hne
    exact h hu hv hne hle

/-- Two elements of a prefix antichain that are both prefixes of a common sequence `w` must
coincide. -/
theorem eq_of_isPrefix_of_isPrefix {V : Type*} {L : ℕ} {T : Finset (BoundedSeq V L)}
    (hT : IsPrefixAntichain T) {u₁ u₂ w : BoundedSeq V L}
    (hu₁ : u₁ ∈ T) (hu₂ : u₂ ∈ T) (h₁ : u₁ ≤ w) (h₂ : u₂ ≤ w) : u₁ = u₂ := by
  rcases le_total u₁.1.1 u₂.1.1 with hlen | hlen
  · have hle : u₁ ≤ u₂ :=
      ⟨hlen, fun j ↦ (h₁.2 j).trans (h₂.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hlen⟩).symm⟩
    exact hT u₁ hu₁ u₂ hu₂ hle
  · have hle : u₂ ≤ u₁ :=
      ⟨hlen, fun j ↦ (h₂.2 j).trans (h₁.2 ⟨j.1, Nat.lt_of_lt_of_le j.2 hlen⟩).symm⟩
    exact (hT u₂ hu₂ u₁ hu₁ hle).symm

/-- Any finite set of bounded sequences all having the same length is a prefix antichain. -/
theorem isPrefixAntichain_of_uniform_length {V : Type*} {L : ℕ}
    (T : Finset (BoundedSeq V L)) (k : Fin (L + 1)) (hk : ∀ u ∈ T, u.1 = k) :
    IsPrefixAntichain T := by
  intro u hu v hv huv
  rw [boundedSeq_eq_iff]
  exact ⟨by rw [hk u hu, hk v hv], huv.2⟩

/-- Embedding of full length-`L` paths `Fin L → V` into `BoundedSeq V L` at length `L`. -/
def fullLengthEmb (V : Type*) (L : ℕ) : (Fin L → V) ↪ BoundedSeq V L where
  toFun a := pathPrefix a (Fin.last L)
  inj' _ _ h := pathPrefix_last_inj.mp h

theorem fullLengthEmb_def (V : Type*) (L : ℕ) :
    fullLengthEmb V L =
      { toFun := fun a ↦ pathPrefix a (Fin.last L)
        inj' := fun _ _ h ↦ pathPrefix_last_inj.mp h } := rfl

@[simp, grind =]
theorem fullLengthEmb_apply (V : Type*) (L : ℕ) (a : Fin L → V) :
    fullLengthEmb V L a = pathPrefix a (Fin.last L) := rfl

/-- Any finite set of length-`L` paths embedded into `BoundedSeq V L` at length `L` forms a
prefix antichain. -/
theorem isPrefixAntichain_of_length_eq {V : Type*} {L : ℕ} (S : Finset (Fin L → V)) :
    IsPrefixAntichain (S.map (fullLengthEmb V L)) := by
  refine isPrefixAntichain_of_uniform_length _ (Fin.last L) fun u hu ↦ ?_
  rcases Finset.mem_map.mp hu with ⟨a, _, rfl⟩
  rfl

/-- The parent set of `S : Finset (NonemptySeq V L)`, consisting of all initial prefixes
`initNonempty u` for `u ∈ S`. -/
noncomputable def parentSet {V : Type*} {L : ℕ}
    (S : Finset (NonemptySeq V L)) : Finset (BoundedSeq V L) :=
  let _ := Classical.decEq V
  S.image initNonempty

theorem parentSet_def {V : Type*} {L : ℕ} (S : Finset (NonemptySeq V L)) :
    parentSet S =
      let _ := Classical.decEq V
      S.image initNonempty := rfl

@[simp, grind =]
theorem mem_parentSet {V : Type*} {L : ℕ} (S : Finset (NonemptySeq V L))
    (v : BoundedSeq V L) : v ∈ parentSet S ↔ ∃ u ∈ S, initNonempty u = v := by
  let _ := Classical.decEq V
  exact Finset.mem_image

/-- Characterization of `v ∈ parentSet S` via appending a single token. -/
theorem mem_parentSet_iff_exists_mkNonempty {V : Type*} {L : ℕ}
    (S : Finset (NonemptySeq V L)) (v : BoundedSeq V L) :
    v ∈ parentSet S ↔ ∃ x : V, mkNonempty v x ∈ S := by
  rw [mem_parentSet]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨lastNonempty u, by simpa using hu⟩
  · rintro ⟨x, hx⟩
    exact ⟨mkNonempty v x, hx, initNonempty_mkNonempty v x⟩

/-- The minimal set of `U : Finset (BoundedSeq V L)`, consisting of all elements of `U` having no
proper prefix in `U`. -/
noncomputable def minimalSet {V : Type*} {L : ℕ}
    (U : Finset (BoundedSeq V L)) : Finset (BoundedSeq V L) :=
  let _ := Classical.decPred (fun u : BoundedSeq V L ↦ ∀ v ∈ U, ¬ v < u)
  U.filter (fun u ↦ ∀ v ∈ U, ¬ v < u)

theorem minimalSet_def {V : Type*} {L : ℕ} (U : Finset (BoundedSeq V L)) :
    minimalSet U =
      let _ := Classical.decPred (fun u : BoundedSeq V L ↦ ∀ v ∈ U, ¬ v < u)
      U.filter (fun u ↦ ∀ v ∈ U, ¬ v < u) := rfl

@[simp, grind =]
theorem mem_minimalSet {V : Type*} {L : ℕ} (U : Finset (BoundedSeq V L))
    (u : BoundedSeq V L) : u ∈ minimalSet U ↔ u ∈ U ∧ ∀ v ∈ U, ¬ v < u := by
  let _ := Classical.decPred (fun u : BoundedSeq V L ↦ ∀ v ∈ U, ¬ v < u)
  exact Finset.mem_filter

/-- Every element of `minimalSet U` belongs to `U`. -/
theorem minimalSet_subset {V : Type*} {L : ℕ} (U : Finset (BoundedSeq V L)) :
    minimalSet U ⊆ U := by
  intro u hu
  exact (mem_minimalSet U u).mp hu |>.1

/-- The minimal set of any finite set `U : Finset (BoundedSeq V L)` is a prefix antichain. -/
theorem isPrefixAntichain_minimalSet {V : Type*} {L : ℕ} (U : Finset (BoundedSeq V L)) :
    IsPrefixAntichain (minimalSet U) := by
  rw [isPrefixAntichain_iff]
  intro u hu v hv huv
  rcases (mem_minimalSet U u).mp hu with ⟨huU, _⟩
  rcases (mem_minimalSet U v).mp hv with ⟨_, hvmin⟩
  by_contra hne
  exact hvmin u huU (lt_of_le_of_ne huv hne)

/-- If `T` is already a prefix antichain, then `minimalSet T = T`. -/
theorem minimalSet_eq_self_of_isPrefixAntichain {V : Type*} {L : ℕ}
    {T : Finset (BoundedSeq V L)} (hT : IsPrefixAntichain T) :
    minimalSet T = T := by
  ext u
  rw [mem_minimalSet]
  constructor
  · exact And.left
  · intro hu
    refine ⟨hu, fun v hv hlt ↦ ?_⟩
    exact lt_irrefl v (lt_of_lt_of_eq hlt (hT v hv u hu (le_of_lt hlt)).symm)

/-- A sequence `w` has a prefix in `minimalSet U` if and only if it has a prefix in `U`. -/
theorem exists_mem_minimalSet_isPrefix_iff {V : Type*} {L : ℕ}
    (U : Finset (BoundedSeq V L)) (w : BoundedSeq V L) :
    (∃ u ∈ minimalSet U, IsPrefix u w) ↔ (∃ u ∈ U, IsPrefix u w) := by
  simp only [isPrefix_iff_le]
  constructor
  · rintro ⟨u, hu, huw⟩
    exact ⟨u, minimalSet_subset U hu, huw⟩
  · rintro ⟨u, hu, huw⟩
    classical
    let U' : Finset (BoundedSeq V L) := U.filter (· ≤ w)
    have hu' : u ∈ U' := Finset.mem_filter.mpr ⟨hu, huw⟩
    obtain ⟨u₀, hu₀, hmin⟩ :=
      Finset.exists_min_image U' (fun x : BoundedSeq V L ↦ x.1.1) ⟨u, hu'⟩
    rcases Finset.mem_filter.mp hu₀ with ⟨hu₀U, hu₀w⟩
    refine ⟨u₀, (mem_minimalSet U u₀).mpr ⟨hu₀U, fun v hv hvu₀ ↦ ?_⟩, hu₀w⟩
    have hv' : v ∈ U' := Finset.mem_filter.mpr ⟨hv, le_trans (le_of_lt hvu₀) hu₀w⟩
    exact Nat.not_lt_of_ge (hmin v hv') (length_lt_of_lt hvu₀)

/-- The set of nonempty sequences `u : NonemptySeq V L` that strictly extend at least one
element of `T : Finset (BoundedSeq V L)`. -/
noncomputable def properExtensions {V : Type*} [Fintype V] {L : ℕ}
    (T : Finset (BoundedSeq V L)) : Finset (NonemptySeq V L) :=
  let _ := Classical.decPred
    (fun u : NonemptySeq V L ↦ ∃ v ∈ T, castSuccBounded v < succBounded u)
  Finset.univ.filter (fun u ↦ ∃ v ∈ T, castSuccBounded v < succBounded u)

theorem properExtensions_def {V : Type*} [Fintype V] {L : ℕ}
    (T : Finset (BoundedSeq V L)) :
    properExtensions T =
      let _ := Classical.decPred
        (fun u : NonemptySeq V L ↦ ∃ v ∈ T, castSuccBounded v < succBounded u)
      Finset.univ.filter (fun u ↦ ∃ v ∈ T, castSuccBounded v < succBounded u) := rfl

@[simp, grind =]
theorem mem_properExtensions {V : Type*} [Fintype V] {L : ℕ}
    (T : Finset (BoundedSeq V L)) (u : NonemptySeq V L) :
    u ∈ properExtensions T ↔ ∃ v ∈ T, castSuccBounded v < succBounded u := by
  let _ := Classical.decPred
    (fun u : NonemptySeq V L ↦ ∃ v ∈ T, castSuccBounded v < succBounded u)
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ u))

/-- Membership in `properExtensions T` characterized via `initNonempty`. -/
theorem mem_properExtensions_iff_exists_le_initNonempty {V : Type*} [Fintype V] {L : ℕ}
    (T : Finset (BoundedSeq V L)) (u : NonemptySeq V L) :
    u ∈ properExtensions T ↔ ∃ v ∈ T, v ≤ initNonempty u := by
  simp

/-- When `V` is nonempty, `parentSet (properExtensions T)` is the upward closure of `T`. -/
theorem mem_parentSet_properExtensions_iff {V : Type*} [Fintype V] [Nonempty V] {L : ℕ}
    (T : Finset (BoundedSeq V L)) (w : BoundedSeq V L) :
    w ∈ parentSet (properExtensions T) ↔ ∃ v ∈ T, v ≤ w := by
  rw [mem_parentSet_iff_exists_mkNonempty]
  simp only [mem_properExtensions, castSuccBounded_lt_succBounded_mkNonempty_iff]
  constructor
  · rintro ⟨_, v, hv, hvw⟩
    exact ⟨v, hv, hvw⟩
  · rintro ⟨v, hv, hvw⟩
    exact ⟨Classical.arbitrary V, v, hv, hvw⟩

/-- Recovering a prefix antichain `T` as the minimal set of the parent set of its proper
extensions. -/
theorem minimalSet_parentSet_properExtensions {V : Type*} [Fintype V] [Nonempty V] {L : ℕ}
    {T : Finset (BoundedSeq V L)} (hT : IsPrefixAntichain T) :
    minimalSet (parentSet (properExtensions T)) = T := by
  ext w
  rw [mem_minimalSet, mem_parentSet_properExtensions_iff]
  constructor
  · rintro ⟨⟨v, hvT, hvw⟩, hmin⟩
    by_cases hvw_eq : v = w
    · exact hvw_eq ▸ hvT
    · exfalso
      have hv_par : v ∈ parentSet (properExtensions T) :=
        (mem_parentSet_properExtensions_iff T v).mpr ⟨v, hvT, le_rfl⟩
      exact hmin v hv_par (lt_of_le_of_ne hvw hvw_eq)
  · intro hwT
    refine ⟨⟨w, hwT, le_rfl⟩, fun w' hw' hlt ↦ ?_⟩
    rcases (mem_parentSet_properExtensions_iff T w').mp hw' with ⟨v, hvT, hvw'⟩
    have hvw : v < w := lt_of_le_of_lt hvw' hlt
    exact lt_irrefl v (lt_of_lt_of_eq hvw (hT v hvT w hwT (le_of_lt hvw)).symm)

/-- Uniqueness of the prefix in an antichain `T` for any sequence extending two elements of
`T`. -/
theorem unique_prefix_of_mem_properExtensions {V : Type*} {L : ℕ}
    {T : Finset (BoundedSeq V L)} (hT : IsPrefixAntichain T)
    {u : NonemptySeq V L} {v₁ v₂ : BoundedSeq V L}
    (hv₁ : v₁ ∈ T) (hv₂ : v₂ ∈ T)
    (h₁ : castSuccBounded v₁ < succBounded u)
    (h₂ : castSuccBounded v₂ < succBounded u) : v₁ = v₂ := by
  classical
  let emb : BoundedSeq V L ↪ BoundedSeq V (L + 1) :=
    ⟨castSuccBounded, castSuccBounded_injective⟩
  have hT' : IsPrefixAntichain (T.map emb) := by
    rw [isPrefixAntichain_iff]
    intro x hx y hy hxy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact congrArg castSuccBounded
      (hT a ha b hb ((castSuccBounded_le_castSuccBounded_iff a b).mp hxy))
  have heq : castSuccBounded v₁ = castSuccBounded v₂ :=
    eq_of_isPrefix_of_isPrefix hT'
      (Finset.mem_map.mpr ⟨v₁, hv₁, rfl⟩)
      (Finset.mem_map.mpr ⟨v₂, hv₂, rfl⟩)
      (le_of_lt h₁) (le_of_lt h₂)
  exact castSuccBounded_injective heq

/-- Unique-prefix characterization on `properExtensions T` for any prefix antichain `T`. -/
theorem existsUnique_prefix_of_mem_properExtensions {V : Type*} [Fintype V] {L : ℕ}
    {T : Finset (BoundedSeq V L)} (hT : IsPrefixAntichain T)
    {u : NonemptySeq V L} (hu : u ∈ properExtensions T) :
    ∃! v ∈ T, castSuccBounded v < succBounded u := by
  rcases (mem_properExtensions T u).mp hu with ⟨v, hv, huv⟩
  exact ⟨v, ⟨hv, huv⟩,
    fun v' ⟨hv', huv'⟩ ↦ unique_prefix_of_mem_properExtensions hT hv' hv huv' huv⟩

end AntichainsAndMinimalSets

section AutoregressiveDistributions

/-- The list of the first `i` tokens of `a : Fin k → V`. -/
def prefixList {V : Type*} {k : ℕ} (a : Fin k → V) (i : Fin k) : List V :=
  List.ofFn (fun j : Fin i.1 ↦ a ⟨j.1, lt_trans j.2 i.2⟩)

theorem prefixList_def {V : Type*} {k : ℕ} (a : Fin k → V) (i : Fin k) :
    prefixList a i = List.ofFn (fun j : Fin i.1 ↦ a ⟨j.1, lt_trans j.2 i.2⟩) := rfl

@[simp, grind =]
theorem length_prefixList {V : Type*} {k : ℕ} (a : Fin k → V) (i : Fin k) :
    (prefixList a i).length = i.1 := by
  simp [prefixList]

@[simp, grind =]
theorem prefixList_zero {V : Type*} {k : ℕ} (a : Fin (k + 1) → V) :
    prefixList a 0 = [] := by
  simp [prefixList]

/-- Prefix lists commute with `Fin.snoc` on indices in `Fin k`. -/
theorem prefixList_snoc_castSucc {V : Type*} {k : ℕ}
    (b : Fin k → V) (x : V) (i : Fin k) :
    prefixList (Fin.snoc b x) i.castSucc = prefixList b i := by
  simp only [prefixList, Fin.val_castSucc]
  congr 1
  ext j
  have hidx : (⟨j.1, lt_trans j.2 i.castSucc.2⟩ : Fin (k + 1)) =
      Fin.castSucc ⟨j.1, lt_trans j.2 i.2⟩ := rfl
  rw [hidx, Fin.snoc_castSucc]

/-- The prefix list at the final index `Fin.last k` of `Fin.snoc b x` is `List.ofFn b`. -/
theorem prefixList_snoc_last {V : Type*} {k : ℕ} (b : Fin k → V) (x : V) :
    prefixList (Fin.snoc b x) (Fin.last k) = List.ofFn b := by
  simp only [prefixList, Fin.val_last]
  congr 1
  ext j
  have hidx : (⟨j.1, lt_trans j.2 (Fin.last k).2⟩ : Fin (k + 1)) = Fin.castSucc j := rfl
  rw [hidx, Fin.snoc_castSucc]

/-- Autoregressive `k`-token distribution induced by next-token conditional distributions `p`
and initial context `c`. -/
noncomputable def arDist {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) : (k : ℕ) → PMF (Fin k → V)
  | 0 => PMF.pure Fin.elim0
  | k + 1 => (arDist p c k).bind fun b ↦ (p (c ++ List.ofFn b)).map (Fin.snoc b)

@[simp]
theorem arDist_zero {V : Type*} [Fintype V] (p : List V → PMF V) (c : List V) :
    arDist p c 0 = PMF.pure Fin.elim0 := rfl

/-- Distributional recurrence for `arDist` at length `k + 1`. -/
theorem arDist_succ {V : Type*} [Fintype V] (p : List V → PMF V) (c : List V) (k : ℕ) :
    arDist p c (k + 1) =
      (arDist p c k).bind fun b ↦ (p (c ++ List.ofFn b)).map (Fin.snoc b) := rfl

/-- Pointwise recurrence for `arDist` evaluated on `Fin.snoc b x`. -/
theorem arDist_snoc {V : Type*} [Fintype V] (p : List V → PMF V) (c : List V)
    (k : ℕ) (b : Fin k → V) (x : V) :
    arDist p c (k + 1) (Fin.snoc b x) = arDist p c k b * p (c ++ List.ofFn b) x := by
  rw [arDist_succ, PMF.bind_apply]
  classical
  simp only [PMF.map_apply, Fin.snoc_inj]
  have hinner : ∀ b' : Fin k → V,
      (∑' x' : V, if b = b' ∧ x = x' then p (c ++ List.ofFn b') x' else 0) =
        if b = b' then p (c ++ List.ofFn b) x else 0 := by
    intro b'
    by_cases hb : b = b'
    · subst hb
      simp
    · simp [hb]
  simp_rw [hinner]
  rw [tsum_eq_single b]
  · simp
  · intro b' hb'
    simp [hb'.symm]

/-- Pointwise conditional factorization formula for `arDist`. -/
theorem arDist_def {V : Type*} [Fintype V] (p : List V → PMF V) (c : List V)
    (k : ℕ) (a : Fin k → V) :
    arDist p c k a = ∏ i : Fin k, p (c ++ prefixList a i) (a i) := by
  induction k with
  | zero =>
      have ha : a = Fin.elim0 := Subsingleton.elim a Fin.elim0
      subst ha
      simp
  | succ k ih =>
      have ha : a = Fin.snoc (Fin.init a) (a (Fin.last k)) := (Fin.snoc_init_self a).symm
      rw [ha, arDist_snoc, ih (Fin.init a), Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Fin.snoc_castSucc, prefixList_snoc_castSucc]
      · rw [Fin.snoc_last, prefixList_snoc_last]

@[simp, grind =]
theorem arDist_apply {V : Type*} [Fintype V] (p : List V → PMF V) (c : List V)
    (k : ℕ) (a : Fin k → V) :
    arDist p c k a = ∏ i : Fin k, p (c ++ prefixList a i) (a i) :=
  arDist_def p c k a

/-- Real-valued conditional factorization formula for `arDist`. -/
theorem toReal_arDist_apply {V : Type*} [Fintype V] (p : List V → PMF V) (c : List V)
    (k : ℕ) (a : Fin k → V) :
    (arDist p c k a).toReal = ∏ i : Fin k, (p (c ++ prefixList a i) (a i)).toReal := by
  rw [arDist_apply, ENNReal.toReal_prod]

/-- Autoregressive factorization across block concatenation `extendNonempty u z`. -/
theorem arDist_extendNonempty {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ)
    (u : NonemptySeq V L) (z : Fin (L - u.1.1) → V) :
    arDist p c (L + 1) (extendNonempty u z) =
      arDist p c (u.1.1 + 1) u.2 * arDist p (c ++ List.ofFn u.2) (L - u.1.1) z := by
  rw [arDist_apply, arDist_apply, arDist_apply]
  have hlen : (u.1.1 + 1) + (L - u.1.1) = L + 1 := by omega
  let e : Fin (u.1.1 + 1) ⊕ Fin (L - u.1.1) ≃ Fin (L + 1) :=
    finSumFinEquiv.trans (finCongr hlen)
  have hprod :
      (∏ s : Fin (u.1.1 + 1) ⊕ Fin (L - u.1.1),
        p (c ++ prefixList (extendNonempty u z) (e s)) (extendNonempty u z (e s))) =
      ∏ i : Fin (L + 1),
        p (c ++ prefixList (extendNonempty u z) i) (extendNonempty u z i) :=
    Fintype.prod_equiv e
      (fun s ↦ p (c ++ prefixList (extendNonempty u z) (e s)) (extendNonempty u z (e s)))
      (fun i ↦ p (c ++ prefixList (extendNonempty u z) i) (extendNonempty u z i))
      (fun _ ↦ rfl)
  rw [← hprod, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hei : e (Sum.inl i) = ⟨i.1, by omega⟩ := rfl
    rw [hei, extendNonempty_left]
    have hpref : prefixList (extendNonempty u z) ⟨i.1, by omega⟩ = prefixList u.2 i := by
      simp only [prefixList]
      congr 1
      ext j
      exact extendNonempty_left u z ⟨j.1, lt_trans j.2 i.2⟩
    rw [hpref]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hej : e (Sum.inr j) = ⟨u.1.1 + 1 + j.1, by omega⟩ := rfl
    rw [hej, extendNonempty_right]
    have hpref : prefixList (extendNonempty u z) ⟨u.1.1 + 1 + j.1, by omega⟩ =
        List.ofFn u.2 ++ prefixList z j := by
      refine List.ext_getElem (by simp; omega) fun k hk₁ hk₂ ↦ ?_
      simp only [prefixList, List.length_ofFn, List.getElem_append, List.getElem_ofFn] at hk₁ hk₂ ⊢
      split_ifs with hk
      · exact extendNonempty_left u z ⟨k, hk⟩
      · have hidx : (⟨k, by omega⟩ : Fin (L + 1)) =
            ⟨u.1.1 + 1 + (k - (u.1.1 + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx]
        exact extendNonempty_right u z ⟨k - (u.1.1 + 1), by omega⟩
    rw [hpref, List.append_assoc]

/-- Real-valued autoregressive factorization across `extendNonempty u z`. -/
theorem toReal_arDist_extendNonempty {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ)
    (u : NonemptySeq V L) (z : Fin (L - u.1.1) → V) :
    (arDist p c (L + 1) (extendNonempty u z)).toReal =
      (arDist p c (u.1.1 + 1) u.2).toReal *
        (arDist p (c ++ List.ofFn u.2) (L - u.1.1) z).toReal := by
  rw [arDist_extendNonempty, ENNReal.toReal_mul]

/-- Marginalizing `arDist p c L` over all paths having a given length-`i` prefix `b` yields
`arDist p c i b` (in `ℝ≥0∞`). -/
theorem sum_arDist_prefix {V : Type*} [Fintype V] [DecidableEq V]
    (p : List V → PMF V) (c : List V) :
    ∀ {L i : ℕ} (hi : i ≤ L) (b : Fin i → V),
      (∑ a : Fin L → V with (∀ j : Fin i, a ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = b j),
        arDist p c L a) = arDist p c i b
  | 0, i, hi, b => by
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
      have hb : b = Fin.elim0 := Subsingleton.elim b Fin.elim0
      subst hb
      have hfilt : (Finset.univ.filter fun a : Fin 0 → V ↦
          ∀ j : Fin 0, a ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = Fin.elim0 j) = {Fin.elim0} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
        exact ⟨fun _ ↦ Subsingleton.elim a Fin.elim0, fun _ j ↦ Fin.elim0 j⟩
      rw [hfilt, Finset.sum_singleton]
  | L + 1, i, hi, b => by
      rcases eq_or_lt_of_le hi with rfl | hlt
      · have hfilt : (Finset.univ.filter fun a : Fin (L + 1) → V ↦
            ∀ j : Fin (L + 1), a ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = b j) = {b} := by
          ext a
          simp [funext_iff]
        rw [hfilt, Finset.sum_singleton]
      · have hi' : i ≤ L := Nat.lt_succ_iff.mp hlt
        let e : (Fin L → V) × V ≃ (Fin (L + 1) → V) :=
          (Equiv.prodComm (Fin L → V) V).trans (Fin.snocEquiv fun _ ↦ V)
        have he_apply : ∀ (a₀ : Fin L → V) (x : V), e (a₀, x) = Fin.snoc a₀ x :=
          fun _ _ ↦ rfl
        have hpred : ∀ q : (Fin L → V) × V,
            (∀ j : Fin i, e q ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = b j) ↔
              (∀ j : Fin i, q.1 ⟨j.1, lt_of_lt_of_le j.2 hi'⟩ = b j) := by
          intro ⟨a₀, x⟩
          refine forall_congr' fun j ↦ ?_
          rw [he_apply]
          have hidx : (⟨j.1, lt_of_lt_of_le j.2 hi⟩ : Fin (L + 1)) =
              Fin.castSucc ⟨j.1, lt_of_lt_of_le j.2 hi'⟩ := rfl
          rw [hidx, Fin.snoc_castSucc]
        rw [Finset.sum_filter]
        have hsum :
            (∑ q : (Fin L → V) × V,
              if ∀ j : Fin i, e q ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = b j
                then arDist p c (L + 1) (e q) else 0) =
            ∑ a : Fin (L + 1) → V,
              if ∀ j : Fin i, a ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = b j
                then arDist p c (L + 1) a else 0 :=
          Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
        rw [← hsum, Fintype.sum_prod_type]
        have hterm : ∀ (a₀ : Fin L → V) (x : V),
            (if ∀ j : Fin i, e (a₀, x) ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = b j
              then arDist p c (L + 1) (e (a₀, x)) else 0) =
            (if ∀ j : Fin i, a₀ ⟨j.1, lt_of_lt_of_le j.2 hi'⟩ = b j
              then arDist p c L a₀ * p (c ++ List.ofFn a₀) x else 0) := by
          intro a₀ x
          simp_rw [hpred (a₀, x), he_apply, arDist_snoc]
        simp_rw [hterm]
        have hinner : ∀ a₀ : Fin L → V,
            (∑ x : V,
              if ∀ j : Fin i, a₀ ⟨j.1, lt_of_lt_of_le j.2 hi'⟩ = b j
                then arDist p c L a₀ * p (c ++ List.ofFn a₀) x else 0) =
            (if ∀ j : Fin i, a₀ ⟨j.1, lt_of_lt_of_le j.2 hi'⟩ = b j
              then arDist p c L a₀ else 0) := by
          intro a₀
          split_ifs
          · rw [← Finset.mul_sum]
            have hpmf : (∑ x : V, p (c ++ List.ofFn a₀) x) = 1 :=
              (tsum_fintype _).symm.trans (p (c ++ List.ofFn a₀)).tsum_coe
            rw [hpmf, mul_one]
          · simp
        simp_rw [hinner, ← Finset.sum_filter]
        exact sum_arDist_prefix p c hi' b

/-- Marginalizing `arDist p c L` over all length-`L` paths having a given prefix `b : Fin i → V`
gives `(arDist p c i b).toReal`. -/
theorem sum_toReal_arDist_prefix {V : Type*} [Fintype V] [DecidableEq V]
    (p : List V → PMF V) (c : List V) {L i : ℕ} (hi : i ≤ L) (b : Fin i → V) :
    (∑ a : Fin L → V with (∀ j : Fin i, a ⟨j.1, lt_of_lt_of_le j.2 hi⟩ = b j),
      (arDist p c L a).toReal) = (arDist p c i b).toReal := by
  have h := congrArg ENNReal.toReal (sum_arDist_prefix p c hi b)
  rwa [ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top _ a)] at h

/-- Marginalizing `arDist p c L` over all length-`L` paths having `u : BoundedSeq V L` as a
prefix gives `(arDist p c u.1.1 u.2).toReal`. -/
theorem sum_toReal_arDist_isPrefix {V : Type*} [Fintype V] [DecidableEq V]
    (p : List V → PMF V) (c : List V) (L : ℕ) (u : BoundedSeq V L) :
    (∑ a : Fin L → V with IsPrefix u (pathPrefix a (Fin.last L)),
      (arDist p c L a).toReal) = (arDist p c u.1.1 u.2).toReal := by
  have hpred : (Finset.univ.filter fun a : Fin L → V ↦ IsPrefix u (pathPrefix a (Fin.last L))) =
      Finset.univ.filter (fun a : Fin L → V ↦
        ∀ j : Fin u.1.1, a ⟨j.1, lt_of_lt_of_le j.2 (Fin.is_le u.1)⟩ = u.2 j) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPrefix_iff_le,
      le_pathPrefix_last_iff]
    exact forall_congr' fun j ↦ eq_comm
  rw [hpred]
  exact sum_toReal_arDist_prefix p c (Fin.is_le u.1) u.2

/-- For any prefix antichain `T : Finset (BoundedSeq V L)`, the total `arDist p c L`-mass of
length-`L` paths having a prefix in `T` equals `∑ u ∈ T, (arDist p c u.1.1 u.2).toReal`. -/
theorem sum_toReal_arDist_antichain {V : Type*} [Fintype V] [DecidableEq V]
    (p : List V → PMF V) (c : List V) (L : ℕ)
    {T : Finset (BoundedSeq V L)} (hT : IsPrefixAntichain T) :
    (∑ a : Fin L → V with (∃ u ∈ T, IsPrefix u (pathPrefix a (Fin.last L))),
      (arDist p c L a).toReal) = ∑ u ∈ T, (arDist p c u.1.1 u.2).toReal := by
  let fiber : BoundedSeq V L → Finset (Fin L → V) :=
    fun u ↦ Finset.univ.filter (fun a : Fin L → V ↦ IsPrefix u (pathPrefix a (Fin.last L)))
  have hunion :
      (Finset.univ.filter fun a : Fin L → V ↦ ∃ u ∈ T, IsPrefix u (pathPrefix a (Fin.last L))) =
        T.biUnion fiber := by
    ext a
    simp [fiber]
  have hdisj : (T : Set (BoundedSeq V L)).PairwiseDisjoint fiber := by
    intro u₁ hu₁ u₂ hu₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    have hp₁ : u₁ ≤ pathPrefix a (Fin.last L) := (Finset.mem_filter.mp ha₁).2
    have hp₂ : u₂ ≤ pathPrefix a (Fin.last L) := (Finset.mem_filter.mp ha₂).2
    exact hne (eq_of_isPrefix_of_isPrefix hT hu₁ hu₂ hp₁ hp₂)
  rw [hunion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  exact sum_toReal_arDist_isPrefix p c L u

/-- The `arDist` mass summed over any prefix antichain is at most `1`. -/
theorem sum_toReal_arDist_antichain_le_one {V : Type*} [Fintype V]
    (p : List V → PMF V) (c : List V) (L : ℕ)
    {T : Finset (BoundedSeq V L)} (hT : IsPrefixAntichain T) :
    ∑ u ∈ T, (arDist p c u.1.1 u.2).toReal ≤ 1 := by
  classical
  rw [← sum_toReal_arDist_antichain p c L hT]
  calc
    (∑ a : Fin L → V with (∃ u ∈ T, IsPrefix u (pathPrefix a (Fin.last L))),
        (arDist p c L a).toReal)
      ≤ ∑ a : Fin L → V, (arDist p c L a).toReal :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
    _ = 1 := PMF.sum_toReal_eq_one (arDist p c L)

end AutoregressiveDistributions

section FullSupportAndMultiPath

/-- Full next-token support of `p` conditioned on context `c`: every continuation `c ++ s`
assigns strictly positive probability to every token `x`. -/
def FullSupportOn {V : Type*} (p : List V → PMF V) (c : List V) : Prop :=
  ∀ (s : List V) (x : V), 0 < p (c ++ s) x

theorem fullSupportOn_def {V : Type*} (p : List V → PMF V) (c : List V) :
    FullSupportOn p c ↔ ∀ (s : List V) (x : V), 0 < p (c ++ s) x :=
  Iff.rfl

/-- Global full next-token support of `p` across all contexts. -/
def FullSupport {V : Type*} (p : List V → PMF V) : Prop :=
  ∀ (h : List V) (x : V), 0 < p h x

theorem fullSupport_def {V : Type*} (p : List V → PMF V) :
    FullSupport p ↔ ∀ (h : List V) (x : V), 0 < p h x :=
  Iff.rfl

/-- Global full support implies full support on every context `c`. -/
theorem FullSupport.fullSupportOn {V : Type*} {p : List V → PMF V}
    (hp : FullSupport p) (c : List V) : FullSupportOn p c :=
  fun s x ↦ hp (c ++ s) x

/-- Positivity of `arDist p c k a` under `FullSupportOn p c`. -/
theorem arDist_pos {V : Type*} [Fintype V] {p : List V → PMF V} {c : List V}
    (hp : FullSupportOn p c) (k : ℕ) (a : Fin k → V) :
    0 < arDist p c k a := by
  rw [arDist_apply, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  exact (hp (prefixList a i) (a i)).ne'

/-- Non-vanishing of `arDist p c k a` under `FullSupportOn p c`. -/
theorem arDist_ne_zero {V : Type*} [Fintype V] {p : List V → PMF V} {c : List V}
    (hp : FullSupportOn p c) (k : ℕ) (a : Fin k → V) :
    arDist p c k a ≠ 0 :=
  (arDist_pos hp k a).ne'

/-- Positivity of `(arDist p c k a).toReal` under `FullSupportOn p c`. -/
theorem toReal_arDist_pos {V : Type*} [Fintype V] {p : List V → PMF V} {c : List V}
    (hp : FullSupportOn p c) (k : ℕ) (a : Fin k → V) :
    0 < (arDist p c k a).toReal :=
  ENNReal.toReal_pos (arDist_ne_zero hp k a) (PMF.apply_ne_top _ _)

/-- Normalization of the product weights defining `iidPaths`. -/
theorem sum_iidPaths_weights_eq_one {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) :
    (∑ X : Fin K → (Fin L → V), ∏ k : Fin K, arDist q c L (X k)) = 1 := by
  rw [← Fintype.piFinset_univ, ← Finset.sum_pow' Finset.univ (fun Q ↦ arDist q c L Q) K]
  have h1 : (∑ Q : Fin L → V, arDist q c L Q) = 1 :=
    (tsum_fintype _).symm.trans (arDist q c L).tsum_coe
  rw [h1, one_pow]

/-- Joint distribution of `K` independent length-`L` draft paths sampled from `arDist q c L`. -/
noncomputable def iidPaths {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) : PMF (Fin K → (Fin L → V)) :=
  PMF.ofFintype (fun X : Fin K → (Fin L → V) ↦ ∏ k : Fin K, arDist q c L (X k))
    (sum_iidPaths_weights_eq_one q c L K)

theorem iidPaths_def {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) :
    iidPaths q c L K =
      PMF.ofFintype (fun X : Fin K → (Fin L → V) ↦ ∏ k : Fin K, arDist q c L (X k))
        (sum_iidPaths_weights_eq_one q c L K) := rfl

@[simp, grind =]
theorem iidPaths_apply {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (X : Fin K → (Fin L → V)) :
    iidPaths q c L K X = ∏ k : Fin K, arDist q c L (X k) := rfl

/-- Real-valued probability of a `K`-tuple of paths under `iidPaths`. -/
theorem toReal_iidPaths_apply {V : Type*} [Fintype V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (X : Fin K → (Fin L → V)) :
    (iidPaths q c L K X).toReal = ∏ k : Fin K, (arDist q c L (X k)).toReal := by
  rw [iidPaths_apply, ENNReal.toReal_prod]

/-- Probability that at least one of `K` i.i.d. draft paths sampled from `arDist q c L` lies in
`S : Finset (Fin L → V)`. -/
theorem sum_toReal_iidPaths_exists_mem {V : Type*} [Fintype V] [DecidableEq V]
    (q : List V → PMF V) (c : List V) (L K : ℕ) (S : Finset (Fin L → V)) :
    (∑ X : Fin K → (Fin L → V) with (∃ k : Fin K, X k ∈ S), (iidPaths q c L K X).toReal) =
      1 - (1 - ∑ Q ∈ S, (arDist q c L Q).toReal) ^ K := by
  have hsplit :
      (∑ X : Fin K → (Fin L → V) with (∃ k : Fin K, X k ∈ S), (iidPaths q c L K X).toReal) +
        (∑ X : Fin K → (Fin L → V) with ¬ (∃ k : Fin K, X k ∈ S), (iidPaths q c L K X).toReal) =
      1 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact PMF.sum_toReal_eq_one (iidPaths q c L K)
  have hcomp_set :
      (Finset.univ.filter fun X : Fin K → (Fin L → V) ↦ ¬ (∃ k : Fin K, X k ∈ S)) =
        Fintype.piFinset (fun _ : Fin K ↦ Sᶜ) := by
    ext X
    simp [Fintype.mem_piFinset]
  have hcomp_sum :
      (∑ X : Fin K → (Fin L → V) with ¬ (∃ k : Fin K, X k ∈ S),
        (iidPaths q c L K X).toReal) =
      (1 - ∑ Q ∈ S, (arDist q c L Q).toReal) ^ K := by
    rw [hcomp_set]
    simp_rw [toReal_iidPaths_apply]
    rw [← Finset.sum_pow' Sᶜ (fun Q ↦ (arDist q c L Q).toReal) K]
    congr 1
    have hS : (∑ Q ∈ Sᶜ, (arDist q c L Q).toReal) +
        (∑ Q ∈ S, (arDist q c L Q).toReal) = 1 := by
      rw [Finset.sum_compl_add_sum]
      exact PMF.sum_toReal_eq_one (arDist q c L)
    exact eq_sub_of_add_eq hS
  rw [hcomp_sum] at hsplit
  exact eq_sub_of_add_eq hsplit

/-- Probability that at least one of `K` i.i.d. draft paths sampled from `arDist q c L` has a
prefix in a prefix antichain `T : Finset (BoundedSeq V L)`. -/
theorem sum_toReal_iidPaths_exists_antichain {V : Type*} [Fintype V] [DecidableEq V]
    (q : List V → PMF V) (c : List V) (L K : ℕ)
    {T : Finset (BoundedSeq V L)} (hT : IsPrefixAntichain T) :
    (∑ X : Fin K → (Fin L → V) with
        (∃ k : Fin K, ∃ u ∈ T, IsPrefix u (pathPrefix (X k) (Fin.last L))),
        (iidPaths q c L K X).toReal) =
      1 - (1 - ∑ u ∈ T, (arDist q c u.1.1 u.2).toReal) ^ K := by
  let S : Finset (Fin L → V) :=
    Finset.univ.filter (fun Q : Fin L → V ↦ ∃ u ∈ T, IsPrefix u (pathPrefix Q (Fin.last L)))
  have hfilter :
      (Finset.univ.filter fun X : Fin K → (Fin L → V) ↦
        ∃ k : Fin K, ∃ u ∈ T, IsPrefix u (pathPrefix (X k) (Fin.last L))) =
      Finset.univ.filter (fun X : Fin K → (Fin L → V) ↦ ∃ k : Fin K, X k ∈ S) := by
    ext X
    simp [S]
  rw [hfilter, sum_toReal_iidPaths_exists_mem, sum_toReal_arDist_antichain q c L hT]

end FullSupportAndMultiPath

end Papers.arxiv_2602_16961
