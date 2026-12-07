module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatole Dahan, "Subgroup Accessibility in
   Group Order Logic", arXiv:2609.00499, https://arxiv.org/abs/2609.00499. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00499.Logics
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith

/-!
# Permutation Table Encodings and Polynomial-Time Generators for `Aut(K_{n,n})`

Polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`) permutation-table encodings,
list-iteration combinators, and the polynomial-time generator construction for `Aut(K_{n,n})`
from Anatole Dahan, *Subgroup Accessibility in Group Order Logic* (`arXiv:2609.00499`,
`limits.tex:29-36, 48-51`, `lem:symmetric_generators_limit`, first bullet):

- Permutation table encoding & operations: `encNatList`, `permToNatList`, `natListToPerm`,
  `natListSlice`, `decodePermFinset`, `permIdTable`, `permMulTable`, `permInvMulTable`,
  `permInvTable`, `isValidPermTable`, and their `Turing.MultiTapeTM.ComputableInPolyTime`
  witnesses.
- `Aut(K_{n,n})` generator algorithm: `encodeGraphAdj`, `knnGenEntry`, `knnGenAlg`,
  `knnGenAlg_computableInPolyTime`, `knnGenAlg_correct`, `lem_symmetric_generators_limit_poly`.
-/

public section

namespace Papers.arxiv_2609_00499

open Turing.MultiTapeTM

/-! ### Polynomial-Time Utility Combinators on `MultiTapeTM` -/

/-- Framed list of little-endian binary natural numbers (`encList encNat`), used as the canonical
binary encoding of permutation tables and flattened generator lists on `MultiTapeTM`. -/
abbrev encNatList : List ℕ ↪ List Bool := encList encNat

/-- Diagrammatic wrapper around `Turing.MultiTapeTM.ComputableInPolyTime f ea eb` placing the
input and output encodings before `f` for compositional combinators. -/
@[expose] def PolyTimeOn {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (f : α → β) : Prop :=
  ComputableInPolyTime f ea eb

namespace PolyTimeOn

variable {α β γ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}

lemma comp {f : α → β} {g : β → γ} (hf : PolyTimeOn ea eb f) (hg : PolyTimeOn eb ec g) :
    PolyTimeOn ea ec (fun x ↦ g (f x)) :=
  ComputableInPolyTime.comp hg hf

lemma prodMk {f : α → β} {g : α → γ} (hf : PolyTimeOn ea eb f) (hg : PolyTimeOn ea ec g) :
    PolyTimeOn ea (encPair eb ec) (fun x ↦ (f x, g x)) :=
  ComputableInPolyTime.prod hf hg

lemma of_eq {f g : α → β} (hf : PolyTimeOn ea eb f) (heq : ∀ x, f x = g x) :
    PolyTimeOn ea eb g :=
  ComputableInPolyTime.of_enc_eq hf fun x ↦ by rw [heq x]

lemma ite {c : α → Bool} {f g : α → β} (hc : PolyTimeOn ea encBool c)
    (hf : PolyTimeOn ea eb f) (hg : PolyTimeOn ea eb g) :
    PolyTimeOn ea eb (fun x ↦ if c x then f x else g x) :=
  ComputableInPolyTime.ite' hc hf hg

lemma not {p : α → Bool} (hp : PolyTimeOn ea encBool p) :
    PolyTimeOn ea encBool (fun x ↦ !(p x)) :=
  ComputableInPolyTime.bool_not.comp hp

lemma and {p q : α → Bool} (hp : PolyTimeOn ea encBool p) (hq : PolyTimeOn ea encBool q) :
    PolyTimeOn ea encBool (fun x ↦ p x && q x) :=
  ComputableInPolyTime.bool_and' hp hq

lemma beq_bool {p q : α → Bool} (hp : PolyTimeOn ea encBool p)
    (hq : PolyTimeOn ea encBool q) :
    PolyTimeOn ea encBool (fun x ↦ p x == q x) :=
  ComputableInPolyTime.beq hp hq

lemma count_lt {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : PolyTimeOn ea encUnary bound)
    (hP : PolyTimeOn (encPair ea encUnary) encBool P) :
    PolyTimeOn ea encUnary
      (fun x ↦ ((List.range (bound x)).filter fun i ↦ P (x, i)).length) :=
  (ComputableInPolyTime.countPWith hP ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hbound)).of_enc_eq fun _ ↦ by
      simp only [Function.comp, List.countP_eq_length_filter]

lemma exists_lt {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : PolyTimeOn ea encUnary bound)
    (hP : PolyTimeOn (encPair ea encUnary) encBool P) :
    PolyTimeOn ea encBool (fun x ↦ (List.range (bound x)).any fun i ↦ P (x, i)) :=
  ComputableInPolyTime.anyWith hP ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hbound)

lemma forall_lt {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : PolyTimeOn ea encUnary bound)
    (hP : PolyTimeOn (encPair ea encUnary) encBool P) :
    PolyTimeOn ea encBool (fun x ↦ (List.range (bound x)).all fun i ↦ P (x, i)) :=
  ComputableInPolyTime.allWith hP ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hbound)

lemma exists_output_length_poly {f : α → β} (hf : PolyTimeOn ea eb f) :
    ∃ P : Polynomial ℕ, ∀ x, (eb (f x)).length ≤ P.eval (ea x).length :=
  hf.polyBounded_length.exists_polynomial

end PolyTimeOn

lemma computableInPolyTime_id {α : Type} (ea : α ↪ List Bool) : PolyTimeOn ea ea id :=
  ComputableInPolyTime.id'

lemma computableInPolyTime_fst {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool) :
    PolyTimeOn (encPair ea eb) ea Prod.fst :=
  ComputableInPolyTime.fst ea eb

lemma computableInPolyTime_snd {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool) :
    PolyTimeOn (encPair ea eb) eb Prod.snd :=
  ComputableInPolyTime.snd ea eb

lemma computableInPolyTime_const {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (c : β) : PolyTimeOn ea eb (fun _ ↦ c) :=
  ComputableInPolyTime.const c

lemma computableInPolyTime_succ_unary : PolyTimeOn encUnary encUnary (· + 1) :=
  ComputableInPolyTime.unary_add.comp
    (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 1))

lemma computableInPolyTime_add_unary :
    PolyTimeOn (encPair encUnary encUnary) encUnary (fun p ↦ p.1 + p.2) :=
  ComputableInPolyTime.unary_add

lemma computableInPolyTime_sub_unary :
    PolyTimeOn (encPair encUnary encUnary) encUnary (fun p ↦ p.1 - p.2) :=
  ComputableInPolyTime.unary_sub

lemma computableInPolyTime_mul_unary :
    PolyTimeOn (encPair encUnary encUnary) encUnary (fun p ↦ p.1 * p.2) :=
  ComputableInPolyTime.unary_mul

lemma computableInPolyTime_div_unary :
    PolyTimeOn (encPair encUnary encUnary) encUnary (fun p ↦ p.1 / p.2) :=
  ComputableInPolyTime.unary_div

lemma computableInPolyTime_mod_unary :
    PolyTimeOn (encPair encUnary encUnary) encUnary (fun p ↦ p.1 % p.2) :=
  ComputableInPolyTime.unary_mod

lemma computableInPolyTime_lt_unary :
    PolyTimeOn (encPair encUnary encUnary) encBool (fun p ↦ decide (p.1 < p.2)) :=
  ComputableInPolyTime.unary_lt

lemma computableInPolyTime_eq_unary :
    PolyTimeOn (encPair encUnary encUnary) encBool (fun p ↦ decide (p.1 = p.2)) :=
  ComputableInPolyTime.unary_eq'
    (ComputableInPolyTime.fst encUnary encUnary) (ComputableInPolyTime.snd encUnary encUnary)

lemma computableInPolyTime_sq_unary : PolyTimeOn encUnary encUnary (fun n ↦ n * n) :=
  ComputableInPolyTime.unary_mul.comp
    (ComputableInPolyTime.id'.prod ComputableInPolyTime.id')

lemma computableInPolyTime_pow_unary (d : ℕ) : PolyTimeOn encUnary encUnary (fun n ↦ n ^ d) :=
  ComputableInPolyTime.unary_pow d

lemma computableInPolyTime_unary_to_binNat : PolyTimeOn encUnary encNat id :=
  ComputableInPolyTime.unary_to_binary

lemma computableInPolyTime_eq_binNat :
    PolyTimeOn (encPair encNat encNat) encBool (fun p ↦ decide (p.1 = p.2)) :=
  ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.fst encNat encNat) (ComputableInPolyTime.snd encNat encNat)

lemma computableInPolyTime_lt_binNat :
    PolyTimeOn (encPair encNat encNat) encBool (fun p ↦ decide (p.1 < p.2)) :=
  ComputableInPolyTime.binary_lt'
    (ComputableInPolyTime.fst encNat encNat) (ComputableInPolyTime.snd encNat encNat)

lemma computableInPolyTime_min_binNat_unary :
    PolyTimeOn (encPair encNat encUnary) encUnary (fun p ↦ min p.1 p.2) :=
  (ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.snd encNat encUnary)
    (ComputableInPolyTime.fst encNat encUnary)).of_enc_eq fun p ↦ by rw [min_comm]

lemma computableInPolyTime_getD_binNatList :
    PolyTimeOn (encPair encNatList encUnary) encNat (fun p ↦ p.1.getD p.2 0) :=
  ComputableInPolyTime.listGetDWithInput
    (ComputableInPolyTime.fst encNatList encUnary)
    (ComputableInPolyTime.snd encNatList encUnary) 0

lemma computableInPolyTime_cons_binNatList :
    PolyTimeOn (encPair encNat encNatList) encNatList (fun p ↦ p.1 :: p.2) :=
  ComputableInPolyTime.cons encNat

lemma computableInPolyTime_length_binNatList : PolyTimeOn encNatList encUnary List.length :=
  ComputableInPolyTime.length_list encNat

lemma computableInPolyTime_build_binNatList {α : Type} {ea : α ↪ List Bool}
    {len : α → ℕ} {elem : α × ℕ → ℕ}
    (hlen : PolyTimeOn ea encUnary len)
    (helem : PolyTimeOn (encPair ea encUnary) encNat elem) :
    PolyTimeOn ea encNatList (fun x ↦ (List.range (len x)).map fun i ↦ elem (x, i)) :=
  ComputableInPolyTime.mapWith helem ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hlen)

lemma computableInPolyTime_length_bits : PolyTimeOn encBits encUnary List.length :=
  ComputableInPolyTime.length_bits

lemma computableInPolyTime_list_getD :
    PolyTimeOn (encPair encBits encUnary) encBool (fun p ↦ p.1.getD p.2 false) :=
  ComputableInPolyTime.bitsGetD false

private abbrev FP := @PolyTimeOn
private abbrev eB := encNat
private abbrev eL := encNatList
private abbrev eU := encUnary
private abbrev eP := @encPair
private abbrev eId := encBits
private abbrev fpFst := @computableInPolyTime_fst
private abbrev fpSnd := @computableInPolyTime_snd
private abbrev fpId := @computableInPolyTime_id
private abbrev fpIte := @PolyTimeOn.ite
private abbrev fpBuild := @computableInPolyTime_build_binNatList

private lemma length_filter_range_lt (bound k : ℕ) :
    ((List.range bound).filter fun i ↦ decide (i < k)).length = min bound k := by
  induction bound with
  | zero => simp
  | succ b ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : b < k <;> simp [h] <;> omega

lemma computableInPolyTime_isqrt_unary : PolyTimeOn encUnary encUnary Nat.sqrt := by
  have hP : PolyTimeOn (encPair encUnary encUnary) encBool
      (fun p : ℕ × ℕ ↦ decide ((p.2 + 1) * (p.2 + 1) ≤ p.1)) := by
    change ComputableInPolyTime _ _ _
    fun_prop
  refine ((computableInPolyTime_id encUnary).count_lt hP).of_eq fun n ↦ ?_
  rw [List.filter_congr (q := fun k ↦ decide (k < Nat.sqrt n)) fun k _ ↦ by
    simp only [decide_eq_decide, ← Nat.le_sqrt]; omega]
  dsimp only [id]
  rw [length_filter_range_lt, Nat.min_eq_right (Nat.sqrt_le_self n)]

/-- Smallest index `k < bound` satisfying `P k = true`, or `bound` if none exists. -/
def firstIdx (bound : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range bound).filter fun i ↦ !(List.range (i + 1)).any P).length

lemma firstIdx_le (bound : ℕ) (P : ℕ → Bool) : firstIdx bound P ≤ bound :=
  (List.length_filter_le _ _).trans (by simp)

lemma firstIdx_eq_of_min {bound k : ℕ} {P : ℕ → Bool}
    (hk : k < bound) (hPk : P k = true) (hprev : ∀ j < k, P j = false) :
    firstIdx bound P = k := by
  unfold firstIdx
  rw [List.filter_congr (q := fun i ↦ decide (i < k)) fun i _ ↦ by
    by_cases hik : i < k
    · have h0 : (List.range (i + 1)).any P = false := List.any_eq_false.mpr fun j hj ↦ by
        rw [hprev j (by have := List.mem_range.mp hj; omega)]; simp
      simp [hik, h0]
    · have h1 : (List.range (i + 1)).any P = true :=
        List.any_eq_true.mpr ⟨k, List.mem_range.mpr (by omega), hPk⟩
      simp [hik, h1]]
  rw [length_filter_range_lt]; omega

lemma firstIdx_eq_bound {bound : ℕ} {P : ℕ → Bool}
    (hall : ∀ j < bound, P j = false) : firstIdx bound P = bound := by
  unfold firstIdx
  rw [List.filter_congr (q := fun _ ↦ true) fun i hi ↦ by
    have h0 : (List.range (i + 1)).any P = false := List.any_eq_false.mpr fun j hj ↦ by
      rw [hall j (by have := List.mem_range.mp hi; have := List.mem_range.mp hj; omega)]; simp
    simp [h0]]
  simp

lemma firstIdx_spec {bound : ℕ} {P : ℕ → Bool} (h : firstIdx bound P < bound) :
    P (firstIdx bound P) = true ∧ ∀ j < firstIdx bound P, P j = false := by
  classical
  have hex : ∃ j, j < bound ∧ P j = true := by
    by_contra hno; push Not at hno
    have := firstIdx_eq_bound fun j hj ↦ Bool.eq_false_iff.mpr (hno j hj); omega
  have hm := Nat.find_spec hex
  have hprev : ∀ j < Nat.find hex, P j = false := fun j hj ↦
    Bool.eq_false_iff.mpr fun hPj ↦ Nat.find_min hex hj ⟨lt_trans hj hm.1, hPj⟩
  rw [firstIdx_eq_of_min hm.1 hm.2 hprev]; exact ⟨hm.2, hprev⟩

lemma firstIdx_lt_of_exists {bound : ℕ} {P : ℕ → Bool}
    {k : ℕ} (hk : k < bound) (hPk : P k = true) : firstIdx bound P < bound := by
  classical
  have hm := Nat.find_spec (⟨k, hk, hPk⟩ : ∃ j, j < bound ∧ P j = true)
  rw [firstIdx_eq_of_min hm.1 hm.2 fun j hj ↦
    Bool.eq_false_iff.mpr fun hPj ↦ Nat.find_min _ hj ⟨lt_trans hj hm.1, hPj⟩]
  exact hm.1

lemma computableInPolyTime_firstIdx {α : Type} {ea : α ↪ List Bool}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : PolyTimeOn ea encUnary bound)
    (hP : PolyTimeOn (encPair ea encUnary) encBool P) :
    PolyTimeOn ea encUnary (fun x ↦ firstIdx (bound x) (fun i ↦ P (x, i))) :=
  hbound.count_lt (((fpSnd ea eU).comp computableInPolyTime_succ_unary).exists_lt
    ((((fpFst (eP ea eU) eU).comp (fpFst ea eU)).prodMk (fpSnd (eP ea eU) eU)).comp hP)).not

lemma length_encodeBinaryNatList_le_poly (ss : List ℕ) (H : ℕ) (hH : ∀ x ∈ ss, x ≤ H) :
    (encNatList ss).length ≤ ss.length * (2 * H + 2) := by
  have hbits : ∀ x ∈ ss, (encNat x).length ≤ H := fun x hx ↦ by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hH x hx)
  exact (length_encList_le encNat ss hbits).trans (Nat.mul_le_mul_left _ (by omega))

section FPCombinators
variable {α : Type} {ea : α ↪ List Bool} {f g : α → ℕ} {xs : α → List ℕ}
private lemma fp_add (hf : FP ea eU f) (hg : FP ea eU g) : FP ea eU (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma fp_mul (hf : FP ea eU f) (hg : FP ea eU g) : FP ea eU (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma fp_div (hf : FP ea eU f) (hg : FP ea eU g) : FP ea eU (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma fp_mod (hf : FP ea eU f) (hg : FP ea eU g) : FP ea eU (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma fp_lt (hf : FP ea eU f) (hg : FP ea eU g) :
    FP ea encBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma fp_eq (hf : FP ea eU f) (hg : FP ea eU g) :
    FP ea encBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma fp_getD (hxs : FP ea eL xs) (hf : FP ea eU f) :
    FP ea eB (fun x ↦ (xs x).getD (f x) 0) :=
  (hxs.prodMk hf).comp computableInPolyTime_getD_binNatList
private lemma fp_eqB (hf : FP ea eB f) (hg : FP ea eB g) :
    FP ea encBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_binNat
private lemma fp_min (hf : FP ea eB f) (hg : FP ea eU g) : FP ea eU (fun x ↦ min (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_min_binNat_unary
private lemma fp_toBin (hf : FP ea eU f) : FP ea eB f :=
  hf.comp computableInPolyTime_unary_to_binNat
private lemma fp_succ (hf : FP ea eU f) : FP ea eU (fun x ↦ f x + 1) :=
  hf.comp computableInPolyTime_succ_unary
end FPCombinators

lemma block_idx_spec {A M a b : ℕ} (ha : a < A) (hb : b < M) :
    a * M + b < A * M ∧ (a * M + b) / M = a ∧ (a * M + b) % M = b :=
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hb
  ⟨(Nat.add_lt_add_left hb _).trans_le (by
      rw [show a * M + M = (a + 1) * M by ring]; exact Nat.mul_le_mul_right M ha),
    by rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hb, add_zero],
    by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]⟩

private lemma map_range_getD {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

/-- Bounded iteration of a state transition `step` on `List ℕ` starting from `init x`. -/
def iterList {α : Type} (step : (α × ℕ) × List ℕ → List ℕ) (init : α → List ℕ)
    (x : α) : ℕ → List ℕ
  | 0 => init x
  | k + 1 => step ((x, k), iterList step init x k)

@[simp] lemma iterList_zero {α : Type} (step : (α × ℕ) × List ℕ → List ℕ) (init : α → List ℕ)
    (x : α) : iterList step init x 0 = init x := by simp [iterList]

@[simp] lemma iterList_succ {α : Type} (step : (α × ℕ) × List ℕ → List ℕ) (init : α → List ℕ)
    (x : α) (k : ℕ) : iterList step init x (k + 1) = step ((x, k), iterList step init x k) := by
  simp [iterList]

private lemma foldl_range_eq_iterList {α : Type} (step : (α × ℕ) × List ℕ → List ℕ)
    (init : α → List ℕ) (x : α) :
    ∀ m, (List.range m).foldl (fun st k ↦ step ((x, k), st)) (init x) = iterList step init x m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_range_eq_iterList step init x m, iterList_succ]

lemma computableInPolyTime_iterList {α : Type} {ea : α ↪ List Bool}
    {bound : α → ℕ} {init : α → List ℕ} {step : (α × ℕ) × List ℕ → List ℕ}
    (hbound : PolyTimeOn ea encUnary bound)
    (hinit : PolyTimeOn ea encNatList init)
    (hstep : PolyTimeOn (encPair (encPair ea encUnary) encNatList) encNatList step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x →
      (encNatList (iterList step init x j)).length ≤ S.eval (ea x).length) :
    PolyTimeOn ea encNatList (fun x ↦ iterList step init x (bound x)) := by
  let encQ := encPair (encPair ea encNatList) encUnary
  have hreassoc : PolyTimeOn encQ (encPair (encPair ea encUnary) encNatList)
      (fun q : (α × List ℕ) × ℕ ↦ ((q.1.1, q.2), q.1.2)) :=
    (((fpFst (eP ea eL) eU).comp (fpFst ea eL)).prodMk (fpSnd (eP ea eL) eU)).prodMk
      ((fpFst (eP ea eL) eU).comp (fpSnd ea eL))
  have hstep' : ComputableInPolyTime (fun q : (α × List ℕ) × ℕ ↦ step ((q.1.1, q.2), q.1.2))
      (encPair (encPair ea encNatList) encUnary) encNatList :=
    hreassoc.comp hstep
  have hB : PolyBounded (fun x ↦ (ea x).length) (fun x ↦ S.eval (ea x).length) :=
    ((ComputableInPolyTime.unary_eval S).comp (ComputableInPolyTime.encoding_length ea)).polyBounded
  have hfold := ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (encB := encNatList) (encP := ea) (par := id) (list := fun x ↦ List.range (bound x))
    (init := init) (step := fun x st k ↦ step ((x, k), st))
    ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hbound) hinit hstep' hB
    fun x i _ ↦ by
      dsimp only [id]
      rw [List.take_range, foldl_range_eq_iterList]
      exact hS x (min i (bound x)) (Nat.min_le_right _ _)
  exact hfold.of_enc_eq fun x ↦ by dsimp only [id]; rw [foldl_range_eq_iterList]

/-! ### Permutation Table Encoding (`Fin N → Fin N`) -/

/-- Encode a permutation `σ : Equiv.Perm (Fin N)` as its value table `[σ(0), ..., σ(N - 1)]`. -/
def permToNatList {N : ℕ} (σ : Equiv.Perm (Fin N)) : List ℕ :=
  List.ofFn fun i : Fin N ↦ (σ i).val

lemma permToNatList_length {N : ℕ} (σ : Equiv.Perm (Fin N)) : (permToNatList σ).length = N := by
  simp [permToNatList]

lemma permToNatList_getD {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    (permToNatList σ).getD i.val 0 = (σ i).val := by
  simp [permToNatList, List.getD_eq_getElem?_getD, i.isLt]

lemma permToNatList_getElem {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : ℕ)
    (hi : i < (permToNatList σ).length) :
    (permToNatList σ)[i] = (σ ⟨i, by rwa [permToNatList_length] at hi⟩).val := by
  simp [permToNatList]

lemma permToNatList_lt {N : ℕ} (σ : Equiv.Perm (Fin N)) {x : ℕ} (hx : x ∈ permToNatList σ) :
    x < N := by
  simp only [permToNatList, List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩; exact (σ i).isLt

lemma permToNatList_injective {N : ℕ} : Function.Injective (permToNatList (N := N)) := fun σ τ h ↦
  Equiv.ext fun i ↦ Fin.ext (by
    have h1 := congrArg (fun l : List ℕ ↦ l.getD i.val 0) h
    rwa [permToNatList_getD, permToNatList_getD] at h1)

/-- Decode a length-`N` natural-number table as a permutation of `Fin N`, or `none` if invalid. -/
noncomputable def natListToPerm (N : ℕ) (xs : List ℕ) : Option (Equiv.Perm (Fin N)) := by
  classical
  exact if h : ∃ σ : Equiv.Perm (Fin N), permToNatList σ = xs then some h.choose else none

lemma natListToPerm_permToNatList {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    natListToPerm N (permToNatList σ) = some σ := by
  classical
  have hex : ∃ τ : Equiv.Perm (Fin N), permToNatList τ = permToNatList σ := ⟨σ, rfl⟩
  unfold natListToPerm; simp only [hex, ↓reduceDIte]
  exact congrArg some (permToNatList_injective hex.choose_spec)

lemma permToNatList_of_natListToPerm_eq_some {N : ℕ} {xs : List ℕ} {σ : Equiv.Perm (Fin N)}
    (h : natListToPerm N xs = some σ) : permToNatList σ = xs := by
  classical
  unfold natListToPerm at h
  by_cases hex : ∃ τ : Equiv.Perm (Fin N), permToNatList τ = xs
  · simp only [hex, ↓reduceDIte, Option.some.injEq] at h; exact h ▸ hex.choose_spec
  · simp only [hex, ↓reduceDIte, reduceCtorEq] at h

lemma natListToPerm_eq_some_iff {N : ℕ} {xs : List ℕ} {σ : Equiv.Perm (Fin N)} :
    natListToPerm N xs = some σ ↔ permToNatList σ = xs :=
  ⟨permToNatList_of_natListToPerm_eq_some, fun h ↦ h ▸ natListToPerm_permToNatList σ⟩

/-- Extract a length-`N` slice starting at `offset` from a flattened `List ℕ`. -/
def natListSlice (xs : List ℕ) (offset N : ℕ) : List ℕ :=
  (List.range N).map fun i ↦ xs.getD (offset + i) 0

lemma natListSlice_length (xs : List ℕ) (offset N : ℕ) : (natListSlice xs offset N).length = N := by
  simp [natListSlice]

lemma natListSlice_getD (xs : List ℕ) (offset N i : ℕ) (hi : i < N) :
    (natListSlice xs offset N).getD i 0 = xs.getD (offset + i) 0 :=
  map_range_getD N (fun j ↦ xs.getD (offset + j) 0) 0 hi

lemma natListSlice_getElem (xs : List ℕ) (offset N i : ℕ)
    (hi : i < (natListSlice xs offset N).length) :
    (natListSlice xs offset N)[i] = xs.getD (offset + i) 0 := by
  simp [natListSlice]

lemma mem_natListSlice {xs : List ℕ} {offset N v : ℕ} :
    v ∈ natListSlice xs offset N ↔ ∃ i < N, xs.getD (offset + i) 0 = v := by
  simp [natListSlice]

/-- Slicing a framed binary natural-number list runs in polynomial time. -/
theorem computableInPolyTime_natListSlice :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ ↦ natListSlice p.1.1 p.1.2 p.2)
      (encPair (encPair encNatList encUnary) encUnary) encNatList :=
  fpBuild (fpSnd _ _) (fp_getD ((fpFst _ _).comp ((fpFst _ _).comp (fpFst _ _)))
    (fp_add ((fpFst _ _).comp ((fpFst _ _).comp (fpSnd _ _))) (fpSnd _ _)))

/-- Decode all valid `N`-entry permutation slices from a flattened list `xs : List ℕ`. -/
noncomputable def decodePermFinset (N : ℕ) (xs : List ℕ) : Finset (Equiv.Perm (Fin N)) :=
  ((List.range (xs.length / N)).filterMap fun k ↦
    natListToPerm N (natListSlice xs (k * N) N)).toFinset

lemma mem_decodePermFinset_iff_natListToPerm {N : ℕ} {xs : List ℕ} {σ : Equiv.Perm (Fin N)} :
    σ ∈ decodePermFinset N xs ↔
      ∃ k < xs.length / N, natListToPerm N (natListSlice xs (k * N) N) = some σ := by
  simp [decodePermFinset]

lemma mem_decodePermFinset_iff {N : ℕ} {xs : List ℕ} {σ : Equiv.Perm (Fin N)} :
    σ ∈ decodePermFinset N xs ↔
      ∃ k < xs.length / N, ∀ i : Fin N, xs.getD (k * N + i.val) 0 = (σ i).val := by
  simp only [decodePermFinset, List.mem_toFinset, List.mem_filterMap, List.mem_range,
    natListToPerm_eq_some_iff]
  refine ⟨fun ⟨k, hk, heq⟩ ↦ ⟨k, hk, fun i ↦ ?_⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨k, hk, List.ext_getElem (by rw [permToNatList_length, natListSlice_length])
      fun i hi _ ↦ by
        have hiN : i < N := by rw [permToNatList_length] at hi; exact hi
        simpa [permToNatList, natListSlice] using (h ⟨i, hiN⟩).symm⟩⟩
  have h1 := congrArg (fun l : List ℕ ↦ l.getD i.val 0) heq
  rw [permToNatList_getD, natListSlice_getD _ _ _ _ i.isLt] at h1
  exact h1.symm

/-- Identity permutation table `[0, 1, ..., N - 1]`. -/
def permIdTable (N : ℕ) : List ℕ := List.range N

lemma permIdTable_eq {N : ℕ} : permIdTable N = permToNatList (1 : Equiv.Perm (Fin N)) :=
  List.ext_getElem (by simp [permIdTable, permToNatList]) fun _ _ _ ↦ by
    simp [permIdTable, permToNatList]

/-- Composition of two length-`N` permutation tables `(xs ∘ ys)(i) = xs(ys(i))`. -/
def permMulTable (N : ℕ) (xs ys : List ℕ) : List ℕ :=
  (List.range N).map fun i ↦ xs.getD (min (ys.getD i 0) N) 0

lemma permMulTable_eq {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    permMulTable N (permToNatList σ) (permToNatList τ) = permToNatList (σ * τ) :=
  List.ext_getElem (by simp [permMulTable, permToNatList]) fun i hi _ ↦ by
    have hiN : i < N := by simpa [permMulTable] using hi
    simp only [permMulTable, List.getElem_map, List.getElem_range]
    rw [permToNatList_getD τ ⟨i, hiN⟩, Nat.min_eq_left (Nat.le_of_lt (τ ⟨i, hiN⟩).isLt),
      permToNatList_getD σ (τ ⟨i, hiN⟩)]
    simp [permToNatList]

/-- Combined `σ⁻¹ * τ` on length-`N` permutation tables. -/
def permInvMulTable (N : ℕ) (xs ys : List ℕ) : List ℕ :=
  (List.range N).map fun i ↦ firstIdx N fun x ↦ decide (xs.getD x 0 = ys.getD i 0)

lemma permInvMulTable_length (N : ℕ) (xs ys : List ℕ) : (permInvMulTable N xs ys).length = N := by
  simp [permInvMulTable]

lemma permInvMulTable_le (N : ℕ) (xs ys : List ℕ) {v : ℕ} (hv : v ∈ permInvMulTable N xs ys) :
    v ≤ N := by
  simp only [permInvMulTable, List.mem_map, List.mem_range] at hv
  rcases hv with ⟨_, _, rfl⟩; exact firstIdx_le N _

lemma permInvMulTable_eq {N : ℕ} (σ τ : Equiv.Perm (Fin N)) :
    permInvMulTable N (permToNatList σ) (permToNatList τ) = permToNatList (σ⁻¹ * τ) :=
  List.ext_getElem (by simp [permInvMulTable, permToNatList]) fun i hi _ ↦ by
    have hiN : i < N := by simpa [permInvMulTable] using hi
    simp only [permInvMulTable, List.getElem_map, List.getElem_range]
    rw [permToNatList_getElem, permToNatList_getD τ ⟨i, hiN⟩]
    exact firstIdx_eq_of_min ((σ⁻¹ * τ) ⟨i, hiN⟩).isLt
      (by rw [permToNatList_getD σ ((σ⁻¹ * τ) ⟨i, hiN⟩)]; simp)
      fun j hj ↦ by
        have hjN := lt_trans hj ((σ⁻¹ * τ) ⟨i, hiN⟩).isLt
        rw [permToNatList_getD σ ⟨j, hjN⟩, decide_eq_false_iff_not]; intro heq
        have : j = ((σ⁻¹ * τ) ⟨i, hiN⟩).val := congrArg Fin.val
          (show (⟨j, hjN⟩ : Fin N) = σ⁻¹ (τ ⟨i, hiN⟩) by rw [← Fin.ext heq]; simp)
        omega

/-- Inverse of a length-`N` permutation table `xs⁻¹(y) = (xs⁻¹ ∘ id)(y)`. -/
def permInvTable (N : ℕ) (xs : List ℕ) : List ℕ := permInvMulTable N xs (permIdTable N)

lemma permInvTable_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    permInvTable N (permToNatList σ) = permToNatList σ⁻¹ := by
  rw [permInvTable, permIdTable_eq, permInvMulTable_eq, mul_one]

/-- Boolean test checking whether the first `N` entries of `xs` form a bijection on `Fin N`. -/
def isValidPermTable (N : ℕ) (xs : List ℕ) : Bool :=
  ((List.range N).all fun x ↦ decide (xs.getD x 0 < N)) &&
    ((List.range N).all fun y ↦ (List.range N).any fun x ↦ decide (xs.getD x 0 = y))

lemma isValidPermTable_iff {N : ℕ} {xs : List ℕ} (hlen : xs.length = N) :
    isValidPermTable N xs = true ↔ ∃ σ : Equiv.Perm (Fin N), natListToPerm N xs = some σ := by
  simp only [isValidPermTable, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq, natListToPerm_eq_some_iff]
  refine ⟨fun ⟨hlt, hsurj⟩ ↦ ?_, fun ⟨σ, hσ⟩ ↦ hσ ▸ ⟨fun x hx ↦ by
      rw [permToNatList_getD σ ⟨x, hx⟩]; exact (σ ⟨x, hx⟩).isLt,
    fun y hy ↦ ⟨(σ⁻¹ ⟨y, hy⟩).val, (σ⁻¹ ⟨y, hy⟩).isLt, by
      rw [permToNatList_getD σ (σ⁻¹ ⟨y, hy⟩)]; simp⟩⟩⟩
  let f : Fin N → Fin N := fun i ↦ ⟨xs.getD i.val 0, hlt i.val i.isLt⟩
  refine ⟨Equiv.ofBijective f (Finite.surjective_iff_bijective.mp fun y ↦
      let ⟨x, hxN, hxy⟩ := hsurj y.val y.isLt; ⟨⟨x, hxN⟩, Fin.ext hxy⟩),
    List.ext_getElem (by rw [permToNatList_length, hlen]) fun i hi _ ↦ by
      have hiN : i < N := by rw [permToNatList_length] at hi; exact hi
      simp [permToNatList, f, List.getD_eq_getElem?_getD, hlen ▸ hiN]⟩

/-- Composition of permutation tables runs in polynomial time. -/
theorem computableInPolyTime_permMulTable :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ permMulTable p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNatList) encNatList) encNatList := by
  let enc0 := eP (eP eU eL) eL; let pf := fpFst enc0 eU
  have hN := (fpFst (eP eU eL) eL).comp (fpFst eU eL)
  exact fpBuild hN (fp_getD (pf.comp ((fpFst _ _).comp (fpSnd _ _)))
    (fp_min (fp_getD (pf.comp (fpSnd _ _)) (fpSnd enc0 eU)) (pf.comp hN)))

/-- Combined inverse-multiplication `σ⁻¹ * τ` on permutation tables runs in polynomial time. -/
theorem computableInPolyTime_permInvMulTable :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ permInvMulTable p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNatList) encNatList) encNatList := by
  let enc0 := eP (eP eU eL) eL; let enc1 := eP enc0 eU
  let pf1 := fpFst enc0 eU; let pf2 := fpFst enc1 eU
  have hN0 := (fpFst (eP eU eL) eL).comp (fpFst eU eL)
  exact fpBuild hN0 (fp_toBin (computableInPolyTime_firstIdx (pf1.comp hN0)
    (fp_eqB (fp_getD (pf2.comp (pf1.comp ((fpFst _ _).comp (fpSnd _ _)))) (fpSnd enc1 eU))
      (fp_getD (pf2.comp (pf1.comp (fpSnd _ _))) (pf2.comp (fpSnd enc0 eU))))))

/-- Inversion of permutation tables runs in polynomial time. -/
theorem computableInPolyTime_permInvTable :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ permInvTable p.1 p.2)
      (encPair encUnary encNatList) encNatList := by
  have hid : FP (eP eU eL) eL (fun p ↦ permIdTable p.1) :=
    (fpBuild (fpFst eU eL) (fp_toBin (fpSnd (eP eU eL) eU))).of_eq fun _ ↦ by
      simp [permIdTable]
  exact ((fpId (eP eU eL)).prodMk hid).comp computableInPolyTime_permInvMulTable

/-- Testing whether a length-`N` table encodes a valid permutation runs in polynomial time. -/
theorem computableInPolyTime_isValidPermTable :
    ComputableInPolyTime (fun p : ℕ × List ℕ ↦ isValidPermTable p.1 p.2)
      (encPair encUnary encNatList) encBool := by
  let enc0 := eP eU eL; let enc1 := eP enc0 eU; let pf1 := fpFst enc0 eU; let pf2 := fpFst enc1 eU
  have hN0 := fpFst eU eL
  have hltP := ((fp_getD (pf1.comp (fpSnd eU eL)) (fpSnd enc0 eU)).prodMk
    (fp_toBin (pf1.comp hN0))).comp computableInPolyTime_lt_binNat
  have heqP := fp_eqB (fp_getD (pf2.comp (pf1.comp (fpSnd eU eL))) (fpSnd enc1 eU))
    (fp_toBin (pf2.comp (fpSnd enc0 eU)))
  exact (hN0.forall_lt hltP).and (hN0.forall_lt ((pf1.comp hN0).exists_lt heqP))

/-! ### Polynomial-Time Generators for `Aut(K_{n,n})` (`lem_symmetric_generators_limit`) -/

/-- Standard row-major adjacency-matrix bit encoding of a simple graph on `Fin N`. -/
noncomputable def encodeGraphAdj {N : ℕ} (G : SimpleGraph (Fin N)) : List Bool := by
  classical
  exact (List.range (N * N)).map fun idx ↦
    if h : idx / N < N ∧ idx % N < N then decide (G.Adj ⟨idx / N, h.1⟩ ⟨idx % N, h.2⟩) else false

lemma encodeGraphAdj_length {N : ℕ} (G : SimpleGraph (Fin N)) :
    (encodeGraphAdj G).length = N * N := by simp [encodeGraphAdj]

lemma encodeGraphAdj_getD {N : ℕ} (G : SimpleGraph (Fin N)) (u v : Fin N) :
    (encodeGraphAdj G).getD (u.val * N + v.val) false = true ↔ G.Adj u v := by
  obtain ⟨hlt, hdiv, hmod⟩ := block_idx_spec u.isLt v.isLt
  rw [encodeGraphAdj, map_range_getD _ _ _ hlt]
  simp only [hdiv, hmod, u.isLt, v.isLt, and_self, ↓reduceDIte, decide_eq_true_eq]

private def sameSideRank (w : List Bool) (v : ℕ) : ℕ :=
  ((List.range v).filter fun u ↦ w.getD u false == w.getD v false).length

private def bipartSwap (w : List Bool) (v : ℕ) : ℕ :=
  firstIdx (Nat.sqrt w.length) fun u ↦
    (w.getD u false != w.getD v false) && decide (sameSideRank w u = sameSideRank w v)

/-- Entry `(k, i)` of the `k`-th generator emitted by `knnGenAlg`: transpositions `(u v)` within
each bipartition part for `k = u * N + v < N²`, and the rank-matching swap for `k = N²`. -/
def knnGenEntry (w : List Bool) (k i : ℕ) : ℕ :=
  let N := Nat.sqrt w.length
  if k < N * N then
    let u := k / N; let v := k % N
    if u < v && (w.getD u false == w.getD v false) then
      if i = u then v else if i = v then u else i
    else i
  else bipartSwap w i

/-- Polynomial-time generator algorithm for `Aut(K_{n,n})` (`limits.tex:48-51`), outputting
`(N² + 1) * N` flattened permutation-table entries where `N = ⌊√|w|⌋`. -/
def knnGenAlg (w : List Bool) : List ℕ :=
  let N := Nat.sqrt w.length
  (List.range ((N * N + 1) * N)).map fun idx ↦ knnGenEntry w (idx / N) (idx % N)

private lemma computableInPolyTime_sameSideRank :
    FP (eP eId eU) eU (fun p ↦ sameSideRank p.1 p.2) :=
  (fpSnd _ _).count_lt
    ((((fpFst (eP eId eU) eU).comp (fpFst eId eU)).prodMk (fpSnd (eP eId eU) eU)).comp
      computableInPolyTime_list_getD |>.beq_bool ((fpFst _ _).comp computableInPolyTime_list_getD))

private lemma computableInPolyTime_bipartSwap : FP (eP eId eU) eU (fun p ↦ bipartSwap p.1 p.2) := by
  let pf := fpFst (eP eId eU) eU; let ps := fpSnd (eP eId eU) eU
  let hw := pf.comp (fpFst eId eU)
  have hN :=
    ((fpFst eId eU).comp computableInPolyTime_length_bits).comp computableInPolyTime_isqrt_unary
  have hP := ((hw.prodMk ps).comp computableInPolyTime_list_getD |>.beq_bool
    (pf.comp computableInPolyTime_list_getD)).not.and
    (fp_eq ((hw.prodMk ps).comp computableInPolyTime_sameSideRank)
      (pf.comp computableInPolyTime_sameSideRank))
  exact (computableInPolyTime_firstIdx hN hP).of_eq fun _ ↦ by simp [bipartSwap, bne]

/-- `knnGenAlg` runs in deterministic polynomial time (`Turing.MultiTapeTM`). -/
theorem knnGenAlg_computableInPolyTime :
    ComputableInPolyTime knnGenAlg encBits encNatList := by
  have hN := computableInPolyTime_length_bits.comp computableInPolyTime_isqrt_unary
  have hNN := hN.comp computableInPolyTime_sq_unary
  let pf := fpFst eId eU; let ps := fpSnd eId eU; have hN1 := pf.comp hN
  have hk := fp_div ps hN1; have hi := fp_mod ps hN1
  have hu := fp_div hk hN1; have hv := fp_mod hk hN1
  have hc2 := (fp_lt hu hv).and (((pf.prodMk hu).comp computableInPolyTime_list_getD).beq_bool
    ((pf.prodMk hv).comp computableInPolyTime_list_getD))
  have hsw := fpIte (fp_eq hi hu) hv (fpIte (fp_eq hi hv) hu hi)
  exact (fpBuild (fp_mul (fp_succ hNN) hN) (fp_toBin (fpIte (fp_lt hk (pf.comp hNN))
    (fpIte hc2 hsw hi) ((pf.prodMk hi).comp computableInPolyTime_bipartSwap)))).of_eq fun _ ↦ by
      simp [knnGenAlg, knnGenEntry]

private lemma finset_card_filter_lt_orderIso {N n : ℕ} (P : Finset (Fin N)) (hcard : P.card = n)
    (i : Fin n) : (P.filter (· < (P.orderIsoOfFin hcard i).1)).card = i.val := by
  let e := P.orderIsoOfFin hcard
  let f : Fin i.val ↪ Fin N := ⟨fun j ↦ (e ⟨j.val, lt_trans j.isLt i.isLt⟩).1, fun _ _ hab ↦
    Fin.ext (congrArg (Fin.val (n := n)) (e.injective (Subtype.ext hab)))⟩
  have hset : P.filter (· < (e i).1) = Finset.univ.map f := by
    ext x; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hxP, hxlt⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ ⟨(e _).2, e.lt_iff_lt.mpr j.isLt⟩⟩
    have hji : e.symm ⟨x, hxP⟩ < i := by
      rw [← e.lt_iff_lt]; simpa using Subtype.mk_lt_mk.mpr hxlt
    exact ⟨⟨(e.symm ⟨x, hxP⟩).val, hji⟩, by change (e (e.symm ⟨x, hxP⟩)).1 = x; simp⟩
  rw [hset, Finset.card_map, Finset.card_fin]

private lemma sameSideRank_eq_orderIso {N n : ℕ} (w : List Bool) (P : Finset (Fin N))
    (hcard : P.card = n) (b : Bool) (hbit : ∀ u : Fin N, w.getD u.val false = b ↔ u ∈ P)
    (v : Fin N) (hv : v ∈ P) :
    sameSideRank w v.val = ((P.orderIsoOfFin hcard).symm ⟨v, hv⟩).val := by
  have hlen : sameSideRank w v.val = (P.filter (· < v)).card := by
    rw [sameSideRank, (hbit v).mpr hv, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    refine Finset.card_bij (fun u hu ↦ ⟨u, lt_trans (List.mem_range.mp
      (List.mem_filter.mp (List.mem_toFinset.mp hu)).1) v.isLt⟩)
      (fun u hu ↦ let h := List.mem_filter.mp (List.mem_toFinset.mp hu)
        Finset.mem_filter.mpr ⟨(hbit _).mp (beq_iff_eq.mp h.2), List.mem_range.mp h.1⟩)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun u hu ↦ let h := Finset.mem_filter.mp hu
        ⟨u.val, List.mem_toFinset.mpr (List.mem_filter.mpr
          ⟨List.mem_range.mpr h.2, beq_iff_eq.mpr ((hbit u).mpr h.1)⟩), Fin.ext rfl⟩)
  have h := finset_card_filter_lt_orderIso P hcard ((P.orderIsoOfFin hcard).symm ⟨v, hv⟩)
  rw [hlen]; simpa only [OrderIso.apply_symm_apply] using h

private lemma perm_ofSubtype_mem_closure_swaps {N : ℕ} (P : Finset (Fin N))
    (S : Set (Equiv.Perm (Fin N))) (hswaps : ∀ a ∈ P, ∀ b ∈ P, a < b → Equiv.swap a b ∈ S)
    (σ : Equiv.Perm (Fin N)) (hfix : ∀ x, x ∉ P → σ x = x) : σ ∈ Subgroup.closure S := by
  let σP : Equiv.Perm {x : Fin N // x ∈ P} := Equiv.Perm.subtypePerm σ fun x ↦
    ⟨fun hx ↦ by by_contra hn; rw [hfix x hn] at hx; exact hn hx,
      fun hx ↦ by by_contra hn; exact hn ((σ.injective (hfix (σ x) hn)).symm ▸ hx)⟩
  have hofSub : Equiv.Perm.ofSubtype σP = σ := Equiv.ext fun x ↦ by
    by_cases hx : x ∈ P
    · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx, σP]
    · simp [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx, hfix x hx]
  rw [← hofSub]
  have hle : Subgroup.map (Equiv.Perm.ofSubtype (p := (· ∈ P)))
      (Subgroup.closure {τ : Equiv.Perm {x : Fin N // x ∈ P} | τ.IsSwap}) ≤ Subgroup.closure S := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro τ ⟨a, b, hab, rfl⟩
    change Equiv.Perm.ofSubtype (Equiv.swap a b) ∈ Subgroup.closure S
    have heq : Equiv.Perm.ofSubtype (Equiv.swap a b) = Equiv.swap a.1 b.1 := Equiv.ext fun x ↦ by
      by_cases hx : x ∈ P
      · rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
        by_cases hxa : x = a.1; · subst hxa; simp [Equiv.swap_apply_left]
        by_cases hxb : x = b.1; · subst hxb; simp [Equiv.swap_apply_right]
        have h1 : (⟨x, hx⟩ : {y // y ∈ P}) ≠ a := fun h ↦ hxa (congrArg Subtype.val h)
        have h2 : (⟨x, hx⟩ : {y // y ∈ P}) ≠ b := fun h ↦ hxb (congrArg Subtype.val h)
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
        exact (Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hx a.2)
          (by rintro rfl; exact hx b.2)).symm
    rw [heq]; rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hab) with hlt | hgt
    · exact Subgroup.subset_closure (hswaps a.1 a.2 b.1 b.2 hlt)
    · rw [Equiv.swap_comm]; exact Subgroup.subset_closure (hswaps b.1 b.2 a.1 a.2 hgt)
  exact hle ⟨σP, by rw [Equiv.Perm.closure_isSwap]; trivial, rfl⟩

/-- Correctness of `knnGenAlg`: on any graph `G` on `Fin (2 * n)` (`n ≥ 1`) isomorphic to `K_{n,n}`,
the permutations decoded from `knnGenAlg (encodeGraphAdj G)` generate `Aut(G)`. -/
theorem knnGenAlg_correct {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin (2 * n)))
    (C D : Finset (Fin (2 * n))) (hC : C.card = n) (hD : D.card = n)
    (hAdj : ∀ x y : Fin (2 * n), G.Adj x y ↔ (x ∈ C ∧ y ∈ D) ∨ (x ∈ D ∧ y ∈ C)) :
    Subgroup.closure (decodePermFinset (2 * n) (knnGenAlg (encodeGraphAdj G)) : Set _) =
      @autSubgroup graphSig (Fin (2 * n)) _ (typedStructOfGraph G) := by
  let N := 2 * n; have hNpos : 0 < N := by omega
  have hdisjCD : Disjoint C D := Finset.disjoint_left.mpr fun x hxC hxD ↦
    G.loopless.irrefl x ((hAdj x x).mpr (Or.inl ⟨hxC, hxD⟩))
  have hunionCD : C ∪ D = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_union_of_disjoint hdisjCD, hC, hD, Fintype.card_fin]; omega)
  obtain ⟨P₀, P₁, hP₀c, hP₁c, h0P₀, hdisj, hunion, hAdjP⟩ :
      ∃ P₀ P₁ : Finset (Fin N), P₀.card = n ∧ P₁.card = n ∧ (⟨0, hNpos⟩ : Fin N) ∈ P₀ ∧
        Disjoint P₀ P₁ ∧ P₀ ∪ P₁ = Finset.univ ∧
        ∀ x y : Fin N, G.Adj x y ↔ (x ∈ P₀ ∧ y ∈ P₁) ∨ (x ∈ P₁ ∧ y ∈ P₀) := by
    rcases (by simpa [← hunionCD] using Finset.mem_univ (⟨0, hNpos⟩ : Fin N)) with h0C | h0D
    · exact ⟨C, D, hC, hD, h0C, hdisjCD, hunionCD, hAdj⟩
    · exact ⟨D, C, hD, hC, h0D, hdisjCD.symm, Finset.union_comm C D ▸ hunionCD,
        fun x y ↦ (hAdj x y).trans or_comm⟩
  have hpart : ∀ x : Fin N, x ∈ P₀ ↔ x ∉ P₁ := fun x ↦
    ⟨fun h0 h1 ↦ Finset.disjoint_left.mp hdisj h0 h1,
      fun h1 ↦ (by simpa [← hunion] using Finset.mem_univ x : x ∈ P₀ ∨ x ∈ P₁).resolve_right h1⟩
  have hpart' : ∀ x : Fin N, x ∈ P₁ ↔ x ∉ P₀ := fun x ↦ by rw [hpart x, not_not]
  let w := encodeGraphAdj G
  have hsqrt : Nat.sqrt w.length = N := by rw [encodeGraphAdj_length]; exact Nat.sqrt_eq N
  have hP₁bit : ∀ v : Fin N, w.getD v.val false = true ↔ v ∈ P₁ := fun v ↦ by
    have h0 := encodeGraphAdj_getD G ⟨0, hNpos⟩ v; simp only [zero_mul, zero_add] at h0
    rw [h0, hAdjP]
    exact ⟨fun h ↦ h.elim And.right fun h2 ↦ (Finset.disjoint_left.mp hdisj h0P₀ h2.1).elim,
      fun hv ↦ Or.inl ⟨h0P₀, hv⟩⟩
  have hP₀bit : ∀ v : Fin N, w.getD v.val false = false ↔ v ∈ P₀ := fun v ↦ by
    rw [hpart v, ← hP₁bit v]; cases w.getD v.val false <;> simp
  let e₀ := P₀.orderIsoOfFin hP₀c; let e₁ := P₁.orderIsoOfFin hP₁c
  let fFun : Fin N → Fin N := fun v ↦
    if hv : v ∈ P₀ then (e₁ (e₀.symm ⟨v, hv⟩)).1 else (e₀ (e₁.symm ⟨v, (hpart' v).mpr hv⟩)).1
  have hf_invol : Function.Involutive fFun := fun v ↦ by
    dsimp only [fFun]; split_ifs with hv₀ h1 h2
    · exact (Finset.disjoint_left.mp hdisj h1 (e₁ _).2).elim
    · simp
    · simp
    · exact (h2 (e₀ _).2).elim
  let fPerm : Equiv.Perm (Fin N) := hf_invol.toPerm fFun
  have hf_P₀ : ∀ v : Fin N, v ∈ P₀ → fPerm v ∈ P₁ := fun v hv ↦ by
    change fFun v ∈ P₁; simp [fFun, hv]
  have hf_P₁ : ∀ v : Fin N, v ∈ P₁ → fPerm v ∈ P₀ := fun v hv ↦ by
    change fFun v ∈ P₀; simp [fFun, (hpart' v).mp hv]
  have hf_iff : ∀ v : Fin N, fPerm v ∈ P₀ ↔ v ∈ P₁ := fun v ↦
    ⟨fun h0 ↦ by by_contra h1; exact Finset.disjoint_left.mp hdisj h0 (hf_P₀ v ((hpart v).mpr h1)),
      hf_P₁ v⟩
  have hrank₀ := sameSideRank_eq_orderIso w P₀ hP₀c false hP₀bit
  have hrank₁ := sameSideRank_eq_orderIso w P₁ hP₁c true hP₁bit
  have hfPerm_swap : ∀ v : Fin N, bipartSwap w v.val = (fPerm v).val := fun v ↦ by
    unfold bipartSwap; rw [hsqrt]; apply firstIdx_eq_of_min (fPerm v).isLt
    · by_cases hv₀ : v ∈ P₀
      · have hfv₁ := hf_P₀ v hv₀
        rw [(hP₀bit v).mpr hv₀, (hP₁bit _).mpr hfv₁, hrank₀ v hv₀, hrank₁ _ hfv₁]
        have hsub : (⟨fPerm v, hfv₁⟩ : ↥P₁) = e₁ (e₀.symm ⟨v, hv₀⟩) :=
          Subtype.ext (by change fFun v = _; simp [fFun, hv₀])
        change (true != false) && decide ((e₁.symm ⟨fPerm v, hfv₁⟩).val = (e₀.symm ⟨v, hv₀⟩).val) =
          true
        rw [hsub, OrderIso.symm_apply_apply]; simp
      · have hv₁ := (hpart' v).mpr hv₀; have hfv₀ := hf_P₁ v hv₁
        rw [(hP₁bit v).mpr hv₁, (hP₀bit _).mpr hfv₀, hrank₁ v hv₁, hrank₀ _ hfv₀]
        have hsub : (⟨fPerm v, hfv₀⟩ : ↥P₀) = e₀ (e₁.symm ⟨v, hv₁⟩) :=
          Subtype.ext (by change fFun v = _; simp [fFun, hv₀])
        change (false != true) && decide ((e₀.symm ⟨fPerm v, hfv₀⟩).val = (e₁.symm ⟨v, hv₁⟩).val) =
          true
        rw [hsub, OrderIso.symm_apply_apply]; simp
    · intro j hj; let u : Fin N := ⟨j, lt_trans hj (fPerm v).isLt⟩
      rw [Bool.and_eq_false_iff]
      by_cases hdiff : w.getD j false != w.getD v.val false
      · right; rw [decide_eq_false_iff_not]; intro hreq
        have hueq : u = fPerm v := by
          by_cases hv₀ : v ∈ P₀
          · have hu₁ : u ∈ P₁ := (hP₁bit u).mp (by
              have hbv := (hP₀bit v).mpr hv₀; change (w.getD u.val false != _) = true at hdiff
              cases hbu : w.getD u.val false
              · rw [hbv, hbu] at hdiff; simp at hdiff
              · rfl)
            simpa [fPerm, fFun, hv₀] using congrArg (fun x ↦ (e₁ x).1)
              (Fin.ext (by rw [← hrank₁ u hu₁, ← hrank₀ v hv₀]; exact hreq) :
                e₁.symm ⟨u, hu₁⟩ = _)
          · have hv₁ := (hpart' v).mpr hv₀
            have hu₀ : u ∈ P₀ := (hP₀bit u).mp (by
              have hbv := (hP₁bit v).mpr hv₁; change (w.getD u.val false != _) = true at hdiff
              cases hbu : w.getD u.val false
              · rfl
              · rw [hbv, hbu] at hdiff; simp at hdiff)
            simpa [fPerm, fFun, hv₀] using congrArg (fun x ↦ (e₀ x).1)
              (Fin.ext (by rw [← hrank₀ u hu₀, ← hrank₁ v hv₁]; exact hreq) :
                e₀.symm ⟨u, hu₀⟩ = _)
        have : j = (fPerm v).val := congrArg Fin.val hueq; omega
      · left; exact Bool.eq_false_iff.mpr hdiff
  have hdiv_alg : (knnGenAlg w).length / N = N * N + 1 := by
    rw [show (knnGenAlg w).length = (N * N + 1) * N by simp [knnGenAlg, hsqrt],
      Nat.mul_div_cancel _ hNpos]
  have hget_alg : ∀ k < N * N + 1, ∀ i : Fin N,
      (knnGenAlg w).getD (k * N + i.val) 0 = knnGenEntry w k i.val := fun k hk i ↦ by
    obtain ⟨hlt, hdiv, hmod⟩ := block_idx_spec hk i.isLt
    rw [knnGenAlg, hsqrt, map_range_getD _ _ _ hlt, hdiv, hmod]
  have hswap_entry : ∀ u v : Fin N, u < v → ∀ i : Fin N,
      (if i.val = u.val then v.val else if i.val = v.val then u.val else i.val) =
        (Equiv.swap u v i).val := fun u v huv i ↦ by
    by_cases hiu : i = u; · subst hiu; simp [Equiv.swap_apply_left]
    by_cases hiv : i = v
    · subst hiv; simp [Equiv.swap_apply_right, Fin.val_ne_of_ne (ne_of_gt huv)]
    simp [Equiv.swap_apply_of_ne_of_ne hiu hiv, Fin.val_ne_of_ne hiu, Fin.val_ne_of_ne hiv]
  have hf_aut : fPerm ∈ @autSubgroup graphSig (Fin N) _ (typedStructOfGraph G) := by
    rw [mem_autSubgroup_graph_iff]; intro x y; rw [hAdjP, hAdjP]
    simp only [hf_iff, hpart', not_not]; exact or_comm
  have hswap_aut : ∀ u v : Fin N, w.getD u.val false = w.getD v.val false →
      Equiv.swap u v ∈ @autSubgroup graphSig (Fin N) _ (typedStructOfGraph G) := fun u v huv ↦ by
    rw [mem_autSubgroup_graph_iff]
    have hbit : ∀ x : Fin N, w.getD (Equiv.swap u v x).val false = w.getD x.val false := fun x ↦ by
      by_cases hxu : x = u; · subst hxu; rw [Equiv.swap_apply_left, huv]
      by_cases hxv : x = v; · subst hxv; rw [Equiv.swap_apply_right, huv]
      rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
    intro x y; rw [hAdjP, hAdjP]; simp only [← hP₀bit, ← hP₁bit, hbit]
  apply le_antisymm
  · rw [Subgroup.closure_le]; intro σ hσ
    rw [Finset.mem_coe, mem_decodePermFinset_iff, hdiv_alg] at hσ; rcases hσ with ⟨k, hk, hki⟩
    by_cases hklt : k < N * N
    · let u : Fin N := ⟨k / N, (Nat.div_lt_iff_lt_mul hNpos).mpr hklt⟩
      let v : Fin N := ⟨k % N, Nat.mod_lt k hNpos⟩
      by_cases hcond : u.val < v.val ∧ w.getD u.val false = w.getD v.val false
      · have hcb : (decide (k / N < k % N) &&
            (w.getD (k / N) false == w.getD (k % N) false)) = true := by
          rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hcond
        have hσeq : σ = Equiv.swap u v := Equiv.ext fun i ↦ Fin.ext (by
          have h1 := hki i; rw [hget_alg k hk i, knnGenEntry, hsqrt] at h1
          simp only [hklt, hcb, ↓reduceIte] at h1; rw [← h1]; exact hswap_entry u v hcond.1 i)
        exact hσeq ▸ hswap_aut u v hcond.2
      · have hcb : (decide (k / N < k % N) &&
            (w.getD (k / N) false == w.getD (k % N) false)) = false :=
          Bool.eq_false_iff.mpr fun htr ↦ by
            rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htr; exact hcond htr
        have hσeq : σ = 1 := Equiv.ext fun i ↦ Fin.ext (by
          have h1 := hki i; rw [hget_alg k hk i, knnGenEntry, hsqrt] at h1
          simp only [hklt, hcb, Bool.false_eq_true, ↓reduceIte] at h1; exact h1.symm)
        exact hσeq ▸ Subgroup.one_mem _
    · have hσeq : σ = fPerm := Equiv.ext fun i ↦ Fin.ext (by
        have h1 := hki i; rw [hget_alg k hk i, knnGenEntry, hsqrt] at h1
        simp only [hklt, ↓reduceIte, hfPerm_swap i] at h1; exact h1.symm)
      exact hσeq ▸ hf_aut
  · have hf_mem : fPerm ∈ decodePermFinset N (knnGenAlg w) :=
      mem_decodePermFinset_iff.mpr ⟨N * N, by rw [hdiv_alg]; exact Nat.lt_succ_self _, fun i ↦ by
        rw [hget_alg (N * N) (Nat.lt_succ_self _) i, knnGenEntry, hsqrt]
        simp only [lt_irrefl, ↓reduceIte, hfPerm_swap i]⟩
    have hswap_mem : ∀ u v : Fin N, u < v → w.getD u.val false = w.getD v.val false →
        Equiv.swap u v ∈ decodePermFinset N (knnGenAlg w) := fun u v huv hbit ↦ by
      obtain ⟨hklt, hdiv, hmod⟩ := block_idx_spec u.isLt v.isLt
      have hcb : (decide (u.val < v.val) && (w.getD u.val false == w.getD v.val false)) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨huv, hbit⟩
      refine mem_decodePermFinset_iff.mpr
        ⟨u.val * N + v.val, by rw [hdiv_alg]; omega, fun i ↦ ?_⟩
      rw [hget_alg _ (lt_trans hklt (Nat.lt_succ_self _)) i, knnGenEntry, hsqrt]
      simp only [hklt, hdiv, hmod, hcb, ↓reduceIte]; exact hswap_entry u v huv i
    have hpres_mem : ∀ σ : Equiv.Perm (Fin N), (∀ x, σ x ∈ P₀ ↔ x ∈ P₀) →
        σ ∈ Subgroup.closure (decodePermFinset N (knnGenAlg w) : Set _) := fun σ hpres ↦ by
      let σ₀ : Equiv.Perm (Fin N) := Equiv.Perm.ofSubtype (Equiv.Perm.subtypePerm σ hpres)
      have hσ₀ := perm_ofSubtype_mem_closure_swaps P₀ _ (fun a ha b hb hab ↦
        hswap_mem a b hab (by rw [(hP₀bit a).mpr ha, (hP₀bit b).mpr hb])) σ₀
        fun x hx ↦ Equiv.Perm.ofSubtype_apply_of_not_mem _ hx
      have hσ₁ := perm_ofSubtype_mem_closure_swaps P₁ _ (fun a ha b hb hab ↦
        hswap_mem a b hab (by rw [(hP₁bit a).mpr ha, (hP₁bit b).mpr hb])) (σ₀⁻¹ * σ) fun x hx ↦ by
          change σ₀⁻¹ (σ x) = x; apply σ₀.injective
          rw [show σ₀ (σ₀⁻¹ (σ x)) = σ x by simp]
          exact (Equiv.Perm.ofSubtype_apply_of_mem (Equiv.Perm.subtypePerm σ hpres)
            ((hpart x).mpr hx)).symm
      rw [show σ = σ₀ * (σ₀⁻¹ * σ) from (mul_inv_cancel_left σ₀ σ).symm]
      exact Subgroup.mul_mem _ hσ₀ hσ₁
    intro τ hτ; rw [mem_autSubgroup_graph_iff] at hτ
    rcases (by simpa [← hunion] using Finset.mem_univ (τ ⟨0, hNpos⟩) :
        τ ⟨0, hNpos⟩ ∈ P₀ ∨ τ ⟨0, hNpos⟩ ∈ P₁) with h0in₀ | h0in₁
    · refine hpres_mem τ fun x ↦ ?_
      have h1 := hτ ⟨0, hNpos⟩ x; rw [hAdjP, hAdjP] at h1
      have hP₁eq : τ x ∈ P₁ ↔ x ∈ P₁ := by
        simpa [h0P₀, h0in₀, (hpart ⟨0, hNpos⟩).mp h0P₀, (hpart _).mp h0in₀] using h1
      rw [hpart x, hpart (τ x), hP₁eq]
    · have hfτ_pres : ∀ x, (fPerm * τ) x ∈ P₀ ↔ x ∈ P₀ := fun x ↦ by
        have h1 := hτ ⟨0, hNpos⟩ x; rw [hAdjP, hAdjP] at h1
        have hτx_P₀ : τ x ∈ P₀ ↔ x ∈ P₁ := by
          simpa [h0P₀, h0in₁, (hpart ⟨0, hNpos⟩).mp h0P₀, (hpart' _).mp h0in₁] using h1
        change fPerm (τ x) ∈ P₀ ↔ x ∈ P₀; rw [hf_iff, hpart', hτx_P₀, ← hpart]
      rw [show τ = fPerm⁻¹ * (fPerm * τ) from (inv_mul_cancel_left fPerm τ).symm]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure hf_mem))
        (hpres_mem (fPerm * τ) hfτ_pres)

/-- **Lemma (`lem:symmetric_generators_limit`, polynomial-time half, `limits.tex:29-36, 48-51`)**:
there is a deterministic polynomial-time algorithm computing a generating set for `Aut(G)` on
every adjacency-matrix encoding of a graph `G` isomorphic to `K_{n,n}` (`n ≥ 1`). -/
theorem lem_symmetric_generators_limit_poly :
    ∃ alg : List Bool → List ℕ,
      ComputableInPolyTime alg encBits encNatList ∧
      ∀ {n : ℕ}, 1 ≤ n → ∀ (G : SimpleGraph (Fin (2 * n))) (C D : Finset (Fin (2 * n))),
        C.card = n → D.card = n →
        (∀ x y : Fin (2 * n), G.Adj x y ↔ (x ∈ C ∧ y ∈ D) ∨ (x ∈ D ∧ y ∈ C)) →
        Subgroup.closure (decodePermFinset (2 * n) (alg (encodeGraphAdj G)) : Set _) =
          @autSubgroup graphSig (Fin (2 * n)) _ (typedStructOfGraph G) :=
  ⟨knnGenAlg, knnGenAlg_computableInPolyTime, fun hn G C D hC hD hAdj ↦
    knnGenAlg_correct hn G C D hC hD hAdj⟩

end Papers.arxiv_2609_00499
