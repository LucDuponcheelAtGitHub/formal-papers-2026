module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky and Armin Weiß, "The
   Complexity of Finding Coset-Generating Polymorphisms and the Promise Metaproblem",
   lipics-icalp-2026-169, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.169. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Logics.Polymorphism
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite Relational Structures, Homomorphisms, and Polymorphisms

This module formalizes finite relational structures over arbitrary signatures represented by lists
of tuples, together with homomorphisms, finite powers, endomorphisms, cores, polymorphisms,
function clones, and the Maltsev / Siggers / cyclic / weak near-unanimity conditions.
-/

public section

namespace Papers.lipics_icalp_2026_169

open Turing.MultiTapeTM ComputableInPolyTime

/-- A finite relational structure represented explicitly by domain size `card` (domain `Fin card`)
and a signature-indexed list of relations `(arity, tuples)`. -/
@[ext]
structure RelStructure where
  /-- Cardinality of the domain `Fin card`. -/
  card : ℕ
  /-- Relations as pairs `(arity, tuples)` matching the signature $\tau$. -/
  rels : List (ℕ × List (List ℕ))
  deriving DecidableEq, Repr, Inhabited

/-- Binary tape encoding of `RelStructure`: unary domain size followed by a framed list of
`(arity, tuples)` pairs using unary arities and tuple entries. -/
enc_structure encRelStructure : RelStructure where
  card : encUnary,
  rels : (encList (encPair encUnary (encList (encList encUnary))))

@[fun_prop]
theorem computableInPolyTime_relStructure_card :
    ComputableInPolyTime RelStructure.card encRelStructure encUnary :=
  encRelStructure_card_polyTime (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_relStructure_rels :
    ComputableInPolyTime RelStructure.rels encRelStructure
      (encList (encPair encUnary (encList (encList encUnary)))) :=
  encRelStructure_rels_polyTime (by fun_prop)

@[fun_prop]
theorem computableInPolyTime_relStructure_mk :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × List (List ℕ)) => RelStructure.mk p.1 p.2)
      (encPair encUnary (encList (encPair encUnary (encList (encList encUnary)))))
      encRelStructure :=
  encRelStructure_mk_polyTime (by fun_prop) (by fun_prop)

namespace RelStructure

/-- Domain cardinality is at most the encoded bit length of `B`. -/
theorem card_le_length (B : RelStructure) : B.card ≤ (encRelStructure B).length := by
  simpa using encRelStructure_card_length_le B

/-- The number of relations is at most the encoded bit length of `B`. -/
theorem rels_length_le_length (B : RelStructure) :
    B.rels.length ≤ (encRelStructure B).length := by
  calc B.rels.length
      ≤ (encList (encPair encUnary (encList (encList encUnary))) B.rels).length :=
        length_le_length_encList _ _
    _ ≤ (encRelStructure B).length := encRelStructure_rels_length_le B

/-- Signature $\tau$ of a relational structure: the list of relation arities. -/
@[expose] def signature (B : RelStructure) : List ℕ :=
  B.rels.map Prod.fst

theorem signature_eq_map (B : RelStructure) : B.signature = B.rels.map Prod.fst := rfl

/-- Two structures have the same signature if their arity lists agree. -/
@[expose] def SameSignature (A B : RelStructure) : Prop :=
  A.signature = B.signature

theorem sameSignature_iff (A B : RelStructure) :
    SameSignature A B ↔ A.signature = B.signature := Iff.rfl

/-- Executable signature equality test. -/
@[expose] def sameSignatureBool (A B : RelStructure) : Bool :=
  A.signature == B.signature

@[simp]
theorem sameSignatureBool_eq_true_iff (A B : RelStructure) :
    sameSignatureBool A B = true ↔ SameSignature A B := by
  simp [sameSignatureBool, SameSignature]

/-- A relational structure is well-formed when every tuple in a declared relation of arity `r`
has length `r` and entries strictly below `card`. -/
@[expose] def WellFormed (B : RelStructure) : Prop :=
  ∀ p ∈ B.rels, ∀ t ∈ p.2, t.length = p.1 ∧ ∀ x ∈ t, x < B.card

theorem wellFormed_iff (B : RelStructure) :
    WellFormed B ↔ ∀ p ∈ B.rels, ∀ t ∈ p.2, t.length = p.1 ∧ ∀ x ∈ t, x < B.card := Iff.rfl

/-- Executable check for `WellFormed`. -/
@[expose] def wellFormedBool (B : RelStructure) : Bool :=
  B.rels.all fun p => p.2.all fun t => (t.length == p.1) && t.all fun x => decide (x < B.card)

@[simp]
theorem wellFormedBool_eq_true_iff (B : RelStructure) :
    wellFormedBool B = true ↔ WellFormed B := by
  simp [wellFormedBool, WellFormed]

@[fun_prop]
theorem computableInPolyTime_signature :
    ComputableInPolyTime signature encRelStructure (encList encUnary) := by
  unfold signature
  fun_prop

@[fun_prop]
theorem computableInPolyTime_sameSignatureBool :
    ComputableInPolyTime (fun p : RelStructure × RelStructure => sameSignatureBool p.1 p.2)
      (encPair encRelStructure encRelStructure) encBool := by
  unfold sameSignatureBool
  fun_prop

@[fun_prop]
theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime wellFormedBool encRelStructure encBool := by
  unfold wellFormedBool
  let ePair := encPair encUnary (encList (encList encUnary))
  let eTuple := encList encUnary
  let hcard : ComputableInPolyTime
      (fun p : ((RelStructure × (ℕ × List (List ℕ))) × List ℕ) × ℕ => p.1.1.1.card)
      (encPair (encPair (encPair encRelStructure ePair) eTuple) encUnary) encUnary :=
    encRelStructure_card_polyTime
      (ComputableInPolyTime.comp (fst _ _) (ComputableInPolyTime.comp (fst _ _) (fst _ _)))
  have h1 : ComputableInPolyTime
      (fun p : ((RelStructure × (ℕ × List (List ℕ))) × List ℕ) × ℕ =>
        decide (p.2 < p.1.1.1.card))
      (encPair (encPair (encPair encRelStructure ePair) eTuple) encUnary) encBool :=
    unary_lt' (snd _ _) hcard
  have hlen : ComputableInPolyTime
      (fun p : (RelStructure × (ℕ × List (List ℕ))) × List ℕ => p.2.length)
      (encPair (encPair encRelStructure ePair) eTuple) encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp (snd _ _)
  have harity : ComputableInPolyTime
      (fun p : (RelStructure × (ℕ × List (List ℕ))) × List ℕ => p.1.2.1)
      (encPair (encPair encRelStructure ePair) eTuple) encUnary :=
    (fst encUnary (encList eTuple)).comp ((snd encRelStructure ePair).comp (fst _ _))
  have hbeq : ComputableInPolyTime
      (fun p : (RelStructure × (ℕ × List (List ℕ))) × List ℕ => (p.2.length == p.1.2.1))
      (encPair (encPair encRelStructure ePair) eTuple) encBool :=
    unary_beq hlen harity
  have h2 : ComputableInPolyTime
      (fun p : (RelStructure × (ℕ × List (List ℕ))) × List ℕ =>
        (p.2.length == p.1.2.1) && p.2.all fun x => decide (x < p.1.1.card))
      (encPair (encPair encRelStructure ePair) eTuple) encBool :=
    bool_and' hbeq (allWithInput (snd _ _) h1)
  have h3 : ComputableInPolyTime
      (fun p : RelStructure × (ℕ × List (List ℕ)) =>
        p.2.2.all fun t => decide (t.length = p.2.1) && t.all fun x => decide (x < p.1.card))
      (encPair encRelStructure ePair) encBool :=
    allWithInput ((snd encUnary (encList eTuple)).comp (snd encRelStructure ePair)) h2
  exact allWithInput (encRelStructure_rels_polyTime id') h3

/-- The $i$-th relation of `B` as a set of tuples `Fin arity → Fin B.card`. -/
@[expose] def relSet (B : RelStructure) (i : Fin B.rels.length) :
    Set (Fin (B.rels[i]).1 → Fin B.card) :=
  {a | List.ofFn (fun j => (a j : ℕ)) ∈ (B.rels[i]).2}

theorem mem_relSet_iff (B : RelStructure) (i : Fin B.rels.length)
    (a : Fin (B.rels[i]).1 → Fin B.card) :
    a ∈ B.relSet i ↔ List.ofFn (fun j => (a j : ℕ)) ∈ (B.rels[i]).2 := Iff.rfl

/-- Decidable membership in `relSet B i`. -/
instance (B : RelStructure) (i : Fin B.rels.length) :
    DecidablePred (· ∈ relSet B i) :=
  fun a => inferInstanceAs (Decidable (List.ofFn (fun j => (a j : ℕ)) ∈ (B.rels[i]).2))

/-- A homomorphism `h : Fin A.card → Fin B.card` preserves relation count, arities, and tuples. -/
@[expose] def IsHomomorphism (A B : RelStructure) (h : Fin A.card → Fin B.card) : Prop :=
  A.rels.length = B.rels.length ∧
    ∀ (i : ℕ) (hiA : i < A.rels.length) (hiB : i < B.rels.length),
      (A.rels[i]).1 = (B.rels[i]).1 ∧
      ∀ a : Fin (A.rels[i]).1 → Fin A.card,
        List.ofFn (fun p => (a p : ℕ)) ∈ (A.rels[i]).2 →
        List.ofFn (fun p => (h (a p) : ℕ)) ∈ (B.rels[i]).2

/-- A homomorphism preserves `SameSignature`. -/
theorem IsHomomorphism.sameSignature {A B : RelStructure} {h : Fin A.card → Fin B.card}
    (hh : IsHomomorphism A B h) : SameSignature A B := by
  refine List.ext_getElem (by simpa [signature] using hh.1) fun i hiA hiB => ?_
  simp only [signature, List.getElem_map]
  exact (hh.2 i (by simpa [signature] using hiA) (by simpa [signature] using hiB)).1

/-- Existence of a homomorphism `A → B`. -/
@[expose] def HasHomomorphism (A B : RelStructure) : Prop :=
  ∃ h : Fin A.card → Fin B.card, IsHomomorphism A B h

theorem isHomomorphism_id (A : RelStructure) : IsHomomorphism A A id :=
  ⟨rfl, fun _ _ _ => ⟨rfl, fun _ ha => ha⟩⟩

theorem isHomomorphism_comp {A B C : RelStructure} {f : Fin A.card → Fin B.card}
    {g : Fin B.card → Fin C.card} (hf : IsHomomorphism A B f) (hg : IsHomomorphism B C g) :
    IsHomomorphism A C (g ∘ f) := by
  refine ⟨hf.1.trans hg.1, fun i hiA hiC => ?_⟩
  have hiB : i < B.rels.length := hf.1 ▸ hiA
  have hf_i := hf.2 i hiA hiB
  have hg_i := hg.2 i hiB hiC
  refine ⟨hf_i.1.trans hg_i.1, fun a ha => ?_⟩
  have hba := hf_i.2 a ha
  let b : Fin (B.rels[i]).1 → Fin B.card := fun p => f (a (Fin.cast hf_i.1.symm p))
  have hb_mem : List.ofFn (fun p => (b p : ℕ)) ∈ (B.rels[i]).2 := by
    rwa [← List.ofFn_congr hf_i.1 (fun p => (f (a p) : ℕ))]
  have hcb := hg_i.2 b hb_mem
  have hcongr : (List.ofFn fun p => (g (b p) : ℕ)) = List.ofFn fun p => (g (f (a p)) : ℕ) :=
    List.ofFn_congr hf_i.1.symm (fun p => (g (b p) : ℕ))
  rwa [hcongr] at hcb

/-- An operation `f : (Fin m → Fin B.card) → Fin B.card` is a polymorphism of `B` if it preserves
every relation of `B` coordinatewise. -/
@[expose] def IsPoly (B : RelStructure) {m : ℕ} (f : (Fin m → Fin B.card) → Fin B.card) : Prop :=
  ∀ i : Fin B.rels.length, Cslib.Logic.IsPolymorphism f (B.relSet i)

theorem isPoly_projection (B : RelStructure) {m : ℕ} (j : Fin m) :
    B.IsPoly (fun a : Fin m → Fin B.card => a j) :=
  fun i => Cslib.Logic.isPolymorphism_projection j (B.relSet i)

theorem IsPoly.comp {B : RelStructure} {k m : ℕ} {f : (Fin k → Fin B.card) → Fin B.card}
    {g : Fin k → (Fin m → Fin B.card) → Fin B.card}
    (hf : B.IsPoly f) (hg : ∀ i, B.IsPoly (g i)) :
    B.IsPoly (fun a => f (fun i => g i a)) :=
  fun r => (hf r).comp (fun i => hg i r)

/-- An endomorphism of `B` is a homomorphism `B → B` (equivalently a unary polymorphism). -/
@[expose] def IsEndomorphism (B : RelStructure) (h : Fin B.card → Fin B.card) : Prop :=
  IsHomomorphism B B h

theorem isEndomorphism_iff_isPoly (B : RelStructure) (h : Fin B.card → Fin B.card) :
    B.IsEndomorphism h ↔ B.IsPoly (fun a : Fin 1 → Fin B.card => h (a 0)) := by
  constructor
  · rintro ⟨_, hrel⟩ i a ha
    have ha0 := (hrel i.1 i.2 i.2).2 (a 0) (ha 0)
    simpa [relSet] using ha0
  · intro hpoly
    refine ⟨rfl, fun i hi1 _ => ⟨rfl, fun a ha => ?_⟩⟩
    exact hpoly ⟨i, hi1⟩ (fun _ => a) (fun _ => ha)

/-- `B` is a core if every endomorphism of `B` is bijective (hence an automorphism). -/
@[expose] def IsCore (B : RelStructure) : Prop :=
  ∀ h : Fin B.card → Fin B.card, B.IsEndomorphism h → Function.Bijective h

end RelStructure

/-! ### Clones and Polymorphism Properties -/

/-- A clone of finitary operations over a domain `D`, containing all projections and closed under
superposition (composition). -/
structure Clone (D : Type*) where
  /-- Operations of arity `k`. -/
  ops : (k : ℕ) → Set ((Fin k → D) → D)
  /-- Every coordinate projection belongs to the clone. -/
  proj : ∀ {k : ℕ} (j : Fin k), (fun a : Fin k → D => a j) ∈ ops k
  /-- Closure under composition. -/
  comp : ∀ {k m : ℕ} {f : (Fin k → D) → D} {g : Fin k → (Fin m → D) → D},
    f ∈ ops k → (∀ i, g i ∈ ops m) → (fun a => f (fun i => g i a)) ∈ ops m

namespace RelStructure

/-- The polymorphism clone `Pol(B)` of a relational structure `B`. -/
@[expose] def polClone (B : RelStructure) : Clone (Fin B.card) where
  ops _ := {f | B.IsPoly f}
  proj j := B.isPoly_projection j
  comp hf hg := IsPoly.comp hf hg

@[simp]
theorem mem_polClone_iff (B : RelStructure) {m : ℕ} (f : (Fin m → Fin B.card) → Fin B.card) :
    f ∈ B.polClone.ops m ↔ B.IsPoly f :=
  Iff.rfl

end RelStructure

/-- Clone of all finitary operations on `D`. -/
@[expose] def fullClone (D : Type*) : Clone D where
  ops _ := Set.univ
  proj _ := Set.mem_univ _
  comp _ _ := Set.mem_univ _

/-- Clone of all idempotent operations on `D`. -/
@[expose] def idempotentClone (D : Type*) : Clone D where
  ops k := {f | 0 < k ∧ ∀ x : D, f (fun _ => x) = x}
  proj j := ⟨Nat.zero_lt_of_lt j.isLt, fun _ => rfl⟩
  comp {k m f g} hf hg := by
    refine ⟨(hg ⟨0, hf.1⟩).1, fun x => ?_⟩
    have hgx : (fun i => g i (fun _ => x)) = (fun _ => x) := funext fun i => (hg i).2 x
    dsimp only
    rw [hgx]
    exact hf.2 x

/-- Clone of all projections on `D` (in particular, `Proj` over `Bool`). -/
@[expose] def projClone (D : Type*) : Clone D where
  ops k := {f | ∃ j : Fin k, f = fun a => a j}
  proj j := ⟨j, rfl⟩
  comp {k m f g} hf hg := by
    obtain ⟨j, rfl⟩ := hf
    exact hg j

/-- Ternary Maltsev identity: `m(x, x, y) = y` and `m(y, x, x) = y`. -/
@[expose] def IsMaltsev {D : Type*} (m : (Fin 3 → D) → D) : Prop :=
  ∀ x y : D, m ![x, x, y] = y ∧ m ![y, x, x] = y

/-- 4-ary Siggers identity: `s(a, r, e, a) = s(r, a, r, e)`. -/
@[expose] def IsSiggers {D : Type*} (s : (Fin 4 → D) → D) : Prop :=
  ∀ a r e : D, s ![a, r, e, a] = s ![r, a, r, e]

/-- $k$-ary cyclic operation ($k \ge 2$): $c(x_1, \dots, x_k) = c(x_2, \dots, x_k, x_1)$. -/
@[expose] def IsCyclic {D : Type*} (k : ℕ) (c : (Fin k → D) → D) : Prop :=
  2 ≤ k ∧ ∀ x : Fin k → D,
    c x = c (fun i => x ⟨(i.1 + 1) % k, Nat.mod_lt _ i.pos⟩)

/-- $k$-ary weak near-unanimity operation ($k \ge 2$). -/
@[expose] def IsWeakNearUnanimity {D : Type*} (k : ℕ) (w : (Fin k → D) → D) : Prop :=
  2 ≤ k ∧ ∀ x y : D, ∀ i j : Fin k,
    w (fun p => if p = i then y else x) = w (fun p => if p = j then y else x)

/-- Every Maltsev operation yields a 4-ary Siggers operation in the same clone via
$s(x_0, x_1, x_2, x_3) := m(x_2, x_0, x_3)$. -/
theorem siggers_of_maltsev {D : Type*} {C : Clone D} {m : (Fin 3 → D) → D}
    (hmC : m ∈ C.ops 3) (hm : IsMaltsev m) :
    ∃ s ∈ C.ops 4, IsSiggers s := by
  let g : Fin 3 → (Fin 4 → D) → D := ![fun a => a 2, fun a => a 0, fun a => a 3]
  have hg : ∀ i, g i ∈ C.ops 4 := by
    intro i
    fin_cases i
    · exact C.proj 2
    · exact C.proj 0
    · exact C.proj 3
  refine ⟨fun a => m (fun i => g i a), C.comp hmC hg, fun a r e => ?_⟩
  have h1 : (fun i => g i ![a, r, e, a]) = ![e, a, a] := by
    ext i; fin_cases i <;> rfl
  have h2 : (fun i => g i ![r, a, r, e]) = ![r, r, e] := by
    ext i; fin_cases i <;> rfl
  dsimp only
  rw [h1, h2, (hm a e).2, (hm r e).1]

/-- Any Maltsev operation on `Fin B.card` preserves `IsPoly` into a Siggers polymorphism. -/
theorem RelStructure.has_siggers_of_has_maltsev (B : RelStructure)
    (h : ∃ m, B.IsPoly m ∧ IsMaltsev m) :
    ∃ s, B.IsPoly s ∧ IsSiggers s :=
  let ⟨_, hmB, hm⟩ := h
  siggers_of_maltsev (C := B.polClone) hmB hm

end Papers.lipics_icalp_2026_169
