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

public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import Papers.lipics_icalp_2026_169.Identities
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Complexity.Reduction.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.OfFn

/-!
# The Promise Metaproblem, Creation-Metaproblem, and Uniform CSP

This module formalizes Sections 4 and 5 of the paper:
- `Meta`, `PMeta`, `PCMetaSolves`, `PCMetaInP`, `UniformCSP`, `UniformCSPInP`,
  `SemiuniformCSPInP`
- Operation-table witness representation and polynomial-time verification (**Observation 5**)
- NP-hardness of `PMeta` for non-trivial consistent finite height-one conditions (**Proposition 6**)
- NP-completeness of `Meta` (**Theorem 4**)
- Polynomial-time reduction from `UniformCSP` to `PCMeta` / `PMeta` (**Proposition 7**)
- Polynomial-time reduction from `PCMeta` + `SemiuniformCSP` to `UniformCSP` (**Proposition 8**)
-/

@[expose] public section

namespace Papers.lipics_icalp_2026_169

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Auxiliary Polynomial-Time Combinators -/

theorem computableInPolyTime_listOfFn {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {r : ℕ} {f : Fin r → α → β}
    (hf : ∀ i, ComputableInPolyTime (f i) encA encB) :
    ComputableInPolyTime (fun x => List.ofFn fun i => f i x) encA (encList encB) := by
  induction r with
  | zero =>
    simpa [List.ofFn_zero] using (const (encIn := encA) (encOut := encList encB) ([] : List β))
  | succ r ih =>
    have h0 := hf 0
    have htl := ih (fun i => hf i.succ)
    simpa only [List.ofFn_succ, Function.comp_def] using (cons encB).comp (h0.prod htl)

/-- Enumerate all `r`-tuples of elements drawn from `tuples`. -/
def allTuplesRec : ℕ → List (List ℕ) → List (List (List ℕ))
  | 0, _ => [[]]
  | r + 1, tuples => tuples.flatMap fun t => (allTuplesRec r tuples).map (t :: ·)

theorem allTuplesRec_zero (tuples : List (List ℕ)) : allTuplesRec 0 tuples = [[]] := rfl

theorem allTuplesRec_succ (r : ℕ) (tuples : List (List ℕ)) :
    allTuplesRec (r + 1) tuples = tuples.flatMap fun t => (allTuplesRec r tuples).map (t :: ·) :=
  rfl

theorem computableInPolyTime_allTuples (r : ℕ) :
    ComputableInPolyTime (fun tuples : List (List ℕ) => allTuplesRec r tuples)
      (encList (encList encUnary)) (encList (encList (encList encUnary))) := by
  induction r with
  | zero =>
    simpa [allTuplesRec] using const ([[]] : List (List (List ℕ)))
  | succ r ih =>
    simp only [allTuplesRec]
    refine flatMapWithInput id' ?_
    exact mapWith (f := fun p : (List (List ℕ) × List ℕ) × List (List ℕ) => p.1.2 :: p.2)
      ((cons (encList encUnary)).comp ((fst _ _).snd'.prod (snd _ _))) id'
      (ih.comp (fst _ _))

/-! ### Computational Problems & Operation Table Witnesses -/

/-- The metaproblem `Meta S`: finite well-formed positive structures whose polymorphism clone
satisfies `S`. -/
def Meta {σ : FnSig} (S : IdSet σ) : Set RelStructure :=
  {B | B.WellFormed ∧ 0 < B.card ∧ B.SatisfiesIds S}

theorem mem_meta_iff {σ : FnSig} (S : IdSet σ) (B : RelStructure) :
    B ∈ Meta S ↔ B.WellFormed ∧ 0 < B.card ∧ B.SatisfiesIds S := Iff.rfl

/-- The promise metaproblem `PMeta h`: distinguish `Pol(B) |= S₁` from `Pol(B) |≠ S₂`. -/
def PMeta {σ : FnSig} {S₁ S₂ : IdSet σ} (h : Entails S₁ S₂) : PromiseProblem RelStructure where
  yes := Meta S₁
  no := (Meta S₂)ᶜ
  disjoint := Set.disjoint_left.2 fun B ⟨hw, hc, hs⟩ hno =>
    hno ⟨hw, hc, h (Fin B.card) B.polClone hs⟩

theorem pmeta_yes_eq {σ : FnSig} {S₁ S₂ : IdSet σ} (h : Entails S₁ S₂) :
    (PMeta h).yes = Meta S₁ := rfl

theorem pmeta_no_eq {σ : FnSig} {S₁ S₂ : IdSet σ} (h : Entails S₁ S₂) :
    (PMeta h).no = (Meta S₂)ᶜ := rfl

/-- Binary tape encoding for an explicit family of finite operation tables `List (List ℕ)`. -/
def encOpTables : List (List ℕ) ↪ List Bool :=
  encList (encList encUnary)

theorem encOpTables_eq : encOpTables = encList (encList encUnary) := rfl

/-- Any finite signature admits a duplicate-free enumeration list of all its symbols. -/
theorem exists_nodup_symList (σ : FnSig) [Finite σ.Sym] :
    ∃ syms : List σ.Sym, syms.Nodup ∧ ∀ f, f ∈ syms := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin σ.Sym
  exact ⟨List.ofFn e.symm, List.nodup_ofFn.2 e.symm.injective,
    fun f => List.mem_ofFn.2 ⟨e f, e.symm_apply_apply f⟩⟩

/-- Row-major base-`d` index of a list `xs` of digits truncated at fixed length `r`. -/
def tupleIdxBounded (d : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | r + 1, xs => xs.headD 0 + d * tupleIdxBounded d r xs.tail

theorem tupleIdxBounded_zero (d : ℕ) (xs : List ℕ) : tupleIdxBounded d 0 xs = 0 := rfl

theorem tupleIdxBounded_succ (d r : ℕ) (xs : List ℕ) :
    tupleIdxBounded d (r + 1) xs = xs.headD 0 + d * tupleIdxBounded d r xs.tail := rfl

theorem tupleIdxBounded_lt {d r : ℕ} (hd : 0 < d) :
    ∀ xs : List ℕ, (∀ i : Fin r, xs.getD i.1 0 < d) → tupleIdxBounded d r xs < d ^ r := by
  induction r with
  | zero => intro _ _; simp [tupleIdxBounded]
  | succ r ih =>
    intro xs hxs
    simp only [tupleIdxBounded, pow_succ']
    have h0 : xs.headD 0 < d := by
      have hi := hxs 0
      cases xs with
      | nil => simpa [List.getD] using hi
      | cons a tl => simpa [List.getD] using hi
    have htl : tupleIdxBounded d r xs.tail < d ^ r := by
      apply ih xs.tail
      intro i
      have hi := hxs i.succ
      cases xs with
      | nil => exact hd
      | cons a tl => simpa [List.getD] using hi
    have hpow : 1 ≤ d ^ r := Nat.one_le_pow r d hd
    calc xs.headD 0 + d * tupleIdxBounded d r xs.tail
        < d + d * (d ^ r - 1) := by
          have : d * tupleIdxBounded d r xs.tail ≤ d * (d ^ r - 1) :=
            Nat.mul_le_mul_left d (Nat.le_pred_of_lt htl)
          omega
      _ = d * (1 + (d ^ r - 1)) := by ring
      _ = d * d ^ r := by rw [Nat.add_sub_of_le hpow]

@[fun_prop]
theorem computableInPolyTime_tupleIdxBounded (r : ℕ) :
    ComputableInPolyTime (fun p : ℕ × List ℕ => tupleIdxBounded p.1 r p.2)
      (encPair encUnary (encList encUnary)) encUnary := by
  induction r with
  | zero =>
    simpa [tupleIdxBounded] using
      (const (encIn := encPair encUnary (encList encUnary)) (encOut := encUnary) 0)
  | succ r ih =>
    have hhead : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.headD 0)
        (encPair encUnary (encList encUnary)) encUnary :=
      (headD (encA := encUnary) (encL := encList encUnary) 0).comp (snd _ _)
    have htail : ComputableInPolyTime (fun p : ℕ × List ℕ => tupleIdxBounded p.1 r p.2.tail)
        (encPair encUnary (encList encUnary)) encUnary :=
      ih.comp ((fst _ _).prod ((listTail encUnary).comp (snd _ _)))
    simpa only [tupleIdxBounded] using hhead.unary_add' ((fst _ _).unary_mul' htail)

/-- Inverse of `tupleIdxBounded d r` on indices `< d ^ r` when `0 < d`. -/
def idxToDigits (d : ℕ) (hd : 0 < d) : (r : ℕ) → ℕ → Fin r → Fin d
  | 0, _, i => i.elim0
  | r + 1, idx, i => Fin.cases ⟨idx % d, Nat.mod_lt _ hd⟩ (idxToDigits d hd r (idx / d)) i

/-- Decode a table `List ℕ` into an `r`-ary operation on `Fin d` (for `0 < d`). -/
def decodeOpTable (d r : ℕ) (hd : 0 < d) (tbl : List ℕ) : (Fin r → Fin d) → Fin d :=
  fun a => ⟨tbl.getD (tupleIdxBounded d r (List.ofFn fun i => (a i).1)) 0 % d, Nat.mod_lt _ hd⟩

theorem decodeOpTable_apply (d r : ℕ) (hd : 0 < d) (tbl : List ℕ) (a : Fin r → Fin d) :
    decodeOpTable d r hd tbl a =
      ⟨tbl.getD (tupleIdxBounded d r (List.ofFn fun i => (a i).1)) 0 % d, Nat.mod_lt _ hd⟩ := rfl

/-- Encode an `r`-ary operation `op` on `Fin d` as a flat table of length `d ^ r`. -/
def encodeOpTable (d r : ℕ) (hd : 0 < d) (op : (Fin r → Fin d) → Fin d) : List ℕ :=
  (List.range (d ^ r)).map fun idx => (op (idxToDigits d hd r idx)).1

theorem idxToDigits_tupleIdxBounded (d : ℕ) (hd : 0 < d) :
    ∀ (r : ℕ) (a : Fin r → Fin d),
      idxToDigits d hd r (tupleIdxBounded d r (List.ofFn fun i => (a i).1)) = a
  | 0, a => funext fun i => i.elim0
  | r + 1, a => by
    funext i
    let idx := tupleIdxBounded d (r + 1) (List.ofFn fun j => (a j).1)
    have hlist : List.ofFn (fun j : Fin (r + 1) => (a j).1) =
        (a 0).1 :: List.ofFn fun j : Fin r => (a j.succ).1 := List.ofFn_succ
    have hidx_eq : idx = (a 0).1 + d * tupleIdxBounded d r
        (List.ofFn fun j : Fin r => (a j.succ).1) := by
      dsimp only [idx]; rw [hlist]; rfl
    have hmod : idx % d = (a 0).1 := by
      rw [hidx_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a 0).isLt]
    have hdiv : idx / d = tupleIdxBounded d r (List.ofFn fun j : Fin r => (a j.succ).1) := by
      rw [hidx_eq, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (a 0).isLt, Nat.zero_add]
    refine Fin.cases ?_ ?_ i
    · exact Fin.ext hmod
    · intro j
      change idxToDigits d hd r (idx / d) j = a j.succ
      rw [hdiv, idxToDigits_tupleIdxBounded d hd r (fun k => a k.succ)]

theorem decodeOpTable_encodeOpTable {d r : ℕ} (hd : 0 < d) (op : (Fin r → Fin d) → Fin d) :
    decodeOpTable d r hd (encodeOpTable d r hd op) = op := by
  funext a
  apply Fin.ext
  let idx := tupleIdxBounded d r (List.ofFn fun i => (a i).1)
  have hlt : idx < d ^ r := tupleIdxBounded_lt hd _ fun i => by simp [(a i).isLt]
  have hget : (encodeOpTable d r hd op).getD idx 0 = (op (idxToDigits d hd r idx)).1 := by
    simp [encodeOpTable, List.getD_eq_getElem?_getD, hlt]
  have hdig : idxToDigits d hd r idx = a := idxToDigits_tupleIdxBounded d hd r a
  dsimp only [decodeOpTable]
  change (encodeOpTable d r hd op).getD idx 0 % d = (op a).1
  rw [hget, hdig, Nat.mod_eq_of_lt (op a).isLt]

/-- Explicit witness predicate that `tables : List (List ℕ)` (indexed alongside `syms`) gives a
well-formed family of polymorphism tables of `B` satisfying `S`. -/
def OpWitness {σ : FnSig} (S : IdSet σ) (syms : List σ.Sym) [DecidableEq σ.Sym]
    (B : RelStructure) (tables : List (List ℕ)) : Prop :=
  ∃ hpos : 0 < B.card,
    B.WellFormed ∧
    tables.length = syms.length ∧
    (∀ k : Fin syms.length,
      (tables.getD k.1 []).length = B.card ^ (σ.arity syms[k.1]) ∧
      (∀ x ∈ tables.getD k.1 [], x < B.card)) ∧
    let I : ∀ f : σ.Sym, (Fin (σ.arity f) → Fin B.card) → Fin B.card := fun f =>
      decodeOpTable B.card (σ.arity f) hpos (tables.getD (syms.idxOf f) [])
    (∀ f : σ.Sym, B.IsPoly (I f)) ∧
    (∀ e ∈ S, ∀ α : ℕ → Fin B.card, e.1.eval I α = e.2.eval I α)

theorem opWitness_satisfiesIds {σ : FnSig} (S : IdSet σ)
    {syms : List σ.Sym} [DecidableEq σ.Sym] {B : RelStructure} {tables : List (List ℕ)}
    (hw : OpWitness S syms B tables) :
    B.SatisfiesIds S := by
  obtain ⟨_, _, _, _, hpoly, hids⟩ := hw
  exact ⟨_, hpoly, hids⟩

theorem exists_opWitness_of_satisfiesIds {σ : FnSig} {S : IdSet σ}
    (syms : List σ.Sym) [DecidableEq σ.Sym] (hsyms : ∀ f, f ∈ syms) {B : RelStructure}
    (hBwf : B.WellFormed) (hpos : 0 < B.card) (hB : B.SatisfiesIds S) :
    ∃ tables : List (List ℕ), OpWitness S syms B tables := by
  obtain ⟨I, hpoly, hids⟩ := hB
  let tables : List (List ℕ) := syms.map fun f => encodeOpTable B.card (σ.arity f) hpos (I f)
  refine ⟨tables, hpos, hBwf, by simp [tables], ?_, ?_⟩
  · intro k
    have hget : tables.getD k.1 [] =
        encodeOpTable B.card (σ.arity syms[k.1]) hpos (I syms[k.1]) := by
      simp [tables, List.getD_eq_getElem?_getD]
    rw [hget]
    refine ⟨by simp [encodeOpTable], fun x hx => ?_⟩
    simp only [encodeOpTable, List.mem_map, List.mem_range] at hx
    obtain ⟨idx, _, rfl⟩ := hx
    exact (I syms[k.1] _).isLt
  · have hdecode (f : σ.Sym) :
        decodeOpTable B.card (σ.arity f) hpos (tables.getD (syms.idxOf f) []) = I f := by
      have hi : syms.idxOf f < syms.length := List.idxOf_lt_length_iff.2 (hsyms f)
      have hget : tables.getD (syms.idxOf f) [] =
          encodeOpTable B.card (σ.arity syms[syms.idxOf f]) hpos (I syms[syms.idxOf f]) := by
        simp [tables, List.getD_eq_getElem?_getD, hi]
      have hsym : syms[syms.idxOf f] = f := List.getElem_idxOf hi
      rw [hget]
      have hsym' : ∀ g, g = f → decodeOpTable B.card (σ.arity f) hpos
          (encodeOpTable B.card (σ.arity g) hpos (I g)) = I f := by
        rintro g rfl; exact decodeOpTable_encodeOpTable hpos (I g)
      exact hsym' _ hsym
    refine ⟨fun f => by dsimp only; rw [hdecode f]; exact hpoly f, fun e he α => ?_⟩
    have hrec (t : Term σ) :
        t.eval (fun f => decodeOpTable B.card (σ.arity f) hpos (tables.getD (syms.idxOf f) [])) α =
          t.eval I α := by
      induction t with
      | var _ => rfl
      | app f args ih =>
        simp only [Term.eval_app, hdecode f]
        congr 1; funext i; exact ih i
    rw [hrec e.1, hrec e.2]
    exact hids e he α

/-- A polynomial-time solution to the promise creation-metaproblem `PCMeta(S₁, S₂)`: computes a
family of polymorphism tables witnessing `S₂` on every `B ∈ Meta S₁`. -/
def PCMetaInP {σ : FnSig} (S₁ S₂ : IdSet σ) (syms : List σ.Sym) [DecidableEq σ.Sym] : Prop :=
  ∃ solve : RelStructure → List (List ℕ),
    ComputableInPolyTime solve encRelStructure encOpTables ∧
    ∀ B, B ∈ Meta S₁ → OpWitness S₂ syms B (solve B)

/-- The uniform CSP for `S`: decide `∃ h : A → B` promised `A, B` are well-formed of the same
signature, `0 < B.card`, and `Pol(B) |= S`. -/
def UniformCSP {σ : FnSig} (S : IdSet σ) : PromiseProblem (RelStructure × RelStructure) where
  yes := {p | p.1.WellFormed ∧ p.2.WellFormed ∧ 0 < p.2.card ∧
    p.1.SameSignature p.2 ∧ p.2.SatisfiesIds S ∧ p.1.HasHomomorphism p.2}
  no := {p | p.1.WellFormed ∧ p.2.WellFormed ∧ 0 < p.2.card ∧
    p.1.SameSignature p.2 ∧ p.2.SatisfiesIds S ∧ ¬ p.1.HasHomomorphism p.2}
  disjoint := Set.disjoint_left.2 fun _ hy hn => hn.2.2.2.2.2 hy.2.2.2.2.2

/-- Polynomial-time tractability of `UniformCSP S`. -/
def UniformCSPInP {σ : FnSig} (S : IdSet σ) : Prop :=
  UniformCSP S ∈ PromiseP (encPair encRelStructure encRelStructure)

/-- Polynomial-time tractability of the semiuniform CSP for `S` (given `A, B` and a polymorphism
table witness for `Pol(B) |= S`). -/
def SemiuniformCSPInP {σ : FnSig} (S : IdSet σ) (syms : List σ.Sym) [DecidableEq σ.Sym] : Prop :=
  ∃ solve : (RelStructure × RelStructure) × List (List ℕ) → Bool,
    ComputableInPolyTime solve (encPair (encPair encRelStructure encRelStructure) encOpTables)
      encBool ∧
    ∀ A B tables, A.WellFormed → B.WellFormed → 0 < B.card → A.SameSignature B →
      OpWitness S syms B tables → (solve ((A, B), tables) = true ↔ A.HasHomomorphism B)

/-! ### Executable Witness Checker and Observation 5 -/

/-- Check table dimensions and range bounds for `tables` along fixed `syms`. -/
def checkTableShapesBool {σ : FnSig} (syms : List σ.Sym) (d : ℕ)
    (tables : List (List ℕ)) : Bool :=
  (tables.length == syms.length) &&
    syms.zipIdx.all fun ⟨f, k⟩ =>
      let tbl := tables.getD k []
      (tbl.length == d ^ (σ.arity f)) && tbl.all fun x => decide (x < d)

@[fun_prop]
theorem computableInPolyTime_checkTableShapesBool {σ : FnSig} (syms : List σ.Sym) :
    ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) => checkTableShapesBool syms p.1 p.2)
      (encPair encUnary encOpTables) encBool := by
  unfold checkTableShapesBool encOpTables
  have hlen : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) => p.2.length == syms.length)
      (encPair encUnary (encList (encList encUnary))) encBool := by fun_prop
  refine bool_and' hlen (allConst syms.zipIdx fun ⟨f, k⟩ _ => ?_)
  have htbl : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) => p.2.getD k [])
      (encPair encUnary (encList (encList encUnary))) (encList encUnary) :=
    listGetDWithInput (snd _ _) (const k) []
  have hpow : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => p.1 ^ (σ.arity f))
      (encPair encUnary (encList (encList encUnary))) encUnary :=
    (unary_pow (σ.arity f)).comp (fst _ _)
  have hlen1 : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) => (p.2.getD k []).length == p.1 ^ (σ.arity f))
      (encPair encUnary (encList (encList encUnary))) encBool :=
    unary_beq ((length_list encUnary).comp htbl) hpow
  have hall : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) => (p.2.getD k []).all fun x => decide (x < p.1))
      (encPair encUnary (encList (encList encUnary))) encBool :=
    allWithInput htbl (unary_lt' (snd _ _) (fst _ _ |>.comp (fst _ _)))
  exact bool_and' hlen1 hall

/-- Apply an operation table `tbl` of fixed arity `r` componentwise across a list of `r`-tuples of
rows `M` of common arity `rRel`. -/
def applyTableRows (d r : ℕ) (tbl : List ℕ) (rRel : ℕ) (M : List (List ℕ)) : List ℕ :=
  (List.range rRel).map fun pos =>
    (tbl.getD (tupleIdxBounded d r (M.map fun row => row.getD pos 0)) 0) % d

@[fun_prop]
theorem computableInPolyTime_applyTableRows (r : ℕ) :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × ℕ) × List (List ℕ) =>
        applyTableRows p.1.1.1 r p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) encUnary)
        (encList (encList encUnary)))
      (encList encUnary) := by
  unfold applyTableRows
  refine mapWithInput (ComputableInPolyTime.range.comp (fst _ _ |>.snd')) ?_
  have hd : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ) × List (List ℕ)) × ℕ => q.1.1.1.1)
      (encPair (encPair (encPair (encPair encUnary (encList encUnary)) encUnary)
        (encList (encList encUnary))) encUnary) encUnary := by fun_prop
  have htbl : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ) × List (List ℕ)) × ℕ => q.1.1.1.2)
      (encPair (encPair (encPair (encPair encUnary (encList encUnary)) encUnary)
        (encList (encList encUnary))) encUnary) (encList encUnary) := by fun_prop
  have hcol : ComputableInPolyTime
      (fun q : (((ℕ × List ℕ) × ℕ) × List (List ℕ)) × ℕ =>
        q.1.2.map fun row => row.getD q.2 0)
      (encPair (encPair (encPair (encPair encUnary (encList encUnary)) encUnary)
        (encList (encList encUnary))) encUnary) (encList encUnary) := by
    refine mapWithInput (by fun_prop) ?_
    exact listGetDWithInput (snd _ _) (fst _ _ |>.snd') 0
  have hidx := (computableInPolyTime_tupleIdxBounded r).comp (hd.prod hcol)
  exact (listGetDWithInput htbl hidx 0).unary_mod' hd

/-- Check that `tables` preserve all relations of `B` along fixed `syms`. -/
def checkTablesPolyBool {σ : FnSig} (syms : List σ.Sym) (B : RelStructure)
    (tables : List (List ℕ)) : Bool :=
  syms.zipIdx.all fun ⟨f, k⟩ =>
    let r := σ.arity f
    let tbl := tables.getD k []
    B.rels.all fun p =>
      (allTuplesRec r p.2).all fun M =>
        p.2.contains (applyTableRows B.card r tbl p.1 M)

@[fun_prop]
theorem computableInPolyTime_checkTablesPolyBool {σ : FnSig} (syms : List σ.Sym) :
    ComputableInPolyTime
      (fun p : RelStructure × List (List ℕ) => checkTablesPolyBool syms p.1 p.2)
      (encPair encRelStructure encOpTables) encBool := by
  unfold checkTablesPolyBool encOpTables
  refine allConst syms.zipIdx fun ⟨f, k⟩ _ => ?_
  have hrels : ComputableInPolyTime (fun p : RelStructure × List (List ℕ) => p.1.rels)
      (encPair encRelStructure (encList (encList encUnary)))
      (encList (encPair encUnary (encList (encList encUnary)))) := by fun_prop
  refine allWithInput hrels ?_
  have htups : ComputableInPolyTime
      (fun q : (RelStructure × List (List ℕ)) × (ℕ × List (List ℕ)) =>
        allTuplesRec (σ.arity f) q.2.2)
      (encPair (encPair encRelStructure (encList (encList encUnary)))
        (encPair encUnary (encList (encList encUnary))))
      (encList (encList (encList encUnary))) :=
    (computableInPolyTime_allTuples (σ.arity f)).comp (by fun_prop)
  refine allWithInput htups ?_
  have hres : ComputableInPolyTime
      (fun w : ((RelStructure × List (List ℕ)) × (ℕ × List (List ℕ))) × List (List ℕ) =>
        applyTableRows w.1.1.1.card (σ.arity f) (w.1.1.2.getD k []) w.1.2.1 w.2)
      (encPair (encPair (encPair encRelStructure (encList (encList encUnary)))
        (encPair encUnary (encList (encList encUnary))))
        (encList (encList encUnary))) (encList encUnary) := by
    have htbl : ComputableInPolyTime
        (fun w : ((RelStructure × List (List ℕ)) × (ℕ × List (List ℕ))) × List (List ℕ) =>
          w.1.1.2.getD k [])
        (encPair (encPair (encPair encRelStructure (encList (encList encUnary)))
          (encPair encUnary (encList (encList encUnary))))
          (encList (encList encUnary))) (encList encUnary) :=
      listGetDWithInput (by fun_prop) (const k) []
    have hcardw : ComputableInPolyTime
        (fun w : ((RelStructure × List (List ℕ)) × (ℕ × List (List ℕ))) × List (List ℕ) =>
          w.1.1.1.card)
        (encPair (encPair (encPair encRelStructure (encList (encList encUnary)))
          (encPair encUnary (encList (encList encUnary))))
          (encList (encList encUnary))) encUnary :=
      encRelStructure_card_polyTime ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    exact (computableInPolyTime_applyTableRows (σ.arity f)).comp
      (((hcardw.prod htbl).prod (by fun_prop)).prod (snd _ _))
  exact ComputableInPolyTime.contains (by fun_prop) hres

/-- Enumerate all `K`-tuples of elements `< d`. -/
def enumAssignments (d : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | K + 1 => (List.range d).flatMap fun x => (enumAssignments d K).map (x :: ·)

theorem enumAssignments_zero (d : ℕ) : enumAssignments d 0 = [[]] := rfl

theorem enumAssignments_succ (d K : ℕ) :
    enumAssignments d (K + 1) =
      (List.range d).flatMap fun x => (enumAssignments d K).map (x :: ·) := rfl

@[fun_prop]
theorem computableInPolyTime_enumAssignments (K : ℕ) :
    ComputableInPolyTime (fun d => enumAssignments d K) encUnary (encList (encList encUnary)) := by
  induction K with
  | zero => exact const ([[]] : List (List ℕ))
  | succ K ih =>
    simp only [enumAssignments]
    refine flatMapWithInput ComputableInPolyTime.range ?_
    exact mapWith (f := fun p : (ℕ × ℕ) × List ℕ => p.1.2 :: p.2)
      ((cons encUnary).comp ((fst _ _).snd'.prod (snd _ _))) id'
      (ih.comp (fst _ _))

/-- Maximum variable index occurring in a `Term σ`, or `0` for nullary constant terms. -/
def termVarBound {σ : FnSig} : Term σ → ℕ
  | .var v => v + 1
  | .app f args => Fin.foldl (σ.arity f) (fun acc i => max acc (termVarBound (args i))) 0

theorem termVarBound_var {σ : FnSig} (v : ℕ) : termVarBound (Term.var (σ := σ) v) = v + 1 := rfl

theorem termVarBound_app {σ : FnSig} (f : σ.Sym) (args : Fin (σ.arity f) → Term σ) :
    termVarBound (Term.app f args) =
      Fin.foldl (σ.arity f) (fun acc i => max acc (termVarBound (args i))) 0 := rfl

/-- Evaluate a fixed term `t : Term σ` on table family `tables` and variable list `env`. -/
def evalTermTable {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym] (d : ℕ)
    (tables : List (List ℕ)) : Term σ → List ℕ → ℕ
  | .var v, env => env.getD v 0
  | .app f args, env =>
    let tbl := tables.getD (syms.idxOf f) []
    let vals := List.ofFn fun i => evalTermTable syms d tables (args i) env
    (tbl.getD (tupleIdxBounded d (σ.arity f) vals) 0) % d

theorem computableInPolyTime_evalTermTable {σ : FnSig}
    (syms : List σ.Sym) [DecidableEq σ.Sym] (t : Term σ) :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × List ℕ => evalTermTable syms p.1.1 p.1.2 t p.2)
      (encPair (encPair encUnary encOpTables) (encList encUnary)) encUnary := by
  induction t with
  | var v =>
    simpa [evalTermTable] using listGetDWithInput (snd _ _) (const v) 0
  | app f args ih =>
    simp only [evalTermTable]
    have htbl : ComputableInPolyTime
        (fun p : (ℕ × List (List ℕ)) × List ℕ => p.1.2.getD (syms.idxOf f) [])
        (encPair (encPair encUnary encOpTables) (encList encUnary)) (encList encUnary) :=
      listGetDWithInput (by unfold encOpTables; fun_prop) (const (syms.idxOf f)) []
    have hvals : ComputableInPolyTime
        (fun p : (ℕ × List (List ℕ)) × List ℕ =>
          List.ofFn fun i => evalTermTable syms p.1.1 p.1.2 (args i) p.2)
        (encPair (encPair encUnary encOpTables) (encList encUnary)) (encList encUnary) :=
      computableInPolyTime_listOfFn ih
    have hidx := (computableInPolyTime_tupleIdxBounded (σ.arity f)).comp
      ((by fun_prop : ComputableInPolyTime (fun p => p.1.1) _ encUnary).prod hvals)
    exact (listGetDWithInput htbl hidx 0).unary_mod' (by fun_prop)

/-- Check that `tables` satisfy every identity in a fixed finite list `ids` on domain `Fin d`. -/
def checkIdsBool {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym] (ids : List (Identity σ))
    (d : ℕ) (tables : List (List ℕ)) : Bool :=
  ids.all fun e =>
    let K := max (termVarBound e.1) (termVarBound e.2)
    (enumAssignments d K).all fun env =>
      evalTermTable syms d tables e.1 env == evalTermTable syms d tables e.2 env

@[fun_prop]
theorem computableInPolyTime_checkIdsBool {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym]
    (ids : List (Identity σ)) :
    ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) => checkIdsBool syms ids p.1 p.2)
      (encPair encUnary encOpTables) encBool := by
  unfold checkIdsBool
  refine allConst ids fun e _ => ?_
  let K := max (termVarBound e.1) (termVarBound e.2)
  have henum : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) => enumAssignments p.1 K)
      (encPair encUnary encOpTables) (encList (encList encUnary)) :=
    (computableInPolyTime_enumAssignments K).comp (fst _ _)
  refine allWithInput henum ?_
  have h1 := computableInPolyTime_evalTermTable syms e.1
  have h2 := computableInPolyTime_evalTermTable syms e.2
  exact unary_beq h1 h2

/-- Complete polynomial-time witness verifier `verifyOpWitnessBool syms ids (B, tables)`. -/
def verifyOpWitnessBool {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym]
    (ids : List (Identity σ)) (B : RelStructure) (tables : List (List ℕ)) : Bool :=
  B.wellFormedBool && decide (0 < B.card) &&
    checkTableShapesBool syms B.card tables &&
    checkTablesPolyBool syms B tables &&
    checkIdsBool syms ids B.card tables

@[fun_prop]
theorem computableInPolyTime_verifyOpWitnessBool {σ : FnSig}
    (syms : List σ.Sym) [DecidableEq σ.Sym] (ids : List (Identity σ)) :
    ComputableInPolyTime
      (fun p : RelStructure × List (List ℕ) => verifyOpWitnessBool syms ids p.1 p.2)
      (encPair encRelStructure encOpTables) encBool := by
  unfold verifyOpWitnessBool
  have hcard : ComputableInPolyTime (fun p : RelStructure × List (List ℕ) => p.1.card)
      (encPair encRelStructure encOpTables) encUnary :=
    encRelStructure_card_polyTime (fst _ _)
  have hwf : ComputableInPolyTime (fun p : RelStructure × List (List ℕ) => p.1.wellFormedBool)
      (encPair encRelStructure encOpTables) encBool :=
    RelStructure.computableInPolyTime_wellFormedBool.comp (fst _ _)
  have hpos : ComputableInPolyTime
      (fun p : RelStructure × List (List ℕ) => decide (0 < p.1.card))
      (encPair encRelStructure encOpTables) encBool :=
    unary_lt' (const 0) hcard
  have hsh : ComputableInPolyTime
      (fun p : RelStructure × List (List ℕ) => checkTableShapesBool syms p.1.card p.2)
      (encPair encRelStructure encOpTables) encBool :=
    (computableInPolyTime_checkTableShapesBool syms).comp (hcard.prod (snd _ _))
  have hpo := computableInPolyTime_checkTablesPolyBool syms
  have hid : ComputableInPolyTime
      (fun p : RelStructure × List (List ℕ) => checkIdsBool syms ids p.1.card p.2)
      (encPair encRelStructure encOpTables) encBool :=
    (computableInPolyTime_checkIdsBool syms ids).comp (hcard.prod (snd _ _))
  exact bool_and' (bool_and' (bool_and' (bool_and' hwf hpos) hsh) hpo) hid

private theorem mem_enumAssignments_iff {d : ℕ} (_hd : 0 < d) :
    ∀ (K : ℕ) (env : List ℕ),
      env ∈ enumAssignments d K ↔ env.length = K ∧ ∀ x ∈ env, x < d := by
  intro K
  induction K with
  | zero =>
    intro env
    simp only [enumAssignments, List.mem_singleton]
    exact ⟨by rintro rfl; simp, fun ⟨hlen, _⟩ => List.eq_nil_of_length_eq_zero hlen⟩
  | succ K ih =>
    intro env
    simp only [enumAssignments, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨x, hx, tl, htl, rfl⟩
      obtain ⟨hlen, hbd⟩ := (ih tl).1 htl
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact hbd y hy
    · intro ⟨hlen, hbd⟩
      cases env with
      | nil => simp at hlen
      | cons x tl =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine ⟨x, hbd x List.mem_cons_self, tl, (ih tl).2 ⟨hlen, fun y hy =>
          hbd y (List.mem_cons_of_mem x hy)⟩, rfl⟩

private theorem termVarBound_lt_of_eval {σ : FnSig} {D : Type*}
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → D) → D)
    {t : Term σ} {α β : ℕ → D} (h : ∀ v < termVarBound t, α v = β v) :
    t.eval I α = t.eval I β := by
  induction t with
  | var v =>
    exact h v (by simp [termVarBound])
  | app f args ih =>
    simp only [Term.eval_app]
    congr 1; ext i
    apply ih i
    intro v hv
    apply h v
    have hle : termVarBound (args i) ≤ termVarBound (Term.app f args) := by
      simp only [termVarBound]
      have hfold (n : ℕ) (g : Fin n → ℕ) (init : ℕ) (j : Fin n) :
          g j ≤ Fin.foldl n (fun acc k => max acc (g k)) init := by
        induction n generalizing init with
        | zero => exact j.elim0
        | succ n ihf =>
          rw [Fin.foldl_succ]
          refine Fin.cases ?_ ?_ j
          · have hbase (m : ℕ) (hfun : Fin m → ℕ) (a : ℕ) :
                a ≤ Fin.foldl m (fun acc k => max acc (hfun k)) a := by
              induction m generalizing a with
              | zero => simp
              | succ m ihm =>
                rw [Fin.foldl_succ]
                exact (le_max_left _ _).trans (ihm _ _)
            exact (le_max_right _ _).trans (hbase n _ _)
          · intro j'
            exact ihf (fun k => g k.succ) (max init (g 0)) j'
      exact hfold (σ.arity f) (fun k => termVarBound (args k)) 0 i
    exact hv.trans_le hle

private theorem evalTermTable_eq_eval {σ : FnSig} [DecidableEq σ.Sym] (syms : List σ.Sym)
    (d : ℕ) (hd : 0 < d) (tables : List (List ℕ)) (t : Term σ) (env : List ℕ)
    (henv : ∀ v < termVarBound t, env.getD v 0 < d) :
    (evalTermTable syms d tables t env) =
      (t.eval (fun f => decodeOpTable d (σ.arity f) hd (tables.getD (syms.idxOf f) []))
        (fun v => ⟨env.getD v 0 % d, Nat.mod_lt _ hd⟩)).1 := by
  induction t with
  | var v =>
    simp only [evalTermTable, Term.eval_var]
    have hv := henv v (by simp [termVarBound])
    exact (Nat.mod_eq_of_lt hv).symm
  | app f args ih =>
    simp only [evalTermTable, Term.eval_app, decodeOpTable]
    congr 2
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      apply ih ⟨i, by simpa using hi1⟩
      intro v hv
      apply henv v
      have hfold (n : ℕ) (g : Fin n → ℕ) (init : ℕ) (j : Fin n) :
          g j ≤ Fin.foldl n (fun acc k => max acc (g k)) init := by
        induction n generalizing init with
        | zero => exact j.elim0
        | succ n ihf =>
          rw [Fin.foldl_succ]
          refine Fin.cases ?_ ?_ j
          · have hbase (m : ℕ) (hfun : Fin m → ℕ) (a : ℕ) :
                a ≤ Fin.foldl m (fun acc k => max acc (hfun k)) a := by
              induction m generalizing a with
              | zero => simp
              | succ m ihm =>
                rw [Fin.foldl_succ]; exact (le_max_left _ _).trans (ihm _ _)
            exact (le_max_right _ _).trans (hbase n _ _)
          · intro j'; exact ihf (fun k => g k.succ) (max init (g 0)) j'
      exact hv.trans_le
        (hfold (σ.arity f) (fun k => termVarBound (args k)) 0 ⟨i, by simpa using hi1⟩)

theorem verifyOpWitnessBool_eq_true_iff {σ : FnSig} {syms : List σ.Sym}
    {ids : List (Identity σ)} {S : IdSet σ} (hsyms : ∀ f, f ∈ syms) [DecidableEq σ.Sym]
    (hnd : syms.Nodup)
    (hids : ∀ e, e ∈ S ↔ e ∈ ids) {B : RelStructure} {tables : List (List ℕ)} :
    verifyOpWitnessBool syms ids B tables = true ↔ OpWitness S syms B tables := by
  constructor
  · intro hv
    simp only [verifyOpWitnessBool, Bool.and_eq_true, decide_eq_true_eq,
      RelStructure.wellFormedBool_eq_true_iff] at hv
    obtain ⟨⟨⟨⟨hBwf, hpos⟩, hsh⟩, hpolyB⟩, hidsB⟩ := hv
    simp only [checkTableShapesBool, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hsh
    refine ⟨hpos, hBwf, hsh.1, fun k => ?_, ?_, ?_⟩
    · have hk := hsh.2 (syms[k.1], k.1)
        (List.mem_zipIdx_iff_getElem?.2 (by simp))
      simpa using hk
    · intro f
      have hfmem : f ∈ syms := hsyms f
      have hk : syms.idxOf f < syms.length := List.idxOf_lt_length_iff.2 hfmem
      have hget : syms[syms.idxOf f] = f := List.getElem_idxOf hk
      simp only [checkTablesPolyBool, List.all_eq_true] at hpolyB
      have hpf := hpolyB (f, syms.idxOf f)
        (List.mem_zipIdx_iff_getElem?.2 (by simp [hk, hget]))
      intro i a ha
      have hpi := hpf B.rels[i.1] (List.getElem_mem _)
      dsimp only at hpi
      let M : List (List ℕ) := List.ofFn fun j => List.ofFn fun p => (a j p).1
      have hMmem : M ∈ allTuplesRec (σ.arity f) B.rels[i.1].2 := by
        have hrec (r : ℕ) (L : List (List ℕ)) (frows : Fin r → List ℕ)
            (hfrows : ∀ j, frows j ∈ L) :
            List.ofFn frows ∈ allTuplesRec r L := by
          induction r with
          | zero => simp [allTuplesRec, List.ofFn_zero]
          | succ r ih =>
            simp only [allTuplesRec, List.ofFn_succ, List.mem_flatMap, List.mem_map]
            exact ⟨frows 0, hfrows 0, List.ofFn fun j => frows j.succ,
              ih (fun j => frows j.succ) (fun j => hfrows j.succ), rfl⟩
        exact hrec (σ.arity f) B.rels[i.1].2 (fun j => List.ofFn fun p => (a j p).1) ha
      have hcontains := List.contains_iff_mem.1 (hpi M hMmem)
      change List.ofFn _ ∈ B.rels[i.1].2
      convert hcontains using 1
      apply List.ext_getElem
      · simp [applyTableRows]
      · intro p hp1 hp2
        simp only [applyTableRows, List.getElem_map, List.getElem_range, List.getElem_ofFn,
          decodeOpTable]
        congr 3
        apply List.ext_getElem
        · simp [M]
        · intro q hq1 hq2
          simp only [M, List.getElem_map, List.getElem_ofFn]
          have hp' : p < B.rels[i.1].1 := by simpa using hp1
          simp [List.getD_eq_getElem?_getD, hp']
    · intro e he α
      rw [hids] at he
      simp only [checkIdsBool, List.all_eq_true, beq_iff_eq] at hidsB
      have heB := hidsB e he
      let K := max (termVarBound e.1) (termVarBound e.2)
      let env : List ℕ := List.ofFn fun k : Fin K => (α k.1).1
      have henvMem : env ∈ enumAssignments B.card K := (mem_enumAssignments_iff hpos K env).2
        ⟨by simp [env], fun x hx => by
          simp only [env, List.mem_ofFn] at hx; obtain ⟨k, rfl⟩ := hx; exact (α k.1).isLt⟩
      have heq := heB env henvMem
      have hb1 : ∀ v < termVarBound e.1, env.getD v 0 < B.card := by
        intro v hv
        have hlt : v < K := lt_of_lt_of_le hv (le_max_left _ _)
        simp [env, List.getD_eq_getElem?_getD, hlt, (α v).isLt]
      have hb2 : ∀ v < termVarBound e.2, env.getD v 0 < B.card := by
        intro v hv
        have hlt : v < K := lt_of_lt_of_le hv (le_max_right _ _)
        simp [env, List.getD_eq_getElem?_getD, hlt, (α v).isLt]
      let I : ∀ f : σ.Sym, (Fin (σ.arity f) → Fin B.card) → Fin B.card := fun f =>
        decodeOpTable B.card (σ.arity f) hpos (tables.getD (syms.idxOf f) [])
      have he1 := evalTermTable_eq_eval syms B.card hpos tables e.1 env hb1
      have he2 := evalTermTable_eq_eval syms B.card hpos tables e.2 env hb2
      have hα1 : e.1.eval I α =
          e.1.eval I (fun v => ⟨env.getD v 0 % B.card, Nat.mod_lt _ hpos⟩) := by
        apply termVarBound_lt_of_eval I
        intro v hv
        have hlt : v < K := lt_of_lt_of_le hv (le_max_left _ _)
        apply Fin.ext
        simp [env, List.getD_eq_getElem?_getD, hlt, Nat.mod_eq_of_lt (α v).isLt]
      have hα2 : e.2.eval I α =
          e.2.eval I (fun v => ⟨env.getD v 0 % B.card, Nat.mod_lt _ hpos⟩) := by
        apply termVarBound_lt_of_eval I
        intro v hv
        have hlt : v < K := lt_of_lt_of_le hv (le_max_right _ _)
        apply Fin.ext
        simp [env, List.getD_eq_getElem?_getD, hlt, Nat.mod_eq_of_lt (α v).isLt]
      rw [hα1, hα2]
      exact Fin.ext (by rw [← he1, ← he2, heq])
  · rintro ⟨hpos, hBwf, hlen, htbls, hpoly, hidsS⟩
    let I : ∀ f : σ.Sym, (Fin (σ.arity f) → Fin B.card) → Fin B.card := fun f =>
      decodeOpTable B.card (σ.arity f) hpos (tables.getD (syms.idxOf f) [])
    simp only [verifyOpWitnessBool, Bool.and_eq_true, decide_eq_true_eq,
      RelStructure.wellFormedBool_eq_true_iff, checkTableShapesBool, checkTablesPolyBool,
      checkIdsBool, List.all_eq_true, beq_iff_eq, List.contains_iff_mem]
    refine ⟨⟨⟨⟨hBwf, hpos⟩, ⟨hlen, fun p hp => ?_⟩⟩, fun p hp i hi M hM => ?_⟩,
      fun e he env henv => ?_⟩
    · obtain ⟨hk, hpk⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)
      have ⟨hlk, hxk⟩ := htbls ⟨p.2, hk⟩
      have hp1 : syms[p.2] = p.1 := by simpa using hpk
      rw [← hp1]
      exact ⟨hlk, hxk⟩
    · obtain ⟨hk, hpk⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hp)
      have hp1 : syms[p.2] = p.1 := by simpa using hpk
      have hidx : syms.idxOf p.1 = p.2 := by rw [← hp1]; exact hnd.idxOf_getElem p.2 hk
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hi
      have hMrows : M.length = σ.arity p.1 ∧ ∀ row ∈ M, row ∈ B.rels[j].2 := by
        have hrec (r : ℕ) (L : List (List ℕ)) (X : List (List ℕ))
            (hX : X ∈ allTuplesRec r L) :
            X.length = r ∧ ∀ row ∈ X, row ∈ L := by
          induction r generalizing X with
          | zero => simp only [allTuplesRec, List.mem_singleton] at hX; subst hX; simp
          | succ r ih =>
            simp only [allTuplesRec, List.mem_flatMap, List.mem_map] at hX
            obtain ⟨t, ht, acc, hacc, rfl⟩ := hX
            obtain ⟨hl, hr⟩ := ih acc hacc
            refine ⟨by simp [hl], fun row hrow => ?_⟩
            rcases List.mem_cons.1 hrow with rfl | hrow
            · exact ht
            · exact hr row hrow
        exact hrec (σ.arity p.1) B.rels[j].2 M hM
      have ha_mem (q : Fin (σ.arity p.1)) :
          (fun pos : Fin B.rels[j].1 =>
            ⟨M[q.1].getD pos.1 0, (hBwf _ (List.getElem_mem hj) _
              (hMrows.2 _ (List.getElem_mem (by rw [hMrows.1]; exact q.isLt)))).2 _
              (by
                have hlenq : M[q.1].length = B.rels[j].1 :=
                  (hBwf _ (List.getElem_mem hj) _ (hMrows.2 _ (List.getElem_mem
                    (by rw [hMrows.1]; exact q.isLt)))).1
                simp [List.getD_eq_getElem?_getD, hlenq, pos.isLt])⟩) ∈ B.relSet ⟨j, hj⟩ := by
        have hlenq : M[q.1].length = B.rels[j].1 :=
          (hBwf _ (List.getElem_mem hj) _ (hMrows.2 _ (List.getElem_mem
            (by rw [hMrows.1]; exact q.isLt)))).1
        have heqM : List.ofFn (fun pos : Fin B.rels[j].1 => M[q.1].getD pos.1 0) = M[q.1] := by
          apply List.ext_getElem (by simp [hlenq])
          intro p hp1 hp2
          simp [List.getD_eq_getElem?_getD, hp2]
        have hmem_raw :
            (List.ofFn fun pos : Fin B.rels[j].1 => M[q.1].getD pos.1 0) ∈ B.rels[j].2 := by
          rw [heqM]
          exact hMrows.2 _ (List.getElem_mem (by rw [hMrows.1]; exact q.isLt))
        exact hmem_raw
      have hpolyJ := hpoly p.1 ⟨j, hj⟩ _ ha_mem
      change (List.ofFn _) ∈ B.rels[j].2 at hpolyJ
      have hrow_eq : applyTableRows B.card (σ.arity p.1) (tables.getD p.2 []) B.rels[j].1 M =
          List.ofFn (fun pos : Fin B.rels[j].1 =>
            (I p.1 (fun q => ⟨M[q.1].getD pos.1 0,
              (hBwf _ (List.getElem_mem hj) _
                (hMrows.2 _ (List.getElem_mem (by rw [hMrows.1]; exact q.isLt)))).2 _
                (by
                  have hlenq : M[q.1].length = B.rels[j].1 :=
                    (hBwf _ (List.getElem_mem hj) _ (hMrows.2 _ (List.getElem_mem
                      (by rw [hMrows.1]; exact q.isLt)))).1
                  simp [List.getD_eq_getElem?_getD, hlenq, pos.isLt])⟩) : ℕ)) := by
        apply List.ext_getElem
        · simp [applyTableRows]
        · intro pos hpos1 hpos2
          simp only [applyTableRows, List.getElem_map, List.getElem_range, List.getElem_ofFn,
            I, decodeOpTable, hidx]
          congr 3
          apply List.ext_getElem
          · simp [hMrows.1]
          · intro q hq1 hq2
            simp [List.getElem_ofFn]
      rw [hrow_eq]
      exact hpolyJ
    · rw [← hids] at he
      obtain ⟨hlenE, hbdE⟩ := (mem_enumAssignments_iff hpos _ env).1 henv
      have hb1 : ∀ v < termVarBound e.1, env.getD v 0 < B.card := by
        intro v hv
        by_cases hlt : v < env.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact hbdE _ (List.getElem_mem _)
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt), hpos]
      have hb2 : ∀ v < termVarBound e.2, env.getD v 0 < B.card := by
        intro v hv
        by_cases hlt : v < env.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact hbdE _ (List.getElem_mem _)
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt), hpos]
      rw [evalTermTable_eq_eval syms B.card hpos tables e.1 env hb1,
          evalTermTable_eq_eval syms B.card hpos tables e.2 env hb2]
      exact congrArg Fin.val (hidsS e he _)

/-- **Observation 5**: If `S₂` is finite and `PCMeta(S₁, S₂)` is in `P`, then `PMeta(S₁, S₂)` is
in `PromiseP`. -/
theorem observation5_pmeta_of_pcmeta {σ : FnSig} {S₁ S₂ : IdSet σ}
    {h : Entails S₁ S₂} {syms : List σ.Sym} {ids : List (Identity σ)}
    (hsyms : ∀ f, f ∈ syms) [DecidableEq σ.Sym] (hnd : syms.Nodup) (hids : ∀ e, e ∈ S₂ ↔ e ∈ ids)
    (hpc : PCMetaInP S₁ S₂ syms) :
    PMeta h ∈ PromiseP encRelStructure := by
  obtain ⟨solve, hsolve, hspec⟩ := hpc
  refine mem_PromiseP_iff.2 ⟨fun B => verifyOpWitnessBool syms ids B (solve B), ?_, ?_⟩
  · exact (computableInPolyTime_verifyOpWitnessBool syms ids).comp (id'.prod hsolve)
  · constructor
    · intro B hB
      exact (verifyOpWitnessBool_eq_true_iff hsyms hnd hids).2 (hspec B hB)
    · intro B hB
      by_contra ht
      rw [Bool.not_eq_false] at ht
      have hw := opWitness_satisfiesIds S₂
        ((verifyOpWitnessBool_eq_true_iff hsyms hnd hids).1 ht)
      exact hB ⟨((verifyOpWitnessBool_eq_true_iff hsyms hnd hids).1 ht).2.1,
        ((verifyOpWitnessBool_eq_true_iff hsyms hnd hids).1 ht).1, hw⟩

/-! ### NP Membership of Finite-Signature `Meta` -/

/-- Maximum arity among function symbols in `syms`. -/
def maxSymArity {σ : FnSig} (syms : List σ.Sym) : ℕ :=
  syms.foldl (fun acc f => max acc (σ.arity f)) 0

theorem arity_le_maxSymArity {σ : FnSig} {syms : List σ.Sym} {f : σ.Sym} (hf : f ∈ syms) :
    σ.arity f ≤ maxSymArity syms := by
  unfold maxSymArity
  suffices h : ∀ (l : List σ.Sym) (init : ℕ), f ∈ l →
      σ.arity f ≤ l.foldl (fun acc g => max acc (σ.arity g)) init by
    exact h syms 0 hf
  intro l
  induction l with
  | nil => intro _ hc; cases hc
  | cons a tl ih =>
    intro init hc
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hc with rfl | htl
    · have hbase (m : List σ.Sym) (x : ℕ) :
          x ≤ m.foldl (fun acc g => max acc (σ.arity g)) x := by
        induction m generalizing x with
        | nil => simp
        | cons b tl' ih' => exact (le_max_left _ _).trans (ih' _)
      exact (le_max_right _ _).trans (hbase tl _)
    · exact ih _ htl

/-- Decode a family of operation tables `List (List ℕ)` from a raw bitstring certificate `w`
encoded as unary blocks of width `B.card`. -/
def decodeCertTables {σ : FnSig} (syms : List σ.Sym) (B : RelStructure) (w : List Bool) :
    List (List ℕ) :=
  syms.zipIdx.map fun ⟨f, k⟩ =>
    let offset := k * (B.card ^ maxSymArity syms)
    (List.range (B.card ^ σ.arity f)).map fun j =>
      (List.range B.card).countP fun c => w.getD (B.card * (offset + j) + c) false

@[fun_prop]
theorem computableInPolyTime_decodeCertTables {σ : FnSig} (syms : List σ.Sym) :
    ComputableInPolyTime
      (fun p : RelStructure × List Bool => decodeCertTables syms p.1 p.2)
      (encPair encRelStructure encBits) encOpTables := by
  unfold decodeCertTables encOpTables
  refine mapConst syms.zipIdx fun ⟨f, k⟩ _ => ?_
  have hlen : ComputableInPolyTime (fun p : RelStructure × List Bool => p.1.card ^ σ.arity f)
      (encPair encRelStructure encBits) encUnary :=
    (unary_pow (σ.arity f)).comp (by fun_prop)
  refine mapWithInput (ComputableInPolyTime.range.comp hlen) ?_
  have hoff : ComputableInPolyTime
      (fun q : (RelStructure × List Bool) × ℕ => k * (q.1.1.card ^ maxSymArity syms) + q.2)
      (encPair (encPair encRelStructure encBits) encUnary) encUnary := by
    have hp : ComputableInPolyTime
        (fun q : (RelStructure × List Bool) × ℕ => q.1.1.card ^ maxSymArity syms)
        (encPair (encPair encRelStructure encBits) encUnary) encUnary :=
      (unary_pow (maxSymArity syms)).comp (by fun_prop)
    exact ((const k).unary_mul' hp).unary_add' (snd _ _)
  have hrc : ComputableInPolyTime
      (fun q : (RelStructure × List Bool) × ℕ => List.range q.1.1.card)
      (encPair (encPair encRelStructure encBits) encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp (by fun_prop)
  refine countPWithInput hrc ?_
  have hidx : ComputableInPolyTime
      (fun r : ((RelStructure × List Bool) × ℕ) × ℕ =>
        r.1.1.1.card * (k * (r.1.1.1.card ^ maxSymArity syms) + r.1.2) + r.2)
      (encPair (encPair (encPair encRelStructure encBits) encUnary) encUnary) encUnary := by
    have hc : ComputableInPolyTime
        (fun r : ((RelStructure × List Bool) × ℕ) × ℕ => r.1.1.1.card)
        (encPair (encPair (encPair encRelStructure encBits) encUnary) encUnary) encUnary :=
      encRelStructure_card_polyTime ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    have hoff' := hoff.comp (fst (encPair (encPair encRelStructure encBits) encUnary) encUnary)
    exact (hc.unary_mul' hoff').unary_add' (snd _ _)
  exact bitsGetDWithInput (by fun_prop) hidx false

theorem meta_mem_NP {σ : FnSig} {S : IdSet σ} (ids : List (Identity σ)) [Finite σ.Sym]
    (hids : ∀ e, e ∈ S ↔ e ∈ ids) :
    Meta S ∈ NP encRelStructure := by
  classical
  obtain ⟨syms, hnd, hsyms⟩ := exists_nodup_symList σ
  let D := maxSymArity syms + 2
  let p : Polynomial ℕ := Polynomial.C (syms.length + 1) * Polynomial.X ^ (D + 1)
  refine ⟨p, fun x => verifyOpWitnessBool syms ids x.1 (decodeCertTables syms x.1 x.2), ?_, ?_⟩
  · exact (computableInPolyTime_verifyOpWitnessBool syms ids).comp
      (by fun_prop : ComputableInPolyTime
        (fun x : RelStructure × List Bool => (x.1, decodeCertTables syms x.1 x.2))
        (encPair encRelStructure encBits) (encPair encRelStructure encOpTables))
  · intro B
    constructor
    · intro ⟨hBwf, hpos, hBS⟩
      obtain ⟨tables, hw⟩ := exists_opWitness_of_satisfiesIds syms hsyms hBwf hpos hBS
      have ⟨_, _, htlen, htbl, _⟩ := hw
      let M := B.card ^ maxSymArity syms
      let N := p.eval (encRelStructure B).length
      have hcardLe : B.card ≤ (encRelStructure B).length := B.card_le_length
      have hN_ge : B.card * (syms.length * M) ≤ N := by
        have hM : M ≤ (encRelStructure B).length ^ maxSymArity syms :=
          Nat.pow_le_pow_left hcardLe _
        have hpow_le : B.card * M ≤ (encRelStructure B).length ^ (maxSymArity syms + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul hcardLe hM
        have hpow2 : (encRelStructure B).length ^ (maxSymArity syms + 1) ≤
            (encRelStructure B).length ^ (D + 1) := by
          by_cases hn0 : (encRelStructure B).length = 0
          · have : 0 < B.card := hpos; omega
          · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn0) (by omega)
        calc B.card * (syms.length * M) = syms.length * (B.card * M) := by ring
          _ ≤ (syms.length + 1) * (encRelStructure B).length ^ (D + 1) :=
            Nat.mul_le_mul (Nat.le_succ _) (hpow_le.trans hpow2)
          _ = N := by simp [N, p]
      let fval : ℕ → ℕ := fun a =>
        let k := a / M
        let j := a % M
        (tables.getD k []).getD j 0
      refine ⟨unaryBlocks B.card N fval, length_unaryBlocks .., ?_⟩
      have hdec : decodeCertTables syms B (unaryBlocks B.card N fval) = tables := by
        apply List.ext_getElem (by simp [decodeCertTables, htlen])
        intro k hk1 hk2
        simp only [decodeCertTables, List.getElem_map, List.getElem_zipIdx] at hk1 ⊢
        have hkm : k < syms.length := by simpa [decodeCertTables] using hk1
        obtain ⟨hlk, hxk⟩ := htbl ⟨k, hkm⟩
        apply List.ext_getElem
        · simpa [List.getD_eq_getElem?_getD, hk2] using hlk.symm
        · intro j hj1 hj2
          simp only [List.getElem_map, List.getElem_range]
          have hjm : j < B.card ^ (σ.arity syms[k]) := by simpa using hj1
          have hMpos : 0 < M := Nat.one_le_pow _ _ hpos
          have hj_lt_M : j < M := lt_of_lt_of_le hjm
            (Nat.pow_le_pow_right hpos (arity_le_maxSymArity (List.getElem_mem hkm)))
          let a := k * M + j
          have ha_lt : a < syms.length * M := by
            calc k * M + j < k * M + M := Nat.add_lt_add_left hj_lt_M _
              _ = (k + 1) * M := by rw [Nat.succ_mul]
              _ ≤ syms.length * M := Nat.mul_le_mul_right M hkm
          have hdiv : a / M = k := by
            dsimp only [a]; rw [Nat.mul_comm k M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hj_lt_M,
              Nat.add_zero]
          have hmod : a % M = j := by
            dsimp only [a]; rw [Nat.mul_comm k M, Nat.mul_add_mod, Nat.mod_eq_of_lt hj_lt_M]
          have hfv : fval a = tables[k][j] := by
            simp only [fval, hdiv, hmod, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hk2, List.getElem?_eq_getElem hj2, Option.getD_some]
          have hfv_lt : fval a < B.card := by
            rw [hfv]
            exact hxk _ (by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2])
          have hbound : B.card * (a + 1) ≤ N := by
            calc B.card * (a + 1) ≤ B.card * (syms.length * M) :=
                  Nat.mul_le_mul_left B.card ha_lt
              _ ≤ N := hN_ge
          have hblock := countP_unaryBlocks (N := N) (f := fval) (a := a) hfv_lt.le hbound
          rw [show (0 + k) * B.card ^ maxSymArity syms + j = a by simp [a, M], hblock, hfv]
      change verifyOpWitnessBool syms ids B (decodeCertTables syms B (unaryBlocks B.card N fval)) =
        true
      rw [hdec]
      exact (verifyOpWitnessBool_eq_true_iff hsyms hnd hids).2 hw
    · rintro ⟨w, _, hw⟩
      have hwo := (verifyOpWitnessBool_eq_true_iff hsyms hnd hids).1 hw
      exact ⟨hwo.2.1, hwo.1, opWitness_satisfiesIds S hwo⟩

end Papers.lipics_icalp_2026_169
