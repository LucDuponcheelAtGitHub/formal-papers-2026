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

public import Papers.lipics_icalp_2026_169.PromiseMeta
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.OfFn

/-!
# Self-Reduction and Reductions Between Uniform CSP and Promise Metaproblems

This module formalizes Section 5 of the paper:
- **Proposition 7** (`proposition7_pcmeta_in_P`, `proposition7_pmeta_in_P`): if `S₁` is an
  idempotent set of identities whose uniform CSP is in `P` and `S₂` is a finite set of linear
  identities entailed by `S₁`, then `PCMeta(S₁, S₂)` and `PMeta(S₁, S₂)` are in `P`.
- **Proposition 8** (`proposition8_uniform_of_pcmeta_semiuniform`): if `PCMeta(S₁, S₂)` is in
  `P` and `S₂` has a polynomial-time semiuniform CSP algorithm, then `UniformCSP(S₁)` is in `P`.
-/

@[expose] public section

namespace Papers.lipics_icalp_2026_169

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Expansion with Equality and Element Constants -/

/-- Expand a finite structure `B` with the equality relation `R_=` and unary singleton
constant relations `R_b = {b}` for every `b < B.card`. -/
def expandStruct (B : RelStructure) : RelStructure where
  card := B.card
  rels := B.rels ++
    [(2, (List.range B.card).map fun b => [b, b])] ++
    (List.range B.card).map fun b => (1, [[b]])

theorem expandStruct_card (B : RelStructure) : (expandStruct B).card = B.card := rfl

theorem expandStruct_rels (B : RelStructure) :
    (expandStruct B).rels = B.rels ++
      [(2, (List.range B.card).map fun b => [b, b])] ++
      (List.range B.card).map fun b => (1, [[b]]) := rfl

@[fun_prop]
theorem computableInPolyTime_expandStruct :
    ComputableInPolyTime expandStruct encRelStructure encRelStructure := by
  unfold expandStruct
  have hcard : ComputableInPolyTime (fun B : RelStructure => B.card)
      encRelStructure encUnary :=
    encRelStructure_card_polyTime id'
  have hrels : ComputableInPolyTime (fun B : RelStructure => B.rels)
      encRelStructure (encList (encPair encUnary (encList (encList encUnary)))) :=
    encRelStructure_rels_polyTime id'
  have hrange : ComputableInPolyTime (fun B : RelStructure => List.range B.card)
      encRelStructure (encList encUnary) :=
    ComputableInPolyTime.range.comp hcard
  have heqTup : ComputableInPolyTime
      (fun B : RelStructure => (List.range B.card).map fun b => [b, b])
      encRelStructure (encList (encList encUnary)) := by
    refine mapWithInput hrange ?_
    exact (cons encUnary).comp
      ((snd encRelStructure encUnary).prod
        ((cons encUnary).comp ((snd encRelStructure encUnary).prod (const []))))
  have heqRel : ComputableInPolyTime
      (fun B : RelStructure => [(2, (List.range B.card).map fun b => [b, b])])
      encRelStructure (encList (encPair encUnary (encList (encList encUnary)))) :=
    (cons (encPair encUnary (encList (encList encUnary)))).comp
      (((const 2).prod heqTup).prod (const []))
  have hconstRels : ComputableInPolyTime
      (fun B : RelStructure => (List.range B.card).map fun b => (1, [[b]]))
      encRelStructure (encList (encPair encUnary (encList (encList encUnary)))) := by
    refine mapWithInput hrange ?_
    have hb : ComputableInPolyTime (fun q : RelStructure × ℕ => [q.2])
        (encPair encRelStructure encUnary) (encList encUnary) :=
      (cons encUnary).comp ((snd _ _).prod (const []))
    have hbb : ComputableInPolyTime (fun q : RelStructure × ℕ => [[q.2]])
        (encPair encRelStructure encUnary) (encList (encList encUnary)) :=
      (cons (encList encUnary)).comp (hb.prod (const []))
    exact (const 1).prod hbb
  let hePair := encPair encUnary (encList (encList encUnary))
  have hallRels : ComputableInPolyTime
      (fun B : RelStructure =>
        B.rels ++ [(2, (List.range B.card).map fun b => [b, b])] ++
          (List.range B.card).map fun b => (1, [[b]]))
      encRelStructure (encList hePair) := by
    simpa [Function.comp_def] using
      (listAppend hePair).comp (((listAppend hePair).comp (hrels.prod heqRel)).prod hconstRels)
  exact encRelStructure_mk_polyTime hcard hallRels

theorem expandStruct_wellFormed {B : RelStructure} (hBwf : B.WellFormed) :
    (expandStruct B).WellFormed := by
  intro p hp t ht
  simp only [expandStruct, List.mem_append, List.mem_singleton, List.mem_map,
    List.mem_range] at hp
  rcases hp with (hp | rfl) | ⟨b, hb, rfl⟩
  · exact hBwf p hp t ht
  · simp only [List.mem_map, List.mem_range] at ht
    obtain ⟨b, hb, rfl⟩ := ht
    refine ⟨rfl, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hb
  · simp only [List.mem_singleton] at ht
    subst ht
    refine ⟨rfl, fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx
    subst hx; exact hb

private theorem ofFn_val_top {n : ℕ} {f : Fin n → ℕ} {l : List ℕ}
    (h : List.ofFn f = l) (m : ℕ) (hm : m < n) : f ⟨m, hm⟩ = l.getD m 0 := by
  have h1 := congrArg (·.getD m 0) h
  have h2 : (List.ofFn f).getD m 0 = f ⟨m, hm⟩ := by simp [List.getD_eq_getElem?_getD, hm]
  exact h2.symm.trans h1

theorem expandStruct_satisfiesIds {σ : FnSig} {S₁ : IdSet σ} (hs1id : S₁.IsIdempotent)
    {B : RelStructure} (hB : B.SatisfiesIds S₁) :
    (expandStruct B).SatisfiesIds S₁ := by
  obtain ⟨I, hpoly, hids⟩ := hB
  have hI_idemp : ∀ (f : σ.Sym) (x : Fin B.card), I f (fun _ => x) = x := by
    intro f x
    exact hs1id f (Fin B.card) B.polClone I hpoly hids (fun _ => x)
  refine ⟨I, fun f i a ha => ?_, hids⟩
  have hlt : i.1 < B.rels.length + 1 + B.card := by
    have := i.isLt
    simp only [expandStruct, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_range] at this
    omega
  by_cases hiB : i.1 < B.rels.length
  · have hget : (expandStruct B).rels[i.1] = B.rels[i.1] := by
      simp only [expandStruct, List.append_assoc]
      exact List.getElem_append_left hiB
    have hfst : (expandStruct B).rels[i.1].1 = B.rels[i.1].1 := congrArg Prod.fst hget
    have hsnd : (expandStruct B).rels[i.1].2 = B.rels[i.1].2 := congrArg Prod.snd hget
    let b_a : Fin (σ.arity f) → Fin B.rels[i.1].1 → Fin B.card :=
      fun k pos =>
        ⟨(a k ⟨pos.1, by change pos.1 < (expandStruct B).rels[i.1].1; rw [hfst]; exact pos.isLt⟩).1,
         (a k _).isLt⟩
    have hmem : ∀ k, b_a k ∈ B.relSet ⟨i.1, hiB⟩ := fun k => by
      have hk := ha k
      change (List.ofFn fun j => (a k j).1) ∈ (expandStruct B).rels[i.1].2 at hk
      change (List.ofFn fun j => (b_a k j).1) ∈ B.rels[i.1].2
      rw [← hsnd]
      convert hk using 1
      apply List.ext_getElem (by simp [hfst])
      intro m hm1 hm2
      simp [b_a]
    have hp := hpoly f ⟨i.1, hiB⟩ b_a hmem
    change (List.ofFn fun j => (I f fun k => b_a k j).1) ∈ B.rels[i.1].2 at hp
    change (List.ofFn fun j => (I f fun k => a k j).1) ∈ (expandStruct B).rels[i.1].2
    rw [hsnd]
    convert hp using 1
    apply List.ext_getElem (by simp [hfst])
    intro m hm1 hm2
    simp only [List.length_ofFn] at hm1 hm2
    simp only [List.getElem_ofFn]
    have hfun_eq : (fun k => a k ⟨m, hm1⟩) = fun k => b_a k ⟨m, hm2⟩ := by
      funext k; apply Fin.ext; rfl
    exact congrArg Fin.val (congrArg (I f) hfun_eq)
  · by_cases hiEq : i.1 = B.rels.length
    · have hget : (expandStruct B).rels[i.1] = (2, (List.range B.card).map fun b => [b, b]) := by
        simp only [expandStruct, List.append_assoc]
        rw [List.getElem_append_right (Nat.le_of_not_lt hiB)]
        simp [hiEq]
      have hfst : (expandStruct B).rels[i.1].1 = 2 := congrArg Prod.fst hget
      have hsnd : (expandStruct B).rels[i.1].2 =
          (List.range B.card).map fun b => [b, b] := congrArg Prod.snd hget
      have h0 : 0 < (expandStruct B).rels[i.1].1 := by rw [hfst]; omega
      have h1 : 1 < (expandStruct B).rels[i.1].1 := by rw [hfst]; omega
      have h01 : ∀ k : Fin (σ.arity f), a k ⟨0, h0⟩ = a k ⟨1, h1⟩ := by
        intro k
        have hk := ha k
        change (List.ofFn fun j => (a k j).1) ∈ (expandStruct B).rels[i.1].2 at hk
        simp only [hsnd, List.mem_map, List.mem_range] at hk
        obtain ⟨b, hb, htup⟩ := hk
        have hq0 := ofFn_val_top htup.symm 0 h0
        have hq1 := ofFn_val_top htup.symm 1 h1
        simp only [List.getD_cons_zero, List.getD_cons_succ] at hq0 hq1
        exact Fin.ext (hq0.trans hq1.symm)
      have hout : I f (fun k => a k ⟨0, h0⟩) = I f (fun k => a k ⟨1, h1⟩) := by
        congr 1; funext k; exact h01 k
      change (List.ofFn fun j => (I f fun k => a k j).1) ∈ (expandStruct B).rels[i.1].2
      simp only [hsnd, List.mem_map, List.mem_range]
      refine ⟨(I f fun k => a k ⟨0, h0⟩).1, (I f fun k => a k ⟨0, h0⟩).isLt, ?_⟩
      apply List.ext_getElem (by simp [hfst])
      intro m hm1 hm2
      rcases m with _ | _ | m'
      · simp only [List.getElem_ofFn, List.getElem_cons_zero]
      · simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero]
        rw [hout]
      · simp [hfst] at hm2
    · have hiGt : B.rels.length + 1 ≤ i.1 := by omega
      let b : ℕ := i.1 - (B.rels.length + 1)
      have hb_lt : b < B.card := by dsimp only [b]; omega
      have hget : (expandStruct B).rels[i.1] = (1, [[b]]) := by
        simp only [expandStruct]
        have hlen1 : (B.rels ++ [(2, (List.range B.card).map fun x => [x, x])]).length =
            B.rels.length + 1 := by simp
        rw [List.getElem_append_right (by simpa [hlen1] using hiGt)]
        simp [b]
      have hfst : (expandStruct B).rels[i.1].1 = 1 := congrArg Prod.fst hget
      have hsnd : (expandStruct B).rels[i.1].2 = [[b]] := congrArg Prod.snd hget
      have h0 : 0 < (expandStruct B).rels[i.1].1 := by rw [hfst]; omega
      have hallb : ∀ k : Fin (σ.arity f), a k ⟨0, h0⟩ = ⟨b, hb_lt⟩ := by
        intro k
        have hk := ha k
        change (List.ofFn fun j => (a k j).1) ∈ (expandStruct B).rels[i.1].2 at hk
        simp only [hsnd, List.mem_singleton] at hk
        have hq0 := ofFn_val_top hk 0 h0
        simp only [List.getD_cons_zero] at hq0
        exact Fin.ext hq0
      have hout : I f (fun k => a k ⟨0, h0⟩) = ⟨b, hb_lt⟩ := by
        have hfun : (fun k => (⟨(a k ⟨0, h0⟩).1, (a k ⟨0, h0⟩).isLt⟩ : Fin B.card)) =
            fun _ => ⟨b, hb_lt⟩ := funext fun k => Fin.ext (congrArg Fin.val (hallb k))
        exact hfun ▸ hI_idemp f ⟨b, hb_lt⟩
      change (List.ofFn fun j => (I f fun k => a k j).1) ∈ (expandStruct B).rels[i.1].2
      simp only [hsnd, List.mem_singleton]
      apply List.ext_getElem (by simp [hfst])
      intro m hm1 hm2
      rcases m with _ | m'
      · simp only [List.getElem_ofFn, List.getElem_singleton]
        have h0_eq : (⟨0, h0⟩ : Fin (expandStruct B).rels[i.1].1) =
            ⟨0, by simp [hfst]⟩ := Fin.ext rfl
        rw [← h0_eq]
        exact congrArg Fin.val hout
      · simp at hm2

/-! ### Indicator Structure Construction and Self-Reduction -/

/-- Sum of `d ^ (σ.arity f)` over a fixed symbol list `l`. -/
def symPowSum {σ : FnSig} : List σ.Sym → ℕ → ℕ
  | [], _ => 0
  | f :: tl, d => d ^ σ.arity f + symPowSum tl d

theorem computableInPolyTime_symPowSum {σ : FnSig} (l : List σ.Sym) :
    ComputableInPolyTime (symPowSum l) encUnary encUnary := by
  induction l with
  | nil => exact const 0
  | cons f tl ih =>
    simpa only [symPowSum] using (unary_pow (σ.arity f)).unary_add' ih

/-- Starting vertex offset for symbol index `k` in the indicator structure. -/
def symOffset {σ : FnSig} (syms : List σ.Sym) (d k : ℕ) : ℕ :=
  symPowSum (syms.take k) d

theorem computableInPolyTime_symOffset {σ : FnSig} (syms : List σ.Sym) (k : ℕ) :
    ComputableInPolyTime (fun d => symOffset syms d k) encUnary encUnary :=
  computableInPolyTime_symPowSum (syms.take k)

theorem symPowSum_take_add {σ : FnSig} (syms : List σ.Sym) (d : ℕ) :
    ∀ (k : ℕ) (hk : k < syms.length),
      symOffset syms d (k + 1) = symOffset syms d k + d ^ σ.arity syms[k] := by
  intro k hk
  simp only [symOffset, List.take_succ_eq_append_getElem hk]
  have happ (l₁ l₂ : List σ.Sym) : symPowSum (l₁ ++ l₂) d = symPowSum l₁ d + symPowSum l₂ d := by
    induction l₁ with
    | nil => simp [symPowSum]
    | cons f tl ih => simp [symPowSum, ih, Nat.add_assoc]
  rw [happ]
  simp [symPowSum]

theorem symOffset_mono {σ : FnSig} (syms : List σ.Sym) (d : ℕ) :
    ∀ {k₁ k₂}, k₁ ≤ k₂ → symOffset syms d k₁ ≤ symOffset syms d k₂ := by
  intro k₁ k₂ hle
  induction k₂ with
  | zero =>
    obtain rfl : k₁ = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have ih' := ih (Nat.lt_succ_iff.1 hlt)
      by_cases hk : k < syms.length
      · rw [symPowSum_take_add syms d k hk]; omega
      · have h1 : syms.take (k + 1) = syms := List.take_of_length_le (by omega)
        have h2 : syms.take k = syms := List.take_of_length_le (by omega)
        simpa [symOffset, h1, h2] using ih'

/-- Vertex index in the indicator structure corresponding to evaluating linear term `t` under `env`.
Variable terms map into the `d` constant-pin vertices starting at `symOffset syms d syms.length`. -/
def termVertex {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym] (d : ℕ)
    (env : List ℕ) : Term σ → ℕ
  | .var v => symOffset syms d syms.length + (env.getD v 0) % d
  | .app f args =>
    symOffset syms d (syms.idxOf f) +
      tupleIdxBounded d (σ.arity f) (List.ofFn fun i => (env.getD (args i).varIdx 0) % d)

theorem termVertex_var {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym] (d : ℕ)
    (env : List ℕ) (v : ℕ) :
    termVertex syms d env (.var v) = symOffset syms d syms.length + (env.getD v 0) % d := rfl

theorem termVertex_app {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym] (d : ℕ)
    (env : List ℕ) (f : σ.Sym) (args : Fin (σ.arity f) → Term σ) :
    termVertex syms d env (.app f args) = symOffset syms d (syms.idxOf f) +
      tupleIdxBounded d (σ.arity f) (List.ofFn fun i => (env.getD (args i).varIdx 0) % d) := rfl

theorem computableInPolyTime_termVertex {σ : FnSig}
    (syms : List σ.Sym) [DecidableEq σ.Sym] (t : Term σ) :
    ComputableInPolyTime (fun p : ℕ × List ℕ => termVertex syms p.1 p.2 t)
      (encPair encUnary (encList encUnary)) encUnary := by
  cases t with
  | var v =>
    simp only [termVertex]
    have hoff := (computableInPolyTime_symOffset syms syms.length).comp
      (fst encUnary (encList encUnary))
    have hget := (listGetDWithInput (snd encUnary (encList encUnary))
      (const (encIn := encPair encUnary (encList encUnary)) v) 0).unary_mod'
      (fst encUnary (encList encUnary))
    exact hoff.unary_add' hget
  | app f args =>
    simp only [termVertex]
    have hoff := (computableInPolyTime_symOffset syms (syms.idxOf f)).comp
      (fst encUnary (encList encUnary))
    have hvals : ComputableInPolyTime
        (fun p : ℕ × List ℕ => List.ofFn fun i => (p.2.getD (args i).varIdx 0) % p.1)
        (encPair encUnary (encList encUnary)) (encList encUnary) :=
      computableInPolyTime_listOfFn fun i =>
        (listGetDWithInput (snd encUnary (encList encUnary))
          (const (encIn := encPair encUnary (encList encUnary)) (args i).varIdx) 0).unary_mod'
          (fst encUnary (encList encUnary))
    have hidx := (computableInPolyTime_tupleIdxBounded (σ.arity f)).comp
      ((fst encUnary (encList encUnary)).prod hvals)
    exact hoff.unary_add' hidx

/-- Helper building indicator tuples for a base relation `(rRel, tupB)` over remaining symbol
suffix `tl` starting at symbol offset index `k`. -/
def indBaseRelAux {σ : FnSig} (syms : List σ.Sym) (d rRel : ℕ) (tupB : List (List ℕ)) :
    ℕ → List σ.Sym → List (List ℕ)
  | _, [] => []
  | k, f :: tl =>
    ((allTuplesRec (σ.arity f) tupB).map fun M =>
      (List.range rRel).map fun pos =>
        symOffset syms d k + tupleIdxBounded d (σ.arity f) (M.map fun row => row.getD pos 0)) ++
      indBaseRelAux syms d rRel tupB (k + 1) tl

theorem computableInPolyTime_indBaseRelAux {σ : FnSig} (syms : List σ.Sym)
    (l : List σ.Sym) (k : ℕ) :
    ComputableInPolyTime
      (fun q : ℕ × (ℕ × List (List ℕ)) => indBaseRelAux syms q.1 q.2.1 q.2.2 k l)
      (encPair encUnary (encPair encUnary (encList (encList encUnary))))
      (encList (encList encUnary)) := by
  induction l generalizing k with
  | nil => exact const []
  | cons f tl ih =>
    simp only [indBaseRelAux]
    let encRel := encPair encUnary (encList (encList encUnary))
    let encIn := encPair encUnary encRel
    have htups : ComputableInPolyTime
        (fun q : ℕ × (ℕ × List (List ℕ)) => allTuplesRec (σ.arity f) q.2.2)
        encIn (encList (encList (encList encUnary))) :=
      (computableInPolyTime_allTuples (σ.arity f)).comp
        ((snd encUnary (encList (encList encUnary))).comp (snd encUnary encRel))
    have hhead : ComputableInPolyTime
        (fun q : ℕ × (ℕ × List (List ℕ)) =>
          (allTuplesRec (σ.arity f) q.2.2).map fun M =>
            (List.range q.2.1).map fun pos =>
              symOffset syms q.1 k +
                tupleIdxBounded q.1 (σ.arity f) (M.map fun row => row.getD pos 0))
        encIn (encList (encList encUnary)) := by
      refine mapWithInput htups ?_
      have hr : ComputableInPolyTime
          (fun w : (ℕ × (ℕ × List (List ℕ))) × List (List ℕ) => List.range w.1.2.1)
          (encPair encIn (encList (encList encUnary))) (encList encUnary) :=
        ComputableInPolyTime.range.comp
          ((fst encUnary (encList (encList encUnary))).comp (snd encUnary encRel |>.comp (fst _ _)))
      refine mapWithInput hr ?_
      have hd : ComputableInPolyTime
          (fun z : ((ℕ × (ℕ × List (List ℕ))) × List (List ℕ)) × ℕ => z.1.1.1)
          (encPair (encPair encIn (encList (encList encUnary))) encUnary) encUnary :=
        (fst encUnary encRel).comp ((fst _ _).comp (fst _ _))
      have hoff := (computableInPolyTime_symOffset syms k).comp hd
      have hcol : ComputableInPolyTime
          (fun z : ((ℕ × (ℕ × List (List ℕ))) × List (List ℕ)) × ℕ =>
            z.1.2.map fun row => row.getD z.2 0)
          (encPair (encPair encIn (encList (encList encUnary))) encUnary) (encList encUnary) := by
        refine mapWithInput ((snd _ _).comp (fst _ _)) ?_
        exact listGetDWithInput (snd _ _) ((snd _ _).comp (fst _ _)) 0
      have hidx := (computableInPolyTime_tupleIdxBounded (σ.arity f)).comp (hd.prod hcol)
      exact hoff.unary_add' hidx
    exact (listAppend (encList encUnary)).comp (hhead.prod (ih (k + 1)))

/-- Equality relation tuples of the indicator structure enforcing `S₂` on a fixed identity list. -/
def indEqTuples {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym] (d : ℕ) :
    List (Identity σ) → List (List ℕ)
  | [] => []
  | e :: rest =>
    let K := max (termVarBound e.1) (termVarBound e.2)
    ((enumAssignments d K).map fun env =>
      [termVertex syms d env e.1, termVertex syms d env e.2]) ++
      indEqTuples syms d rest

theorem computableInPolyTime_indEqTuples {σ : FnSig}
    (syms : List σ.Sym) [DecidableEq σ.Sym] (ids : List (Identity σ)) :
    ComputableInPolyTime (fun d => indEqTuples syms d ids)
      encUnary (encList (encList encUnary)) := by
  induction ids with
  | nil => exact const []
  | cons e rest ih =>
    simp only [indEqTuples]
    let K := max (termVarBound e.1) (termVarBound e.2)
    have henum : ComputableInPolyTime (fun d => enumAssignments d K)
        encUnary (encList (encList encUnary)) :=
      computableInPolyTime_enumAssignments K
    have hhead : ComputableInPolyTime
        (fun d => (enumAssignments d K).map fun env =>
          [termVertex syms d env e.1, termVertex syms d env e.2])
        encUnary (encList (encList encUnary)) := by
      refine mapWithInput henum ?_
      have h1 := computableInPolyTime_termVertex syms e.1
      have h2 := computableInPolyTime_termVertex syms e.2
      exact (cons encUnary).comp (h1.prod ((cons encUnary).comp (h2.prod (const []))))
    exact (listAppend (encList encUnary)).comp (hhead.prod ih)

/-- Helper collecting diagonal tuples `[symOffset k + idx(b,...,b)]` for symbol suffix `l`. -/
def indDiagAux {σ : FnSig} (syms : List σ.Sym) (d b : ℕ) :
    ℕ → List σ.Sym → List (List ℕ)
  | _, [] => []
  | k, f :: tl =>
    [symOffset syms d k + tupleIdxBounded d (σ.arity f) (List.replicate (σ.arity f) b)] ::
      indDiagAux syms d b (k + 1) tl

theorem computableInPolyTime_indDiagAux {σ : FnSig} (syms : List σ.Sym)
    (l : List σ.Sym) (k : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => indDiagAux syms p.1 p.2 k l)
      (encPair encUnary encUnary) (encList (encList encUnary)) := by
  induction l generalizing k with
  | nil => exact const []
  | cons f tl ih =>
    simp only [indDiagAux]
    have hoff := (computableInPolyTime_symOffset syms k).comp (fst encUnary encUnary)
    have hrep : ComputableInPolyTime
        (fun p : ℕ × ℕ => List.replicate (σ.arity f) p.2)
        (encPair encUnary encUnary) (encList encUnary) :=
      ComputableInPolyTime.replicate (const (σ.arity f)) (snd _ _)
    have hidx := (computableInPolyTime_tupleIdxBounded (σ.arity f)).comp
      ((fst encUnary encUnary).prod hrep)
    have helem : ComputableInPolyTime
        (fun p : ℕ × ℕ => [symOffset syms p.1 k +
          tupleIdxBounded p.1 (σ.arity f) (List.replicate (σ.arity f) p.2)])
        (encPair encUnary encUnary) (encList encUnary) :=
      (cons encUnary).comp ((hoff.unary_add' hidx).prod (const []))
    exact (cons (encList encUnary)).comp (helem.prod (ih (k + 1)))

/-- Construct the full indicator structure with constant pins and partial assignments `assigned`. -/
def indicatorWithPins {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym]
    (ids : List (Identity σ)) (B : RelStructure) (assigned : List ℕ) : RelStructure where
  card := symOffset syms B.card syms.length + B.card
  rels :=
    (B.rels.map fun p => (p.1, indBaseRelAux syms B.card p.1 p.2 0 syms)) ++
    [(2, indEqTuples syms B.card ids)] ++
    (List.range B.card).map fun b =>
      let diagTuples := indDiagAux syms B.card b 0 syms
      let pinTuple := [symOffset syms B.card syms.length + b]
      let assignedTuples :=
        ((List.range assigned.length).filter fun pos => assigned.getD pos 0 == b).map fun pos =>
          [pos]
      (1, diagTuples ++ [pinTuple] ++ assignedTuples)

theorem indicatorWithPins_card {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym]
    (ids : List (Identity σ)) (B : RelStructure) (assigned : List ℕ) :
    (indicatorWithPins syms ids B assigned).card =
      symOffset syms B.card syms.length + B.card := rfl

theorem indicatorWithPins_rels {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym]
    (ids : List (Identity σ)) (B : RelStructure) (assigned : List ℕ) :
    (indicatorWithPins syms ids B assigned).rels =
      (B.rels.map fun p => (p.1, indBaseRelAux syms B.card p.1 p.2 0 syms)) ++
      [(2, indEqTuples syms B.card ids)] ++
      (List.range B.card).map fun b =>
        let diagTuples := indDiagAux syms B.card b 0 syms
        let pinTuple := [symOffset syms B.card syms.length + b]
        let assignedTuples :=
          ((List.range assigned.length).filter fun pos => assigned.getD pos 0 == b).map fun pos =>
            [pos]
        (1, diagTuples ++ [pinTuple] ++ assignedTuples) := rfl

theorem computableInPolyTime_indicatorWithPins {σ : FnSig}
    (syms : List σ.Sym) [DecidableEq σ.Sym] (ids : List (Identity σ)) :
    ComputableInPolyTime
      (fun p : RelStructure × List ℕ => indicatorWithPins syms ids p.1 p.2)
      (encPair encRelStructure (encList encUnary)) encRelStructure := by
  unfold indicatorWithPins
  let encIn := encPair encRelStructure (encList encUnary)
  have hBcard : ComputableInPolyTime (fun p : RelStructure × List ℕ => p.1.card)
      encIn encUnary :=
    encRelStructure_card_polyTime (fst _ _)
  have hBrels : ComputableInPolyTime (fun p : RelStructure × List ℕ => p.1.rels)
      encIn (encList (encPair encUnary (encList (encList encUnary)))) :=
    encRelStructure_rels_polyTime (fst _ _)
  have hN : ComputableInPolyTime
      (fun p : RelStructure × List ℕ => symOffset syms p.1.card syms.length) encIn encUnary :=
    (computableInPolyTime_symOffset syms syms.length).comp hBcard
  have hcardInd : ComputableInPolyTime
      (fun p : RelStructure × List ℕ => symOffset syms p.1.card syms.length + p.1.card)
      encIn encUnary :=
    hN.unary_add' hBcard
  have hbase : ComputableInPolyTime
      (fun p : RelStructure × List ℕ =>
        p.1.rels.map fun r => (r.1, indBaseRelAux syms p.1.card r.1 r.2 0 syms))
      encIn (encList (encPair encUnary (encList (encList encUnary)))) := by
    refine mapWithInput hBrels ?_
    have hd : ComputableInPolyTime
        (fun q : (RelStructure × List ℕ) × (ℕ × List (List ℕ)) => q.1.1.card)
        (encPair encIn (encPair encUnary (encList (encList encUnary)))) encUnary :=
      hBcard.comp (fst _ _)
    have hr := (snd encIn (encPair encUnary (encList (encList encUnary))))
    have haux := (computableInPolyTime_indBaseRelAux syms syms 0).comp (hd.prod hr)
    exact ((fst encUnary (encList (encList encUnary))).comp hr).prod haux
  have heqRel : ComputableInPolyTime
      (fun p : RelStructure × List ℕ => [(2, indEqTuples syms p.1.card ids)])
      encIn (encList (encPair encUnary (encList (encList encUnary)))) := by
    have heqt := (computableInPolyTime_indEqTuples syms ids).comp hBcard
    exact (cons (encPair encUnary (encList (encList encUnary)))).comp
      (((const 2).prod heqt).prod (const []))
  have hconstRels : ComputableInPolyTime
      (fun p : RelStructure × List ℕ =>
        (List.range p.1.card).map fun b =>
          let diagTuples := indDiagAux syms p.1.card b 0 syms
          let pinTuple := [symOffset syms p.1.card syms.length + b]
          let assignedTuples :=
            ((List.range p.2.length).filter fun pos => p.2.getD pos 0 == b).map fun pos =>
              [pos]
          (1, diagTuples ++ [pinTuple] ++ assignedTuples))
      encIn (encList (encPair encUnary (encList (encList encUnary)))) := by
    refine mapWithInput (ComputableInPolyTime.range.comp hBcard) ?_
    let encQ := encPair encIn encUnary
    have hqd : ComputableInPolyTime (fun q : (RelStructure × List ℕ) × ℕ => q.1.1.card)
        encQ encUnary :=
      hBcard.comp (fst _ _)
    have hdiag : ComputableInPolyTime
        (fun q : (RelStructure × List ℕ) × ℕ => indDiagAux syms q.1.1.card q.2 0 syms)
        encQ (encList (encList encUnary)) :=
      (computableInPolyTime_indDiagAux syms syms 0).comp (hqd.prod (snd _ _))
    have hpinVal : ComputableInPolyTime
        (fun q : (RelStructure × List ℕ) × ℕ => symOffset syms q.1.1.card syms.length + q.2)
        encQ encUnary :=
      (hN.comp (fst _ _)).unary_add' (snd _ _)
    have hpinList : ComputableInPolyTime
        (fun q : (RelStructure × List ℕ) × ℕ => [[symOffset syms q.1.1.card syms.length + q.2]])
        encQ (encList (encList encUnary)) :=
      (cons (encList encUnary)).comp
        (((cons encUnary).comp (hpinVal.prod (const []))).prod (const []))
    have hposRange : ComputableInPolyTime
        (fun q : (RelStructure × List ℕ) × ℕ => List.range q.1.2.length)
        encQ (encList encUnary) :=
      ComputableInPolyTime.range.comp
        ((length_list encUnary).comp ((snd encRelStructure (encList encUnary)).comp (fst _ _)))
    have hposFilt : ComputableInPolyTime
        (fun q : (RelStructure × List ℕ) × ℕ =>
          (List.range q.1.2.length).filter fun pos => q.1.2.getD pos 0 == q.2)
        encQ (encList encUnary) := by
      refine filterWithInput hposRange ?_
      have hget := listGetDWithInput (encIn := encPair encQ encUnary)
        ((snd encRelStructure (encList encUnary)).comp
          ((fst encIn encUnary).comp (fst encQ encUnary)))
        (snd encQ encUnary) 0
      exact unary_beq hget ((snd encIn encUnary).comp (fst encQ encUnary))
    have hassigned : ComputableInPolyTime
        (fun q : (RelStructure × List ℕ) × ℕ =>
          ((List.range q.1.2.length).filter fun pos => q.1.2.getD pos 0 == q.2).map fun pos =>
            [pos])
        encQ (encList (encList encUnary)) := by
      refine mapWithInput hposFilt ?_
      exact (cons encUnary).comp ((snd _ _).prod (const []))
    have htups : ComputableInPolyTime
        (fun q : (RelStructure × List ℕ) × ℕ =>
          indDiagAux syms q.1.1.card q.2 0 syms ++
            [[symOffset syms q.1.1.card syms.length + q.2]] ++
            ((List.range q.1.2.length).filter fun pos => q.1.2.getD pos 0 == q.2).map fun pos =>
              [pos])
        encQ (encList (encList encUnary)) :=
      (listAppend (encList encUnary)).comp
        (((listAppend (encList encUnary)).comp (hdiag.prod hpinList)).prod hassigned)
    exact (const 1).prod htups
  let hePair := encPair encUnary (encList (encList encUnary))
  have hallRels : ComputableInPolyTime
      (fun p : RelStructure × List ℕ =>
        (p.1.rels.map fun p_1 => (p_1.1, indBaseRelAux syms p.1.card p_1.1 p_1.2 0 syms)) ++
          [(2, indEqTuples syms p.1.card ids)] ++
          (List.range p.1.card).map fun b =>
            (1, indDiagAux syms p.1.card b 0 syms ++ [[symOffset syms p.1.card syms.length + b]] ++
              ((List.range p.2.length).filter fun pos => p.2.getD pos 0 == b).map fun pos =>
                [pos]))
      encIn (encList hePair) := by
    simpa [Function.comp_def] using
      (listAppend hePair).comp (((listAppend hePair).comp (hbase.prod heqRel)).prod hconstRels)
  exact encRelStructure_mk_polyTime hcardInd hallRels

/-- Slice a flat vertex-value list `vals` of total length `symOffset syms d syms.length` back into
operation tables corresponding to `syms`. -/
def sliceTablesAux {σ : FnSig} (syms : List σ.Sym) (d : ℕ) (vals : List ℕ) :
    ℕ → List σ.Sym → List (List ℕ)
  | _, [] => []
  | k, f :: tl =>
    ((vals.drop (symOffset syms d k)).take (d ^ σ.arity f)) ::
      sliceTablesAux syms d vals (k + 1) tl

theorem computableInPolyTime_sliceTablesAux {σ : FnSig} (syms : List σ.Sym)
    (l : List σ.Sym) (k : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ => sliceTablesAux syms p.1 p.2 k l)
      (encPair encUnary (encList encUnary)) encOpTables := by
  induction l generalizing k with
  | nil => exact const []
  | cons f tl ih =>
    simp only [sliceTablesAux, encOpTables_eq]
    have hdrop : ComputableInPolyTime
        (fun p : ℕ × List ℕ => p.2.drop (symOffset syms p.1 k))
        (encPair encUnary (encList encUnary)) (encList encUnary) :=
      listDropWithInput (snd _ _) ((computableInPolyTime_symOffset syms k).comp (fst _ _))
    have htake : ComputableInPolyTime
        (fun p : ℕ × List ℕ => (p.2.drop (symOffset syms p.1 k)).take (p.1 ^ σ.arity f))
        (encPair encUnary (encList encUnary)) (encList encUnary) :=
      listTakeWithInput hdrop ((unary_pow (σ.arity f)).comp (fst _ _))
    exact (cons (encList encUnary)).comp (htake.prod (ih (k + 1)))

/-! ### Auxiliary Indicator Correctness Lemmas -/

theorem mem_enumAssignments_iff' {d : ℕ} :
    ∀ (K : ℕ) (env : List ℕ),
      env ∈ enumAssignments d K ↔ env.length = K ∧ ∀ x ∈ env, x < d := by
  intro K
  induction K with
  | zero =>
    intro env
    simp only [enumAssignments_zero, List.mem_singleton]
    exact ⟨by rintro rfl; simp, fun ⟨hlen, _⟩ => List.eq_nil_of_length_eq_zero hlen⟩
  | succ K ih =>
    intro env
    simp only [enumAssignments_succ, List.mem_flatMap, List.mem_range, List.mem_map]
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

theorem tupleIdxBounded_idxToDigits {d : ℕ} (hd : 0 < d) :
    ∀ (r j : ℕ), j < d ^ r →
      tupleIdxBounded d r (List.ofFn fun i : Fin r => (idxToDigits d hd r j i).1) = j := by
  intro r
  induction r with
  | zero =>
    intro j hj
    simp only [pow_zero] at hj
    simp only [tupleIdxBounded_zero]
    omega
  | succ r ih =>
    intro j hj
    have hj' : j / d < d ^ r := by
      rw [pow_succ'] at hj
      exact Nat.div_lt_iff_lt_mul hd |>.2 (by rw [Nat.mul_comm]; exact hj)
    have hlist : List.ofFn (fun i : Fin (r + 1) => (idxToDigits d hd (r + 1) j i).1) =
        (j % d) :: List.ofFn fun i : Fin r => (idxToDigits d hd r (j / d) i).1 := by
      rw [List.ofFn_succ]; rfl
    rw [hlist, tupleIdxBounded_succ]
    simp only [List.headD_cons, List.tail_cons]
    rw [ih (j / d) hj', Nat.mod_add_div]

private theorem termVarBound_lt_of_eval' {σ : FnSig} {D : Type*}
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → D) → D)
    {t : Term σ} {α β : ℕ → D} (h : ∀ v < termVarBound t, α v = β v) :
    t.eval I α = t.eval I β := by
  induction t with
  | var v => exact h v (by simp [termVarBound_var])
  | app f args ih =>
    simp only [Term.eval_app]
    congr 1; funext i
    apply ih i
    intro v hv
    apply h v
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
            | succ m ihm => rw [Fin.foldl_succ]; exact (le_max_left _ _).trans (ihm _ _)
          exact (le_max_right _ _).trans (hbase n _ _)
        · intro j'; exact ihf (fun k => g k.succ) (max init (g 0)) j'
    exact hv.trans_le (hfold (σ.arity f) (fun k => termVarBound (args k)) 0 i)

/-- Evaluate vertex `pos < symOffset syms d syms.length` under operation family `I` by locating
which symbol block `[symOffset k, symOffset k + d ^ arity f)` contains `pos`. -/
def evalPosAux {σ : FnSig} (d : ℕ) (hd : 0 < d)
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → Fin d) → Fin d) (pos : ℕ) :
    ℕ → List σ.Sym → Fin d
  | off, [] => ⟨(pos - off) % d, Nat.mod_lt _ hd⟩
  | off, f :: tl =>
    if pos < off + d ^ σ.arity f then
      I f (idxToDigits d hd (σ.arity f) (pos - off))
    else
      evalPosAux d hd I pos (off + d ^ σ.arity f) tl

theorem evalPosAux_spec {σ : FnSig} (syms : List σ.Sym) (d : ℕ) (hd : 0 < d)
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → Fin d) → Fin d) :
    ∀ (k₀ k j : ℕ), k₀ ≤ k → ∀ (hk : k < syms.length), j < d ^ σ.arity syms[k] →
      evalPosAux d hd I (symOffset syms d k + j) (symOffset syms d k₀) (syms.drop k₀) =
        I syms[k] (idxToDigits d hd (σ.arity syms[k]) j) := by
  intro k₀
  have hlen_dec : ∀ m k j, syms.length - k₀ = m →
      k₀ ≤ k → ∀ (hk : k < syms.length), j < d ^ σ.arity syms[k] →
      evalPosAux d hd I (symOffset syms d k + j) (symOffset syms d k₀) (syms.drop k₀) =
        I syms[k] (idxToDigits d hd (σ.arity syms[k]) j) := by
    intro m
    induction m generalizing k₀ with
    | zero => intro k j hdif hk₀ hk _; omega
    | succ m ih =>
      intro k j hdif hk₀ hk hj
      have hk₀_lt : k₀ < syms.length := by omega
      rw [List.drop_eq_getElem_cons hk₀_lt, evalPosAux]
      have hadd := symPowSum_take_add syms d k₀ hk₀_lt
      by_cases hkeq : k = k₀
      · subst hkeq
        have hlt : symOffset syms d k + j < symOffset syms d k + d ^ σ.arity syms[k] := by omega
        simp [hlt]
      · have hlt' : k₀ + 1 ≤ k := by omega
        have hle : symOffset syms d (k₀ + 1) ≤ symOffset syms d k :=
          symOffset_mono syms d hlt'
        have hnlt : ¬ (symOffset syms d k + j < symOffset syms d k₀ + d ^ σ.arity syms[k₀]) := by
          omega
        rw [ite_eq_right hnlt, ← hadd]
        exact ih (k₀ + 1) k j (by omega) hlt' hk hj
  exact fun k j hk₀ hk => hlen_dec (syms.length - k₀) k j rfl hk₀ hk

theorem indBaseRelAux_mem_iff {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym]
    (d rRel : ℕ) (tupB : List (List ℕ)) :
    ∀ (l : List σ.Sym), l.Nodup → ∀ (k : ℕ) (t : List ℕ),
      t ∈ indBaseRelAux syms d rRel tupB k l ↔
        ∃ f ∈ l, ∃ M ∈ allTuplesRec (σ.arity f) tupB,
          t = (List.range rRel).map fun pos =>
            symOffset syms d (k + l.idxOf f) +
              tupleIdxBounded d (σ.arity f) (M.map fun row => row.getD pos 0) := by
  intro l hl
  induction l with
  | nil => intro k t; simp [indBaseRelAux]
  | cons f tl ih =>
    intro k t
    obtain ⟨hf_not_tl, htl_nd⟩ := List.nodup_cons.1 hl
    simp only [indBaseRelAux, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨M, hM, rfl⟩ | htl)
      · exact ⟨f, List.mem_cons_self, M, hM, by simp⟩
      · obtain ⟨g, hg, M, hM, rfl⟩ := (ih htl_nd (k + 1) t).1 htl
        have hgf : g ≠ f := fun h => hf_not_tl (h ▸ hg)
        exact ⟨g, List.mem_cons_of_mem f hg, M, hM, by
          simp [List.idxOf_cons_ne _ (Ne.symm hgf), Nat.add_assoc, Nat.add_comm 1]⟩
    · rintro ⟨g, hg, M, hM, rfl⟩
      rcases List.mem_cons.1 hg with rfl | htl
      · left; exact ⟨M, hM, by simp⟩
      · have hgf : g ≠ f := fun h => hf_not_tl (h ▸ htl)
        right; exact (ih htl_nd (k + 1) _).2 ⟨g, htl, M, hM, by
          simp [List.idxOf_cons_ne _ (Ne.symm hgf), Nat.add_assoc, Nat.add_comm 1]⟩

theorem evalPosAux_pin {σ : FnSig} (syms : List σ.Sym) (d : ℕ) (hd : 0 < d)
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → Fin d) → Fin d) (b : Fin d) :
    ∀ (k₀ : ℕ), k₀ ≤ syms.length →
      evalPosAux d hd I (symOffset syms d syms.length + b.1) (symOffset syms d k₀)
        (syms.drop k₀) = b := by
  intro k₀ hk₀
  have hlen : ∀ m k₀, syms.length - k₀ = m → k₀ ≤ syms.length →
      evalPosAux d hd I (symOffset syms d syms.length + b.1) (symOffset syms d k₀)
        (syms.drop k₀) = b := by
    intro m
    induction m with
    | zero =>
      intro k₀ hdiff hk₀'
      obtain rfl : k₀ = syms.length := by omega
      rw [List.drop_length, evalPosAux]
      apply Fin.ext
      simp [Nat.mod_eq_of_lt b.isLt]
    | succ m ih =>
      intro k₀ hdiff hk₀'
      have hk_lt : k₀ < syms.length := by omega
      rw [List.drop_eq_getElem_cons hk_lt, evalPosAux]
      have hadd := symPowSum_take_add syms d k₀ hk_lt
      have hle : symOffset syms d (k₀ + 1) ≤ symOffset syms d syms.length :=
        symOffset_mono syms d hk_lt
      have hnlt : ¬ (symOffset syms d syms.length + b.1 <
          symOffset syms d k₀ + d ^ σ.arity syms[k₀]) := by omega
      rw [ite_eq_right hnlt, ← hadd]
      exact ih (k₀ + 1) (by omega) hk_lt
  exact hlen (syms.length - k₀) k₀ rfl hk₀

theorem indEqTuples_mem_iff {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym]
    (d : ℕ) : ∀ (ids : List (Identity σ)) (t : List ℕ),
      t ∈ indEqTuples syms d ids ↔
        ∃ e ∈ ids, ∃ env ∈ enumAssignments d (max (termVarBound e.1) (termVarBound e.2)),
          t = [termVertex syms d env e.1, termVertex syms d env e.2] := by
  intro ids
  induction ids with
  | nil => intro t; simp [indEqTuples]
  | cons e rest ih =>
    intro t
    simp only [indEqTuples, List.mem_append, List.mem_map, ih, List.mem_cons]
    constructor
    · rintro (⟨env, henv, rfl⟩ | ⟨e', he', env, henv, rfl⟩)
      · exact ⟨e, Or.inl rfl, env, henv, rfl⟩
      · exact ⟨e', Or.inr he', env, henv, rfl⟩
    · rintro ⟨e', rfl | he', env, henv, rfl⟩
      · left; exact ⟨env, henv, rfl⟩
      · right; exact ⟨e', he', env, henv, rfl⟩

theorem indDiagAux_mem_iff {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym]
    (d b : ℕ) : ∀ (l : List σ.Sym), l.Nodup → ∀ (k : ℕ) (t : List ℕ),
      t ∈ indDiagAux syms d b k l ↔
        ∃ f ∈ l, t = [symOffset syms d (k + l.idxOf f) +
          tupleIdxBounded d (σ.arity f) (List.replicate (σ.arity f) b)] := by
  intro l hl
  induction l with
  | nil => intro k t; simp [indDiagAux]
  | cons f tl ih =>
    intro k t
    obtain ⟨hf_not_tl, htl_nd⟩ := List.nodup_cons.1 hl
    simp only [indDiagAux, List.mem_cons]
    constructor
    · rintro (rfl | htl)
      · exact ⟨f, Or.inl rfl, by simp⟩
      · obtain ⟨g, hg, rfl⟩ := (ih htl_nd (k + 1) t).1 htl
        have hgf : g ≠ f := fun h => hf_not_tl (h ▸ hg)
        exact ⟨g, Or.inr hg, by
          simp [List.idxOf_cons_ne _ (Ne.symm hgf), Nat.add_assoc, Nat.add_comm 1]⟩
    · rintro ⟨g, rfl | htl, rfl⟩
      · left; simp
      · have hgf : g ≠ f := fun h => hf_not_tl (h ▸ htl)
        right; exact (ih htl_nd (k + 1) _).2 ⟨g, htl, by
          simp [List.idxOf_cons_ne _ (Ne.symm hgf), Nat.add_assoc, Nat.add_comm 1]⟩

theorem symOffset_add_lt {σ : FnSig} {syms : List σ.Sym}
    (hsyms : ∀ f, f ∈ syms) [DecidableEq σ.Sym] {d j : ℕ} (f : σ.Sym) (hj : j < d ^ σ.arity f) :
    symOffset syms d (syms.idxOf f) + j < symOffset syms d syms.length := by
  have hk : syms.idxOf f < syms.length := List.idxOf_lt_length_iff.2 (hsyms f)
  have hadd := symPowSum_take_add syms d (syms.idxOf f) hk
  have hsym : syms[syms.idxOf f] = f := List.getElem_idxOf hk
  have hle : symOffset syms d (syms.idxOf f + 1) ≤ symOffset syms d syms.length :=
    symOffset_mono syms d hk
  rw [hadd, hsym] at hle
  omega

theorem termVertex_lt {σ : FnSig} {syms : List σ.Sym}
    (hsyms : ∀ f, f ∈ syms) [DecidableEq σ.Sym] {d : ℕ} (hd : 0 < d) (env : List ℕ)
    {t : Term σ} (ht : t.IsLinear) :
    termVertex syms d env t < symOffset syms d syms.length + d := by
  cases t with
  | var v =>
    simp only [termVertex]
    have hm := Nat.mod_lt (env.getD v 0) hd
    omega
  | app f args =>
    simp only [termVertex]
    have hj : tupleIdxBounded d (σ.arity f) (List.ofFn fun i => (env.getD (args i).varIdx 0) % d) <
        d ^ σ.arity f := by
      apply tupleIdxBounded_lt hd
      intro i
      simp [Nat.mod_lt _ hd]
    have hlt := symOffset_add_lt hsyms f hj
    omega

theorem indicatorWithPins_sameSignature {σ : FnSig} (syms : List σ.Sym) [DecidableEq σ.Sym]
    (ids : List (Identity σ)) (B : RelStructure) (assigned : List ℕ) :
    (indicatorWithPins syms ids B assigned).SameSignature (expandStruct B) := by
  simp only [RelStructure.sameSignature_iff, RelStructure.signature_eq_map, indicatorWithPins,
    expandStruct, List.map_append, List.map_map, Function.comp_def]
  rfl

theorem allTuplesRec_mem {r : ℕ} {L : List (List ℕ)} {M : List (List ℕ)}
    (hM : M ∈ allTuplesRec r L) : M.length = r ∧ ∀ row ∈ M, row ∈ L := by
  induction r generalizing M with
  | zero =>
    simp only [allTuplesRec_zero, List.mem_singleton] at hM
    subst hM; simp
  | succ r ih =>
    simp only [allTuplesRec_succ, List.mem_flatMap, List.mem_map] at hM
    obtain ⟨row, hrow, rest, hrest, rfl⟩ := hM
    obtain ⟨hlen, hmem⟩ := ih hrest
    refine ⟨by simp [hlen], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hrow
    · exact hmem x hx

theorem mem_allTuplesRec {r : ℕ} {L : List (List ℕ)} {rows : Fin r → List ℕ}
    (hrows : ∀ j, rows j ∈ L) : List.ofFn rows ∈ allTuplesRec r L := by
  induction r with
  | zero => simp [allTuplesRec_zero, List.ofFn_zero]
  | succ r ih =>
    simp only [allTuplesRec_succ, List.ofFn_succ, List.mem_flatMap, List.mem_map]
    exact ⟨rows 0, hrows 0, List.ofFn fun j => rows j.succ,
      ih (fun j => hrows j.succ), rfl⟩

theorem indicatorWithPins_wellFormed {σ : FnSig} {syms : List σ.Sym}
    {ids : List (Identity σ)} (hsyms : ∀ f, f ∈ syms) [DecidableEq σ.Sym] (hnd : syms.Nodup)
    (hids_lin : ∀ e ∈ ids, e.1.IsLinear ∧ e.2.IsLinear)
    {B : RelStructure} (hBwf : B.WellFormed) (hpos : 0 < B.card)
    {assigned : List ℕ} (hlen : assigned.length ≤ symOffset syms B.card syms.length) :
    (indicatorWithPins syms ids B assigned).WellFormed := by
  intro p hp t ht
  simp only [indicatorWithPins, List.mem_append, List.mem_map, List.mem_singleton,
    List.mem_range] at hp
  rcases hp with (⟨r, hr, rfl⟩ | rfl) | ⟨b, hb, rfl⟩
  · rw [indBaseRelAux_mem_iff syms B.card r.1 r.2 syms hnd 0 t] at ht
    obtain ⟨f, _, M, hM, rfl⟩ := ht
    obtain ⟨hMlen, hMmem⟩ := allTuplesRec_mem hM
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨pos, hpos_lt, rfl⟩ := hx
    have hj : tupleIdxBounded B.card (σ.arity f) (M.map fun row => row.getD pos 0) <
        B.card ^ σ.arity f := by
      apply tupleIdxBounded_lt hpos
      intro i
      have hi : i.1 < M.length := by rw [hMlen]; exact i.isLt
      have hget : (M.map fun row => row.getD pos 0).getD i.1 0 = M[i.1].getD pos 0 := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hget]
      obtain ⟨hrow_len, hrow_bd⟩ := hBwf r hr M[i.1] (hMmem _ (List.getElem_mem hi))
      have hpos_row : pos < M[i.1].length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos_row, Option.getD_some]
      exact hrow_bd _ (List.getElem_mem hpos_row)
    have hlt := symOffset_add_lt hsyms f hj
    dsimp only [indicatorWithPins]; rw [Nat.zero_add] at *; omega
  · rw [indEqTuples_mem_iff syms B.card ids t] at ht
    obtain ⟨e, he, env, _, rfl⟩ := ht
    obtain ⟨he1, he2⟩ := hids_lin e he
    refine ⟨rfl, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact termVertex_lt hsyms hpos env he1
    · exact termVertex_lt hsyms hpos env he2
  · simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | rfl) | ht
    · rw [indDiagAux_mem_iff syms B.card b syms hnd 0 t] at ht
      obtain ⟨f, _, rfl⟩ := ht
      refine ⟨rfl, fun x hx => ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx
      have hj : tupleIdxBounded B.card (σ.arity f) (List.replicate (σ.arity f) b) <
          B.card ^ σ.arity f := by
        apply tupleIdxBounded_lt hpos
        intro i
        simp [List.getD_eq_getElem?_getD, hb]
      have hlt := symOffset_add_lt hsyms f hj
      dsimp only [indicatorWithPins]; rw [Nat.zero_add] at *; omega
    · refine ⟨rfl, fun x hx => ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx; dsimp only [indicatorWithPins]; omega
    · simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at ht
      obtain ⟨pos, ⟨hpos_len, _⟩, rfl⟩ := ht
      refine ⟨rfl, fun x hx => ?_⟩
      simp only [List.mem_singleton] at hx
      subst hx; dsimp only [indicatorWithPins]; omega

theorem sliceTablesAux_len {σ : FnSig} (syms : List σ.Sym) (d : ℕ) (vals : List ℕ) :
    ∀ (l : List σ.Sym) (k : ℕ), (sliceTablesAux syms d vals k l).length = l.length
  | [], _ => rfl
  | _ :: tl, k => by simp [sliceTablesAux, sliceTablesAux_len syms d vals tl (k + 1)]

theorem sliceTablesAux_getD {σ : FnSig} (syms : List σ.Sym) (d : ℕ) (vals : List ℕ) :
    ∀ (k₀ j : ℕ), k₀ ≤ syms.length → ∀ (hj : j < syms.length - k₀),
      (sliceTablesAux syms d vals k₀ (syms.drop k₀)).getD j [] =
        (vals.drop (symOffset syms d (k₀ + j))).take (d ^ σ.arity syms[k₀ + j]) := by
  intro k₀ j hk₀ hj
  induction j generalizing k₀ with
  | zero =>
    have hlt : k₀ < syms.length := by omega
    rw [List.drop_eq_getElem_cons hlt, sliceTablesAux]
    simp [List.getD_eq_getElem?_getD]
  | succ j ih =>
    have hlt : k₀ < syms.length := by omega
    rw [List.drop_eq_getElem_cons hlt, sliceTablesAux]
    have h1 := ih (k₀ + 1) (by omega) (by omega)
    simpa [List.getD_eq_getElem?_getD, Nat.add_assoc, Nat.add_comm 1 j] using h1

private theorem term_eval_evalPosAux {σ : FnSig} [DecidableEq σ.Sym] {syms : List σ.Sym}
    (hsyms : ∀ f, f ∈ syms) (_hnd : syms.Nodup) {d : ℕ} (hd : 0 < d)
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → Fin d) → Fin d) (env : List ℕ)
    {t : Term σ} (ht : t.IsLinear) :
    evalPosAux d hd I (termVertex syms d env t) 0 syms =
      t.eval I (fun v => ⟨env.getD v 0 % d, Nat.mod_lt _ hd⟩) := by
  cases t with
  | var v =>
    simpa [termVertex, Term.eval_var, symOffset, symPowSum] using
      evalPosAux_pin syms d hd I ⟨env.getD v 0 % d, Nat.mod_lt _ hd⟩ 0 (Nat.zero_le _)
  | app f args =>
    have hf_lt : syms.idxOf f < syms.length := List.idxOf_lt_length_iff.2 (hsyms f)
    have hsym : syms[syms.idxOf f] = f := List.getElem_idxOf hf_lt
    have hj : tupleIdxBounded d (σ.arity f) (List.ofFn fun i => (env.getD (args i).varIdx 0) % d) <
        d ^ σ.arity syms[syms.idxOf f] := by
      rw [hsym]
      apply tupleIdxBounded_lt hd
      intro i; simp [Nat.mod_lt _ hd]
    have hev := evalPosAux_spec syms d hd I 0 (syms.idxOf f) _ (Nat.zero_le _) hf_lt hj
    simp only [List.drop_zero] at hev
    rw [show symOffset syms d 0 = 0 by simp [symOffset, symPowSum]] at hev
    change evalPosAux d hd I (symOffset syms d (syms.idxOf f) +
        tupleIdxBounded d (σ.arity f) (List.ofFn fun i => env.getD (args i).varIdx 0 % d))
        0 syms = _
    rw [hev]
    have hspec : ∀ (g : σ.Sym) (hg : g = f),
        I g (idxToDigits d hd (σ.arity g)
          (tupleIdxBounded d (σ.arity f) (List.ofFn fun i => env.getD (args i).varIdx 0 % d))) =
        (Term.app f args).eval I (fun v => ⟨env.getD v 0 % d, Nat.mod_lt _ hd⟩) := by
      rintro g rfl
      simp only [Term.eval_app]
      congr 1
      have harg : (fun i : Fin (σ.arity g) =>
          ((⟨env.getD (args i).varIdx 0 % d, Nat.mod_lt _ hd⟩ : Fin d) : ℕ)) =
          fun i => env.getD (args i).varIdx 0 % d := by
        funext i; rfl
      have hdig := idxToDigits_tupleIdxBounded d hd (σ.arity g)
        (fun i => (⟨env.getD (args i).varIdx 0 % d, Nat.mod_lt _ hd⟩ : Fin d))
      rw [hdig]
      funext i
      rcases ht with hfalse | h1
      · cases hfalse
      have hi_var := Term.eq_var_of_isVar (h1 i)
      conv_rhs => rw [hi_var]
      rfl
    exact hspec syms[syms.idxOf f] hsym

theorem homomorphism_indicatorWithPins_of_ids {σ : FnSig}
    {syms : List σ.Sym} {ids : List (Identity σ)}
    (hsyms : ∀ f, f ∈ syms) [DecidableEq σ.Sym] (hnd : syms.Nodup)
    (hids_lin : ∀ e ∈ ids, e.1.IsLinear ∧ e.2.IsLinear)
    {B : RelStructure} (hBwf : B.WellFormed) (hpos : 0 < B.card)
    {assigned : List ℕ} (_hlen : assigned.length ≤ symOffset syms B.card syms.length)
    (I : ∀ f : σ.Sym, (Fin (σ.arity f) → Fin B.card) → Fin B.card)
    (hpoly : ∀ f, B.IsPoly (I f))
    (hidemp : ∀ (f : σ.Sym) (x : Fin B.card), I f (fun _ => x) = x)
    (hidsI : ∀ e ∈ ids, ∀ α : ℕ → Fin B.card, e.1.eval I α = e.2.eval I α)
    (hagree : ∀ pos, pos < assigned.length →
      assigned.getD pos 0 = (evalPosAux B.card hpos I pos 0 syms).1) :
    (indicatorWithPins syms ids B assigned).HasHomomorphism (expandStruct B) := by
  let hfun : Fin (indicatorWithPins syms ids B assigned).card → Fin (expandStruct B).card :=
    fun v => evalPosAux B.card hpos I v.1 0 syms
  refine ⟨hfun, by simp [indicatorWithPins, expandStruct], fun r hrI hrE => ?_⟩
  by_cases hrB : r < B.rels.length
  · have hgetI : (indicatorWithPins syms ids B assigned).rels[r] =
        (B.rels[r].1, indBaseRelAux syms B.card B.rels[r].1 B.rels[r].2 0 syms) := by
      simp only [indicatorWithPins, List.append_assoc]
      rw [List.getElem_append_left (by simpa using hrB)]
      simp
    have hgetE : (expandStruct B).rels[r] = B.rels[r] := by
      simp only [expandStruct, List.append_assoc]
      exact List.getElem_append_left hrB
    have hfstI : (indicatorWithPins syms ids B assigned).rels[r].1 = B.rels[r].1 := by
      rw [hgetI]
    have hfstE : (expandStruct B).rels[r].1 = B.rels[r].1 := congrArg Prod.fst hgetE
    have hsndI : (indicatorWithPins syms ids B assigned).rels[r].2 =
        indBaseRelAux syms B.card B.rels[r].1 B.rels[r].2 0 syms := by
      rw [hgetI]
    have hsndE : (expandStruct B).rels[r].2 = B.rels[r].2 := congrArg Prod.snd hgetE
    refine ⟨hfstI.trans hfstE.symm, fun t ht => ?_⟩
    rw [hsndI, indBaseRelAux_mem_iff syms B.card B.rels[r].1 B.rels[r].2 syms hnd 0] at ht
    obtain ⟨f, _, M, hM, hteq⟩ := ht
    obtain ⟨hMlen, hMmem⟩ := allTuplesRec_mem hM
    let a : Fin (σ.arity f) → Fin B.rels[r].1 → Fin B.card := fun q pos =>
      ⟨M[q.1].getD pos.1 0, (hBwf B.rels[r] (List.getElem_mem hrB) M[q.1]
        (hMmem _ (List.getElem_mem (by rw [hMlen]; exact q.isLt)))).2 _
        (by
          have hql := (hBwf B.rels[r] (List.getElem_mem hrB) M[q.1]
            (hMmem _ (List.getElem_mem (by rw [hMlen]; exact q.isLt)))).1
          simp [List.getD_eq_getElem?_getD, hql, pos.isLt])⟩
    have ha_mem : ∀ q : Fin (σ.arity f), a q ∈ B.relSet ⟨r, hrB⟩ := fun q => by
      have hql := (hBwf B.rels[r] (List.getElem_mem hrB) M[q.1]
        (hMmem _ (List.getElem_mem (by rw [hMlen]; exact q.isLt)))).1
      have hof : List.ofFn (fun pos : Fin B.rels[r].1 => (a q pos).1) = M[q.1] := by
        apply List.ext_getElem (by simp [hql])
        intro pos hp1 hp2
        simp [a, List.getD_eq_getElem?_getD, hp2]
      change (List.ofFn fun pos : Fin B.rels[r].1 => (a q pos).1) ∈ B.rels[r].2
      rw [hof]
      exact hMmem _ (List.getElem_mem (by rw [hMlen]; exact q.isLt))
    have hpoly_app := hpoly f ⟨r, hrB⟩ a ha_mem
    change (List.ofFn _) ∈ B.rels[r].2 at hpoly_app
    rw [hsndE]
    convert hpoly_app using 1
    apply List.ext_getElem (by simp [hfstI])
    intro pos hp1 hp2
    have hpos_B : pos < B.rels[r].1 := by simpa using hp2
    have ht_pos : (t ⟨pos, by simpa [hfstI] using hpos_B⟩).1 =
        symOffset syms B.card (syms.idxOf f) +
          tupleIdxBounded B.card (σ.arity f) (M.map fun row => row.getD pos 0) := by
      have hget : (List.ofFn fun i => (t i).1).getD pos 0 =
          (t ⟨pos, by simpa [hfstI] using hpos_B⟩).1 := by
        simp [List.getD_eq_getElem?_getD, hfstI, hpos_B]
      rw [← hget, hteq]
      simp [List.getD_eq_getElem?_getD, hpos_B]
    have hfk : syms.idxOf f < syms.length := List.idxOf_lt_length_iff.2 (hsyms f)
    have hsym : syms[syms.idxOf f] = f := List.getElem_idxOf hfk
    have hj : tupleIdxBounded B.card (σ.arity f) (M.map fun row => row.getD pos 0) <
        B.card ^ σ.arity syms[syms.idxOf f] := by
      rw [hsym]
      apply tupleIdxBounded_lt hpos
      intro i
      have hi : i.1 < M.length := by rw [hMlen]; exact i.isLt
      have hql := (hBwf B.rels[r] (List.getElem_mem hrB) M[i.1]
        (hMmem _ (List.getElem_mem hi))).1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
        List.getElem?_eq_getElem (by omega : pos < M[i.1].length)]
      exact (hBwf B.rels[r] (List.getElem_mem hrB) M[i.1]
        (hMmem _ (List.getElem_mem hi))).2 _ (List.getElem_mem (by omega))
    have heval := evalPosAux_spec syms B.card hpos I 0 (syms.idxOf f) _ (Nat.zero_le _) hfk hj
    simp only [List.drop_zero] at heval
    rw [show symOffset syms B.card 0 = 0 by simp [symOffset, symPowSum]] at heval
    have hfun_eq : (hfun (t ⟨pos, by simpa [hfstI] using hpos_B⟩)).1 =
        (I f (fun q => a q ⟨pos, hpos_B⟩)).1 := by
      dsimp only [hfun]
      change (evalPosAux B.card hpos I (t ⟨pos, by simpa [hfstI] using hpos_B⟩).1 0 syms).1 = _
      rw [ht_pos]
      rw [heval]
      have hspec : ∀ (g : σ.Sym) (hg : g = f),
          (I g (idxToDigits B.card hpos (σ.arity g)
            (tupleIdxBounded B.card (σ.arity f) (M.map fun row => row.getD pos 0)))).1 =
          (I f (fun q => a q ⟨pos, hpos_B⟩)).1 := by
        rintro g rfl
        have hlist : (List.ofFn fun q : Fin (σ.arity g) => (a q ⟨pos, hpos_B⟩).1) =
            M.map fun row => row.getD pos 0 := by
          apply List.ext_getElem (by simp [hMlen])
          intro q hq1 hq2
          simp [a]
        rw [← hlist, idxToDigits_tupleIdxBounded B.card hpos (σ.arity g)
          (fun q => a q ⟨pos, hpos_B⟩)]
      exact hspec syms[syms.idxOf f] hsym
    simpa [hfstI] using hfun_eq
  · by_cases hrEq : r = B.rels.length
    · have hgetI : (indicatorWithPins syms ids B assigned).rels[r] =
          (2, indEqTuples syms B.card ids) := by
        simp only [indicatorWithPins, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega)]
        simp [hrEq]
      have hgetE : (expandStruct B).rels[r] = (2, (List.range B.card).map fun b => [b, b]) := by
        simp only [expandStruct, List.append_assoc]
        rw [List.getElem_append_right (Nat.le_of_not_lt hrB)]
        simp [hrEq]
      have hfstI : (indicatorWithPins syms ids B assigned).rels[r].1 = 2 :=
        congrArg Prod.fst hgetI
      have hfstE : (expandStruct B).rels[r].1 = 2 := congrArg Prod.fst hgetE
      have hsndI : (indicatorWithPins syms ids B assigned).rels[r].2 =
          indEqTuples syms B.card ids := congrArg Prod.snd hgetI
      have hsndE : (expandStruct B).rels[r].2 =
          (List.range B.card).map fun b => [b, b] := congrArg Prod.snd hgetE
      refine ⟨hfstI.trans hfstE.symm, fun t ht => ?_⟩
      rw [hsndI, indEqTuples_mem_iff] at ht
      obtain ⟨e, he, env, _, hteq⟩ := ht
      obtain ⟨he1, he2⟩ := hids_lin e he
      have ht0 := ofFn_val hteq 0 (by rw [hfstI]; omega)
      have ht1 := ofFn_val hteq 1 (by rw [hfstI]; omega)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at ht0 ht1
      have hv0 : hfun (t ⟨0, by rw [hfstI]; omega⟩) =
          e.1.eval I (fun v => ⟨env.getD v 0 % B.card, Nat.mod_lt _ hpos⟩) := by
        dsimp only [hfun]; rw [ht0]
        exact term_eval_evalPosAux hsyms hnd hpos I env he1
      have hv1 : hfun (t ⟨1, by rw [hfstI]; omega⟩) =
          e.2.eval I (fun v => ⟨env.getD v 0 % B.card, Nat.mod_lt _ hpos⟩) := by
        dsimp only [hfun]; rw [ht1]
        exact term_eval_evalPosAux hsyms hnd hpos I env he2
      have hveq : (hfun (t ⟨0, by rw [hfstI]; omega⟩)).1 =
          (hfun (t ⟨1, by rw [hfstI]; omega⟩)).1 :=
        congrArg Fin.val (by rw [hv0, hv1]; exact hidsI e he _)
      rw [hsndE]
      simp only [List.mem_map, List.mem_range]
      refine ⟨(hfun (t ⟨0, by rw [hfstI]; omega⟩)).1,
        (hfun (t ⟨0, by rw [hfstI]; omega⟩)).isLt, ?_⟩
      apply List.ext_getElem (by simp [hfstI])
      intro m hm1 hm2
      rcases m with _ | _ | m'
      · simp only [List.getElem_ofFn, List.getElem_cons_zero]
      · simp only [List.getElem_ofFn, List.getElem_cons_succ, List.getElem_cons_zero]
        exact hveq
      · simp [hfstI] at hm2
    · have hrlt : r < B.rels.length + 1 + B.card := by
        simp only [indicatorWithPins, List.length_append, List.length_map, List.length_cons,
          List.length_nil, List.length_range] at hrI
        omega
      have hrGt : B.rels.length + 1 ≤ r := by omega
      let b : ℕ := r - (B.rels.length + 1)
      have hb_lt : b < B.card := by dsimp only [b]; omega
      let diag := indDiagAux syms B.card b 0 syms
      let pin := [symOffset syms B.card syms.length + b]
      let assg := ((List.range assigned.length).filter fun pos =>
        assigned.getD pos 0 == b).map fun pos => [pos]
      have hgetI : (indicatorWithPins syms ids B assigned).rels[r] =
          (1, diag ++ [pin] ++ assg) := by
        simp only [indicatorWithPins]
        have hlen1 : ((List.map (fun p : ℕ × List (List ℕ) =>
              (p.1, indBaseRelAux syms B.card p.1 p.2 0 syms)) B.rels) ++
            [(2, indEqTuples syms B.card ids)]).length = B.rels.length + 1 := by simp
        rw [List.getElem_append_right (by simpa [hlen1] using hrGt)]
        simp [b, diag, pin, assg]
      have hgetE : (expandStruct B).rels[r] = (1, [[b]]) := by
        simp only [expandStruct]
        have hlen1 : (B.rels ++ [(2, (List.range B.card).map fun x => [x, x])]).length =
            B.rels.length + 1 := by simp
        rw [List.getElem_append_right (by simpa [hlen1] using hrGt)]
        simp [b]
      have hfstI : (indicatorWithPins syms ids B assigned).rels[r].1 = 1 :=
        congrArg Prod.fst hgetI
      have hfstE : (expandStruct B).rels[r].1 = 1 := congrArg Prod.fst hgetE
      have hsndI : (indicatorWithPins syms ids B assigned).rels[r].2 =
          diag ++ [pin] ++ assg := congrArg Prod.snd hgetI
      have hsndE : (expandStruct B).rels[r].2 = [[b]] := congrArg Prod.snd hgetE
      have h0_lt : 0 < (indicatorWithPins syms ids B assigned).rels[r].1 := by
        rw [hfstI]; exact Nat.zero_lt_one
      refine ⟨hfstI.trans hfstE.symm, fun t ht => ?_⟩
      rw [hsndI] at ht
      have hres : (hfun (t ⟨0, h0_lt⟩)).1 = b := by
        dsimp only [hfun]
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with (ht | ht) | ht
        · rw [indDiagAux_mem_iff syms B.card b syms hnd 0] at ht
          obtain ⟨f, hf, hteq⟩ := ht
          have hval := ofFn_val hteq 0 h0_lt
          simp only [List.getD_cons_zero] at hval
          have hfk : syms.idxOf f < syms.length := List.idxOf_lt_length_iff.2 (hsyms f)
          have hsym : syms[syms.idxOf f] = f := List.getElem_idxOf hfk
          have hj : tupleIdxBounded B.card (σ.arity f) (List.replicate (σ.arity f) b) <
              B.card ^ σ.arity syms[syms.idxOf f] := by
            rw [hsym]
            apply tupleIdxBounded_lt hpos
            intro i; simp [List.getD_eq_getElem?_getD, hb_lt]
          have hev := evalPosAux_spec syms B.card hpos I 0 (syms.idxOf f) _ (Nat.zero_le _) hfk hj
          simp only [List.drop_zero] at hev
          rw [show symOffset syms B.card 0 = 0 by simp [symOffset, symPowSum]] at hev
          rw [hval]
          change (evalPosAux B.card hpos I (symOffset syms B.card (0 + syms.idxOf f) +
            tupleIdxBounded B.card (σ.arity f) (List.replicate (σ.arity f) b)) 0 syms).1 = b
          rw [Nat.zero_add, hev]
          have hspec : ∀ (g : σ.Sym) (hg : g = f),
              (I g (idxToDigits B.card hpos (σ.arity g)
                (tupleIdxBounded B.card (σ.arity f) (List.replicate (σ.arity f) b)))).1 = b := by
            rintro g rfl
            have hlist : (List.ofFn fun _ : Fin (σ.arity g) =>
                ((⟨b, hb_lt⟩ : Fin B.card) : ℕ)) = List.replicate (σ.arity g) b := by
              apply List.ext_getElem <;> simp
            rw [← hlist, idxToDigits_tupleIdxBounded B.card hpos (σ.arity g)
              (fun _ => ⟨b, hb_lt⟩), hidemp g]
          exact hspec syms[syms.idxOf f] hsym
        · have hval := ofFn_val ht 0 h0_lt
          simp only [pin, List.getD_cons_zero] at hval
          rw [hval]
          exact congrArg Fin.val (evalPosAux_pin syms B.card hpos I ⟨b, hb_lt⟩ 0 (Nat.zero_le _))
        · simp only [assg, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at ht
          obtain ⟨pos, ⟨hpos_len, hpos_b⟩, hteq⟩ := ht
          have hval := ofFn_val hteq.symm 0 h0_lt
          simp only [List.getD_cons_zero] at hval
          rw [hval, ← hagree pos hpos_len, hpos_b]
      rw [hsndE, List.mem_singleton]
      apply List.ext_getElem (by simp [hfstI])
      intro m hm1 hm2
      rcases m with _ | m'
      · simp only [List.getElem_ofFn, List.getElem_singleton]
        have h0_eq : (⟨0, h0_lt⟩ : Fin (indicatorWithPins syms ids B assigned).rels[r].1) =
            ⟨0, by simp [hfstI]⟩ := Fin.ext rfl
        rw [← h0_eq]
        exact hres
      · simp at hm2
where
  ofFn_val {n : ℕ} {f : Fin n → ℕ} {l : List ℕ} (h : List.ofFn f = l) (m : ℕ) (hm : m < n) :
      f ⟨m, hm⟩ = l.getD m 0 := by
    have h1 := congrArg (·.getD m 0) h
    have h2 : (List.ofFn f).getD m 0 = f ⟨m, hm⟩ := by simp [List.getD_eq_getElem?_getD, hm]
    exact h2.symm.trans h1

end Papers.lipics_icalp_2026_169
