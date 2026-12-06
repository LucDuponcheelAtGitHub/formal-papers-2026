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

public import Papers.lipics_icalp_2026_169.Indicator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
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

private theorem ofFn_val_csp {n : ℕ} {f : Fin n → ℕ} {l : List ℕ}
    (h : List.ofFn f = l) (m : ℕ) (hm : m < n) : f ⟨m, hm⟩ = l.getD m 0 := by
  have h1 := congrArg (·.getD m 0) h
  have h2 : (List.ofFn f).getD m 0 = f ⟨m, hm⟩ := by simp [List.getD_eq_getElem?_getD, hm]
  exact h2.symm.trans h1

theorem opWitness_of_indicatorWithPins_hom {σ : FnSig}
    {S₂ : IdSet σ} {syms : List σ.Sym} {ids : List (Identity σ)}
    (hsyms : ∀ f, f ∈ syms) [DecidableEq σ.Sym] (hnd : syms.Nodup) (hids : ∀ e, e ∈ S₂ ↔ e ∈ ids)
    (hids_lin : ∀ e ∈ ids, e.1.IsLinear ∧ e.2.IsLinear)
    {B : RelStructure} (hBwf : B.WellFormed) (hpos : 0 < B.card)
    {assigned : List ℕ} (hlen : assigned.length = symOffset syms B.card syms.length)
    (hassign : ∀ pos < assigned.length, assigned.getD pos 0 < B.card)
    {h : Fin (indicatorWithPins syms ids B assigned).card → Fin (expandStruct B).card}
    (hhom : (indicatorWithPins syms ids B assigned).IsHomomorphism (expandStruct B) h) :
    OpWitness S₂ syms B (sliceTablesAux syms B.card assigned 0 syms) := by
  let N := symOffset syms B.card syms.length
  let tables := sliceTablesAux syms B.card assigned 0 syms
  have hcardE : (expandStruct B).card = B.card := rfl
  have hcardI : (indicatorWithPins syms ids B assigned).card = N + B.card := rfl
  have hconst_hit (b : ℕ) (hb : b < B.card) (v : Fin (indicatorWithPins syms ids B assigned).card)
      (hv : [v.1] ∈ ((indicatorWithPins syms ids B assigned).rels[B.rels.length + 1 + b]'(by
        simp only [indicatorWithPins_rels, List.length_append, List.length_map, List.length_cons,
          List.length_nil, List.length_range]; omega)).2) :
      (h v).1 = b := by
    have hr : B.rels.length + 1 + b < (indicatorWithPins syms ids B assigned).rels.length := by
      simp only [indicatorWithPins_rels, List.length_append, List.length_map, List.length_cons,
        List.length_nil, List.length_range]; omega
    have hgetI :
        ((indicatorWithPins syms ids B assigned).rels[B.rels.length + 1 + b]'hr).1 = 1 := by
      simp only [indicatorWithPins_rels]
      have hlen1 : ((List.map (fun p : ℕ × List (List ℕ) =>
            (p.1, indBaseRelAux syms B.card p.1 p.2 0 syms)) B.rels) ++
          [(2, indEqTuples syms B.card ids)]).length = B.rels.length + 1 := by simp
      rw [List.getElem_append_right (by rw [hlen1]; omega)]
      simp [hlen1]
    have hgetE : (expandStruct B).rels[B.rels.length + 1 + b]'(by
        simp only [expandStruct_rels, List.length_append, List.length_cons, List.length_nil,
          List.length_map, List.length_range]; omega) = (1, [[b]]) := by
      simp only [expandStruct_rels]
      have hlen1 : (B.rels ++ [(2, (List.range B.card).map fun x => [x, x])]).length =
          B.rels.length + 1 := by simp
      rw [List.getElem_append_right (by rw [hlen1]; omega)]
      simp [hlen1]
    have h0 : 0 < ((indicatorWithPins syms ids B assigned).rels[B.rels.length + 1 + b]'hr).1 := by
      rw [hgetI]; exact Nat.zero_lt_one
    have ha : List.ofFn (fun _ : Fin ((indicatorWithPins syms ids B assigned).rels[
        B.rels.length + 1 + b]'hr).1 => v.1) ∈
        ((indicatorWithPins syms ids B assigned).rels[B.rels.length + 1 + b]'hr).2 := by
      rwa [show (List.ofFn fun _ : Fin ((indicatorWithPins syms ids B assigned).rels[
        B.rels.length + 1 + b]'hr).1 => v.1) = [v.1] by
        apply List.ext_getElem (by simp [hgetI])
        intro m hm1 hm2; rcases m with _ | m' <;> simp at hm2 ⊢]
    have hp := (hhom.2 (B.rels.length + 1 + b) hr (by
      simp only [expandStruct_rels, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_range]; omega)).2 (fun _ => v) ha
    rw [congrArg Prod.snd hgetE, List.mem_singleton] at hp
    have h0v := congrArg (·.getD 0 0) hp
    simpa [List.getD_eq_getElem?_getD, hgetI] using h0v
  have hpos_eq (pos : ℕ) (hpos_lt : pos < assigned.length) :
      (h ⟨pos, by rw [hcardI]; omega⟩).1 = assigned.getD pos 0 := by
    let b := assigned.getD pos 0
    have hb : b < B.card := hassign pos hpos_lt
    apply hconst_hit b hb
    simp only [indicatorWithPins_rels]
    have hlen1 : ((List.map (fun p : ℕ × List (List ℕ) =>
          (p.1, indBaseRelAux syms B.card p.1 p.2 0 syms)) B.rels) ++
        [(2, indEqTuples syms B.card ids)]).length = B.rels.length + 1 := by simp
    rw [List.getElem_append_right (by rw [hlen1]; omega)]
    simp only [hlen1, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range]
    simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq]
    right; refine ⟨pos, ⟨hpos_lt, ?_⟩, rfl⟩
    simp [List.getD_eq_getElem?_getD, b]
  have hpin_eq (b : ℕ) (hb : b < B.card) :
      (h ⟨N + b, by rw [hcardI]; omega⟩).1 = b := by
    apply hconst_hit b hb
    simp only [indicatorWithPins_rels]
    have hlen1 : ((List.map (fun p : ℕ × List (List ℕ) =>
          (p.1, indBaseRelAux syms B.card p.1 p.2 0 syms)) B.rels) ++
        [(2, indEqTuples syms B.card ids)]).length = B.rels.length + 1 := by simp
    rw [List.getElem_append_right (by rw [hlen1]; omega)]
    simp [hlen1, N]
  have htlen : tables.length = syms.length := sliceTablesAux_len syms B.card assigned syms 0
  have htbl_shape (k : Fin syms.length) :
      (tables.getD k.1 []).length = B.card ^ (σ.arity syms[k.1]) ∧
      ∀ x ∈ tables.getD k.1 [], x < B.card := by
    have hget := sliceTablesAux_getD syms B.card assigned 0 k.1 (Nat.zero_le _) (by simp)
    simp only [List.drop_zero, Nat.zero_add] at hget
    change tables.getD k.1 [] = _ at hget
    rw [hget]
    have hadd := symPowSum_take_add syms B.card k.1 k.isLt
    have hle : symOffset syms B.card (k.1 + 1) ≤ N := symOffset_mono syms B.card k.isLt
    refine ⟨by simp; omega, fun x hx => ?_⟩
    have hx' := List.mem_of_mem_drop (List.mem_of_mem_take hx)
    obtain ⟨pos, hp, hpe⟩ := List.mem_iff_getElem.1 hx'
    rw [← hpe]
    simpa [List.getD_eq_getElem?_getD, hp] using hassign pos hp
  have htbl_dec (f : σ.Sym) (a : Fin (σ.arity f) → Fin B.card) :
      (decodeOpTable B.card (σ.arity f) hpos (tables.getD (syms.idxOf f) []) a).1 =
        (h ⟨symOffset syms B.card (syms.idxOf f) +
          tupleIdxBounded B.card (σ.arity f) (List.ofFn fun i => (a i).1), by
          have hj : tupleIdxBounded B.card (σ.arity f) (List.ofFn fun i => (a i).1) <
              B.card ^ σ.arity f :=
            tupleIdxBounded_lt hpos _ fun i => by simp [(a i).isLt]
          have hlt := symOffset_add_lt hsyms f hj
          rw [hcardI]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)⟩).1 := by
    have hfk : syms.idxOf f < syms.length := List.idxOf_lt_length_iff.2 (hsyms f)
    have hsym : syms[syms.idxOf f] = f := List.getElem_idxOf hfk
    have hget := sliceTablesAux_getD syms B.card assigned 0 (syms.idxOf f)
      (Nat.zero_le _) (by simpa using hfk)
    simp only [List.drop_zero, Nat.zero_add] at hget
    change tables.getD (syms.idxOf f) [] = _ at hget
    let idx := tupleIdxBounded B.card (σ.arity f) (List.ofFn fun i => (a i).1)
    have hj : idx < B.card ^ σ.arity f :=
      tupleIdxBounded_lt hpos _ fun i => by simp [(a i).isLt]
    have hltN : symOffset syms B.card (syms.idxOf f) + idx < assigned.length := by
      rw [hlen]; exact symOffset_add_lt hsyms f hj
    have hget_idx : (tables.getD (syms.idxOf f) []).getD idx 0 =
        assigned.getD (symOffset syms B.card (syms.idxOf f) + idx) 0 := by
      rw [hget, List.getD_eq_getElem?_getD, List.getElem?_take]
      have hidx_lt : idx < B.card ^ σ.arity syms[syms.idxOf f] := by rw [hsym]; exact hj
      simp only [hsym, List.getD_eq_getElem?_getD, hltN, List.getElem?_drop,
        List.getElem?_eq_getElem, Option.getD_some]
      by_cases hc : idx < B.card ^ σ.arity f
      · simp [hc]
      · exact absurd hj hc
    have hltB := hassign _ hltN
    rw [decodeOpTable_apply]
    dsimp only
    rw [hget_idx, Nat.mod_eq_of_lt hltB, hpos_eq _ hltN]
  refine ⟨hpos, hBwf, htlen, htbl_shape, fun f i a ha => ?_, fun e he α => ?_⟩
  · let M : List (List ℕ) := List.ofFn fun q => List.ofFn fun pos => (a q pos).1
    have hMmem : M ∈ allTuplesRec (σ.arity f) B.rels[i.1].2 :=
      mem_allTuplesRec fun q => ha q
    let tNat : List ℕ := (List.range B.rels[i.1].1).map fun pos =>
      symOffset syms B.card (syms.idxOf f) +
        tupleIdxBounded B.card (σ.arity f) (M.map fun row => row.getD pos 0)
    have htNat_mem : tNat ∈ indBaseRelAux syms B.card B.rels[i.1].1 B.rels[i.1].2 0 syms := by
      rw [indBaseRelAux_mem_iff syms B.card B.rels[i.1].1 B.rels[i.1].2 syms hnd 0 tNat]
      refine ⟨f, hsyms f, M, hMmem, ?_⟩
      simp [tNat]
    have hi_lt : i.1 < (indicatorWithPins syms ids B assigned).rels.length := by
      simp only [indicatorWithPins_rels, List.length_append, List.length_map, List.length_cons,
        List.length_nil, List.length_range]; omega
    have hgetI : (indicatorWithPins syms ids B assigned).rels[i.1]'hi_lt =
        (B.rels[i.1].1, indBaseRelAux syms B.card B.rels[i.1].1 B.rels[i.1].2 0 syms) := by
      simp only [indicatorWithPins_rels, List.append_assoc]
      rw [List.getElem_append_left (by simp)]
      simp
    have hiE : i.1 < (expandStruct B).rels.length := by
      simp only [expandStruct_rels, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_range]; omega
    have hgetE : (expandStruct B).rels[i.1]'hiE = B.rels[i.1] := by
      simp only [expandStruct_rels, List.append_assoc]
      rw [List.getElem_append_left i.isLt]
    have hfstI : ((indicatorWithPins syms ids B assigned).rels[i.1]'hi_lt).1 = B.rels[i.1].1 := by
      simpa using congrArg Prod.fst hgetI
    have hsndI : ((indicatorWithPins syms ids B assigned).rels[i.1]'hi_lt).2 =
        indBaseRelAux syms B.card B.rels[i.1].1 B.rels[i.1].2 0 syms := by
      simpa using congrArg Prod.snd hgetI
    let tup : Fin ((indicatorWithPins syms ids B assigned).rels[i.1]'hi_lt).1 →
        Fin (indicatorWithPins syms ids B assigned).card := fun pos =>
      ⟨symOffset syms B.card (syms.idxOf f) +
        tupleIdxBounded B.card (σ.arity f) (M.map fun row => row.getD pos.1 0), by
        have hpB : pos.1 < B.rels[i.1].1 := by rw [← hfstI]; exact pos.isLt
        have hj : tupleIdxBounded B.card (σ.arity f) (M.map fun row => row.getD pos.1 0) <
            B.card ^ σ.arity f := by
          apply tupleIdxBounded_lt hpos
          intro q; simp [M, hpB, (a q ⟨pos.1, hpB⟩).isLt]
        have hlt := symOffset_add_lt hsyms f hj
        rw [hcardI]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)⟩
    have htup_mem : List.ofFn (fun pos => (tup pos).1) ∈
        ((indicatorWithPins syms ids B assigned).rels[i.1]'hi_lt).2 := by
      rw [hsndI]
      convert htNat_mem using 1
      apply List.ext_getElem (by simp [tNat, hfstI])
      intro m hm1 hm2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, tNat, tup]
    have hhom_app := (hhom.2 i.1 hi_lt hiE).2 tup htup_mem
    rw [congrArg Prod.snd hgetE] at hhom_app
    change (List.ofFn _) ∈ B.rels[i.1].2
    convert hhom_app using 1
    apply List.ext_getElem (by simp [hfstI])
    intro pos hp1 hp2
    have hpos_B : pos < B.rels[i.1].1 := by simpa using hp1
    simp only [List.getElem_ofFn]
    have h1 := htbl_dec f (fun q => a q ⟨pos, hpos_B⟩)
    rw [h1]
    congr 2; apply Fin.ext; dsimp only [tup]
    congr 2; apply List.ext_getElem (by simp [M])
    intro q hq1 hq2; simp [M, hpos_B]
  · rw [hids] at he
    obtain ⟨he1, he2⟩ := hids_lin e he
    let K := max (termVarBound e.1) (termVarBound e.2)
    let env := List.ofFn fun v : Fin K => (α v.1).1
    have henv : env ∈ enumAssignments B.card K :=
      (mem_enumAssignments_iff' K env).2 ⟨by simp [env], fun x hx => by
        simp only [env, List.mem_ofFn] at hx; obtain ⟨v, rfl⟩ := hx; exact (α v.1).isLt⟩
    let I : ∀ f : σ.Sym, (Fin (σ.arity f) → Fin B.card) → Fin B.card := fun f =>
      decodeOpTable B.card (σ.arity f) hpos (tables.getD (syms.idxOf f) [])
    have hrEq : B.rels.length < (indicatorWithPins syms ids B assigned).rels.length := by
      simp [indicatorWithPins_rels]
    have hgetI : (indicatorWithPins syms ids B assigned).rels[B.rels.length]'hrEq =
        (2, indEqTuples syms B.card ids) := by
      simp [indicatorWithPins_rels, List.append_assoc]
    have hgetE : (expandStruct B).rels[B.rels.length]'(by simp [expandStruct_rels]) =
        (2, (List.range B.card).map fun b => [b, b]) := by
      simp [expandStruct_rels, List.append_assoc]
    have hfstI : ((indicatorWithPins syms ids B assigned).rels[B.rels.length]'hrEq).1 = 2 :=
      congrArg Prod.fst hgetI
    have hsndI : ((indicatorWithPins syms ids B assigned).rels[B.rels.length]'hrEq).2 =
        indEqTuples syms B.card ids := congrArg Prod.snd hgetI
    let tup : Fin ((indicatorWithPins syms ids B assigned).rels[B.rels.length]'hrEq).1 →
        Fin (indicatorWithPins syms ids B assigned).card := fun j =>
      if j.1 = 0 then ⟨termVertex syms B.card env e.1, by
        simpa [hcardI, N] using termVertex_lt hsyms hpos env he1⟩
      else ⟨termVertex syms B.card env e.2, by
        simpa [hcardI, N] using termVertex_lt hsyms hpos env he2⟩
    have htup_mem : List.ofFn (fun j => (tup j).1) ∈
        ((indicatorWithPins syms ids B assigned).rels[B.rels.length]'hrEq).2 := by
      rw [hsndI, indEqTuples_mem_iff]
      refine ⟨e, he, env, henv, ?_⟩
      apply List.ext_getElem (by simp [hfstI])
      intro m hm1 hm2
      rcases m with _ | _ | m'
      · simp [tup]
      · simp [tup]
      · simp [hfstI] at hm1
    have hhom_app := (hhom.2 B.rels.length hrEq (by simp [expandStruct_rels])).2 tup htup_mem
    change (List.ofFn _) ∈ ((expandStruct B).rels[B.rels.length]'(by
      simp [expandStruct_rels])).2 at hhom_app
    rw [congrArg Prod.snd hgetE, List.mem_map] at hhom_app
    obtain ⟨b, _, hbeq⟩ := hhom_app
    have h0eq : (h (tup ⟨0, by rw [hfstI]; omega⟩)).1 =
        (h (tup ⟨1, by rw [hfstI]; omega⟩)).1 := by
      have h0' := ofFn_val_csp hbeq.symm 0 (by rw [hfstI]; omega)
      have h1' := ofFn_val_csp hbeq.symm 1 (by rw [hfstI]; omega)
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h0' h1'
      exact h0'.trans h1'.symm
    have heval_eq (t : Term σ) (ht : t.IsLinear) (htK : termVarBound t ≤ K) :
        (t.eval I α).1 = (h ⟨termVertex syms B.card env t, by
          simpa [hcardI, N] using termVertex_lt hsyms hpos env ht⟩).1 := by
      cases t with
      | var v =>
        have hvK : v < K := by simpa [termVarBound_var] using htK
        have henvv : (env.getD v 0) % B.card = (α v).1 := by
          simp [env, List.getD_eq_getElem?_getD, hvK, Nat.mod_eq_of_lt (α v).isLt]
        simp only [Term.eval_var, termVertex_var, henvv]
        exact (hpin_eq (α v).1 (α v).isLt).symm
      | app f args =>
        simp only [Term.eval_app, termVertex_app]
        have harg (i : Fin (σ.arity f)) :
            ((args i).eval I α).1 = (env.getD (args i).varIdx 0) % B.card := by
          rcases ht with hfalse | h1
          · cases hfalse
          have hi_var := Term.eq_var_of_isVar (h1 i)
          have hvi : (args i).varIdx < K := by
            have hlt : termVarBound (args i) ≤ termVarBound (Term.app f args) := by
              simp only [termVarBound_app]
              have hfold (n : ℕ) (g : Fin n → ℕ) (init : ℕ) (j : Fin n) :
                  g j ≤ Fin.foldl n (fun acc k => max acc (g k)) init := by
                induction n generalizing init with
                | zero => exact j.elim0
                | succ n ihf =>
                  rw [Fin.foldl_succ]; refine Fin.cases ?_ ?_ j
                  · have hbase (m : ℕ) (hfun : Fin m → ℕ) (a : ℕ) :
                        a ≤ Fin.foldl m (fun acc k => max acc (hfun k)) a := by
                      induction m generalizing a with
                      | zero => simp
                      | succ m ihm => rw [Fin.foldl_succ]; exact (le_max_left _ _).trans (ihm _ _)
                    exact (le_max_right _ _).trans (hbase n _ _)
                  · intro j'; exact ihf (fun k => g k.succ) (max init (g 0)) j'
              exact hfold (σ.arity f) (fun k => termVarBound (args k)) 0 i
            have : termVarBound (@Term.var σ (args i).varIdx) ≤ K := by
              rw [← hi_var]; exact hlt.trans htK
            simpa [termVarBound_var] using this
          conv_lhs => rw [hi_var]
          simp [Term.eval_var, env, List.getD_eq_getElem?_getD, hvi, Nat.mod_eq_of_lt (α _).isLt]
        have hfun : (List.ofFn fun i => (((args i).eval I α).1)) =
            (List.ofFn fun i => (env.getD (args i).varIdx 0) % B.card) := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2; simp [harg]
        have h1 := htbl_dec f (fun i => (args i).eval I α)
        have hfin : (⟨symOffset syms B.card (syms.idxOf f) +
            tupleIdxBounded B.card (σ.arity f) (List.ofFn fun i => (Term.eval I α (args i)).1),
            by
              have hj : tupleIdxBounded B.card (σ.arity f)
                  (List.ofFn fun i => (Term.eval I α (args i)).1) < B.card ^ σ.arity f :=
                tupleIdxBounded_lt hpos _ fun i => by simp [((args i).eval I α).isLt]
              have hlt := symOffset_add_lt hsyms f hj
              rw [hcardI]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)⟩ :
            Fin (indicatorWithPins syms ids B assigned).card) =
          ⟨symOffset syms B.card (syms.idxOf f) +
            tupleIdxBounded B.card (σ.arity f)
              (List.ofFn fun i => (env.getD (args i).varIdx 0) % B.card),
            by
              have hj : tupleIdxBounded B.card (σ.arity f)
                  (List.ofFn fun i => (env.getD (args i).varIdx 0) % B.card) <
                  B.card ^ σ.arity f :=
                tupleIdxBounded_lt hpos _ fun i => by simp [Nat.mod_lt _ hpos]
              have hlt := symOffset_add_lt hsyms f hj
              rw [hcardI]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)⟩ := by
          apply Fin.ext; simp only; rw [hfun]
        change ((I f fun i => (args i).eval I α) : ℕ) = _
        rw [h1, congrArg (fun x => (h x).1) hfin]
    apply Fin.ext
    rw [heval_eq e.1 he1 (le_max_left _ _), heval_eq e.2 he2 (le_max_right _ _)]
    simpa [tup] using h0eq

private def selfReduceStep {σ : FnSig} [DecidableEq σ.Sym] (syms : List σ.Sym)
    (ids : List (Identity σ)) (solveCSP : RelStructure × RelStructure → Bool)
    (B : RelStructure) (assigned : List ℕ) : List ℕ :=
  let next := ((List.range B.card).find? fun b =>
    solveCSP (indicatorWithPins syms ids B (assigned ++ [b]), expandStruct B)).getD 0
  assigned ++ [next]

private theorem computableInPolyTime_selfReduceStep {σ : FnSig} [DecidableEq σ.Sym]
    (syms : List σ.Sym) (ids : List (Identity σ))
    {solveCSP : RelStructure × RelStructure → Bool}
    (hsolve : ComputableInPolyTime solveCSP (encPair encRelStructure encRelStructure) encBool) :
    ComputableInPolyTime
      (fun p : RelStructure × List ℕ => selfReduceStep syms ids solveCSP p.1 p.2)
      (encPair encRelStructure (encList encUnary)) (encList encUnary) := by
  unfold selfReduceStep
  have hrange : ComputableInPolyTime (fun p : RelStructure × List ℕ => List.range p.1.card)
      (encPair encRelStructure (encList encUnary)) (encList encUnary) :=
    ComputableInPolyTime.range.comp (encRelStructure_card_polyTime (fst _ _))
  have hfind : ComputableInPolyTime
      (fun p : RelStructure × List ℕ => (List.range p.1.card).find? fun b =>
        solveCSP (indicatorWithPins syms ids p.1 (p.2 ++ [b]), expandStruct p.1))
      (encPair encRelStructure (encList encUnary)) (encOption encUnary) := by
    refine findWithInput hrange ?_
    have hass : ComputableInPolyTime
        (fun q : (RelStructure × List ℕ) × ℕ => q.1.2 ++ [q.2])
        (encPair (encPair encRelStructure (encList encUnary)) encUnary) (encList encUnary) :=
      (listAppend encUnary).comp
        (((snd encRelStructure (encList encUnary)).comp (fst _ _)).prod
          ((cons encUnary).comp ((snd _ _).prod (const []))))
    have hind : ComputableInPolyTime
        (fun q : (RelStructure × List ℕ) × ℕ =>
          indicatorWithPins syms ids q.1.1 (q.1.2 ++ [q.2]))
        (encPair (encPair encRelStructure (encList encUnary)) encUnary) encRelStructure :=
      (computableInPolyTime_indicatorWithPins syms ids).comp
        (((fst encRelStructure (encList encUnary)).comp (fst _ _)).prod hass)
    have hexp : ComputableInPolyTime
        (fun q : (RelStructure × List ℕ) × ℕ => expandStruct q.1.1)
        (encPair (encPair encRelStructure (encList encUnary)) encUnary) encRelStructure :=
      computableInPolyTime_expandStruct.comp ((fst _ _).comp (fst _ _))
    exact hsolve.comp (hind.prod hexp)
  have hnext := optionGetDWithInput hfind (const 0)
  exact (listAppend encUnary).comp ((snd _ _).prod ((cons encUnary).comp (hnext.prod (const []))))

private theorem selfReduceStep_lt {σ : FnSig} [DecidableEq σ.Sym] (syms : List σ.Sym)
    (ids : List (Identity σ)) (solveCSP : RelStructure × RelStructure → Bool)
    (B : RelStructure) (hpos : 0 < B.card) (assigned : List ℕ) :
    ((selfReduceStep syms ids solveCSP B assigned).getLast
      (by simp [selfReduceStep])) < B.card := by
  dsimp only [selfReduceStep]
  rw [List.getLast_append_singleton]
  cases h : ((List.range B.card).find? fun b =>
      solveCSP (indicatorWithPins syms ids B (assigned ++ [b]), expandStruct B)) with
  | none => exact hpos
  | some b => exact List.mem_range.1 (List.mem_of_find?_eq_some h)

private theorem selfReduce_iter_poly {σ : FnSig} [DecidableEq σ.Sym]
    (syms : List σ.Sym) (ids : List (Identity σ))
    {solveCSP : RelStructure × RelStructure → Bool}
    (hsolve : ComputableInPolyTime solveCSP (encPair encRelStructure encRelStructure) encBool) :
    ComputableInPolyTime
      (fun B : RelStructure =>
        (selfReduceStep syms ids solveCSP B)^[symOffset syms B.card syms.length] [])
      encRelStructure (encList encUnary) := by
  let growth : RelStructure → ℕ := fun B => 2 * B.card + 2
  have hgrowth_poly : PolyBounded (fun B => (encRelStructure B).length) growth :=
    ((PolyBounded.const 2).mul (.of_forall_le 1 1 fun B => by
      simpa using B.card_le_length.trans (Nat.le_succ _))).add (.const 2)
  refine iterateWithInput_of_bounded_growth
    ((computableInPolyTime_symOffset syms syms.length).comp (encRelStructure_card_polyTime id'))
    (const []) (computableInPolyTime_selfReduceStep syms ids hsolve)
    ⟨hgrowth_poly, fun B assigned => ?_⟩
  dsimp only [selfReduceStep]
  set nxt := ((List.range B.card).find? fun b =>
    solveCSP (indicatorWithPins syms ids B (assigned ++ [b]), expandStruct B)).getD 0
  have hnxt : nxt ≤ B.card := by
    dsimp only [nxt]
    cases h : ((List.range B.card).find? fun b =>
        solveCSP (indicatorWithPins syms ids B (assigned ++ [b]), expandStruct B)) with
    | none => exact Nat.zero_le _
    | some b => exact (List.mem_range.1 (List.mem_of_find?_eq_some h)).le
  simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
    length_frame, encUnary_apply, List.length_replicate, growth]
  omega

/-- **Proposition 7 (`PCMeta`)**: If `S₁` is idempotent with uniform CSP in `P`, and `S₂` is a
finite set of linear identities entailed by `S₁`, then `PCMeta(S₁, S₂)` is in `P`. -/
theorem proposition7_pcmeta_in_P {σ : FnSig} {S₁ S₂ : IdSet σ}
    (h : Entails S₁ S₂) [DecidableEq σ.Sym] (hs1id : S₁.IsIdempotent) (hs2lin : S₂.IsLinear)
    {syms : List σ.Sym} {ids : List (Identity σ)}
    (hsyms : ∀ f, f ∈ syms) (hnd : syms.Nodup) (hids : ∀ e, e ∈ S₂ ↔ e ∈ ids)
    (hunif : UniformCSPInP S₁) :
    PCMetaInP S₁ S₂ syms := by
  obtain ⟨solveCSP, hsolveCSP, hspecCSP⟩ := mem_PromiseP_iff.1 hunif
  let run := fun B : RelStructure =>
    (selfReduceStep syms ids solveCSP B)^[symOffset syms B.card syms.length] []
  let outFn := fun B : RelStructure => sliceTablesAux syms B.card (run B) 0 syms
  refine ⟨outFn, (computableInPolyTime_sliceTablesAux syms syms 0).comp
    ((encRelStructure_card_polyTime id').prod (selfReduce_iter_poly syms ids hsolveCSP)),
    fun B hB => ?_⟩
  obtain ⟨hBwf, hpos, hBS1⟩ := hB
  have hids_lin : ∀ e ∈ ids, e.1.IsLinear ∧ e.2.IsLinear := fun e he =>
    hs2lin e ((hids e).2 he)
  have hEwf : (expandStruct B).WellFormed := expandStruct_wellFormed hBwf
  have hEpos : 0 < (expandStruct B).card := hpos
  have hES1 : (expandStruct B).SatisfiesIds S₁ := expandStruct_satisfiesIds hs1id hBS1
  have hinv (t : ℕ) (ht : t ≤ symOffset syms B.card syms.length) :
      let st := (selfReduceStep syms ids solveCSP B)^[t] []
      st.length = t ∧ (∀ pos < st.length, st.getD pos 0 < B.card) ∧
      (indicatorWithPins syms ids B st).HasHomomorphism (expandStruct B) := by
    induction t with
    | zero =>
      refine ⟨rfl, fun pos hp => False.elim (Nat.not_lt_zero _ hp), ?_⟩
      obtain ⟨I_e, hI_e_poly, hI_e_ids⟩ := h (Fin B.card) (expandStruct B).polClone hES1
      have hI_e_B : ∀ f, B.IsPoly (I_e f) := fun f r a ha => by
        have hr : r.1 < (expandStruct B).rels.length := by
          simp only [expandStruct_rels, List.length_append, List.length_cons, List.length_nil,
            List.length_map, List.length_range]; omega
        have hget : (expandStruct B).rels[r.1] = B.rels[r.1] := by
          simp [expandStruct_rels, List.append_assoc, List.getElem_append_left, r.isLt]
        have hfst : ((expandStruct B).rels[r.1]'hr).1 = B.rels[r.1].1 := congrArg Prod.fst hget
        have hsnd : ((expandStruct B).rels[r.1]'hr).2 = B.rels[r.1].2 := congrArg Prod.snd hget
        let a' : Fin (σ.arity f) →
            Fin ((expandStruct B).rels[r.1]'hr).1 → Fin (expandStruct B).card :=
          fun k pos =>
            ⟨(a k ⟨pos.1, by change pos.1 < B.rels[r.1].1; rw [← hfst]; exact pos.isLt⟩).1,
              (a k _).isLt⟩
        have ha' : ∀ k, a' k ∈ (expandStruct B).relSet ⟨r.1, hr⟩ := fun k => by
          have hk := ha k
          change (List.ofFn fun j => (a k j).1) ∈ B.rels[r.1].2 at hk
          change (List.ofFn fun j => (a' k j).1) ∈ ((expandStruct B).rels[r.1]'hr).2
          rw [hsnd]
          convert hk using 1
          apply List.ext_getElem (by simp [hfst])
          intro m hm1 hm2; simp [a']
        have hp := hI_e_poly f ⟨r.1, hr⟩ a' ha'
        change (List.ofFn _) ∈ ((expandStruct B).rels[r.1]'hr).2 at hp
        change (List.ofFn _) ∈ B.rels[r.1].2
        rw [← hsnd]
        convert hp using 1
        apply List.ext_getElem (by simp [hfst])
        intro m hm1 hm2
        simp only [List.length_ofFn] at hm1 hm2
        simp only [List.getElem_ofFn]
        have hfun : (fun k => a k ⟨m, hm1⟩) = fun k => a' k ⟨m, hm2⟩ := by
          funext k; apply Fin.ext; rfl
        exact congrArg Fin.val (congrArg (I_e f) hfun)
      have hI_e_idemp : ∀ f x, I_e f (fun _ => x) = x := fun f x => by
        have hr : B.rels.length + 1 + x.1 < (expandStruct B).rels.length := by
          simp only [expandStruct_rels, List.length_append, List.length_cons, List.length_nil,
            List.length_map, List.length_range]; omega
        have hget : ((expandStruct B).rels[B.rels.length + 1 + x.1]'hr) = (1, [[x.1]]) := by
          simp only [expandStruct_rels]
          have hlen1 : (B.rels ++ [(2, (List.range B.card).map fun y => [y, y])]).length =
              B.rels.length + 1 := by simp
          rw [List.getElem_append_right (by rw [hlen1]; omega)]
          simp [hlen1]
        have hfst : ((expandStruct B).rels[B.rels.length + 1 + x.1]'hr).1 = 1 :=
          congrArg Prod.fst hget
        have ha' : ∀ _ : Fin (σ.arity f),
            (fun _ => x) ∈ (expandStruct B).relSet ⟨B.rels.length + 1 + x.1, hr⟩ := fun _ => by
          change (List.ofFn _) ∈ ((expandStruct B).rels[B.rels.length + 1 + x.1]'hr).2
          rw [congrArg Prod.snd hget, List.mem_singleton]
          apply List.ext_getElem (by simp [hfst])
          intro m hm1 hm2; rcases m with _ | m' <;> simp [hfst] at hm2 ⊢
        have hp := hI_e_poly f ⟨B.rels.length + 1 + x.1, hr⟩ _ ha'
        change (List.ofFn _) ∈ ((expandStruct B).rels[B.rels.length + 1 + x.1]'hr).2 at hp
        rw [congrArg Prod.snd hget, List.mem_singleton] at hp
        have hval := ofFn_val_csp hp 0 (by simp [hfst])
        simp only [List.getD_cons_zero] at hval
        exact Fin.ext hval
      exact homomorphism_indicatorWithPins_of_ids hsyms hnd hids_lin hBwf hpos (Nat.zero_le _)
        I_e hI_e_B hI_e_idemp (fun e he => hI_e_ids e ((hids e).2 he))
        (fun pos hp => False.elim (Nat.not_lt_zero _ hp))
    | succ t ih =>
      obtain ⟨hlen, hbd, hhom_t⟩ := ih (Nat.le_of_succ_le ht)
      set st := (selfReduceStep syms ids solveCSP B)^[t] []
      have hst_len : st.length = t := hlen
      rw [Function.iterate_succ_apply']
      obtain ⟨h_map, h_map_len, h_map_hom⟩ := hhom_t
      let b₀ := (h_map ⟨t, by simp [indicatorWithPins_card]; omega⟩).1
      have hb₀ : b₀ < B.card := (h_map ⟨t, _⟩).isLt
      have hhom_b₀ :
          (indicatorWithPins syms ids B (st ++ [b₀])).HasHomomorphism (expandStruct B) := by
        refine ⟨fun v => h_map ⟨v.1, v.isLt⟩, by simp [indicatorWithPins_rels, expandStruct_rels],
          fun r hrNew hrE => ?_⟩
        have hrlt : r < (indicatorWithPins syms ids B st).rels.length := by
          simpa [indicatorWithPins_rels] using hrNew
        by_cases hrb : r = B.rels.length + 1 + b₀
        · have hgetNew : (indicatorWithPins syms ids B (st ++ [b₀])).rels[r]'hrNew =
              (1, indDiagAux syms B.card b₀ 0 syms ++
                [[symOffset syms B.card syms.length + b₀]] ++
                (((List.range (st.length + 1)).filter fun pos =>
                  (st ++ [b₀]).getD pos 0 == b₀).map fun pos => [pos])) := by
            simp only [indicatorWithPins_rels]
            have hlen1 : ((List.map (fun p : ℕ × List (List ℕ) =>
                  (p.1, indBaseRelAux syms B.card p.1 p.2 0 syms)) B.rels) ++
                [(2, indEqTuples syms B.card ids)]).length = B.rels.length + 1 := by simp
            rw [List.getElem_append_right (by rw [hlen1, hrb]; omega)]
            simp [hlen1, hrb]
          have hgetOld : (indicatorWithPins syms ids B st).rels[r]'hrlt =
              (1, indDiagAux syms B.card b₀ 0 syms ++
                [[symOffset syms B.card syms.length + b₀]] ++
                (((List.range st.length).filter fun pos =>
                  st.getD pos 0 == b₀).map fun pos => [pos])) := by
            simp only [indicatorWithPins_rels]
            have hlen1 : ((List.map (fun p : ℕ × List (List ℕ) =>
                  (p.1, indBaseRelAux syms B.card p.1 p.2 0 syms)) B.rels) ++
                [(2, indEqTuples syms B.card ids)]).length = B.rels.length + 1 := by simp
            rw [List.getElem_append_right (by rw [hlen1, hrb]; omega)]
            simp [hlen1, hrb]
          have hgetE : (expandStruct B).rels[r]'hrE = (1, [[b₀]]) := by
            simp only [expandStruct_rels]
            have hlen1 : (B.rels ++ [(2, (List.range B.card).map fun x => [x, x])]).length =
                B.rels.length + 1 := by simp
            rw [List.getElem_append_right (by rw [hlen1, hrb]; omega)]
            simp [hlen1, hrb]
          have hfstN : ((indicatorWithPins syms ids B (st ++ [b₀])).rels[r]'hrNew).1 = 1 := by
            simpa using congrArg Prod.fst hgetNew
          have hfstOld : ((indicatorWithPins syms ids B st).rels[r]'hrlt).1 = 1 := by
            simpa using congrArg Prod.fst hgetOld
          have h0N : 0 < ((indicatorWithPins syms ids B (st ++ [b₀])).rels[r]'hrNew).1 := by
            rw [hfstN]; exact Nat.zero_lt_one
          refine ⟨hfstN.trans (congrArg Prod.fst hgetE).symm, fun tup htup => ?_⟩
          rw [congrArg Prod.snd hgetNew] at htup
          simp only [List.mem_append, List.mem_singleton] at htup
          rcases htup with (hm | hm) | hm
          · have hmemOld : List.ofFn
                (fun j : Fin ((indicatorWithPins syms ids B st).rels[r]'hrlt).1 =>
                  ((⟨(tup ⟨j.1, by rw [hfstN, ← hfstOld]; exact j.isLt⟩).1,
                    (tup _).isLt⟩ :
                    Fin (indicatorWithPins syms ids B st).card) : ℕ)) ∈
                ((indicatorWithPins syms ids B st).rels[r]'hrlt).2 := by
              rw [congrArg Prod.snd hgetOld]
              simp only [List.mem_append]; left; left
              convert hm using 1
              apply List.ext_getElem (by simp [hfstN, hfstOld])
              intro m hm1 hm2
              simp only [List.getElem_ofFn]
            have htarget := (h_map_hom r hrlt hrE).2 _ hmemOld
            rwa [show (List.ofFn fun p : Fin ((indicatorWithPins syms ids B (st ++ [b₀])).rels[r]'
                hrNew).1 => (h_map ⟨(tup p).1, (tup p).isLt⟩ : Fin (expandStruct B).card).1) =
                List.ofFn fun p : Fin ((indicatorWithPins syms ids B st).rels[r]'hrlt).1 =>
                  (h_map ⟨(tup ⟨p.1, by rw [hfstN, ← hfstOld]; exact p.isLt⟩).1,
                    (tup _).isLt⟩).1 from by
              apply List.ext_getElem (by simp [hfstN, hfstOld])
              intro m hm1 hm2; simp only [List.getElem_ofFn]]
          · have hmemOld : List.ofFn
                (fun j : Fin ((indicatorWithPins syms ids B st).rels[r]'hrlt).1 =>
                  ((⟨(tup ⟨j.1, by rw [hfstN, ← hfstOld]; exact j.isLt⟩).1,
                    (tup _).isLt⟩ :
                    Fin (indicatorWithPins syms ids B st).card) : ℕ)) ∈
                ((indicatorWithPins syms ids B st).rels[r]'hrlt).2 := by
              rw [congrArg Prod.snd hgetOld]
              simp only [List.mem_append, List.mem_singleton]; left; right
              convert hm using 1
              apply List.ext_getElem (by simp [hfstN, hfstOld])
              intro m hm1 hm2
              simp only [List.getElem_ofFn]
            have htarget := (h_map_hom r hrlt hrE).2 _ hmemOld
            rwa [show (List.ofFn fun p : Fin ((indicatorWithPins syms ids B (st ++ [b₀])).rels[r]'
                hrNew).1 => (h_map ⟨(tup p).1, (tup p).isLt⟩ : Fin (expandStruct B).card).1) =
                List.ofFn fun p : Fin ((indicatorWithPins syms ids B st).rels[r]'hrlt).1 =>
                  (h_map ⟨(tup ⟨p.1, by rw [hfstN, ← hfstOld]; exact p.isLt⟩).1,
                    (tup _).isLt⟩).1 from by
              apply List.ext_getElem (by simp [hfstN, hfstOld])
              intro m hm1 hm2; simp only [List.getElem_ofFn]]
          · simp only [List.mem_map, List.mem_filter, List.mem_range, beq_iff_eq] at hm
            obtain ⟨pos, ⟨hpos_r, hpos_b⟩, hpeq⟩ := hm
            by_cases hpt : pos = t
            · have ht0 : (tup ⟨0, h0N⟩).1 = t := by
                have h1 := congrArg (·.getD 0 0) hpeq
                rw [hpt, List.getD_cons_zero, List.getD_eq_getElem?_getD,
                  List.getElem?_ofFn] at h1
                simp only [h0N, ↓reduceDIte, Option.getD_some] at h1
                exact h1.symm
              rw [congrArg Prod.snd hgetE, List.mem_singleton]
              apply List.ext_getElem (by simp [hfstN])
              intro m hm1 hm2
              rcases m with _ | m'
              · simp only [List.getElem_ofFn, List.getElem_cons_zero]
                change (h_map ⟨(tup ⟨0, h0N⟩).1, (tup ⟨0, h0N⟩).isLt⟩).1 = b₀
                congr 1; exact congrArg h_map (Fin.ext ht0)
              · simp at hm2
            · have hpos_st : pos < st.length := by omega
              have hget_st : st.getD pos 0 = b₀ := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hpos_st] at hpos_b
                simpa [List.getD_eq_getElem?_getD] using hpos_b
              have hmemOld : List.ofFn
                  (fun j : Fin ((indicatorWithPins syms ids B st).rels[r]'hrlt).1 =>
                    ((⟨(tup ⟨j.1, by rw [hfstN, ← hfstOld]; exact j.isLt⟩).1,
                      (tup _).isLt⟩ :
                      Fin (indicatorWithPins syms ids B st).card) : ℕ)) ∈
                  ((indicatorWithPins syms ids B st).rels[r]'hrlt).2 := by
                rw [congrArg Prod.snd hgetOld]
                simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
                  beq_iff_eq]
                right; exact ⟨pos, ⟨hpos_st, hget_st⟩, by
                  convert hpeq using 1
                  apply List.ext_getElem (by simp [hfstN, hfstOld])
                  intro m hm1 hm2
                  simp only [List.getElem_ofFn]⟩
              have htarget := (h_map_hom r hrlt hrE).2 _ hmemOld
              rwa [show (List.ofFn fun p : Fin ((indicatorWithPins syms ids B (st ++ [b₀])).rels[r]'
                  hrNew).1 => (h_map ⟨(tup p).1, (tup p).isLt⟩ : Fin (expandStruct B).card).1) =
                  List.ofFn fun p : Fin ((indicatorWithPins syms ids B st).rels[r]'hrlt).1 =>
                    (h_map ⟨(tup ⟨p.1, by rw [hfstN, ← hfstOld]; exact p.isLt⟩).1,
                      (tup _).isLt⟩).1 from by
                apply List.ext_getElem (by simp [hfstN, hfstOld])
                intro m hm1 hm2; simp only [List.getElem_ofFn]]
        · have hget_eq : (indicatorWithPins syms ids B (st ++ [b₀])).rels[r]'hrNew =
              (indicatorWithPins syms ids B st).rels[r]'hrlt := by
            have hrlt_ind : r < B.rels.length + 1 + B.card := by
              simp only [indicatorWithPins_rels, List.length_append, List.length_map,
                List.length_cons, List.length_nil, List.length_range] at hrNew
              omega
            by_cases hrB : r < B.rels.length
            · simp [indicatorWithPins_rels, List.append_assoc, List.getElem_append_left, hrB]
            · by_cases hrEq : r = B.rels.length
              · simp [indicatorWithPins_rels, List.append_assoc, List.getElem_append_right, hrEq]
              · have hrGt : B.rels.length + 1 ≤ r := by omega
                let b' := r - (B.rels.length + 1)
                have hbb' : b' ≠ b₀ := by omega
                have hflt : (List.range (st.length + 1)).filter
                      (fun pos => (st ++ [b₀]).getD pos 0 == b') =
                    (List.range st.length).filter (fun pos => st.getD pos 0 == b') := by
                  rw [List.range_succ, List.filter_append]
                  have h1 : (List.range st.length).filter
                        (fun pos => (st ++ [b₀]).getD pos 0 == b') =
                      (List.range st.length).filter (fun pos => st.getD pos 0 == b') := by
                    apply List.filter_congr
                    intro pos hpos_r
                    rw [List.mem_range] at hpos_r
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                      List.getElem?_append_left hpos_r]
                  rw [h1]
                  have h2 : ([st.length].filter fun pos => (st ++ [b₀]).getD pos 0 == b') = [] := by
                    simp [List.getD_eq_getElem?_getD, hst_len, hbb'.symm]
                  rw [h2, List.append_nil]
                simp only [indicatorWithPins_rels]
                have hlen1 : ((List.map (fun p : ℕ × List (List ℕ) =>
                      (p.1, indBaseRelAux syms B.card p.1 p.2 0 syms)) B.rels) ++
                    [(2, indEqTuples syms B.card ids)]).length = B.rels.length + 1 := by simp
                rw [List.getElem_append_right (by rw [hlen1]; omega),
                    List.getElem_append_right (by rw [hlen1]; omega)]
                simp only [List.getElem_map, List.getElem_range]
                have hcong := congrArg (fun l =>
                  (1, indDiagAux syms B.card b' 0 syms ++
                    [[symOffset syms B.card syms.length + b']] ++
                    List.map (fun pos => [pos]) l)) hflt
                simpa [hlen1, List.getD_eq_getElem?_getD, b'] using hcong
          have hget_fst : (indicatorWithPins syms ids B (st ++ [b₀])).rels[r].1 =
              (indicatorWithPins syms ids B st).rels[r].1 := congrArg Prod.fst hget_eq
          refine ⟨(congrArg Prod.fst hget_eq).trans (h_map_hom r hrlt hrE).1, fun tup htup => ?_⟩
          have hmem_st : (List.ofFn
              fun j : Fin ((indicatorWithPins syms ids B st).rels[r]'hrlt).1 =>
                ((⟨(tup ⟨j.1, by rw [hget_fst]; exact j.isLt⟩).1, (tup _).isLt⟩ :
                  Fin (indicatorWithPins syms ids B st).card) : ℕ)) ∈
              ((indicatorWithPins syms ids B st).rels[r]'hrlt).2 := by
            rw [← congrArg Prod.snd hget_eq]
            convert htup using 1
            apply List.ext_getElem (by simp [hget_fst])
            intro m hm1 hm2; simp
          have htarget := (h_map_hom r hrlt hrE).2 _ hmem_st
          rwa [show (List.ofFn fun p : Fin ((indicatorWithPins syms ids B (st ++ [b₀])).rels[r]'
              hrNew).1 => (h_map ⟨(tup p).1, (tup p).isLt⟩ : Fin (expandStruct B).card).1) =
              List.ofFn fun p : Fin ((indicatorWithPins syms ids B st).rels[r]'hrlt).1 =>
                (h_map ⟨(tup ⟨p.1, by rw [hget_fst]; exact p.isLt⟩).1, (tup _).isLt⟩).1 from by
            apply List.ext_getElem (by simp [hget_fst])
            intro m hm1 hm2; simp only [List.getElem_ofFn]]
      have hfind_ex : ∃ b, (List.range B.card).find? (fun b =>
          solveCSP (indicatorWithPins syms ids B (st ++ [b]), expandStruct B)) = some b := by
        by_contra hnone
        have hall : ∀ b ∈ List.range B.card,
            solveCSP (indicatorWithPins syms ids B (st ++ [b]), expandStruct B) = false :=
          fun b hb => by
            cases hfb : ((List.range B.card).find? fun b =>
                solveCSP (indicatorWithPins syms ids B (st ++ [b]), expandStruct B)) with
            | none => exact Bool.eq_false_iff.2 (List.find?_eq_none.1 hfb b hb)
            | some b' => exact False.elim (hnone ⟨b', hfb⟩)
        have hf0 := hall b₀ (List.mem_range.2 hb₀)
        have hyes : (indicatorWithPins syms ids B (st ++ [b₀]), expandStruct B) ∈
            (UniformCSP S₁).yes :=
          ⟨indicatorWithPins_wellFormed hsyms hnd hids_lin hBwf hpos (by simpa [hst_len] using ht),
            hEwf, hEpos, indicatorWithPins_sameSignature syms ids B _, hES1, hhom_b₀⟩
        have ht0 := hspecCSP.1 _ hyes
        rw [ht0] at hf0; cases hf0
      obtain ⟨b, hb_find⟩ := hfind_ex
      have hb_lt : b < B.card := List.mem_range.1 (List.mem_of_find?_eq_some hb_find)
      have hb_true : solveCSP (indicatorWithPins syms ids B (st ++ [b]), expandStruct B) = true :=
        (List.find?_eq_some_iff_append.1 hb_find).1
      have hnext_eq : selfReduceStep syms ids solveCSP B st = st ++ [b] := by
        simp [selfReduceStep, hb_find]
      rw [hnext_eq]
      refine ⟨by simp [hst_len], fun pos hp => ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton] at hp
        by_cases hps : pos < st.length
        · have hbdp := hbd pos hps
          simpa [List.getD_eq_getElem?_getD, hps, List.getElem?_append_left hps] using hbdp
        · obtain rfl : pos = st.length := by omega
          simpa [List.getD_eq_getElem?_getD] using hb_lt
      · by_contra hno
        have hno' : (indicatorWithPins syms ids B (st ++ [b]), expandStruct B) ∈
            (UniformCSP S₁).no :=
          ⟨indicatorWithPins_wellFormed hsyms hnd hids_lin hBwf hpos (by simpa [hst_len] using ht),
            hEwf, hEpos, indicatorWithPins_sameSignature syms ids B _, hES1, hno⟩
        have hf' := hspecCSP.2 _ hno'
        rw [hf'] at hb_true; cases hb_true
  obtain ⟨hlenN, hbdN, ⟨hN, hN_hom⟩⟩ := hinv (symOffset syms B.card syms.length) le_rfl
  exact opWitness_of_indicatorWithPins_hom hsyms hnd hids hids_lin hBwf hpos hlenN hbdN hN_hom

/-- **Proposition 7 (`PMeta`)**: Under the hypotheses of Proposition 7, `PMeta(S₁, S₂)` is in
`PromiseP`. -/
theorem proposition7_pmeta_in_P {σ : FnSig} {S₁ S₂ : IdSet σ}
    (h : Entails S₁ S₂) (hs1id : S₁.IsIdempotent) (hs2lin : S₂.IsLinear)
    {syms : List σ.Sym} {ids : List (Identity σ)}
    (hsyms : ∀ f, f ∈ syms) (hnd : syms.Nodup) (hids : ∀ e, e ∈ S₂ ↔ e ∈ ids)
    (hunif : UniformCSPInP S₁) :
    PMeta h ∈ PromiseP encRelStructure := by
  classical
  exact observation5_pmeta_of_pcmeta hsyms hnd hids
    (proposition7_pcmeta_in_P h hs1id hs2lin hsyms hnd hids hunif)

/-- **Proposition 8**: If `PCMeta(S₁, S₂)` is in `P` and `S₂` has a polynomial-time semiuniform
CSP algorithm, then the uniform CSP for `S₁` is in `P`. -/
theorem proposition8_uniform_of_pcmeta_semiuniform {σ : FnSig}
    {S₁ S₂ : IdSet σ} (syms : List σ.Sym) [DecidableEq σ.Sym]
    (hpc : PCMetaInP S₁ S₂ syms) (hsemi : SemiuniformCSPInP S₂ syms) :
    UniformCSPInP S₁ := by
  obtain ⟨solvePC, hsolvePC, hspecPC⟩ := hpc
  obtain ⟨solveSemi, hsolveSemi, hspecSemi⟩ := hsemi
  refine mem_PromiseP_iff.2 ⟨fun p => solveSemi (p, solvePC p.2), ?_, ?_⟩
  · exact hsolveSemi.comp (id'.prod (hsolvePC.comp (snd _ _)))
  · constructor
    · rintro ⟨A, B⟩ ⟨hAwf, hBwf, hBpos, hsig, hBS1, hhom⟩
      have hw := hspecPC B ⟨hBwf, hBpos, hBS1⟩
      exact (hspecSemi A B (solvePC B) hAwf hBwf hBpos hsig hw).2 hhom
    · rintro ⟨A, B⟩ ⟨hAwf, hBwf, hBpos, hsig, hBS1, hnhom⟩
      have hw := hspecPC B ⟨hBwf, hBpos, hBS1⟩
      by_contra ht
      rw [Bool.not_eq_false] at ht
      exact hnhom ((hspecSemi A B (solvePC B) hAwf hBwf hBpos hsig hw).1 ht)

end Papers.lipics_icalp_2026_169
