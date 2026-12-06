module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Ben Daniel, "Constant-Probability
   Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$", arXiv:2609.29302,
   https://arxiv.org/abs/2609.29302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29302.TaggedGadgets
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Problems.USAT
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import Mathlib.Data.Matrix.Basic

import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Circuit.Boolean.BoundedError
import CslibFrontier.Computability.Circuit.Boolean.CodeComposition
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani.Reduction
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Languages.Slice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.TakeQuantifiers
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unique-Satisfiability Transfer, Affine Hashing, and Self-Reduction (`§2.3`–`§2.4`)

This module formalizes Sections 2.3 and 2.4 of Sebastian Ben Daniel,
*"Constant-Probability Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$"*
(`arXiv:2609.29302`), together with nonuniform multi-output circuit synthesis and prefix
self-reduction pruning:

1. **Multi-output nonuniform circuit synthesis (`exists_multiOutput_circuit_of_polyTime_advice`)**:
   compiles any polynomial-time-with-advice bit-indexed word transformation into a polynomial-size
   multi-output De Morgan circuit family `(C L : Circuit Boolean.signature (L + seedLen L)
   (outLen L))`.
2. **Polynomial-time raw circuit evaluation (`evalRawDescAt`)**: evaluates any encoded
   `CircuitDesc` in polynomial time via `rawCircuitDescDecoder` and `Boolean.evalOutput`.
3. **Unique-satisfiability transfer (`Lemma 2.3`, `lem:usatransfer`)**: proves that deterministic
   (`PromisePPoly`) or bounded-error randomized polynomial-size circuit families for
   `PromiseCircuitUSAT` imply `NP ⊆ P/poly`, via a witness-preserving distinct-variable
   CNF-to-circuit reduction and the nonuniform Valiant–Vazirani reduction.
4. **Dimension-free affine hashing (`Lemma 2.4`, `lem:zerohash`)**: instantiates
   `PaperLib.BinaryAffine` to give the `1 / 4` conditional and `1 / (4 * (d + 1))` unconditional
   isolation lower bounds on affine subspaces.
5. **Prefix self-reduction pruning (`Corollary 3.14` converse)**: constructs a deterministic
   `PruningTransformation` from `NP ⊆ P/poly` with isolation probability `1` on every satisfiable
   circuit.
-/

public section

namespace Papers.arxiv_2609_29302

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime PaperLib
open scoped BigOperators

/-! ### 1. Multi-Output Nonuniform Circuit Synthesis and Polynomial-Time Raw Evaluation -/

/-- The gate count of `Circuit.pi cs` equals `∑ j, (cs j).size`. -/
theorem size_circuit_pi {n k : ℕ} (cs : Fin k → Circuit Boolean.signature n 1) :
    (Circuit.pi cs).size = ∑ j : Fin k, (cs j).size := by
  rw [← Circuit.length_code_fst (Circuit.pi cs), ← Boolean.appendCodes_code,
    Boolean.length_appendCodes, List.length_flatMap, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun j _ => Circuit.length_code_fst (cs j)

/-- Compile any polynomial-time bit-indexed transformation with polynomial-length advice
`adv : ℕ → List Bool` into a polynomial-size multi-output De Morgan circuit family. -/
theorem exists_multiOutput_circuit_of_polyTime_advice
    {seedLen outLen : ℕ → ℕ} (hseed : PolynomiallyBounded seedLen)
    (hout : PolynomiallyBounded outLen)
    (adv : ℕ → List Bool) (hadv : PolynomiallyBounded fun L => (adv L).length)
    {bitFn : (List Bool × ℕ) × List Bool → Bool}
    (hbit : ComputableInPolyTime bitFn (encPair (encPair encBits encUnary) encBits) encBool) :
    ∃ C : ∀ L : ℕ, Circuit Boolean.signature (L + seedLen L) (outLen L),
      PolynomiallyBounded (fun L => (C L).size) ∧
      ∀ (L : ℕ) (z : BitString (L + seedLen L)) (k : Fin (outLen L)),
        (C L).eval Boolean.interpretation z k = bitFn ((adv L, k.val), List.ofFn z) := by
  obtain ⟨M, hM, hbitM⟩ := Boolean.PPoly.exists_of_polyTime hbit
  set q : ℕ → ℕ := fun N => complexity Boolean.interpretation (single (M.slice N))
  have hq : PolynomiallyBounded q := hM
  obtain ⟨cq, dq, hq_le⟩ := polynomiallyBounded_iff_le.mp hq
  have hslice_comp : ∀ (L : ℕ) (k : Fin (outLen L)),
      ∃ c : Circuit Boolean.signature (L + seedLen L) 1,
        c.size ≤ cq * (4 * (adv L).length + 2 * outLen L + 3 + (L + seedLen L) + 1) ^ dq + 2 ∧
        ∀ z : BitString (L + seedLen L),
          c.eval Boolean.interpretation z 0 = bitFn ((adv L, k.val), List.ofFn z) := by
    intro L k
    set u : List Bool := frame (encPair encBits encUnary (adv L, k.val))
    let a : Fin u.length → Bool := fun j => u[j]
    have ha : List.ofFn a = u := List.ofFn_getElem
    let g : BitString (L + seedLen L) → Bool := fun z =>
      M.slice (u.length + (L + seedLen L)) (Boolean.substitute (Boolean.prependInputs a) z)
    have hg_eq : ∀ z : BitString (L + seedLen L), g z = bitFn ((adv L, k.val), List.ofFn z) := by
      intro z
      rw [Bool.eq_iff_iff, hbitM]
      dsimp only [g]
      rw [Language.slice_eq_true_iff, Boolean.substitute_prependInputs, List.ofFn_fin_append, ha]
      rfl
    have hc_le : complexity Boolean.interpretation (single g) ≤
        q (u.length + (L + seedLen L)) + 2 := by
      simpa only [g, q] using Boolean.complexity_substitute_le (Boolean.prependInputs a)
        (M.slice (u.length + (L + seedLen L)))
    obtain ⟨c, hc_comp, hc_size⟩ :=
      exists_computes_size_eq_complexity (I := Boolean.interpretation) (f := single g)
    have hu_len : u.length ≤ 4 * (adv L).length + 2 * outLen L + 3 := by
      have hk_le : k.val ≤ outLen L := k.isLt.le
      dsimp only [u]
      rw [length_frame, length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
      dsimp only
      omega
    have hq_bound : q (u.length + (L + seedLen L)) ≤
        cq * (4 * (adv L).length + 2 * outLen L + 3 + (L + seedLen L) + 1) ^ dq :=
      (hq_le _).trans (Nat.mul_le_mul_left cq
        (Nat.pow_le_pow_left (by omega) dq))
    refine ⟨c, by omega, fun z => ?_⟩
    rw [congrFun (hc_comp z) 0, single_apply, hg_eq z]
  choose c hc_size hc_eval using hslice_comp
  refine ⟨fun L => Circuit.pi (c L), ?_, fun L z k => ?_⟩
  · refine PolynomiallyBounded.mono_of_le
      (g := fun L => outLen L *
        (cq * (4 * (adv L).length + 2 * outLen L + 3 + (L + seedLen L) + 1) ^ dq + 2))
      (by fun_prop) fun L => ?_
    rw [size_circuit_pi]
    calc ∑ k : Fin (outLen L), (c L k).size
        ≤ ∑ _k : Fin (outLen L),
            (cq * (4 * (adv L).length + 2 * outLen L + 3 + (L + seedLen L) + 1) ^ dq + 2) :=
          Finset.sum_le_sum fun k _ => hc_size L k
      _ = outLen L *
            (cq * (4 * (adv L).length + 2 * outLen L + 3 + (L + seedLen L) + 1) ^ dq + 2) := by
          simp
  · rw [congrFun (Circuit.eval_pi (c L) z) k, hc_eval L k z]

/-- Evaluate a raw serialized `CircuitDesc` word `w` on an input bit-list `u` (padding or
truncating `u` to the decoded arity). -/
def evalRawDescAt (w u : List Bool) : Bool :=
  let decoded := rawCircuitDescDecoder.decode w
  let n := decoded.1.1
  let code := decoded.1.2
  Boolean.evalOutput ((u ++ List.replicate n false).take n) code.1 (code.2.getD 0 0)

/-- `evalRawDescAt` is computable in polynomial time on `(w, u)`. -/
@[fun_prop]
theorem computableInPolyTime_evalRawDescAt :
    ComputableInPolyTime (fun p : List Bool × List Bool => evalRawDescAt p.1 p.2)
      (encPair encBits encBits) encBool := by
  have hdec : ComputableInPolyTime
      (fun p : List Bool × List Bool => rawCircuitDescDecoder.decode p.1)
      (encPair encBits encBits)
      (encPair (encPair encUnary Boolean.encCode) encBits) :=
    rawCircuitDescDecoder.computableInPolyTime.comp (fst _ _)
  have hn : ComputableInPolyTime
      (fun p : List Bool × List Bool => (rawCircuitDescDecoder.decode p.1).1.1)
      (encPair encBits encBits) encUnary := hdec.fst'.fst'
  have hcode : ComputableInPolyTime
      (fun p : List Bool × List Bool => (rawCircuitDescDecoder.decode p.1).1.2)
      (encPair encBits encBits) Boolean.encCode := hdec.fst'.snd'
  have hpad : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let n := (rawCircuitDescDecoder.decode p.1).1.1
        (p.2 ++ List.replicate n false).take n)
      (encPair encBits encBits) encBits :=
    bitsTakeWithInput ((snd _ _).bitsAppend ((bitsReplicate false).comp hn)) hn
  have hout : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        (rawCircuitDescDecoder.decode p.1).1.2.2.getD 0 0)
      (encPair encBits encBits) encNat :=
    listGetD_binary (encA := encNat) 0 hcode.snd' (const 0)
  exact Boolean.computableInPolyTime_evalOutput hpad hcode.fst' hout

/-- On any encoded `H : CircuitDesc` and bit-list `u`, `evalRawDescAt (encCircuitDesc H) u` equals
`H.eval (BitString.ofList H.arity u)`. -/
theorem evalRawDescAt_encCircuitDesc (H : CircuitDesc) (u : List Bool) :
    evalRawDescAt (encCircuitDesc H) u = H.eval (BitString.ofList H.arity u) := by
  rw [evalRawDescAt, decode_rawCircuitDescDecoder_encCircuitDesc,
    CircuitDesc.eval_eq_circuit_eval, Circuit.eval_ofList_eq_evalOutput]
  rfl

/-- On `List.ofFn x` (`x : BitString H.arity`), `evalRawDescAt (encCircuitDesc H) (List.ofFn x)`
equals `H.eval x`. -/
theorem evalRawDescAt_encCircuitDesc_ofFn (H : CircuitDesc) (x : BitString H.arity) :
    evalRawDescAt (encCircuitDesc H) (List.ofFn x) = H.eval x := by
  rw [evalRawDescAt_encCircuitDesc, BitString.ofList_ofFn]

/-! ### 2. Witness-Preserving CNF-to-Circuit Reduction and `Lemma 2.3` (`lem:usatransfer`) -/

/-- Fixed 2-input OR De Morgan circuit of size `1`. -/
def orOpCircuit : Circuit Boolean.signature (1 + 1) 1 :=
  Circuit.oneGate (σ := Boolean.signature) Boolean.Op.or id

private theorem eval_orOpCircuit (u v : Fin 1 → Bool) :
    orOpCircuit.eval Boolean.interpretation (Fin.append u v) = fun _ => u 0 || v 0 := by
  funext j
  rw [Subsingleton.elim j 0]
  simp [orOpCircuit, Circuit.eval_oneGate]
  rfl

private theorem size_orOpCircuit : orOpCircuit.size = 1 := by
  simp [orOpCircuit, Circuit.size_oneGate]

/-- Balanced disjunction of a list of 1-output circuits on `n` shared inputs. -/
def balancedOr1 (n : ℕ) (cs : List (Circuit Boolean.signature n 1)) :
    Circuit Boolean.signature n 1 :=
  Circuit.balanced orOpCircuit (constCircuit1 n false) cs

/-- Serialized `CircuitCode` of `balancedOr1 n cs`. -/
theorem code_balancedOr1 (n : ℕ) (cs : List (Circuit Boolean.signature n 1)) :
    (balancedOr1 n cs).code =
      Circuit.balancedCode n orOpCircuit.code ([(.const false, [])], [n])
        (cs.map Circuit.code) := by
  dsimp only [balancedOr1]
  rw [Circuit.code_balanced, code_constCircuit1]

/-- Gate-count bound for `balancedOr1`: at most `1 + (cs.map size).sum + cs.length`. -/
theorem size_balancedOr1_le (n : ℕ) (cs : List (Circuit Boolean.signature n 1)) :
    (balancedOr1 n cs).size ≤ 1 + (cs.map Circuit.size).sum + cs.length := by
  have h := Circuit.size_balanced_le orOpCircuit (constCircuit1 n false) cs
  simpa [balancedOr1, size_orOpCircuit] using h

/-- `balancedOr1` evaluates to `cs.any` of the leaf circuit evaluations. -/
@[simp]
theorem eval_balancedOr1 (n : ℕ) (cs : List (Circuit Boolean.signature n 1)) (x : BitString n) :
    (balancedOr1 n cs).eval Boolean.interpretation x 0 =
      cs.any fun c => c.eval Boolean.interpretation x 0 := by
  have heval := congrFun (Circuit.eval_balanced Boolean.interpretation orOpCircuit
    (constCircuit1 n false) cs x) 0
  rw [balancedOr1, heval]
  have hhom : (cs.balancedFold (fun u v : Fin 1 → Bool => fun _ => u 0 || v 0)
      (fun _ => false) (fun c => c.eval Boolean.interpretation x)) 0 =
      cs.balancedFold (· || ·) false (fun c => c.eval Boolean.interpretation x 0) :=
    List.balancedFold_hom (fun f : Fin 1 → Bool => f 0) (op' := (· || ·))
      (fun _ _ => rfl) cs
  simp only [eval_orOpCircuit]
  have hunit : (constCircuit1 n false).eval Boolean.interpretation x = fun _ => false :=
    funext fun j => by rw [Subsingleton.elim j 0]; simp
  rw [hunit, hhom, List.balancedFold_eq_foldr]
  have hfold_any : ∀ l : List (Circuit Boolean.signature n 1),
      (l.map (fun c => c.eval Boolean.interpretation x 0)).foldr (· || ·) false =
        l.any (fun c => c.eval Boolean.interpretation x 0) := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih => simp [ih]
  exact hfold_any cs

/-- Single-literal circuit over distinct-variable list `vs : List ℕ`. -/
def cnfLitCircuit (vs : List ℕ) (lit : Logic.PL.Literal ℕ) :
    Circuit Boolean.signature vs.length 1 :=
  if h : vs.idxOf lit.1 < vs.length then
    if lit.2 then wireCircuit1 ⟨vs.idxOf lit.1, h⟩
    else notCircuit1 (wireCircuit1 ⟨vs.idxOf lit.1, h⟩)
  else constCircuit1 vs.length false

/-- Clause circuit over distinct-variable list `vs : List ℕ`. -/
def cnfClauseCircuit (vs : List ℕ) (cl : Logic.PL.Clause ℕ) :
    Circuit Boolean.signature vs.length 1 :=
  balancedOr1 vs.length (cl.map (cnfLitCircuit vs))

/-- Distinct-variable witness-preserving circuit for `φ : Logic.PL.CNF ℕ`. -/
def cnfCircuit (φ : Logic.PL.CNF ℕ) : Circuit Boolean.signature φ.distinctVars.length 1 :=
  balancedAnd1 φ.distinctVars.length (φ.map (cnfClauseCircuit φ.distinctVars))

/-- Distinct-variable witness-preserving `CircuitDesc` for `φ : Logic.PL.CNF ℕ`. -/
@[expose, implicit_reducible]
def cnfToCircuitDesc (φ : Logic.PL.CNF ℕ) : CircuitDesc where
  arity := φ.distinctVars.length
  circuit := cnfCircuit φ
  pad := []

private def extendDistinctVars (φ : Logic.PL.CNF ℕ) (x : BitString φ.distinctVars.length)
    (v : ℕ) : Bool :=
  if h : φ.distinctVars.idxOf v < φ.distinctVars.length then
    x ⟨φ.distinctVars.idxOf v, h⟩
  else false

private theorem eval_cnfToCircuitDesc (φ : Logic.PL.CNF ℕ)
    (x : BitString φ.distinctVars.length) :
    (cnfToCircuitDesc φ).eval x = φ.eval (extendDistinctVars φ x) := by
  dsimp only [cnfToCircuitDesc]
  rw [CircuitDesc.eval_mk]
  dsimp only [cnfCircuit]
  rw [Bool.eq_iff_iff, eval_balancedAnd1, List.all_map, List.all_eq_true,
    Logic.PL.CNF.eval, List.all_eq_true]
  refine forall_congr' fun cl => imp_congr_right fun hcl => ?_
  dsimp only [Function.comp_apply, cnfClauseCircuit]
  rw [eval_balancedOr1, List.any_map, List.any_eq_true,
    Logic.PL.Clause.eval, List.any_eq_true]
  refine exists_congr fun lit => and_congr_right fun hlit => ?_
  have hv_vars : lit.1 ∈ φ.vars := Logic.PL.CNF.mem_vars.mpr ⟨cl, hcl, lit.2, by
    rcases lit with ⟨v, b⟩; exact hlit⟩
  have hv_dist : lit.1 ∈ φ.distinctVars := Logic.PL.CNF.mem_distinctVars.mpr hv_vars
  have hlt : φ.distinctVars.idxOf lit.1 < φ.distinctVars.length :=
    List.idxOf_lt_length_iff.mpr hv_dist
  dsimp only [Function.comp_apply, cnfLitCircuit]
  rw [dite_eq_left_of_eq_true (eq_true hlt)]
  rcases lit with ⟨v, (_ | _)⟩ <;> simp [Logic.PL.Literal.eval, extendDistinctVars, hlt]

/-- `cnfToCircuitDesc φ` has the exact same number of satisfying assignments as `φ.modelCount`. -/
theorem card_solSet_cnfToCircuitDesc (φ : Logic.PL.CNF ℕ) :
    (cnfToCircuitDesc φ).solSet.card = φ.modelCount := by
  have hsol_eq : (cnfToCircuitDesc φ).solSet =
      Finset.univ.filter fun x => (cnfToCircuitDesc φ).eval x = true := by
    ext x
    simp
  rw [hsol_eq]
  symm
  let restrictVar (σ : ℕ → Bool) : BitString φ.distinctVars.length :=
    fun i => σ (φ.distinctVars[i.val]'(i.isLt))
  have hnodup := φ.nodup_distinctVars
  refine Logic.PL.CNF.modelCount_eq_card_filter (φ := φ) restrictVar
    (fun x => (cnfToCircuitDesc φ).eval x = true) ?_ ?_
  · intro σ τ _ _
    constructor
    · intro hEq v hv
      have hdist : v ∈ φ.distinctVars := Logic.PL.CNF.mem_distinctVars.mpr hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hdist
      exact congrFun hEq ⟨i, hi⟩
    · intro hall
      funext i
      have hmem : φ.distinctVars[i.val]'(i.isLt) ∈ φ.vars :=
        Logic.PL.CNF.mem_distinctVars.mp (List.getElem_mem i.isLt)
      exact hall _ hmem
  · intro x
    rw [eval_cnfToCircuitDesc]
    constructor
    · intro hx
      refine ⟨extendDistinctVars φ x, hx, ?_⟩
      funext i
      dsimp only [restrictVar, extendDistinctVars]
      have hidx : φ.distinctVars.idxOf (φ.distinctVars[i.val]'(i.isLt)) = i.val :=
        List.Nodup.idxOf_getElem hnodup i.val i.isLt
      simp [hidx, i.isLt]
    · rintro ⟨σ, hσ, rfl⟩
      have hcongr : φ.eval (extendDistinctVars φ (restrictVar σ)) = φ.eval σ := by
        refine Logic.PL.CNF.eval_congr fun v hv => ?_
        have hdist : v ∈ φ.distinctVars := Logic.PL.CNF.mem_distinctVars.mpr hv
        have hlt : φ.distinctVars.idxOf v < φ.distinctVars.length :=
          List.idxOf_lt_length_iff.mpr hdist
        dsimp only [extendDistinctVars, restrictVar]
        rw [dite_eq_left_of_eq_true (eq_true hlt), List.getElem_idxOf hlt]
      rwa [hcongr]

/-- `φ ↦ encCircuitDesc (cnfToCircuitDesc φ)` is computable in polynomial time. -/
theorem computableInPolyTime_cnfToCircuitDesc :
    ComputableInPolyTime (fun φ : Logic.PL.CNF ℕ => encCircuitDesc (cnfToCircuitDesc φ))
      Complexity.encCNF encBits := by
  let litCode (vs : List ℕ) (lit : Logic.PL.Literal ℕ) : Complexity.CircuitCode :=
    let idx := vs.idxOf lit.1
    if idx < vs.length then
      if lit.2 then ([], [idx])
      else Boolean.compCode vs.length
        (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code ([], [idx])
    else ([(.const false, [])], [vs.length])
  have hlit_eq (vs : List ℕ) (lit : Logic.PL.Literal ℕ) :
      (cnfLitCircuit vs lit).code = litCode vs lit := by
    by_cases hlt : vs.idxOf lit.1 < vs.length <;> by_cases hb : lit.2 = true <;>
      simp [cnfLitCircuit, litCode, hlt, hb, code_wireCircuit1, code_notCircuit1,
        code_constCircuit1]
  let clauseCode (vs : List ℕ) (cl : Logic.PL.Clause ℕ) : Complexity.CircuitCode :=
    Circuit.balancedCode vs.length orOpCircuit.code ([(.const false, [])], [vs.length])
      (cl.map (litCode vs))
  have hclause_eq (vs : List ℕ) (cl : Logic.PL.Clause ℕ) :
      (cnfClauseCircuit vs cl).code = clauseCode vs cl := by
    dsimp only [cnfClauseCircuit, clauseCode]
    rw [code_balancedOr1, List.map_map]
    congr 2
    exact funext (hlit_eq vs)
  let fullCode (φ : Logic.PL.CNF ℕ) : Complexity.CircuitCode :=
    let vs := φ.distinctVars
    Circuit.balancedCode vs.length andOpCircuit.code ([(.const true, [])], [vs.length])
      (φ.map (clauseCode vs))
  have hfull_eq (φ : Logic.PL.CNF ℕ) : (cnfCircuit φ).code = fullCode φ := by
    dsimp only [cnfCircuit, fullCode]
    rw [code_balancedAnd1, List.map_map]
    congr 2
    exact funext (hclause_eq φ.distinctVars)
  have hdistinct : ComputableInPolyTime (Logic.PL.CNF.distinctVars (V := ℕ))
      Complexity.encCNF (encList encNat) :=
    Complexity.SAT.computableInPolyTime_distinctVars
  have hn_unary : ComputableInPolyTime (fun φ : Logic.PL.CNF ℕ => φ.distinctVars.length)
      Complexity.encCNF encUnary := by
    simpa [Logic.PL.CNF.length_distinctVars] using Complexity.SAT.computableInPolyTime_numVars
  have hn_bin : ComputableInPolyTime (fun φ : Logic.PL.CNF ℕ => φ.distinctVars.length)
      Complexity.encCNF encNat := unary_to_binary.comp hn_unary
  have hlit_poly : ComputableInPolyTime
      (fun p : List ℕ × Logic.PL.Literal ℕ => litCode p.1 p.2)
      (encPair (encList encNat) (encPair encNat encBool)) Boolean.encCode := by
    have hidx_u : ComputableInPolyTime (fun p : List ℕ × Logic.PL.Literal ℕ => p.1.idxOf p.2.1)
        (encPair (encList encNat) (encPair encNat encBool)) encUnary :=
      idxOfWithInput (fst _ _) (fst _ _ |>.comp (snd _ _))
    have hlen_u : ComputableInPolyTime (fun p : List ℕ × Logic.PL.Literal ℕ => p.1.length)
        (encPair (encList encNat) (encPair encNat encBool)) encUnary := by fun_prop
    have hidx_b := unary_to_binary.comp hidx_u
    have hlen_b := unary_to_binary.comp hlen_u
    have hlt_b : ComputableInPolyTime
        (fun p : List ℕ × Logic.PL.Literal ℕ => decide (p.1.idxOf p.2.1 < p.1.length))
        (encPair (encList encNat) (encPair encNat encBool)) encBool :=
      binary_lt' hidx_b hlen_b
    have hwire_code : ComputableInPolyTime
        (fun p : List ℕ × Logic.PL.Literal ℕ =>
          (([] : List (Boolean.Op × List ℕ)), [p.1.idxOf p.2.1]))
        (encPair (encList encNat) (encPair encNat encBool)) Boolean.encCode :=
      (const []).prod (hidx_b.cons' (const []))
    have hnot_code : ComputableInPolyTime
        (fun p : List ℕ × Logic.PL.Literal ℕ =>
          Boolean.compCode p.1.length
            (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code
            ([], [p.1.idxOf p.2.1]))
        (encPair (encList encNat) (encPair encNat encBool)) Boolean.encCode :=
      Boolean.computableInPolyTime_compCode hlen_b (const _) hwire_code
    have hfalse_code : ComputableInPolyTime
        (fun p : List ℕ × Logic.PL.Literal ℕ =>
          (([(Boolean.Op.const false, ([] : List ℕ))] : List (Boolean.Op × List ℕ)),
            [p.1.length]))
        (encPair (encList encNat) (encPair encNat encBool)) Boolean.encCode :=
      (const [(Boolean.Op.const false, ([] : List ℕ))]).prod (hlen_b.cons' (const []))
    have hinner := ((snd _ _).comp (snd _ _)).ite hwire_code hnot_code
    simpa only [litCode, Function.comp_apply, decide_eq_true_eq] using
      hlt_b.ite hinner hfalse_code
  have hclause_poly : ComputableInPolyTime
      (fun p : List ℕ × Logic.PL.Clause ℕ => clauseCode p.1 p.2)
      (encPair (encList encNat) (encList (encPair encNat encBool))) Boolean.encCode := by
    have hlen_b : ComputableInPolyTime
        (fun p : List ℕ × Logic.PL.Clause ℕ => p.1.length)
        (encPair (encList encNat) (encList (encPair encNat encBool))) encNat :=
      unary_to_binary.comp (by fun_prop)
    have hunit : ComputableInPolyTime
        (fun p : List ℕ × Logic.PL.Clause ℕ =>
          (([(Boolean.Op.const false, ([] : List ℕ))] : List (Boolean.Op × List ℕ)),
            [p.1.length]))
        (encPair (encList encNat) (encList (encPair encNat encBool))) Boolean.encCode :=
      (const [(Boolean.Op.const false, ([] : List ℕ))]).prod (hlen_b.cons' (const []))
    have hlits : ComputableInPolyTime
        (fun p : List ℕ × Logic.PL.Clause ℕ => p.2.map (litCode p.1))
        (encPair (encList encNat) (encList (encPair encNat encBool)))
        (encList Boolean.encCode) :=
      mapWith hlit_poly (fst _ _) (snd _ _)
    exact Circuit.computableInPolyTime_balancedCode hlen_b (const orOpCircuit.code) hunit hlits
  have hclauses_list : ComputableInPolyTime
      (fun φ : Logic.PL.CNF ℕ => φ.map (clauseCode φ.distinctVars))
      Complexity.encCNF (encList Boolean.encCode) := by
    have hid_clauses : ComputableInPolyTime
        (fun φ : Logic.PL.CNF ℕ => (φ : List (Logic.PL.Clause ℕ)))
        Complexity.encCNF (encList (encList (encPair encNat encBool))) :=
      of_eq fun _ => rfl
    exact mapWith hclause_poly hdistinct hid_clauses
  have hfull_poly : ComputableInPolyTime fullCode Complexity.encCNF Boolean.encCode := by
    have hunit : ComputableInPolyTime
        (fun φ : Logic.PL.CNF ℕ =>
          (([(Boolean.Op.const true, ([] : List ℕ))] : List (Boolean.Op × List ℕ)),
            [φ.distinctVars.length]))
        Complexity.encCNF Boolean.encCode :=
      (const [(Boolean.Op.const true, ([] : List ℕ))]).prod (hn_bin.cons' (const []))
    exact Circuit.computableInPolyTime_balancedCode hn_bin (const andOpCircuit.code)
      hunit hclauses_list
  have hpair : ComputableInPolyTime
      (fun φ : Logic.PL.CNF ℕ => ((φ.distinctVars.length, fullCode φ), ([] : List Bool)))
      Complexity.encCNF (encPair (encPair encUnary Boolean.encCode) encBits) :=
    (hn_unary.prod hfull_poly).prod (const [])
  have hraw : ComputableInPolyTime
      (fun φ : Logic.PL.CNF ℕ =>
        encPair (encPair encUnary Boolean.encCode) encBits
          ((φ.distinctVars.length, fullCode φ), []))
      Complexity.encCNF encBits :=
    (of_eq (encOut := encBits) fun _ => rfl).comp hpair
  refine hraw.of_enc_eq fun φ => ?_
  simp [CircuitDesc.encCircuitDesc_apply, cnfToCircuitDesc, hfull_eq]

/-- **Nonuniform Valiant–Vazirani collapse**: if `PromiseUSAT` on CNF formulas is separated by a
problem in `PPolyOn encCNF`, then `NP enc ⊆ PPolyOn enc` for every instance encoding `enc`. -/
theorem valiantVazirani_nonuniform_collapse
    (hUSAT : Complexity.PromiseUSAT ∈ Complexity.promiseClass (Boolean.PPolyOn Complexity.encCNF))
    {α : Type} (enc : α ↪ List Bool) :
    Complexity.NP enc ⊆ Boolean.PPolyOn enc := by
  classical
  suffices hSAT : Complexity.SAT ∈ Boolean.PPolyOn Complexity.encCNF by
    intro A hA
    exact (Complexity.CookLevin.SAT_npHard enc A hA).mem_PPolyOn hSAT
  obtain ⟨B, ⟨LB, hLB, hBLB⟩, hyesB, hnoB⟩ := hUSAT
  let queries : Logic.PL.CNF ℕ × List Bool → List (List Bool) := fun x =>
    let N := (Complexity.encCNF x.1).length
    (BitString.listRows (11 * (N + 3)) ((N + 2) ^ 2) x.2).map
      fun b => Complexity.encCNF (Complexity.ValiantVazirani.reduce (x.1, b))
  have hreduce := Complexity.ValiantVazirani.computableInPolyTime_reduce
  have hqueries_poly : ComputableInPolyTime queries
      (encPair Complexity.encCNF encBits) (encList encBits) := by
    dsimp only [queries]
    fun_prop
  obtain ⟨cr, dr, hred_len⟩ := hreduce.polyBounded_length.exists_le
  let QBound : Polynomial ℕ :=
    Polynomial.C cr * (2 * Polynomial.X + 1 + (Polynomial.X + 2) ^ 2 + 1) ^ dr
  have hq_len (φ : Logic.PL.CNF ℕ) (b : List Bool)
      (hb : b.length = ((Complexity.encCNF φ).length + 2) ^ 2) :
      (Complexity.encCNF (Complexity.ValiantVazirani.reduce (φ, b))).length ≤
        QBound.eval (Complexity.encCNF φ).length := by
    refine (hred_len (φ, b)).trans ?_
    simp only [length_encPair, encBits_apply, hb, QBound, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_ofNat]
    exact le_rfl
  obtain ⟨S, W, _, α_adv, -, hα_poly, h_eval⟩ := Boolean.PPoly.exists_evalAdvice hLB QBound
  let V_adv : List Bool × (Logic.PL.CNF ℕ × List Bool) → Bool := fun p =>
    let n := (Complexity.encCNF p.2.1).length
    (queries p.2).any fun w => Boolean.evalAdvice (S.eval n) (W.eval n) p.1 w
  have hV_adv : ComputableInPolyTime V_adv
      (encPair encBits (encPair Complexity.encCNF encBits)) encBool := by
    have hn_u : ComputableInPolyTime
        (fun p : List Bool × (Logic.PL.CNF ℕ × List Bool) => (Complexity.encCNF p.2.1).length)
        (encPair encBits (encPair Complexity.encCNF encBits)) encUnary := by fun_prop
    have hq_list : ComputableInPolyTime
        (fun p : List Bool × (Logic.PL.CNF ℕ × List Bool) => queries p.2)
        (encPair encBits (encPair Complexity.encCNF encBits)) (encList encBits) :=
      hqueries_poly.comp (snd _ _)
    refine anyWithInput hq_list ?_
    exact Boolean.computableInPolyTime_evalAdvice_eval S W
      (hn_u.comp (fst _ _)) ((fst _ _).comp (fst _ _)) (snd _ _)
  obtain ⟨L_V, hL_V, hLV_iff⟩ := Boolean.PPoly.exists_of_polyTime hV_adv
  let randLen : ℕ → ℕ := fun n => 11 * (n + 3) * (n + 2) ^ 2
  have hrand_poly : PolynomiallyBounded randLen := by dsimp only [randLen]; fun_prop
  let F_slice (n : ℕ) : BitString (n + randLen n) → Bool := fun y =>
    let u := frame (α_adv n)
    let a : Fin u.length → Bool := fun j => u[j]
    L_V.slice (u.length + (2 * n + 1 + randLen n))
      (Boolean.substitute (Boolean.prependInputs a)
        (Boolean.substitute (Boolean.frameWiring n (randLen n)) y))
  have hF_comp : PolynomiallyBounded fun n =>
      complexity Boolean.interpretation (single (F_slice n)) := by
    set qV := fun N => complexity Boolean.interpretation (single (L_V.slice N))
    have hqV : PolynomiallyBounded qV := hL_V
    refine PolynomiallyBounded.mono_of_le
      (g := fun n => qV (2 * (α_adv n).length + 1 + (2 * n + 1 + randLen n)) + 4)
      (by fun_prop) fun n => ?_
    dsimp only [F_slice]
    calc complexity Boolean.interpretation
          (single fun y => L_V.slice ((frame (α_adv n)).length + (2 * n + 1 + randLen n))
            (Boolean.substitute (Boolean.prependInputs fun j => (frame (α_adv n))[j])
              (Boolean.substitute (Boolean.frameWiring n (randLen n)) y)))
        ≤ complexity Boolean.interpretation
            (single fun z => L_V.slice ((frame (α_adv n)).length + (2 * n + 1 + randLen n))
              (Boolean.substitute (Boolean.prependInputs fun j => (frame (α_adv n))[j]) z)) + 2 :=
          Boolean.complexity_substitute_le (Boolean.frameWiring n (randLen n))
            (fun z => L_V.slice ((frame (α_adv n)).length + (2 * n + 1 + randLen n))
              (Boolean.substitute (Boolean.prependInputs fun j => (frame (α_adv n))[j]) z))
      _ ≤ (complexity Boolean.interpretation
            (single (L_V.slice ((frame (α_adv n)).length + (2 * n + 1 + randLen n)))) + 2) + 2 :=
          Nat.add_le_add_right
            (Boolean.complexity_substitute_le
              (Boolean.prependInputs fun j => (frame (α_adv n))[j])
              (L_V.slice ((frame (α_adv n)).length + (2 * n + 1 + randLen n)))) 2
      _ = qV (2 * (α_adv n).length + 1 + (2 * n + 1 + randLen n)) + 4 := by
          dsimp only [qV]
          rw [length_frame]
  have hF_eval {n : ℕ} {x : Fin n → Bool} {φ : Logic.PL.CNF ℕ}
      (hφ : Complexity.encCNF φ = List.ofFn x) (r : Fin (randLen n) → Bool) :
      F_slice n (Fin.append x r) = true ↔ V_adv (α_adv n, (φ, List.ofFn r)) = true := by
    dsimp only [F_slice]
    rw [Language.slice_eq_true_iff, Boolean.substitute_prependInputs, List.ofFn_fin_append]
    have ha_eq : (List.ofFn fun j : Fin (frame (α_adv n)).length => (frame (α_adv n))[j]) =
        frame (α_adv n) := by
      simpa only [Fin.getElem_fin] using List.ofFn_getElem (xs := frame (α_adv n))
    rw [ha_eq, Boolean.ofFn_substitute_frameWiring, ← hφ, hLV_iff]
    rfl
  obtain ⟨L_SAT, hL_SAT, hSAT_slice⟩ := Boolean.PPoly.exists_of_oneSidedError F_slice hF_comp
    (Language.encodes Complexity.encCNF)
    (Language.encodesMember Complexity.encCNF Complexity.SAT)
    (fun n x ⟨φ, hφ⟩ hx => by
      have hφSAT : φ ∈ Complexity.SAT := (Language.encodesMember_eq_true_iff hφ).mp hx
      have hn_eq : (Complexity.encCNF φ).length = n := by rw [hφ, List.length_ofFn]
      have hvars : φ.vars.length ≤ n := by
        rw [← hn_eq]
        exact Complexity.SAT.length_vars_le φ
      have hrb : Complexity.ValiantVazirani.randomBits φ ≤ (n + 2) ^ 2 :=
        (Complexity.ValiantVazirani.randomBits_le φ).trans
          (Nat.pow_le_pow_left (by omega) 2)
      have hvv := Complexity.ValiantVazirani.two_pow_le_two_mul_card_exists_row (M := n + 3)
        (by omega) (fun b => Complexity.ValiantVazirani.reduce (φ, b) ∈ Complexity.USAT)
        ((Complexity.ValiantVazirani.three_mul_two_pow_le_card_reduce_mem_USAT hφSAT hrb).trans
          (Nat.mul_le_mul_right _ (by omega)))
      refine hvv.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card fun r hr => ?_))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      obtain ⟨b, hb_mem, hb_usat⟩ := hr
      rw [hF_eval hφ r]
      dsimp only [V_adv, queries]
      rw [hn_eq, List.any_eq_true]
      have hb_len : b.length = (n + 2) ^ 2 := BitString.length_of_mem_listRows hb_mem
      have hq_bound : (Complexity.encCNF (Complexity.ValiantVazirani.reduce (φ, b))).length ≤
          QBound.eval n := by
        rw [← hn_eq]
        exact hq_len φ b (by rwa [hn_eq])
      refine ⟨Complexity.encCNF (Complexity.ValiantVazirani.reduce (φ, b)),
        List.mem_map.mpr ⟨b, hb_mem, rfl⟩, ?_⟩
      rw [h_eval n _ hq_bound, ← hBLB]
      exact hyesB hb_usat)
    (fun n x ⟨φ, hφ⟩ hx r => by
      have hφUNSAT : φ ∈ Complexity.UNSAT := fun hsat =>
        Bool.noConfusion
          (hx.symm.trans ((Language.encodesMember_eq_true_iff hφ).mpr hsat))
      have hn_eq : (Complexity.encCNF φ).length = n := by rw [hφ, List.length_ofFn]
      rw [Bool.eq_false_iff]
      intro htrue
      rw [hF_eval hφ r] at htrue
      dsimp only [V_adv, queries] at htrue
      rw [hn_eq, List.any_eq_true] at htrue
      obtain ⟨w, hw_mem, hw_eval⟩ := htrue
      obtain ⟨b, hb_mem, rfl⟩ := List.mem_map.mp hw_mem
      have hb_len : b.length = (n + 2) ^ 2 := BitString.length_of_mem_listRows hb_mem
      have hq_bound : (Complexity.encCNF (Complexity.ValiantVazirani.reduce (φ, b))).length ≤
          QBound.eval n := by
        rw [← hn_eq]
        exact hq_len φ b (by rwa [hn_eq])
      have hmemB : Complexity.ValiantVazirani.reduce (φ, b) ∈ B :=
        (hBLB _).mpr ((h_eval n _ hq_bound).mp hw_eval)
      have hmemUNSAT := Complexity.ValiantVazirani.reduce_mem_UNSAT hφUNSAT b
      exact Set.disjoint_left.mp hnoB hmemB hmemUNSAT)
  exact ⟨L_SAT, hL_SAT, Language.mem_iff_of_slice_eq_encodesMember hSAT_slice⟩

/-- **Lemma 2.3 (`lem:usatransfer`, deterministic circuit form)**: If `PromiseCircuitUSAT` has
nonuniform polynomial-size circuits (`PromiseCircuitUSAT ∈ PromisePPoly`), then
`NP encBits ⊆ PPolyOn encBits`. -/
theorem lem_usatransfer (h : PromiseCircuitUSAT ∈ Complexity.PromisePPoly) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  obtain ⟨M, hM, hyesM, hnoM⟩ := h
  let red : Logic.PL.CNF ℕ → List Bool := fun φ => encCircuitDesc (cnfToCircuitDesc φ)
  have hred_poly : Complexity.PolyTimeReducible Complexity.encCNF encBits
      {φ : Logic.PL.CNF ℕ | red φ ∈ M} (M : Set (List Bool)) :=
    ⟨red, computableInPolyTime_cnfToCircuitDesc, fun _ => Iff.rfl⟩
  have hB_ppoly : {φ : Logic.PL.CNF ℕ | red φ ∈ M} ∈ Boolean.PPolyOn Complexity.encCNF :=
    hred_poly.mem_PPolyOn (Boolean.mem_PPolyOn_encBits_iff.mpr hM)
  refine valiantVazirani_nonuniform_collapse ⟨{φ | red φ ∈ M}, hB_ppoly, ?_, ?_⟩ encBits
  · intro φ hφ
    have h1 : φ.modelCount = 1 :=
      (Logic.PL.CNF.modelCount_eq_one_iff (φ := φ)).mpr (Complexity.mem_USAT.mp hφ)
    have hyes : cnfToCircuitDesc φ ∈ YesCircuit := by
      change (cnfToCircuitDesc φ).solSet.card = 1
      rw [card_solSet_cnfToCircuitDesc, h1]
    exact hyesM ⟨cnfToCircuitDesc φ, hyes, rfl⟩
  · refine Set.disjoint_left.mpr fun φ hφM hφUNSAT => ?_
    have h0 : φ.modelCount = 0 := by
      by_contra hpos
      exact hφUNSAT ((Logic.PL.CNF.modelCount_pos_iff (φ := φ)).mp (Nat.pos_of_ne_zero hpos))
    have hno : cnfToCircuitDesc φ ∈ NoCircuit := by
      change (cnfToCircuitDesc φ).solSet.card = 0
      rw [card_solSet_cnfToCircuitDesc, h0]
    exact Set.disjoint_left.mp hnoM hφM ⟨cnfToCircuitDesc φ, hno, rfl⟩

/-- A promise problem `Q` over bitstrings has a *bounded-error randomized polynomial-size circuit
family* if there exist polynomially bounded `seedLen` and circuits `C L` of polynomial size
accepting every `w ∈ Q.yes` with probability `≥ 2 / 3` and rejecting every `w ∈ Q.no` with
probability `≥ 2 / 3`. -/
@[expose]
def HasBoundedErrorPromiseCircuits (Q : Complexity.PromiseProblem (List Bool)) : Prop :=
  ∃ (seedLen : ℕ → ℕ) (C : ∀ L : ℕ, Circuit Boolean.signature (L + seedLen L) 1),
    PolynomiallyBounded seedLen ∧
    PolynomiallyBounded (fun L => (C L).size) ∧
    (∀ (L : ℕ) (x : BitString L), List.ofFn x ∈ Q.yes →
      2 * 2 ^ seedLen L ≤
        3 * ((Finset.univ : Finset (BitString (seedLen L))).filter fun ρ =>
          (C L).eval Boolean.interpretation (Fin.append x ρ) 0 = true).card) ∧
    (∀ (L : ℕ) (x : BitString L), List.ofFn x ∈ Q.no →
      2 * 2 ^ seedLen L ≤
        3 * ((Finset.univ : Finset (BitString (seedLen L))).filter fun ρ =>
          (C L).eval Boolean.interpretation (Fin.append x ρ) 0 = false).card)

/-- **Lemma 2.3 (`lem:usatransfer`, bounded-error randomized circuit form)**: A bounded-error
randomized polynomial-size circuit family for `PromiseCircuitUSAT` also implies
`NP encBits ⊆ PPolyOn encBits`. -/
theorem lem_usatransfer_randomized (h : HasBoundedErrorPromiseCircuits PromiseCircuitUSAT) :
    Complexity.NP encBits ⊆ Boolean.PPolyOn encBits := by
  classical
  obtain ⟨seedLen, C, _, hsize, hyes, hno⟩ := h
  let F (n : ℕ) : BitString (n + seedLen n) → Bool := fun z =>
    (C n).eval Boolean.interpretation z 0
  have hF : PolynomiallyBounded fun n => complexity Boolean.interpretation (single (F n)) :=
    hsize.mono_of_le fun n =>
      complexity_le_of_computes (C n) fun z => funext fun j => by rw [Subsingleton.elim j 0]; rfl
  let S (n : ℕ) : Set (Fin n → Bool) :=
    {x | List.ofFn x ∈ PromiseCircuitUSAT.yes ∪ PromiseCircuitUSAT.no}
  let g (n : ℕ) : BitString n → Bool := fun x =>
    decide (List.ofFn x ∈ PromiseCircuitUSAT.yes)
  obtain ⟨L_det, hL_det, hslice⟩ := Boolean.PPoly.exists_of_boundedError F hF S g
    (fun n x hx => by
      rcases hx with hx_yes | hx_no
      · rw [show g n x = true from decide_eq_true hx_yes]
        exact hyes n x hx_yes
      · have hnot_yes : List.ofFn x ∉ PromiseCircuitUSAT.yes :=
          Set.disjoint_right.mp PromiseCircuitUSAT.disjoint hx_no
        rw [show g n x = false from decide_eq_false hnot_yes]
        exact hno n x hx_no)
  refine lem_usatransfer ⟨L_det, hL_det, ?_, ?_⟩
  · intro w hw
    let x : Fin w.length → Bool := fun i => w[i.val]'(i.isLt)
    have hx_ofFn : List.ofFn x = w := List.ofFn_getElem
    have hyes_x : List.ofFn x ∈ PromiseCircuitUSAT.yes := hx_ofFn.symm ▸ hw
    have hxS : x ∈ S w.length := .inl hyes_x
    have hsl := hslice w.length x hxS
    rw [show g w.length x = true from decide_eq_true hyes_x] at hsl
    rwa [Language.slice_eq_true_iff, hx_ofFn] at hsl
  · refine Set.disjoint_right.mpr fun w hw hL => ?_
    let x : Fin w.length → Bool := fun i => w[i.val]'(i.isLt)
    have hx_ofFn : List.ofFn x = w := List.ofFn_getElem
    have hno_x : List.ofFn x ∈ PromiseCircuitUSAT.no := hx_ofFn.symm ▸ hw
    have hxS : x ∈ S w.length := .inr hno_x
    have hnot_yes : w ∉ PromiseCircuitUSAT.yes :=
      Set.disjoint_right.mp PromiseCircuitUSAT.disjoint hw
    have hsl := hslice w.length x hxS
    have hslice_true : L_det.slice w.length x = true := by
      rw [Language.slice_eq_true_iff, hx_ofFn]
      exact hL
    rw [hslice_true] at hsl
    simp [g, hx_ofFn, hnot_yes] at hsl

/-! ### 3. The Affine-Hashing Benchmark (`Lemma 2.4`, `lem:zerohash`) -/

/-- **Lemma 2.4 (`lem:zerohash`, conditional part)**: For every nonempty affine subspace
`W ⊆ Fin n → ZMod 2` of dimension `m`, a uniform binary matrix `A : Matrix (Fin m) (Fin n) (ZMod 2)`
satisfies `#{x ∈ W | A.mulVec x = 0} = 1` with probability at least `1 / 4`. -/
theorem lem_zerohash_conditional {n m : ℕ}
    (W : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hW : (W : Set (Fin n → ZMod 2)).Nonempty)
    (hm : Module.finrank (ZMod 2) W.direction = m) :
    (1 / 4 : ℝ) ≤
      (((Finset.univ : Finset (Matrix (Fin m) (Fin n) (ZMod 2))).filter fun A =>
        ((BinaryAffine.affineFinset W).filter fun x => A.mulVec x = 0).card = 1).card : ℝ) /
        (2 : ℝ) ^ (m * n) :=
  BinaryAffine.quarter_le_prob_affine_inter_ker_eq_one W hW hm

/-- **Lemma 2.4 (`lem:zerohash`, dimension-free bound)**: For every `n, d : ℕ` and every nonempty
affine subspace `W ⊆ Fin n → ZMod 2` of dimension at most `d`, choosing `i ∈ {0, …, d}` uniformly
and then `A ∈ (ZMod 2)^{i × n}` uniformly isolates `W ∩ ker(A)` with probability at least
`1 / (4 * (d + 1))`. -/
theorem lem_zerohash {n d : ℕ}
    (W : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hW : (W : Set (Fin n → ZMod 2)).Nonempty)
    (hd : Module.finrank (ZMod 2) W.direction ≤ d) :
    (1 : ℝ) / (4 * ((d : ℝ) + 1)) ≤
      (1 / ((d : ℝ) + 1)) * ∑ i : Fin (d + 1),
        (((Finset.univ : Finset (Matrix (Fin i.val) (Fin n) (ZMod 2))).filter fun A =>
          ((BinaryAffine.affineFinset W).filter fun x => A.mulVec x = 0).card = 1).card : ℝ) /
          (2 : ℝ) ^ (i.val * n) :=
  BinaryAffine.inv_four_mul_succ_le_avg_prob_zeroHash W hW hd

/-! ### 4. Prefix Self-Reduction Pruning Transformation (`Corollary 3.14` Converse) -/

/-- Exact point-indicator circuit on `n` inputs accepting exclusively `BitString.ofList n
target`. -/
def pointIndicatorCircuit (n : ℕ) (target : List Bool) : Circuit Boolean.signature n 1 :=
  balancedAnd1 n ((List.finRange n).map fun i =>
    if target.getD i.val false then wireCircuit1 i else notCircuit1 (wireCircuit1 i))

/-- `pointIndicatorCircuit n target` evaluates to `true` on `x` iff `x = BitString.ofList n
target`. -/
theorem eval_pointIndicatorCircuit_eq_true_iff (n : ℕ) (target : List Bool) (x : BitString n) :
    (pointIndicatorCircuit n target).eval Boolean.interpretation x 0 = true ↔
      x = BitString.ofList n target := by
  dsimp only [pointIndicatorCircuit]
  rw [eval_balancedAnd1, List.all_map, List.all_eq_true]
  constructor
  · intro hall
    funext i
    have hi := hall i (List.mem_finRange i)
    dsimp only [Function.comp_apply] at hi
    change x i = target.getD i.val false
    cases hb : target.getD i.val false
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, eval_notCircuit1, eval_wireCircuit1,
        Bool.not_eq_true'] at hi
      exact hi
    · simp only [hb, ↓reduceIte, eval_wireCircuit1] at hi
      exact hi
  · rintro rfl i _
    dsimp only [Function.comp_apply]
    change (if target.getD i.val false then wireCircuit1 i
      else notCircuit1 (wireCircuit1 i)).eval Boolean.interpretation
        (fun j => target.getD j.val false) 0 = true
    cases hb : target.getD i.val false
    · simp only [Bool.false_eq_true, ↓reduceIte, eval_notCircuit1, eval_wireCircuit1,
        Bool.not_eq_true']
      exact hb
    · simp only [↓reduceIte, eval_wireCircuit1]
      exact hb

/-- Gate-count bound for `pointIndicatorCircuit n target`: at most `2 * n + 1`. -/
theorem size_pointIndicatorCircuit_le (n : ℕ) (target : List Bool) :
    (pointIndicatorCircuit n target).size ≤ 2 * n + 1 := by
  dsimp only [pointIndicatorCircuit]
  set cs := (List.finRange n).map fun i : Fin n =>
    if target.getD i.val false then wireCircuit1 i else notCircuit1 (wireCircuit1 i)
  have hbal := size_balancedAnd1_le n cs
  have hsum : (cs.map Circuit.size).sum ≤ n := by
    have h := List.sum_le_length_nsmul (cs.map Circuit.size) 1 fun s hs => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      cases target.getD i.val false
      · simp only [Bool.false_eq_true, ↓reduceIte, size_notCircuit1, size_wireCircuit1, zero_add,
          le_refl]
      · simp only [↓reduceIte, size_wireCircuit1, Nat.zero_le]
    simpa [cs] using h
  have hlen : cs.length = n := by simp [cs]
  omega

private def pointIndicatorCode (n : ℕ) (target : List Bool) : Complexity.CircuitCode :=
  Circuit.balancedCode n andOpCircuit.code ([(.const true, [])], [n])
    ((List.range n).map fun i =>
      if target.getD i false then ([], [i])
      else Boolean.compCode n
        (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code ([], [i]))

private theorem code_pointIndicatorCircuit (n : ℕ) (target : List Bool) :
    (pointIndicatorCircuit n target).code = pointIndicatorCode n target := by
  dsimp only [pointIndicatorCircuit, pointIndicatorCode]
  rw [code_balancedAnd1]
  congr 1
  refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
  simp only [List.length_map, List.length_finRange] at hi₁
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.val_cast]
  cases target.getD i false
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [code_notCircuit1, code_wireCircuit1]
    rfl
  · simp only [↓reduceIte]
    rw [code_wireCircuit1]
    rfl

/-- **Prefix self-reduction pruning (`Corollary 3.14` converse)**: If `NP encBits ⊆ PPolyOn
encBits`, then there exists a deterministic (`seedLen = 0`) polynomial-size `PruningTransformation`
whose output isolates a unique witness (`isolationProb = 1`) on every satisfiable circuit `H` (and
hence on every affine circuit at every length). -/
theorem exists_pruningTransformation_of_NP_subset_PPoly
    (hNP : Complexity.NP encBits ⊆ Boolean.PPolyOn encBits) :
    ∃ I : PruningTransformation,
      (∀ L, I.seedLen L = 0) ∧
      ∀ H : CircuitDesc, H.solSet.Nonempty → I.isolationProb H = 1 := by
  let arityOfWord (w : List Bool) : ℕ := (rawCircuitDescDecoder.decode w).1.1
  have harity_le_len (w : List Bool) : arityOfWord w ≤ w.length :=
    fst_fst_decode_rawCircuitDescDecoder_le w
  let PrefixExtLang : Language Bool :=
    {z : List Bool |
      z = encPair encBits encBits (unframe z, dropFrame z) ∧
      ∃ suff : List Bool,
        suff.length = arityOfWord (unframe z) - (dropFrame z).length ∧
        evalRawDescAt (unframe z) (dropFrame z ++ suff) = true}
  have hPrefixNP : (PrefixExtLang : Set (List Bool)) ∈ Complexity.NP encBits := by
    let V : List Bool × List Bool → Bool := fun p =>
      let z := p.1
      let w := unframe z
      let pref := dropFrame z
      decide (z = encPair encBits encBits (w, pref)) &&
        evalRawDescAt w (pref ++ p.2.take (arityOfWord w - pref.length))
    have hdec_w : ComputableInPolyTime (fun p : List Bool × List Bool =>
        rawCircuitDescDecoder.decode (unframe p.1))
        (encPair encBits encBits)
        (encPair (encPair encUnary Boolean.encCode) encBits) :=
      rawCircuitDescDecoder.computableInPolyTime.comp (by fun_prop)
    have harity_u : ComputableInPolyTime
        (fun p : List Bool × List Bool => arityOfWord (unframe p.1))
        (encPair encBits encBits) encUnary := hdec_w.fst'.fst'
    have hrem_u : ComputableInPolyTime
        (fun p : List Bool × List Bool => arityOfWord (unframe p.1) - (dropFrame p.1).length)
        (encPair encBits encBits) encUnary := by fun_prop
    have hV_poly : ComputableInPolyTime V (encPair encBits encBits) encBool := by
      dsimp only [V]
      have hpair_eq : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            decide (p.1 = encPair encBits encBits (unframe p.1, dropFrame p.1)))
          (encPair encBits encBits) encBool := by fun_prop
      have harg2 : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            dropFrame p.1 ++ p.2.take (arityOfWord (unframe p.1) - (dropFrame p.1).length))
          (encPair encBits encBits) encBits :=
        (by fun_prop : ComputableInPolyTime (fun p : List Bool × List Bool => dropFrame p.1) _ _)
          |>.bitsAppend (bitsTakeWithInput (snd _ _) hrem_u)
      have heval : ComputableInPolyTime
          (fun p : List Bool × List Bool =>
            evalRawDescAt (unframe p.1)
              (dropFrame p.1 ++ p.2.take (arityOfWord (unframe p.1) - (dropFrame p.1).length)))
          (encPair encBits encBits) encBool :=
        computableInPolyTime_evalRawDescAt.comp ((by fun_prop : ComputableInPolyTime
          (fun p : List Bool × List Bool => unframe p.1) _ _).prod harg2)
      exact bool_and' hpair_eq heval
    refine ⟨Polynomial.X, V, hV_poly, fun z => ?_⟩
    simp only [Polynomial.eval_X, encBits_apply, V, Bool.and_eq_true, decide_eq_true_eq]
    have hrem_le : arityOfWord (unframe z) - (dropFrame z).length ≤ z.length :=
      (Nat.sub_le _ _).trans ((harity_le_len (unframe z)).trans (length_unframe_le z))
    constructor
    · rintro ⟨hframe, suff, hsuff_len, heval⟩
      obtain ⟨cert, hcert_len, htake⟩ :=
        (List.exists_length_eq_take_iff
          (P := fun s => evalRawDescAt (unframe z) (dropFrame z ++ s) = true) hrem_le).mpr
          ⟨suff, hsuff_len, heval⟩
      exact ⟨cert, hcert_len, hframe, htake⟩
    · rintro ⟨cert, hcert_len, hframe, heval⟩
      exact ⟨hframe, cert.take (arityOfWord (unframe z) - (dropFrame z).length),
        List.length_take_of_le (hcert_len ▸ hrem_le), heval⟩
  have hPrefixPPoly : PrefixExtLang ∈ Boolean.PPoly :=
    Boolean.mem_PPolyOn_encBits_iff.mp (hNP hPrefixNP)
  let QBound : Polynomial ℕ := 3 * Polynomial.X + 2
  obtain ⟨S, W, _, α_adv, -, hα_poly, h_eval⟩ :=
    Boolean.PPoly.exists_evalAdvice hPrefixPPoly QBound
  let outPoly : Polynomial ℕ :=
    2 * (2 * Polynomial.X + 1 +
      (2 * (2 * Polynomial.X + 1) * (23 + 8 * (3 * Polynomial.X + 1)) + 1 +
        (2 * (3 * Polynomial.X + 1) + 1))) + 10
  let outLen (L : ℕ) : ℕ := outPoly.eval L
  have hout_eval (L : ℕ) : outLen L =
      2 * (2 * L + 1 + (2 * (2 * L + 1) * (23 + 8 * (3 * L + 1)) + 1 +
        (2 * (3 * L + 1) + 1))) + 10 := by
    dsimp only [outLen, outPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_one, Polynomial.eval_X]
  have hout_poly : PolynomiallyBounded outLen := by
    refine PolynomiallyBounded.mono_of_le
      (g := fun L =>
        2 * (2 * L + 1 + (2 * (2 * L + 1) * (23 + 8 * (3 * L + 1)) + 1 +
          (2 * (3 * L + 1) + 1))) + 10)
      (by fun_prop) fun L => (hout_eval L).le
  let searchStep (par : List Bool × List Bool) (pref : List Bool) : List Bool :=
    let adv := par.1
    let w := par.2
    let L := w.length
    let q0 := encPair encBits encBits (w, pref ++ [false])
    let bit := if Boolean.evalAdvice (S.eval L) (W.eval L) adv q0 then false else true
    pref ++ [bit]
  let buildRawOut (adv w : List Bool) : List Bool :=
    let L := w.length
    let n := arityOfWord w
    let sat := Boolean.evalAdvice (S.eval L) (W.eval L) adv (encPair encBits encBits (w, []))
    let chosenCode : Complexity.CircuitCode :=
      if sat then
        let witness := (searchStep (adv, w))^[n] []
        pointIndicatorCode n witness
      else ([(.const false, [])], [n])
    let baseWord := encPair (encPair encUnary Boolean.encCode) encBits ((n, chosenCode), [])
    baseWord ++ List.replicate (outLen L - baseWord.length) false
  have hstep_poly : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × List Bool => searchStep p.1 p.2)
      (encPair (encPair encBits encBits) encBits) encBits := by
    have hL_u : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool => p.1.2.length)
        (encPair (encPair encBits encBits) encBits) encUnary := by fun_prop
    have hq0 : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool =>
          encPair encBits encBits (p.1.2, p.2 ++ [false]))
        (encPair (encPair encBits encBits) encBits) encBits := by
      have hp : ComputableInPolyTime
          (fun p : (List Bool × List Bool) × List Bool => (p.1.2, p.2 ++ [false]))
          (encPair (encPair encBits encBits) encBits) (encPair encBits encBits) :=
        ((snd _ _).comp (fst _ _)).prod ((snd _ _).bitsAppend (const [false]))
      exact (of_eq (encOut := encBits) fun _ => rfl).comp hp
    have hadv_call : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool =>
          Boolean.evalAdvice (S.eval p.1.2.length) (W.eval p.1.2.length) p.1.1
            (encPair encBits encBits (p.1.2, p.2 ++ [false])))
        (encPair (encPair encBits encBits) encBits) encBool :=
      Boolean.computableInPolyTime_evalAdvice_eval S W hL_u
        ((fst _ _).comp (fst _ _)) hq0
    have hbit_list : ComputableInPolyTime
        (fun p : (List Bool × List Bool) × List Bool =>
          [if Boolean.evalAdvice (S.eval p.1.2.length) (W.eval p.1.2.length) p.1.1
              (encPair encBits encBits (p.1.2, p.2 ++ [false])) then false else true])
        (encPair (encPair encBits encBits) encBits) encBits := by
      convert hadv_call.ite (const (encOut := encBits) [false])
        (const (encOut := encBits) [true]) using 1
      funext _
      split_ifs <;> rfl
    exact (snd _ _).bitsAppend hbit_list
  have hsearch_len : ∀ par : List Bool × List Bool, ∀ i : ℕ,
      ((searchStep par)^[i] []).length = i := by
    intro par i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [searchStep]
      rw [List.length_append, ih, List.length_singleton]
  have hpind_poly : ComputableInPolyTime
      (fun p : ℕ × List Bool => pointIndicatorCode p.1 p.2)
      (encPair encUnary encBits) Boolean.encCode := by
    have hn_b : ComputableInPolyTime (fun p : ℕ × List Bool => p.1)
        (encPair encUnary encBits) encNat := unary_to_binary.comp (fst _ _)
    have hunit : ComputableInPolyTime
        (fun p : ℕ × List Bool =>
          (([(Boolean.Op.const true, ([] : List ℕ))] : List (Boolean.Op × List ℕ)), [p.1]))
        (encPair encUnary encBits) Boolean.encCode :=
      (const [(Boolean.Op.const true, ([] : List ℕ))]).prod (hn_b.cons' (const []))
    have hrange : ComputableInPolyTime (fun p : ℕ × List Bool => List.range p.1)
        (encPair encUnary encBits) (encList encUnary) := range.comp (fst _ _)
    have hleaf_body : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ =>
          if q.1.2.getD q.2 false then
            (([] : List (Boolean.Op × List ℕ)), [q.2])
          else
            Boolean.compCode q.1.1
              (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code ([], [q.2]))
        (encPair (encPair encUnary encBits) encUnary) Boolean.encCode := by
      have hi_b : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.2)
          (encPair (encPair encUnary encBits) encUnary) encNat :=
        unary_to_binary.comp (snd _ _)
      have hqn_b : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1.1)
          (encPair (encPair encUnary encBits) encUnary) encNat :=
        unary_to_binary.comp ((fst _ _).comp (fst _ _))
      have hw_code : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × ℕ => (([] : List (Boolean.Op × List ℕ)), [q.2]))
          (encPair (encPair encUnary encBits) encUnary) Boolean.encCode :=
        (const []).prod (hi_b.cons' (const []))
      have hnw_code : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × ℕ =>
            Boolean.compCode q.1.1
              (Circuit.oneGate (σ := Boolean.signature) Boolean.Op.not id).code ([], [q.2]))
          (encPair (encPair encUnary encBits) encUnary) Boolean.encCode :=
        Boolean.computableInPolyTime_compCode hqn_b (const _) hw_code
      have hcond : ComputableInPolyTime
          (fun q : (ℕ × List Bool) × ℕ => q.1.2.getD q.2 false)
          (encPair (encPair encUnary encBits) encUnary) encBool :=
        bitsGetDWithInput ((snd _ _).comp (fst _ _)) (snd _ _) false
      exact hcond.ite hw_code hnw_code
    exact Circuit.computableInPolyTime_balancedCode hn_b (const andOpCircuit.code) hunit
      (mapWithInput hrange hleaf_body)
  have hbuild_poly : ComputableInPolyTime
      (fun p : List Bool × List Bool => buildRawOut p.1 p.2)
      (encPair encBits encBits) encBits := by
    have hn_u : ComputableInPolyTime
        (fun p : List Bool × List Bool => arityOfWord p.2)
        (encPair encBits encBits) encUnary :=
      (rawCircuitDescDecoder.computableInPolyTime.comp (snd _ _)).fst'.fst'
    have hn_b := unary_to_binary.comp hn_u
    have hL_u : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.2.length)
        (encPair encBits encBits) encUnary := by fun_prop
    have hout_u : ComputableInPolyTime
        (fun p : List Bool × List Bool => outLen p.2.length)
        (encPair encBits encBits) encUnary :=
      (unary_eval outPoly).comp hL_u
    have hwit : ComputableInPolyTime
        (fun p : List Bool × List Bool => (searchStep p)^[arityOfWord p.2] [])
        (encPair encBits encBits) encBits :=
      iterateWith id' hn_u (const []) hstep_poly PolyBounded.self fun p i _ => by
        rw [encBits_apply, hsearch_len, length_encPair, encBits_apply, encBits_apply]
        have := harity_le_len p.2
        omega
    have hsat : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          Boolean.evalAdvice (S.eval p.2.length) (W.eval p.2.length) p.1
            (encPair encBits encBits (p.2, [])))
        (encPair encBits encBits) encBool := by
      have hq_nil : ComputableInPolyTime
          (fun p : List Bool × List Bool => encPair encBits encBits (p.2, ([] : List Bool)))
          (encPair encBits encBits) encBits :=
        (of_eq (encOut := encBits) fun _ => rfl).comp ((snd _ _).prod (const []))
      exact Boolean.computableInPolyTime_evalAdvice_eval S W hL_u (fst _ _) hq_nil
    have hchosen : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          if Boolean.evalAdvice (S.eval p.2.length) (W.eval p.2.length) p.1
              (encPair encBits encBits (p.2, [])) then
            pointIndicatorCode (arityOfWord p.2) ((searchStep p)^[arityOfWord p.2] [])
          else ([(Boolean.Op.const false, ([] : List ℕ))], [arityOfWord p.2]))
        (encPair encBits encBits) Boolean.encCode :=
      hsat.ite (hpind_poly.comp (hn_u.prod hwit))
        ((const [(Boolean.Op.const false, ([] : List ℕ))]).prod (hn_b.cons' (const [])))
    have hbase : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          encPair (encPair encUnary Boolean.encCode) encBits
            ((arityOfWord p.2,
              if Boolean.evalAdvice (S.eval p.2.length) (W.eval p.2.length) p.1
                  (encPair encBits encBits (p.2, [])) then
                pointIndicatorCode (arityOfWord p.2) ((searchStep p)^[arityOfWord p.2] [])
              else ([(.const false, [])], [arityOfWord p.2])), []))
        (encPair encBits encBits) encBits :=
      (of_eq (encOut := encBits) fun _ => rfl).comp ((hn_u.prod hchosen).prod (const []))
    have hpad_len : ComputableInPolyTime
        (fun p : List Bool × List Bool => outLen p.2.length -
          (encPair (encPair encUnary Boolean.encCode) encBits
            ((arityOfWord p.2,
              if Boolean.evalAdvice (S.eval p.2.length) (W.eval p.2.length) p.1
                  (encPair encBits encBits (p.2, [])) then
                pointIndicatorCode (arityOfWord p.2) ((searchStep p)^[arityOfWord p.2] [])
              else ([(.const false, [])], [arityOfWord p.2])), [])).length)
        (encPair encBits encBits) encUnary := by
      have hblen := length_bits_comp hbase
      exact unary_sub.comp (hout_u.prod hblen)
    exact hbase.bitsAppend ((bitsReplicate false).comp hpad_len)
  let bitFn : (List Bool × ℕ) × List Bool → Bool := fun q =>
    (buildRawOut q.1.1 q.2).getD q.1.2 false
  have hbit_poly : ComputableInPolyTime bitFn
      (encPair (encPair encBits encUnary) encBits) encBool :=
    bitsGetDWithInput (hbuild_poly.comp (((fst _ _).comp (fst _ _)).prod (snd _ _)))
      ((snd _ _).comp (fst _ _)) false
  obtain ⟨C, hC_size, hC_eval⟩ := exists_multiOutput_circuit_of_polyTime_advice
    (seedLen := fun _ => 0) (PolynomiallyBounded.const 0) hout_poly α_adv hα_poly hbit_poly
  have hcorrect : ∀ H : CircuitDesc,
      let L := H.descLength
      let w := encCircuitDesc H
      ∃ H' : CircuitDesc,
        encCircuitDesc H' = buildRawOut (α_adv L) w ∧
        ∃ har : H'.arity = H.arity,
          (∀ x : BitString H'.arity, H'.eval x = true →
            H.eval (x ∘ Fin.cast har.symm) = true) ∧
          (H.solSet.Nonempty → H'.solSet.card = 1) := by
    intro H
    set L := H.descLength
    set w := encCircuitDesc H
    have hw_len : w.length = L := H.length_encCircuitDesc
    have har_w : arityOfWord w = H.arity := by
      dsimp only [arityOfWord, w]
      rw [decode_rawCircuitDescDecoder_encCircuitDesc]
    have hn_le_L : H.arity ≤ L := H.arity_le_descLength
    have hadv_iff : ∀ pref : List Bool, pref.length ≤ H.arity + 1 →
        (Boolean.evalAdvice (S.eval L) (W.eval L) (α_adv L)
          (encPair encBits encBits (w, pref)) = true ↔
          ∃ suff : List Bool, suff.length = H.arity - pref.length ∧
            evalRawDescAt w (pref ++ suff) = true) := by
      intro pref hpref
      have hq_len : (encPair encBits encBits (w, pref)).length ≤ QBound.eval L := by
        simp only [length_encPair, encBits_apply, hw_len, QBound, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
        omega
      rw [h_eval L _ hq_len]
      change (encPair encBits encBits (w, pref) =
          encPair encBits encBits
            (unframe (encPair encBits encBits (w, pref)),
             dropFrame (encPair encBits encBits (w, pref))) ∧
        ∃ suff : List Bool,
          suff.length = arityOfWord (unframe (encPair encBits encBits (w, pref))) -
            (dropFrame (encPair encBits encBits (w, pref))).length ∧
          evalRawDescAt (unframe (encPair encBits encBits (w, pref)))
            (dropFrame (encPair encBits encBits (w, pref)) ++ suff) = true) ↔ _
      rw [encPair_apply, encBits_apply, encBits_apply,
        unframe_frame_append, dropFrame_frame_append, har_w]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩
    cases hsat_bool : Boolean.evalAdvice (S.eval L) (W.eval L) (α_adv L)
        (encPair encBits encBits (w, []))
    · let c_out := constCircuit1 H.arity false
      let H_unpad : CircuitDesc := ⟨H.arity, c_out, []⟩
      refine ⟨H_unpad.padTo (outLen L), ?_, rfl, ?_, ?_⟩
      · rw [CircuitDesc.encCircuitDesc_padTo, ← CircuitDesc.length_encCircuitDesc]
        dsimp only [buildRawOut, H_unpad, c_out]
        rw [CircuitDesc.encCircuitDesc_apply, code_constCircuit1, hw_len, har_w, hsat_bool]
        rfl
      · intro x hx
        rw [CircuitDesc.eval_padTo, CircuitDesc.eval_mk] at hx
        dsimp only [c_out] at hx
        rw [eval_constCircuit1] at hx
        exact Bool.noConfusion hx
      · rintro ⟨x₀, hx₀⟩
        have htrue : Boolean.evalAdvice (S.eval L) (W.eval L) (α_adv L)
            (encPair encBits encBits (w, [])) = true := by
          refine (hadv_iff [] (by simp)).mpr ⟨List.ofFn x₀, by simp, ?_⟩
          rw [List.nil_append, evalRawDescAt_encCircuitDesc_ofFn]
          exact CircuitDesc.mem_solSet.mp hx₀
        exact Bool.noConfusion (hsat_bool.symm.trans htrue)
    · have hinv : ∀ i ≤ H.arity,
          ∃ suff : List Bool, suff.length = H.arity - i ∧
            evalRawDescAt w ((searchStep (α_adv L, w))^[i] [] ++ suff) = true := by
        intro i hi
        induction i with
        | zero =>
          simpa using (hadv_iff [] (by simp)).mp hsat_bool
        | succ i ih =>
          obtain ⟨suff, hsuff_len, hsuff_eval⟩ := ih (by omega)
          set pref := (searchStep (α_adv L, w))^[i] []
          have hpref_len : pref.length = i := hsearch_len _ i
          have hstep_eq : (searchStep (α_adv L, w))^[i + 1] [] =
              pref ++ [if Boolean.evalAdvice (S.eval L) (W.eval L) (α_adv L)
                (encPair encBits encBits (w, pref ++ [false])) then false else true] := by
            rw [Function.iterate_succ_apply']
            change searchStep (α_adv L, w) pref = _
            dsimp only [searchStep]
            rw [hw_len]
          rw [hstep_eq]
          cases hcan0 : Boolean.evalAdvice (S.eval L) (W.eval L) (α_adv L)
              (encPair encBits encBits (w, pref ++ [false]))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rcases suff with _ | ⟨b, rest⟩
            · simp only [List.length_nil] at hsuff_len
              omega
            · rcases b with _ | _
              · exfalso
                have htrue : Boolean.evalAdvice (S.eval L) (W.eval L) (α_adv L)
                    (encPair encBits encBits (w, pref ++ [false])) = true := by
                  refine (hadv_iff (pref ++ [false])
                    (by rw [List.length_append, hpref_len, List.length_singleton]; omega)).mpr
                    ⟨rest, ?_, ?_⟩
                  · simp only [List.length_cons] at hsuff_len
                    rw [List.length_append, hpref_len, List.length_singleton]
                    omega
                  · simpa [List.append_assoc] using hsuff_eval
                exact Bool.noConfusion (hcan0.symm.trans htrue)
              · refine ⟨rest, ?_, ?_⟩
                · simp only [List.length_cons] at hsuff_len
                  omega
                · simpa [List.append_assoc] using hsuff_eval
          · simp only [↓reduceIte]
            have h0 := (hadv_iff (pref ++ [false])
              (by rw [List.length_append, hpref_len, List.length_singleton]; omega)).mp hcan0
            obtain ⟨rest, hrest_len, hrest_eval⟩ := h0
            refine ⟨rest, ?_, ?_⟩
            · rw [List.length_append, hpref_len, List.length_singleton] at hrest_len
              omega
            · simpa [List.append_assoc] using hrest_eval
      obtain ⟨suff_end, hsuff_end_len, heval_end⟩ := hinv H.arity le_rfl
      have hsuff_nil : suff_end = [] := List.length_eq_zero_iff.mp (by omega)
      subst hsuff_nil
      rw [List.append_nil] at heval_end
      set wit := (searchStep (α_adv L, w))^[H.arity] []
      have hwit_sat : H.eval (BitString.ofList H.arity wit) = true := by
        rwa [← evalRawDescAt_encCircuitDesc]
      let c_out := pointIndicatorCircuit H.arity wit
      let H_unpad : CircuitDesc := ⟨H.arity, c_out, []⟩
      refine ⟨H_unpad.padTo (outLen L), ?_, rfl, ?_, ?_⟩
      · rw [CircuitDesc.encCircuitDesc_padTo, ← CircuitDesc.length_encCircuitDesc]
        dsimp only [buildRawOut, H_unpad, c_out]
        rw [CircuitDesc.encCircuitDesc_apply, code_pointIndicatorCircuit, hw_len, har_w, hsat_bool]
        rfl
      · intro x hx
        rw [CircuitDesc.eval_padTo, CircuitDesc.eval_mk] at hx
        have hx_eq := (eval_pointIndicatorCircuit_eq_true_iff H.arity wit x).mp hx
        simpa [hx_eq] using hwit_sat
      · intro _
        rw [CircuitDesc.solSet_padTo]
        refine Finset.card_eq_one.mpr ⟨BitString.ofList H.arity wit, ?_⟩
        ext x
        rw [CircuitDesc.mem_solSet, Finset.mem_singleton, CircuitDesc.eval_mk]
        exact eval_pointIndicatorCircuit_eq_true_iff H.arity wit x
  have hbuild_len : ∀ H : CircuitDesc,
      (buildRawOut (α_adv H.descLength) (encCircuitDesc H)).length = outLen H.descLength := by
    intro H
    dsimp only [buildRawOut]
    set baseWord := encPair (encPair encUnary Boolean.encCode) encBits
      ((arityOfWord (encCircuitDesc H),
        if Boolean.evalAdvice (S.eval (encCircuitDesc H).length)
            (W.eval (encCircuitDesc H).length) (α_adv H.descLength)
            (encPair encBits encBits (encCircuitDesc H, [])) then
          pointIndicatorCode (arityOfWord (encCircuitDesc H))
            ((searchStep (α_adv H.descLength, encCircuitDesc H))^[arityOfWord (encCircuitDesc H)]
              [])
        else ([(Boolean.Op.const false, ([] : List ℕ))],
          [arityOfWord (encCircuitDesc H)])), [])
    have hbase_le : baseWord.length ≤ outLen (encCircuitDesc H).length := by
      have har_eq : arityOfWord (encCircuitDesc H) = H.arity := by
        dsimp only [arityOfWord]
        rw [decode_rawCircuitDescDecoder_encCircuitDesc]
      have hcode_bound : ∀ c_p : Circuit Boolean.signature H.arity 1,
          c_p.size ≤ 2 * H.descLength + 1 →
          (Boolean.encCode c_p.code).length ≤
            2 * (2 * H.descLength + 1) * (23 + 8 * (3 * H.descLength + 1)) + 1 +
              (2 * (3 * H.descLength + 1) + 1) := by
        intro c_p hc_s
        have hc_l := Boolean.length_encCode_le c_p
        have h1 : H.arity + c_p.size ≤ 3 * H.descLength + 1 := by
          have := H.arity_le_descLength; omega
        have hmul : 2 * c_p.size * (23 + 8 * (H.arity + c_p.size)) ≤
            2 * (2 * H.descLength + 1) * (23 + 8 * (3 * H.descLength + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      rw [hout_eval]
      dsimp only [baseWord]
      cases hcond : Boolean.evalAdvice (S.eval (encCircuitDesc H).length)
          (W.eval (encCircuitDesc H).length) (α_adv H.descLength)
          (encPair encBits encBits (encCircuitDesc H, []))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hcode_eq : (([(Boolean.Op.const false, ([] : List ℕ))] :
            List (Boolean.Op × List ℕ)), [H.arity]) =
            (constCircuit1 H.arity false).code := (code_constCircuit1 H.arity false).symm
        have hcb := hcode_bound (constCircuit1 H.arity false)
          (by rw [size_constCircuit1]; omega)
        rw [har_eq, hcode_eq, length_encPair, length_encPair, encUnary_apply,
          List.length_replicate, encBits_apply, List.length_nil, H.length_encCircuitDesc]
        dsimp only
        have := H.arity_le_descLength
        omega
      · simp only [↓reduceIte]
        have hcode_eq : pointIndicatorCode H.arity
            ((searchStep (α_adv H.descLength, encCircuitDesc H))^[H.arity] []) =
            (pointIndicatorCircuit H.arity
              ((searchStep (α_adv H.descLength, encCircuitDesc H))^[H.arity] [])).code :=
          (code_pointIndicatorCircuit _ _).symm
        have hcb := hcode_bound
          (pointIndicatorCircuit H.arity
            ((searchStep (α_adv H.descLength, encCircuitDesc H))^[H.arity] []))
          ((size_pointIndicatorCircuit_le _ _).trans (by have := H.arity_le_descLength; omega))
        rw [har_eq, hcode_eq, length_encPair, length_encPair, encUnary_apply,
          List.length_replicate, encBits_apply, List.length_nil, H.length_encCircuitDesc]
        dsimp only
        have := H.arity_le_descLength
        omega
    rw [List.length_append, List.length_replicate, H.length_encCircuitDesc]
    rw [H.length_encCircuitDesc] at hbase_le
    omega
  let I : PruningTransformation :=
    { seedLen := fun _ => 0
      outLen := outLen
      circuit := C
      poly_seedLen := PolynomiallyBounded.const 0
      poly_outLen := hout_poly
      poly_size := hC_size
      valid_output := fun H ρ => by
        obtain ⟨H', hH'_enc, hH'_ar, hH'_prune, -⟩ := hcorrect H
        refine ⟨H', ?_, hH'_ar, hH'_prune⟩
        rw [hH'_enc]
        have hlen := hbuild_len H
        refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun k hk₁ hk₂ => ?_
        simp only [List.length_ofFn] at hk₂
        rw [List.getElem_ofFn, hC_eval H.descLength _ ⟨k, hk₂⟩]
        have hz_eq : List.ofFn (Fin.append (fun i : Fin H.descLength =>
            (encCircuitDesc H)[i.val]'(i.isLt)) ρ) =
            encCircuitDesc H := by
          rw [List.ofFn_fin_append, show List.ofFn ρ = [] by simp, List.append_nil]
          exact H.ofFn_getElem_encCircuitDesc
        dsimp only [bitFn]
        rw [hz_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₁, Option.getD_some] }
  refine ⟨I, fun _ => rfl, fun H hne => ?_⟩
  obtain ⟨H', hH'_enc, _, _, hH'_one⟩ := hcorrect H
  have hcard_one := hH'_one hne
  rw [I.isolationProb_eq_card_div]
  dsimp only [I]
  rw [pow_zero, div_one]
  suffices hcard_filt : ((Finset.univ : Finset (BitString 0)).filter fun ρ =>
      (I.solSetOn H ρ).card = 1).card = 1 by
    exact_mod_cast hcard_filt
  have huniv0 : (Finset.univ : Finset (BitString 0)) = {fun i => Fin.elim0 i} := by
    ext ρ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact Fin.elim0 i
  have helem_one : (I.solSetOn H (fun i => Fin.elim0 i)).card = 1 := by
    rw [I.card_solSetOn_eq]
    have happly_eq : I.apply H (fun i => Fin.elim0 i) = H' := by
      apply encCircuitDesc.injective
      rw [I.encCircuitDesc_apply, I.rawOut_eq_ofFn, hH'_enc]
      dsimp only [I]
      have hlen := hbuild_len H
      refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun k hk₁ hk₂ => ?_
      simp only [List.length_ofFn] at hk₁
      rw [List.getElem_ofFn, hC_eval H.descLength _ ⟨k, hk₁⟩]
      have hz_eq : List.ofFn (Fin.append (fun i : Fin H.descLength =>
          (encCircuitDesc H)[i.val]'(i.isLt))
          (fun i : Fin 0 => Fin.elim0 i)) =
          encCircuitDesc H := by
        rw [List.ofFn_fin_append, show List.ofFn (fun i : Fin 0 => Fin.elim0 i) = [] by simp,
          List.append_nil]
        exact H.ofFn_getElem_encCircuitDesc
      dsimp only [bitFn]
      rw [hz_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₂, Option.getD_some]
    rw [happly_eq, hcard_one]
  rw [huniv0, Finset.filter_singleton]
  split_ifs with h
  · exact Finset.card_singleton _
  · exact absurd helem_one h

end Papers.arxiv_2609_29302
