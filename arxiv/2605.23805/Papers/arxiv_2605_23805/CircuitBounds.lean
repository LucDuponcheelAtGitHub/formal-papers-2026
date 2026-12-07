module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Rui Li,
   "Recursion and proof theoretical characterizations of small circuit classes with modulo
   counting via discrete differential equations (long version)", arXiv:2605.23805v1,
   https://arxiv.org/abs/2605.23805v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Basic
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import Papers.arxiv_2605_23805.UniformCircuits
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.Circuit.Boolean.Majority
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Smolensky
import CslibFrontier.Computability.Circuit.CompositionDepth
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Logics.FirstOrder.Ordered.BitArithmetic
import CslibFrontier.Logics.FirstOrder.Ordered.FullTuple
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Embeddings into `Cslib` Circuit Classes and Strict Lower-Bound Separations (`arXiv:2605.23805`)

This module embeds `FO(≤, BIT)`-uniform circuit functions (`InFAC0`, `InFAC0Mod`, `InFTC0`) into
`Cslib.Circuits.Boolean.{AC0, AC0Mod, TC0}`, proves strict separations `cmodn n ∉ FAC⁰` for every
`n > 1` directly from Håstad's parity lower bound and Razborov–Smolensky's `MOD_p ∉ AC⁰[q]` theorem
in `CslibFrontier`, and establishes the uniform class inclusions `FAC⁰ ⊆ FAC⁰[n] ⊆ FACC⁰ ⊆ FTC⁰`.

## Main results

* `slice_mem_constDepth_of_inUniformClass`, `slice_mem_AC0_of_inFAC0`,
  `slice_mem_AC0Mod_of_inFAC0Mod`, `slice_mem_TC0_of_inFTC0`: embedding into
  `Cslib.Circuits.Boolean.{AC0, AC0Mod, TC0}`.
* `bcount_equivFin_eq_weight`: Hamming weight identity for `bcount`.
* `cmod2_not_inFAC0`, `cmodn_not_inFAC0`: `cmodn n ∉ FAC⁰` for all `n > 1`.
-/

public section

namespace Papers.arxiv_2605_23805

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
open Cslib.Logic.FO.Ordered FirstOrder FirstOrder.Language

private theorem wireDepths_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (w : Wire n g) :
    (p.mapInputs f).wireDepths (w.mapInputs f) = p.wireDepths w := by
  induction p with
  | empty =>
    cases w with
    | input _ => rfl
    | gate j => exact Fin.elim0 j
  | @gate g p line ih =>
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Program.mapInputs_gate, Wire.mapInputs_gate, Program.wireDepths_gateWire,
          Program.depths_gate_last, Line.depth, Line.mapInputs]
        congr 1; congr 1; funext acc k; simp only [Function.comp_apply]; rw [ih]
      · simp only [Program.mapInputs_gate, Wire.mapInputs_gate, Program.wireDepths_gateWire,
          Program.depths_gate_castSucc]
        exact ih (.gate j')

private theorem testBit_val_equivFin {n : ℕ} (w : BitString n) (i : ℕ) :
    (BitString.equivFin n w : ℕ).testBit i = if h : i < n then w ⟨i, h⟩ else false := by
  induction n generalizing i with
  | zero =>
    simp
  | succ n ih =>
    rw [BitString.val_equivFin_succ]
    by_cases hi : i < n
    · have htest : ((BitString.equivFin n (Fin.init w) : ℕ) +
          (w (Fin.last n)).toNat * 2 ^ n).testBit i =
          (BitString.equivFin n (Fin.init w) : ℕ).testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : ((BitString.equivFin n (Fin.init w) : ℕ) +
            (w (Fin.last n)).toNat * 2 ^ n) / 2 ^ i =
            (BitString.equivFin n (Fin.init w) : ℕ) / 2 ^ i +
              (w (Fin.last n)).toNat * 2 ^ (n - i) := by
          have hmul : (w (Fin.last n)).toNat * 2 ^ n =
              (w (Fin.last n)).toNat * 2 ^ (n - i) * 2 ^ i := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hi.le]
          rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
        obtain ⟨q, hq⟩ : 2 ∣ 2 ^ (n - i) := dvd_pow_self 2 (by omega)
        rw [hdiv, hq]
        have hmul2 : (w (Fin.last n)).toNat * (2 * q) = 2 * ((w (Fin.last n)).toNat * q) := by ring
        rw [hmul2, Nat.add_mul_mod_self_left]
      rw [htest, ih (Fin.init w) i]
      simp only [hi, Nat.lt_succ_of_lt hi, ↓reduceDIte]
      rfl
    · by_cases heq : i = n
      · rw [heq]
        have hlt : (BitString.equivFin n (Fin.init w) : ℕ) < 2 ^ n :=
          (BitString.equivFin n (Fin.init w)).isLt
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : ((BitString.equivFin n (Fin.init w) : ℕ) +
            (w (Fin.last n)).toNat * 2 ^ n) / 2 ^ n = (w (Fin.last n)).toNat := by
          rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt, zero_add]
        rw [hdiv]
        simp only [Nat.lt_succ_self n, ↓reduceDIte]
        change decide ((w (Fin.last n)).toNat % 2 = 1) = w (Fin.last n)
        cases w (Fin.last n) <;> rfl
      · have hgt : n + 1 ≤ i := by omega
        have hlt : (BitString.equivFin n (Fin.init w) : ℕ) +
            (w (Fin.last n)).toNat * 2 ^ n < 2 ^ i := by
          have h1 : (BitString.equivFin n (Fin.init w) : ℕ) < 2 ^ n :=
            (BitString.equivFin n (Fin.init w)).isLt
          have h2 : (w (Fin.last n)).toNat ≤ 1 := by cases w (Fin.last n) <;> decide
          have h3 : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hgt
          rw [Nat.pow_succ] at h3
          nlinarith
        have hnot : ¬ i < n + 1 := by omega
        simp only [hnot, ↓reduceDIte]
        exact Nat.testBit_lt_two_pow hlt

private theorem unary_zero_or_one_circuit (B : GateBasis) {n : ℕ} (hn : n < 2)
    (g : BitString n → Bool) :
    ∃ C : Circuit B.sig n 1, C.Computes B.interp (single g) ∧ C.depth ≤ 1 ∧ C.size ≤ 1 := by
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · refine ⟨constCircuit B.toSigHom (g Fin.elim0), fun x => ?_, depth_constCircuit_le _,
      (size_constCircuit _).le⟩
    funext o
    rw [eval_constCircuit, single_apply, Subsingleton.elim x Fin.elim0]
  · by_cases h0 : g (fun _ => false) = g (fun _ => true)
    · refine ⟨constCircuit B.toSigHom (g (fun _ => false)), fun x => ?_, depth_constCircuit_le _,
        (size_constCircuit _).le⟩
      funext o
      rw [eval_constCircuit, single_apply]
      cases hx : x 0
      · congr 1; funext i; rw [Subsingleton.elim i 0, hx]
      · rw [h0]; congr 1; funext i; rw [Subsingleton.elim i 0, hx]
    · by_cases ht : g (fun _ => true) = true
      · have hf : g (fun _ => false) = false := by
          cases hfv : g (fun _ => false) <;> simp_all
        refine ⟨Circuit.wiring B.sig (fun _ => 0), fun x => ?_, by simp, by simp⟩
        funext o
        rw [Circuit.eval_wiring, Function.comp_apply, single_apply]
        cases hx : x 0
        · rw [show x = fun _ => false from funext fun i => by rw [Subsingleton.elim i 0, hx], hf]
        · rw [show x = fun _ => true from funext fun i => by rw [Subsingleton.elim i 0, hx], ht]
      · have htr : g (fun _ => true) = false := by cases htv : g (fun _ => true) <;> simp_all
        have hfl : g (fun _ => false) = true := by cases hfv : g (fun _ => false) <;> simp_all
        refine ⟨notCircuit B.toSigHom (Circuit.wiring B.sig fun _ => 0), fun x => ?_,
          (depth_notCircuit_le _).trans (by simp), by simp⟩
        funext o
        rw [eval_notCircuit, Circuit.eval_wiring, Function.comp_apply, single_apply]
        cases hx : x 0
        · rw [show x = fun _ => false from funext fun i => by rw [Subsingleton.elim i 0, hx], hfl]
          rfl
        · rw [show x = fun _ => true from funext fun i => by rw [Subsingleton.elim i 0, hx], htr]
          rfl

/-- Every unary function `f` in `InUniformClass B` yields a decision language (via bit `0` of
`f`) inside `Cslib.Circuits.Boolean.ConstDepth B.interp`. -/
theorem slice_mem_constDepth_of_inUniformClass {B : GateBasis} {f : (Fin 1 → ℕ) → ℕ}
    (hf : InUniformClass B f) :
    Language.ofSlices (fun n (w : BitString n) => (f ![BitString.equivFin n w]).testBit 0) ∈
      ConstDepth B.interp := by
  obtain ⟨m, e, hm, he⟩ := hf
  refine ConstDepth.mem_iff.2 ⟨max 1 e.exprDepth, fun n => 1 + e.gateConst * n ^ e.maxWidth,
    by fun_prop, fun n => ?_⟩
  rw [Language.slice_ofSlices]
  by_cases hn : 2 ≤ n
  · have : Fact (2 ≤ n) := ⟨hn⟩
    have hpos : 0 < n ^ m := Nat.pow_pos (by omega)
    let C0 : Circuit B.sig (1 * n) 1 :=
      (e.toCircuit n).comapOutputs (fun _ => ⟨0, hpos⟩)
    let C : Circuit B.sig n 1 := C0.mapInputs (fun i : Fin (1 * n) => ⟨i.val, by omega⟩)
    refine ⟨C, fun w => ?_, ?_, ?_⟩
    · funext o
      rw [single_apply]
      simp only [C, C0, Circuit.eval_mapInputs, Circuit.eval_comapOutputs, Function.comp_apply]
      rw [e.eval_toCircuit]
      have hx : ∀ j : Fin 1, (![(BitString.equivFin n w : ℕ)] j) < 2 ^ n := fun j => by
        rw [Subsingleton.elim j 0]; exact (BitString.equivFin n w).isLt
      have hev := (he n ![(BitString.equivFin n w : ℕ)] hx).2 (tupleZero (n := n) (k := m))
      rw [lexRank_tupleZero] at hev
      rw [hev]
      have hsymm : lexEquiv.symm (⟨0, hpos⟩ : Fin (n ^ m)) = tupleZero (n := n) (k := m) := by
        apply lexEquiv.injective
        rw [Equiv.apply_symm_apply]
        ext
        exact (lexRank_tupleZero (n := n) (k := m)).symm
      rw [hsymm]
      congr 1
      funext j b
      rw [Subsingleton.elim j 0]
      change w ⟨(finProdFinEquiv ((0 : Fin 1), b)).val, _⟩ =
        (BitString.equivFin n w : ℕ).testBit b.val
      rw [testBit_val_equivFin]
      simp only [b.isLt, ↓reduceDIte]
      congr 1
    · have hd1 : C.depth ≤ C0.depth := by
        rw [Circuit.depth_le_iff]
        intro j
        change (C0.program.mapInputs _).wireDepths ((C0.outputs j).mapInputs _) ≤ C0.depth
        rw [wireDepths_mapInputs]
        exact C0.outputDepths_le_depth j
      have hd2 : C0.depth ≤ (e.toCircuit n).depth := by
        rw [Circuit.depth_le_iff]
        intro j
        exact (e.toCircuit n).outputDepths_le_depth _
      exact ((hd1.trans hd2).trans (e.depth_toCircuit_le n)).trans (le_max_right _ _)
    · have hs : C.size = (e.toCircuit n).size := rfl
      rw [hs]
      exact (e.size_toCircuit_le n).trans (Nat.le_add_left _ _)
  · obtain ⟨C, hCc, hCd, hCs⟩ := unary_zero_or_one_circuit B (by omega)
      (fun w : BitString n => (f ![BitString.equivFin n w]).testBit 0)
    exact ⟨C, hCc, hCd.trans (le_max_left _ _), hCs.trans (Nat.le_add_right _ _)⟩

/-- Embedding of unary `FAC⁰` functions into `Cslib.Circuits.Boolean.AC0`. -/
theorem slice_mem_AC0_of_inFAC0 {f : (Fin 1 → ℕ) → ℕ} (hf : InFAC0 f) :
    Language.ofSlices (fun n (w : BitString n) => (f ![BitString.equivFin n w]).testBit 0) ∈
      AC0 :=
  slice_mem_constDepth_of_inUniformClass hf

/-- Embedding of unary `FAC⁰[q]` functions into `Cslib.Circuits.Boolean.AC0Mod q`. -/
theorem slice_mem_AC0Mod_of_inFAC0Mod {q : ℕ} {f : (Fin 1 → ℕ) → ℕ} (hf : InFAC0Mod q f) :
    Language.ofSlices (fun n (w : BitString n) => (f ![BitString.equivFin n w]).testBit 0) ∈
      AC0Mod q :=
  slice_mem_constDepth_of_inUniformClass hf

/-- Embedding of unary `FTC⁰` functions into `Cslib.Circuits.Boolean.TC0`. -/
theorem slice_mem_TC0_of_inFTC0 {f : (Fin 1 → ℕ) → ℕ} (hf : InFTC0 f) :
    Language.ofSlices (fun n (w : BitString n) => (f ![BitString.equivFin n w]).testBit 0) ∈
      TC0 :=
  slice_mem_constDepth_of_inUniformClass hf

/-- Hamming weight of `w : BitString n` equals `bcount (equivFin n w) (equivFin n w)`. -/
theorem bcount_equivFin_eq_weight {n : ℕ} (w : BitString n) :
    bcount (BitString.equivFin n w) (BitString.equivFin n w) = BitString.weight w := by
  have hlen : len (BitString.equivFin n w : ℕ) ≤ n :=
    len_le_iff_lt_two_pow.mpr (BitString.equivFin n w).isLt
  rw [bcount_eq_sum, BitString.weight_eq_sum_toNat]
  have h1 : ∑ u ∈ Finset.range (len (BitString.equivFin n w : ℕ)),
      bit u (BitString.equivFin n w) =
      ∑ u ∈ Finset.range n, bit u (BitString.equivFin n w) := by
    refine Finset.sum_subset (Finset.range_mono hlen) fun u _ hu => ?_
    exact bit_eq_zero_of_len_le (by simp only [Finset.mem_range] at hu; omega)
  rw [h1, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [bit, testBit_val_equivFin, i.isLt, ↓reduceDIte]

/-- `cmodn 2` is not in `FAC⁰` (from Håstad's parity lower bound `parity_notMem_AC0`). -/
theorem cmod2_not_inFAC0 : ¬ InFAC0 (fun x : Fin 1 → ℕ => cmodn 2 (x 0) (x 0)) := by
  intro hf
  have hmem := slice_mem_AC0_of_inFAC0 hf
  apply parity_notMem_AC0
  convert hmem using 1
  congr 1
  funext n w
  have hw := bcount_equivFin_eq_weight w
  change parity n w = (cmodn 2 (BitString.equivFin n w) (BitString.equivFin n w)).testBit 0
  have hc : cmodn 2 (BitString.equivFin n w) (BitString.equivFin n w) = BitString.weight w % 2 := by
    rw [cmodn_eq_sum_mod, ← bcount_eq_sum, hw]
  rw [hc, Nat.testBit_zero, parity, parityOn, BitString.weight]
  rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter fun i => w i = true).card with h | h <;>
    simp [h]

/-- For every `n > 1`, `cmodn n` is not in `FAC⁰` (from Håstad / Razborov–Smolensky in
`CslibFrontier`). -/
theorem cmodn_not_inFAC0 {n : ℕ} (hn : 1 < n) :
    ¬ InFAC0 (fun x : Fin 1 → ℕ => cmodn n (x 0) (x 0)) := by
  intro hf
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq, hpq⟩ : ∃ q, Nat.Prime q ∧ p ≠ q := by
    by_cases hp2 : p = 2
    · exact ⟨3, Nat.prime_three, by omega⟩
    · exact ⟨2, Nat.prime_two, hp2⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨m, e, hm, he⟩ := hf
  have hAC0 : Language.ofSlices (modGate p) ∈ AC0 := by
    let bnd := len n
    let relIdx : Fin 1 × Fin m → Fin (0 + m) := fun p => Fin.natAdd 0 p.2
    let eShift : UniformGateExpr .ac0 1 (0 + m) := e.relabel (fun k : Fin m => Fin.natAdd 0 k)
    let bitExpr (k : ℕ) : UniformGateExpr .ac0 1 0 :=
      .orMany m (.and2
        (.foConst (((emptyTupleInterp m).onFormula
          (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty k
            (Term.var (0 : Fin 1)))).relabel relIdx))
        eShift)
    let check : UniformGateExpr .ac0 1 0 :=
      .bigOr fun r : Fin n =>
        if r.val % p ≠ 0 then
          Fin.foldl bnd (fun acc j =>
            UniformGateExpr.and2 acc
              (if r.val.testBit j.val then bitExpr j.val else .not (bitExpr j.val)))
            (UniformGateExpr.constTrue .ac0 1 0)
        else .constFalse .ac0 1 0
    have hcheck : ∀ (N : ℕ) [Fact (2 ≤ N)] (w : BitString N),
        n ≤ N ^ m → bnd < N ^ m →
        check.eval N (fun _ => w) Fin.elim0 = modGate p N w := by
      intro N _ w _ hbnd
      classical
      have hN : 2 ≤ N := Fact.out
      have hNpos : 0 < N ^ m := Nat.pow_pos (by omega)
      have hx : ∀ j : Fin 1, (![(BitString.equivFin N w : ℕ)] j) < 2 ^ N := fun j => by
        rw [Subsingleton.elim j 0]; exact (BitString.equivFin N w).isLt
      have hev := he N ![(BitString.equivFin N w : ℕ)] hx
      have hcval : cmodn n (BitString.equivFin N w) (BitString.equivFin N w) =
          BitString.weight w % n := by
        rw [cmodn_eq_sum_mod, ← bcount_eq_sum, bcount_equivFin_eq_weight]
      have hmod : (BitString.weight w % n) % p = BitString.weight w % p :=
        Nat.mod_mod_of_dvd _ hpn
      have hbitE : ∀ (j : Fin bnd),
          (bitExpr j.val).eval N (fun _ => w) Fin.elim0 =
          (BitString.weight w % n).testBit j.val := by
        intro j
        simp only [bitExpr, UniformGateExpr.eval_orMany]
        have hjlt : j.val < N ^ m := lt_trans j.isLt hbnd
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        have harg : (fun j0 : Fin 1 => fun b : Fin N =>
            (![(BitString.equivFin N w : ℕ)] j0).testBit b.val) = fun _ => w := by
          funext j0 b
          rw [Subsingleton.elim j0 0]
          simp [testBit_val_equivFin, b.isLt]
        have hfin : ∀ a : Fin m → Fin N,
            (Fin.append (Fin.elim0 : Fin 0 → Fin N) a) ∘ (fun k : Fin m => Fin.natAdd 0 k) = a :=
          fun a => funext fun k => Fin.append_right _ _ k
        have hcomp : ∀ a : Fin m → Fin N,
            (Fin.append (Fin.elim0 : Fin 0 → Fin N) a) ∘ relIdx = fun p : Fin 1 × Fin m => a p.2 :=
          fun a => funext fun ⟨_, k⟩ => Fin.append_right _ _ k
        constructor
        · rintro ⟨a, ha⟩
          simp only [UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst,
            UniformGateExpr.eval_relabel, eShift, hfin, Bool.and_eq_true] at ha
          have hfo := of_decide_eq_true ha.1
          have hreal := foRealize_pullback hm
            (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty j.val (Term.var (0 : Fin 1)))
            N (fun _ => a)
          have hfo' : foRealize N ((emptyTupleInterp m).onFormula
              (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty j.val (Term.var (0 : Fin 1))))
              (fun p => a p.2) := by
            let _ := emptyLangStruct (Fin N)
            simp only [foRealize_iff_realize] at hfo ⊢
            rw [Formula.realize_relabel, hcomp] at hfo
            exact hfo
          have hrank : lexRank a = j.val := by
            have h1 := hreal.mp hfo'
            let _ := emptyLangStruct (Fin (N ^ m))
            let _ : Fact (2 ≤ N ^ m) := ⟨FullTupleInterpretation.two_le_pow (n := N) hm⟩
            simpa [foRealize_iff_realize, realize_natEq, lexRank] using h1
          have hbit := hev.2 a
          simp only [Matrix.cons_val_zero] at hbit
          rw [harg, hrank, hcval] at hbit
          exact hbit.trans ha.2
        · intro hbit
          let a : Fin m → Fin N := lexEquiv.symm ⟨j.val, hjlt⟩
          refine ⟨a, ?_⟩
          simp only [UniformGateExpr.eval_and2, UniformGateExpr.eval_foConst,
            UniformGateExpr.eval_relabel, eShift, hfin, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · rw [decide_eq_true_iff]
            have hreal := foRealize_pullback hm
              (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty j.val
                (Term.var (0 : Fin 1))) N (fun _ => a)
            have h1 : foRealize N ((emptyTupleInterp m).onFormula
                (Cslib.Logic.FO.Ordered.natEq FirstOrder.Language.empty j.val
                  (Term.var (0 : Fin 1))))
                (fun p => a p.2) := by
              apply hreal.mpr
              let _ := emptyLangStruct (Fin (N ^ m))
              let _ : Fact (2 ≤ N ^ m) := ⟨FullTupleInterpretation.two_le_pow (n := N) hm⟩
              simp [foRealize_iff_realize, realize_natEq, a]
            let _ := emptyLangStruct (Fin N)
            simp only [foRealize_iff_realize] at h1 ⊢
            rw [Formula.realize_relabel, hcomp]
            exact h1
          · have h2 := hev.2 a
            simp only [Matrix.cons_val_zero] at h2
            rw [harg, hcval] at h2
            have hrank : lexRank a = j.val := by simp [a, lexRank]
            rw [hrank] at h2
            exact h2.symm.trans hbit
      rw [UniformGateExpr.eval_bigOr, modGate, Bool.eq_iff_iff, decide_eq_true_iff,
        decide_eq_true_iff]
      change (∃ r : Fin n, _) ↔ BitString.weight w % p ≠ 0
      have hfold : ∀ (r : Fin n),
          (Fin.foldl bnd (fun acc j =>
            UniformGateExpr.and2 acc
              (if r.val.testBit j.val then bitExpr j.val else .not (bitExpr j.val)))
            (UniformGateExpr.constTrue .ac0 1 0)).eval N (fun _ => w) Fin.elim0 = true ↔
          ∀ j : Fin bnd, (BitString.weight w % n).testBit j.val = r.val.testBit j.val := by
        intro r
        have hgen : ∀ (k : ℕ) (hk : k ≤ bnd),
            (Fin.foldl k (fun acc (j : Fin k) =>
              UniformGateExpr.and2 acc
                (if r.val.testBit j.val then bitExpr j.val else .not (bitExpr j.val)))
              (UniformGateExpr.constTrue .ac0 1 0)).eval N (fun _ => w) Fin.elim0 = true ↔
            ∀ j : Fin k, (BitString.weight w % n).testBit j.val = r.val.testBit j.val := by
          intro k hk
          induction k with
          | zero => simp [UniformGateExpr.eval_constTrue]
          | succ k ih =>
            rw [Fin.foldl_succ_last]
            simp only [UniformGateExpr.eval_and2, Bool.and_eq_true, Fin.val_castSucc, Fin.val_last]
            rw [ih (Nat.le_of_succ_le hk)]
            have hlast : (if r.val.testBit k = true then bitExpr k else .not (bitExpr k)).eval N
                (fun _ => w) Fin.elim0 = true ↔
                (BitString.weight w % n).testBit k = r.val.testBit k := by
              have hbe := hbitE ⟨k, hk⟩
              cases hrk : r.val.testBit k
              · simp [hbe]
              · simp [hbe]
            rw [hlast]
            exact ⟨fun ⟨h1, h2⟩ j => Fin.lastCases h2 h1 j,
              fun h => ⟨fun j => h j.castSucc, h (Fin.last k)⟩⟩
        exact hgen bnd le_rfl
      have heq_iff : ∀ r : Fin n,
          (∀ j : Fin bnd, (BitString.weight w % n).testBit j.val = r.val.testBit j.val) ↔
            BitString.weight w % n = r.val := by
        intro r
        constructor
        · intro hall
          apply Nat.eq_of_testBit_eq
          intro j
          by_cases hj : j < bnd
          · exact hall ⟨j, hj⟩
          · have h1 : BitString.weight w % n < 2 ^ bnd :=
              (Nat.mod_lt _ (by omega)).trans (lt_two_pow_len n)
            have h2 : r.val < 2 ^ bnd := r.isLt.trans (lt_two_pow_len n)
            have hpow : 2 ^ bnd ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 hpow),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 hpow)]
        · intro heq j; rw [heq]
      constructor
      · rintro ⟨r, hr⟩
        split_ifs at hr with hrp
        · have hreq := (heq_iff r).mp ((hfold r).mp hr)
          rw [← hmod, hreq]; exact hrp
        · simp at hr
      · intro hne
        refine ⟨⟨BitString.weight w % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
        rw [ite_eq_left (by rwa [hmod]), hfold, heq_iff]
    let N₀ := max 2 (n + bnd + 1)
    have hsmall : ∀ N < N₀, ∃ C : Circuit Unbounded.signature N 1,
        C.Computes Unbounded.interpretation (single (modGate p N)) ∧
        C.depth ≤ 3 ∧ C.size ≤ 2 ^ N₀ + N₀ * 2 ^ N₀ + 1 := by
      intro N hN
      let minterm (a : BitString N) : Circuit Unbounded.signature N 1 :=
        (Circuit.oneGate (σ := Unbounded.signature) (.and N) id).comp
          (Circuit.pi fun i : Fin N =>
            if a i then Circuit.wiring Unbounded.signature (fun _ => i)
            else notCircuit (Signature.Hom.id _) (Circuit.wiring Unbounded.signature (fun _ => i)))
      let eBits : BitString N ≃ Fin (2 ^ N) := BitString.equivFin N
      let C : Circuit Unbounded.signature N 1 :=
        (Circuit.oneGate (σ := Unbounded.signature) (.or (2 ^ N)) id).comp
          (Circuit.pi fun k : Fin (2 ^ N) =>
            if modGate p N (eBits.symm k) then minterm (eBits.symm k)
            else constCircuit (Signature.Hom.id _) false)
      have hmin_eval : ∀ (a x : BitString N),
          (minterm a).eval Unbounded.interpretation x 0 = decide (x = a) := by
        intro a x
        simp only [minterm, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
          interpretation_and, id_eq]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, funext_iff]
        refine forall_congr' fun i => ?_
        cases a i <;> simp
      refine ⟨C, fun x => ?_, ?_, ?_⟩
      · funext o
        rw [single_apply]
        simp only [C, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
          interpretation_or, id_eq]
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        constructor
        · rintro ⟨k, hk⟩
          split_ifs at hk with hmk
          · rw [hmin_eval, decide_eq_true_iff] at hk
            rwa [hk]
          · simp at hk
        · intro hmx
          refine ⟨eBits x, ?_⟩
          rw [Equiv.symm_apply_apply, ite_eq_left hmx, hmin_eval, decide_eq_true_iff]
      · have hmd : ∀ a : BitString N, (minterm a).depth ≤ 2 := fun a => by
          refine (Circuit.depth_comp_le _ _).trans ?_
          have h1 : (Circuit.pi fun i : Fin N =>
              if a i then Circuit.wiring Unbounded.signature (fun _ => i)
              else notCircuit (Signature.Hom.id _)
                (Circuit.wiring Unbounded.signature (fun _ => i))).depth ≤ 1 :=
            Circuit.depth_pi_le _ fun i => by
              cases a i
              · exact (depth_notCircuit_le _).trans (by simp)
              · simp
          simp only [Circuit.depth_oneGate]; omega
        refine (Circuit.depth_comp_le _ _).trans ?_
        have h2 : (Circuit.pi fun k : Fin (2 ^ N) =>
            if modGate p N (eBits.symm k) then minterm (eBits.symm k)
            else constCircuit (Signature.Hom.id _) false).depth ≤ 2 :=
          Circuit.depth_pi_le _ fun k => by
            split_ifs
            · exact hmd _
            · exact (depth_constCircuit_le _).trans (by omega)
        simp only [Circuit.depth_oneGate]; omega
      · have hms : ∀ a : BitString N, (minterm a).size ≤ N + 1 := fun a => by
          simp only [minterm, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
          have hsum : ∑ i : Fin N, (if a i then Circuit.wiring Unbounded.signature (fun _ => i)
              else notCircuit (Signature.Hom.id _)
                (Circuit.wiring Unbounded.signature (fun _ => i))).size ≤ N := by
            calc _ ≤ ∑ _i : Fin N, 1 := Finset.sum_le_sum fun i _ => by cases a i <;> simp
              _ = N := by simp
          exact Nat.add_le_add_right hsum 1
        simp only [C, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
        have hsum : ∑ k : Fin (2 ^ N), (if modGate p N (eBits.symm k) then minterm (eBits.symm k)
            else constCircuit (Signature.Hom.id _) false).size ≤ 2 ^ N * (N + 1) := by
          calc _ ≤ ∑ _k : Fin (2 ^ N), (N + 1) := Finset.sum_le_sum fun k _ => by
                split_ifs
                · exact hms _
                · simp
            _ = 2 ^ N * (N + 1) := by simp
        have hpow : 2 ^ N ≤ 2 ^ N₀ := Nat.pow_le_pow_right (by omega) hN.le
        have hmul : 2 ^ N * (N + 1) ≤ 2 ^ N₀ * (N₀ + 1) := Nat.mul_le_mul hpow (by omega)
        calc _ ≤ 2 ^ N * (N + 1) + 1 := Nat.add_le_add_right hsum 1
          _ ≤ 2 ^ N₀ + N₀ * 2 ^ N₀ + 1 := by linarith
    refine ConstDepth.mem_iff.2 ⟨max 3 check.exprDepth,
      fun N => (2 ^ N₀ + N₀ * 2 ^ N₀ + 1) + check.gateConst * N ^ check.maxWidth,
      by fun_prop, fun N => ?_⟩
    rw [Language.slice_ofSlices]
    by_cases hN : N < N₀
    · obtain ⟨C, hCc, hCd, hCs⟩ := hsmall N hN
      exact ⟨C, hCc, hCd.trans (le_max_left _ _), hCs.trans (Nat.le_add_right _ _)⟩
    · have hN2 : 2 ≤ N := le_trans (le_max_left _ _) (not_lt.mp hN)
      have : Fact (2 ≤ N) := ⟨hN2⟩
      have hNm : N ≤ N ^ m := Nat.le_self_pow hm.ne' N
      have hnle : n ≤ N ^ m := le_trans (by omega) hNm
      have hbndlt : bnd < N ^ m := lt_of_lt_of_le (by omega) hNm
      let C : Circuit Unbounded.signature N 1 :=
        (check.toCircuit N).mapInputs (fun i : Fin (1 * N) => ⟨i.val, by omega⟩)
      refine ⟨C, fun w => ?_, ?_, ?_⟩
      · funext o
        rw [single_apply, Subsingleton.elim o 0]
        have hevC : C.eval Unbounded.interpretation w 0 =
            (check.toCircuit N).eval GateBasis.ac0.interp
              (w ∘ fun i : Fin (1 * N) => ⟨i.val, by omega⟩) 0 :=
          congrFun (Circuit.eval_mapInputs _ _ _ _) 0
        rw [hevC, check.eval_toCircuit]
        have harg : (fun j : Fin 1 => fun b : Fin N =>
            (w ∘ fun i : Fin (1 * N) => ⟨i.val, by omega⟩) (finProdFinEquiv (j, b))) =
            fun _ => w := by
          funext j b; simp only [Function.comp_apply]
          congr 1; ext; simp [finProdFinEquiv, Subsingleton.elim j 0]
        rw [harg, Subsingleton.elim (lexEquiv.symm _) Fin.elim0]
        exact hcheck N w hnle hbndlt
      · have hd : C.depth ≤ (check.toCircuit N).depth := by
          rw [Circuit.depth_le_iff]; intro j
          change ((check.toCircuit N).program.mapInputs _).wireDepths
            (((check.toCircuit N).outputs j).mapInputs _) ≤ _
          rw [wireDepths_mapInputs]
          exact (check.toCircuit N).outputDepths_le_depth j
        exact (hd.trans (check.depth_toCircuit_le N)).trans (le_max_right _ _)
      · exact (check.size_toCircuit_le N).trans (Nat.le_add_left _ _)
  exact Smolensky.modGate_notMem_AC0Mod hpq (AC0_subset_AC0Mod q hAC0)

end Papers.arxiv_2605_23805
