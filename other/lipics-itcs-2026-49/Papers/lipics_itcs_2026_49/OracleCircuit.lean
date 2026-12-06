module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anakin Dey and Zeyu Guo, "Debordering Closure
   Results in Determinantal and Pfaffian Ideals", lipics-itcs-2026-49, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2026.49. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Depth
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic Oracle Circuits and Coefficient Extraction via Interpolation

This file formalizes:
* Approximate computation / border complexity (Definition 1) over the rational function field
  `F(ε)` (`RatFunc F`), checking `h - g ∈ ε · F[[ε]][x]` inside `F((ε))[x]` (`LaurentSeries F`).
* Unbounded-fan-in algebraic `g`-oracle circuits built on `Cslib.Circuits.Circuit` (Definition 8),
  with exact gate/wire counts, non-input wire counts, depth bounds, scaling, base-change along
  ring homomorphisms, and bottom-layer affine substitution.
* Coefficient extraction `coeff_{t^i}(f)` (Definition 25) and its oracle-circuit realization via
  Lagrange interpolation (Lemma 26), both for general depth `Δ → Δ + 1` and with top-addition-gate
  merging preserving depth `Δ`.
-/

public section

namespace Papers.lipics_itcs_2026_49

open Cslib.Circuits

universe u v

/-! ### Definition 1: Approximate computation (border complexity) -/

/-- Canonical embedding of the rational function field `F(ε)` (`RatFunc F`) into the field of
formal Laurent series `F((ε))` (`LaurentSeries F`). -/
noncomputable def ratFuncToLaurentSeries (F : Type u) [Field F] : RatFunc F →+* LaurentSeries F :=
  IsFractionRing.lift (FaithfulSMul.algebraMap_injective (Polynomial F) (LaurentSeries F))

theorem ratFuncToLaurentSeries_C {F : Type u} [Field F] (c : F) :
    ratFuncToLaurentSeries F (RatFunc.C c) = HahnSeries.C c := by
  rw [← RatFunc.algebraMap_C, ratFuncToLaurentSeries, IsFractionRing.lift_algebraMap,
    Polynomial.algebraMap_hahnSeries_apply]
  have h : ((Polynomial.C c : Polynomial F) : PowerSeries F) = PowerSeries.C c := by
    ext n
    simp [PowerSeries.coeff_C]
  rw [h, HahnSeries.ofPowerSeries_C]

theorem ratFuncToLaurentSeries_X {F : Type u} [Field F] :
    ratFuncToLaurentSeries F RatFunc.X = HahnSeries.ofPowerSeries ℤ F PowerSeries.X := by
  have hX : (RatFunc.X : RatFunc F) = algebraMap (Polynomial F) (RatFunc F) Polynomial.X := rfl
  rw [hX, ratFuncToLaurentSeries, IsFractionRing.lift_algebraMap,
    Polynomial.algebraMap_hahnSeries_apply]
  have h : ((Polynomial.X : Polynomial F) : PowerSeries F) = PowerSeries.X := by
    ext n
    simp [PowerSeries.coeff_X]
  rw [h]

/-- **Definition 1**: `g ∈ F[x₁, ..., x_n]` is approximately computed by a polynomial `h` over the
rational function field `F(ε)` (`RatFunc F`) when `h - g ∈ ε · F[[ε]][x₁, ..., x_n]`, viewed inside
the Laurent series polynomial ring `F((ε))[x₁, ..., x_n]`. -/
@[expose] def ApproxComputes {F : Type u} [Field F] {σ : Type*}
    (h : MvPolynomial σ (RatFunc F)) (g : MvPolynomial σ F) : Prop :=
  ∃ q : MvPolynomial σ (PowerSeries F),
    MvPolynomial.map (ratFuncToLaurentSeries F) h -
      MvPolynomial.map (HahnSeries.C : F →+* LaurentSeries F) g =
    MvPolynomial.map (HahnSeries.ofPowerSeries ℤ F) (MvPolynomial.C PowerSeries.X * q)

theorem approxComputes_iff_coeff {F : Type u} [Field F] {σ : Type*}
    (h : MvPolynomial σ (RatFunc F)) (g : MvPolynomial σ F) :
    ApproxComputes h g ↔
      ∀ e : σ →₀ ℕ, ∃ p : PowerSeries F,
        ratFuncToLaurentSeries F (h.coeff e) - HahnSeries.C (g.coeff e) =
          HahnSeries.ofPowerSeries ℤ F (PowerSeries.X * p) := by
  classical
  constructor
  · rintro ⟨q, hq⟩ e
    refine ⟨q.coeff e, ?_⟩
    have he := congrArg (fun P : MvPolynomial σ (LaurentSeries F) ↦ P.coeff e) hq
    simpa [MvPolynomial.coeff_sub, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] using he
  · intro H
    choose p hp using H
    have hzero : ∀ e : σ →₀ ℕ, e ∉ h.support ∪ g.support → p e = 0 := by
      intro e he
      have heh : h.coeff e = 0 := by
        rw [← MvPolynomial.notMem_support_iff]
        exact fun hc ↦ he (Finset.mem_union_left _ hc)
      have heg : g.coeff e = 0 := by
        rw [← MvPolynomial.notMem_support_iff]
        exact fun hc ↦ he (Finset.mem_union_right _ hc)
      have hpe := hp e
      rw [heh, heg, map_zero, map_zero, sub_zero] at hpe
      have hinj : HahnSeries.ofPowerSeries ℤ F (PowerSeries.X * p e) =
          HahnSeries.ofPowerSeries ℤ F 0 := by
        rw [map_zero]
        exact hpe.symm
      have hmul : PowerSeries.X * p e = 0 := HahnSeries.ofPowerSeries_injective hinj
      exact (mul_eq_zero.1 hmul).resolve_left PowerSeries.X_ne_zero
    let q : MvPolynomial σ (PowerSeries F) :=
      ∑ e ∈ h.support ∪ g.support, MvPolynomial.monomial e (p e)
    refine ⟨q, ?_⟩
    apply MvPolynomial.ext
    intro e
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, q,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    have hpe : (if e ∈ h.support ∪ g.support then p e else 0) = p e := by
      split_ifs with he
      · rfl
      · exact (hzero e he).symm
    rw [hpe, hp e]

theorem approxComputes_iff_exists_powerSeries {F : Type u} [Field F] {σ : Type*}
    (h : MvPolynomial σ (RatFunc F)) (g : MvPolynomial σ F) :
    ApproxComputes h g ↔
      ∀ e : σ →₀ ℕ, ∃ s : PowerSeries F,
        ratFuncToLaurentSeries F (h.coeff e) = HahnSeries.ofPowerSeries ℤ F s ∧
        PowerSeries.constantCoeff s = g.coeff e := by
  rw [approxComputes_iff_coeff]
  constructor
  · intro H e
    obtain ⟨p, hp⟩ := H e
    refine ⟨PowerSeries.C (g.coeff e) + PowerSeries.X * p, ?_, ?_⟩
    · rw [map_add, HahnSeries.ofPowerSeries_C, ← hp]
      abel
    · simp
  · intro H e
    obtain ⟨s, hs, hconst⟩ := H e
    have hs' : ∃ p : PowerSeries F, s - PowerSeries.C (g.coeff e) = PowerSeries.X * p := by
      refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) s, ?_⟩
      ext n
      cases n with
      | zero => simp [hconst, PowerSeries.coeff_zero_eq_constantCoeff]
      | succ m => simp
    obtain ⟨p, hp⟩ := hs'
    refine ⟨p, ?_⟩
    rw [hs, ← HahnSeries.ofPowerSeries_C (Γ := ℤ) (g.coeff e), ← map_sub, hp]

/-- Any polynomial over `F` is approximately computed by its `RatFunc.C`-image over `F(ε)`. -/
theorem approxComputes_map_C {F : Type u} [Field F] {σ : Type*} (g : MvPolynomial σ F) :
    ApproxComputes (MvPolynomial.map (RatFunc.C : F →+* RatFunc F) g) g := by
  refine ⟨0, ?_⟩
  simp only [mul_zero, map_zero, sub_eq_zero]
  have hcomp : (ratFuncToLaurentSeries F).comp (RatFunc.C : F →+* RatFunc F) = HahnSeries.C :=
    RingHom.ext ratFuncToLaurentSeries_C
  rw [MvPolynomial.map_map, hcomp]

/-! ### Definition 8: Unbounded-fan-in algebraic `g`-oracle circuits -/

/-- Operations of an unbounded-fan-in algebraic oracle circuit over `F` with an oracle gate of
arity `oracleArity` and free scalar multiplications along wires. -/
inductive OracleArithOp (F : Type u) (oracleArity : ℕ) : Type u
  /-- Unbounded-fan-in addition gate computing `constTerm + ∑ i, weights i * arg_i`. -/
  | add (k : ℕ) (weights : Fin k → F) (constTerm : F)
  /-- Unbounded-fan-in multiplication gate computing `scalar * ∏ i, arg_i`. -/
  | mul (k : ℕ) (scalar : F)
  /-- Oracle gate computing `g(weights 0 * arg_0, ..., weights (N-1) * arg_{N-1})`. -/
  | oracle (weights : Fin oracleArity → F)

/-- Fan-in (arity) of an `OracleArithOp`. -/
abbrev OracleArithOp.arity {F : Type u} {oracleArity : ℕ} : OracleArithOp F oracleArity → ℕ
  | .add k _ _ => k
  | .mul k _ => k
  | .oracle _ => oracleArity

/-- The `Cslib.Circuits.Signature` for unbounded-fan-in algebraic oracle circuits over `F`. -/
abbrev oracleArithSignature (F : Type u) (oracleArity : ℕ) : Signature.{u} where
  Op := OracleArithOp F oracleArity
  Arity := OracleArithOp.arity

/-- Interpretation of `oracleArithSignature F oracleArity` in `MvPolynomial (Fin inputCount) F`
with oracle polynomial `g : MvPolynomial (Fin oracleArity) F`. -/
noncomputable def oracleArithInterpretation {F : Type u} [CommSemiring F]
    {oracleArity inputCount : ℕ} (g : MvPolynomial (Fin oracleArity) F) :
    Interpretation (oracleArithSignature F oracleArity) (MvPolynomial (Fin inputCount) F)
  | .add _ weights constTerm, args =>
      MvPolynomial.C constTerm + ∑ i, MvPolynomial.C (weights i) * args i
  | .mul _ scalar, args => MvPolynomial.C scalar * ∏ i, args i
  | .oracle weights, args => MvPolynomial.aeval (fun i ↦ MvPolynomial.C (weights i) * args i) g

/-- An algebraic `g`-oracle circuit with `inputCount` inputs and a single output. -/
abbrev OracleCircuit (F : Type u) (oracleArity inputCount : ℕ) : Type u :=
  Circuit (oracleArithSignature F oracleArity) inputCount 1

/-- The formal polynomial in `F[x₁, ..., x_{inputCount}]` computed by a `g`-oracle circuit. -/
noncomputable def OracleCircuit.computePoly {F : Type u} [CommSemiring F]
    {oracleArity inputCount : ℕ} (g : MvPolynomial (Fin oracleArity) F)
    (c : OracleCircuit F oracleArity inputCount) : MvPolynomial (Fin inputCount) F :=
  c.eval (oracleArithInterpretation g) MvPolynomial.X 0

/-- Predicate testing whether a wire is a gate wire (not an input wire). -/
def wireIsGate {n g : ℕ} : Wire n g → Bool
  | .input _ => false
  | .gate _ => true

/-- Total number of wires in a straight-line program (sum of gate arities). -/
def programWireCount {σ : Signature.{u}} {n g : ℕ} : Program σ n g → ℕ
  | .empty => 0
  | .gate p line => programWireCount p + σ.Arity line.op

/-- Number of wires in a program that do not originate directly at an input gate. -/
def programNonInputWireCount {σ : Signature.{u}} {n g : ℕ} : Program σ n g → ℕ
  | .empty => 0
  | .gate p line =>
      programNonInputWireCount p +
        (Finset.univ.filter fun j : Fin (σ.Arity line.op) ↦ wireIsGate (line.wires j)).card

/-- Total circuit size: number of internal gates plus number of wires. -/
@[expose] def OracleCircuit.totalSize {F : Type u} {oracleArity inputCount : ℕ}
    (c : OracleCircuit F oracleArity inputCount) : ℕ :=
  c.size + programWireCount c.program

theorem OracleCircuit.totalSize_eq {F : Type u} {oracleArity inputCount : ℕ}
    (c : OracleCircuit F oracleArity inputCount) :
    c.totalSize = c.size + programWireCount c.program := rfl

/-- Circuit size excluding wires between input gates and gates (internal gates + non-input
wires). -/
@[expose] def OracleCircuit.nonInputSize {F : Type u} {oracleArity inputCount : ℕ}
    (c : OracleCircuit F oracleArity inputCount) : ℕ :=
  c.size + programNonInputWireCount c.program

/-- Predicate asserting that the designated output wire of `c` is an addition gate. -/
@[expose] def OracleCircuit.TopGateIsAdd {F : Type u} {oracleArity inputCount : ℕ}
    (c : OracleCircuit F oracleArity inputCount) : Prop :=
  ∃ (j : Fin c.size) (k : ℕ) (w : Fin k → F) (b : F),
    c.outputs 0 = Wire.gate j ∧ (c.program.lines j).op = OracleArithOp.add k w b

/-- Predicate asserting that every gate touching an input wire is an addition gate reading only
input wires (i.e. inputs enter strictly through a bottom addition layer). -/
def Program.HasBottomAddLayer {F : Type u} {oracleArity n g : ℕ}
    (p : Program (oracleArithSignature F oracleArity) n g) : Prop :=
  ∀ (j : Fin g),
    (∃ i, ∃ a, (p.lines j).wires i = Wire.input a) →
      ∃ (k : ℕ) (w : Fin k → F) (b : F),
        (p.lines j).op = OracleArithOp.add k w b ∧
        ∀ i, ∃ a, (p.lines j).wires i = Wire.input a

private theorem cslib_program_append_empty {σ : Signature.{u}} {n k g₁ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) :
    p.append feed (.empty : Program σ k 0) = p := rfl

private theorem cslib_program_append_gate {σ : Signature.{u}} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (line : Line σ k g₂) :
    p.append feed (q.gate line) =
      (p.append feed q).gate (line.mapWires (Program.appendedWire feed)) := rfl

private theorem cslib_circuit_append_program {σ : Signature.{u}} {n m p : ℕ}
    (c : Circuit σ n m) (d : Circuit σ n p) :
    (c.append d).program = c.program.append Wire.input d.program := rfl

private theorem cslib_circuit_append_outputs {σ : Signature.{u}} {n m p : ℕ}
    (c : Circuit σ n m) (d : Circuit σ n p) :
    (c.append d).outputs =
      Fin.append (fun i ↦ (c.outputs i).castAdd d.size)
        (fun j ↦ Program.appendedWire Wire.input (d.outputs j)) := rfl

private theorem cslib_circuit_eval_eq {σ : Signature.{u}} {U : Type*}
    (sem : Interpretation σ U) {n m : ℕ} (c : Circuit σ n m) (x : Fin n → U) :
    c.eval sem x = c.program.trace sem x ∘ c.outputs := rfl

private theorem cslib_circuit_outputDepths_eq {σ : Signature.{u}} {n m : ℕ} (c : Circuit σ n m) :
    c.outputDepths = c.program.wireDepths ∘ c.outputs := rfl

/-! ### Wire-count and depth lemmas for `Program.append` -/

theorem programWireCount_append {σ : Signature.{u}} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) :
    programWireCount (p.append feed q) = programWireCount p + programWireCount q := by
  induction q with
  | empty => rw [cslib_program_append_empty]; simp [programWireCount]
  | gate q line ih =>
    simp only [cslib_program_append_gate, programWireCount, Line.mapWires_op, ih]
    omega

theorem programNonInputWireCount_append_input {σ : Signature.{u}} {n g₁ g₂ : ℕ}
    (p : Program σ n g₁) (q : Program σ n g₂) :
    programNonInputWireCount (p.append Wire.input q) =
      programNonInputWireCount p + programNonInputWireCount q := by
  induction q with
  | empty => simp [cslib_program_append_empty, programNonInputWireCount]
  | gate q line ih =>
    cases line with
    | mk op wires =>
      simp only [cslib_program_append_gate, programNonInputWireCount, Line.mapWires,
        Function.comp_apply, ih]
      have hcard :
          (Finset.univ.filter fun j : Fin (σ.Arity op) ↦
            wireIsGate (Program.appendedWire (g₁ := g₁) Wire.input (wires j))).card =
          (Finset.univ.filter fun j : Fin (σ.Arity op) ↦ wireIsGate (wires j)).card := by
        congr 1
        refine Finset.filter_congr fun j _ ↦ ?_
        cases wires j <;> rfl
      rw [hcard]
      omega

private theorem arity_le_programWireCount {σ : Signature.{u}} {n g : ℕ}
    (p : Program σ n g) (j : Fin g) :
    σ.Arity (p.lines j).op ≤ programWireCount p := by
  induction p with
  | empty => exact j.elim0
  | gate p line ih =>
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [programWireCount]
    · simp only [programWireCount, Program.lines_gate_castSucc, Line.mapWires_op]
      exact (ih j').trans (Nat.le_add_right _ _)

theorem wireDepths_append_castAdd {σ : Signature.{u}} {n k g₁ g₂ : ℕ}
    (p : Program σ n g₁) (feed : Fin k → Wire n g₁) (q : Program σ k g₂) (w : Wire n g₁) :
    (p.append feed q).wireDepths (w.castAdd g₂) = p.wireDepths w := by
  induction q with
  | empty => cases w <;> rfl
  | @gate g₂' q line ih =>
    cases w with
    | input i => rfl
    | gate j =>
      have hcast : Wire.castAdd (g₂' + 1) (Wire.gate j : Wire n g₁) =
          (Wire.castAdd g₂' (Wire.gate j : Wire n g₁)).castSucc := rfl
      simp only [cslib_program_append_gate]
      rw [hcast, Program.wireDepths_gate_castSucc]
      exact ih

theorem wireDepths_append_input {σ : Signature.{u}} {n g₁ g₂ : ℕ}
    (p : Program σ n g₁) (q : Program σ n g₂) (w : Wire n g₂) :
    (p.append Wire.input q).wireDepths (Program.appendedWire Wire.input w) = q.wireDepths w := by
  induction q with
  | empty =>
    cases w with
    | input i => rfl
    | gate j => exact j.elim0
  | @gate g₂' q line ih =>
    cases w with
    | input i => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [cslib_program_append_gate, Program.appendedWire_gate, Fin.natAdd_last,
          Program.wireDepths_gateWire]
        erw [Program.depths_gate_last, Program.depths_gate_last]
        simp only [Line.depth, Line.mapWires_op, Line.mapWires_wires]
        congr 1
        have hfn : (fun depth (k : Fin (σ.Arity line.op)) ↦
            max depth ((p.append Wire.input q).wireDepths
              (Program.appendedWire Wire.input (line.wires k)))) =
            (fun depth (k : Fin (σ.Arity line.op)) ↦ max depth (q.wireDepths (line.wires k))) := by
          funext depth k
          rw [ih]
        rw [hfn]
      · simp only [cslib_program_append_gate, Program.appendedWire_gate]
        have hcast : Fin.natAdd g₁ j'.castSucc = (Fin.natAdd g₁ j').castSucc := rfl
        rw [hcast, Program.wireDepths_gateWire, Program.depths_gate_castSucc,
          ← Program.wireDepths_gateWire]
        exact (ih (.gate j')).trans (by simp)

private theorem line_wire_depth_lt_line_depth {σ : Signature.{u}} {n g : ℕ}
    (line : Line σ n g) (depths : Wire n g → ℕ) (j : Fin (σ.Arity line.op)) :
    depths (line.wires j) < line.depth depths := by
  cases h : line.depth depths with
  | zero => exact absurd h (Nat.ne_of_gt (Line.depth_pos line depths))
  | succ d =>
    have hmem := (Line.depth_le_add_one_iff line depths (d := d)).1 h.le j
    omega

private theorem program_depths_eq_line_depth {σ : Signature.{u}} {n g : ℕ}
    (p : Program σ n g) (j : Fin g) :
    p.depths j = (p.lines j).depth p.wireDepths := by
  induction p with
  | empty => exact j.elim0
  | gate p line ih =>
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [Program.depths_gate_last, Program.lines_gate_last]
      simp only [Line.depth, Line.mapWires_op, Line.mapWires_wires]
      congr 1
      have hfn : (fun depth (k : Fin (σ.Arity line.op)) ↦
          max depth ((p.gate line).wireDepths (Wire.Renaming.castSucc.apply (line.wires k)))) =
          (fun depth (k : Fin (σ.Arity line.op)) ↦ max depth (p.wireDepths (line.wires k))) := by
        funext depth k
        exact congrArg (max depth) (Program.wireDepths_gate_castSucc p line (line.wires k))
      rw [hfn]
    · simp only [Program.depths_gate_castSucc, Program.lines_gate_castSucc]
      rw [ih j']
      simp only [Line.depth, Line.mapWires_op, Line.mapWires_wires]
      congr 1
      have hfn : (fun depth (k : Fin (σ.Arity (p.lines j').op)) ↦
          max depth ((p.gate line).wireDepths
            (Wire.Renaming.castSucc.apply ((p.lines j').wires k)))) =
          (fun depth (k : Fin (σ.Arity (p.lines j').op)) ↦
            max depth (p.wireDepths ((p.lines j').wires k))) := by
        funext depth k
        exact congrArg (max depth) (Program.wireDepths_gate_castSucc p line ((p.lines j').wires k))
      rw [hfn]

/-! ### Parallel bundling of `N` circuits and linear combinations -/

/-- Run a finite family of `N` circuits `cs : Fin N → OracleCircuit F oracleArity n` in parallel
on the same `n` inputs, producing an `N`-output circuit. -/
def parallelCircuits {F : Type u} {oracleArity n : ℕ} :
    ∀ {N : ℕ}, (Fin N → OracleCircuit F oracleArity n) →
      Circuit (oracleArithSignature F oracleArity) n N
  | 0, _ => ⟨.empty, Fin.elim0⟩
  | N + 1, cs =>
      (parallelCircuits (fun i : Fin N ↦ cs i.castSucc)).append (cs (Fin.last N))

theorem size_parallelCircuits {F : Type u} {oracleArity n : ℕ} :
    ∀ {N : ℕ} (cs : Fin N → OracleCircuit F oracleArity n),
      (parallelCircuits cs).size = ∑ i : Fin N, (cs i).size
  | 0, _ => rfl
  | N + 1, cs => by
    simp only [parallelCircuits, Circuit.size_append, Fin.sum_univ_castSucc,
      size_parallelCircuits]

theorem wireCount_parallelCircuits {F : Type u} {oracleArity n : ℕ} :
    ∀ {N : ℕ} (cs : Fin N → OracleCircuit F oracleArity n),
      programWireCount (parallelCircuits cs).program = ∑ i : Fin N, programWireCount (cs i).program
  | 0, _ => rfl
  | N + 1, cs => by
    simp only [parallelCircuits, Circuit.append, programWireCount_append, Fin.sum_univ_castSucc,
      wireCount_parallelCircuits]

theorem nonInputWireCount_parallelCircuits {F : Type u} {oracleArity n : ℕ} :
    ∀ {N : ℕ} (cs : Fin N → OracleCircuit F oracleArity n),
      programNonInputWireCount (parallelCircuits cs).program =
        ∑ i : Fin N, programNonInputWireCount (cs i).program
  | 0, _ => rfl
  | N + 1, cs => by
    simp only [parallelCircuits, Circuit.append, programNonInputWireCount_append_input,
      Fin.sum_univ_castSucc, nonInputWireCount_parallelCircuits]

theorem eval_parallelCircuits {F : Type u} [CommSemiring F] {oracleArity n : ℕ}
    (g : MvPolynomial (Fin oracleArity) F) :
    ∀ {N : ℕ} (cs : Fin N → OracleCircuit F oracleArity n) (i : Fin N),
      (parallelCircuits cs).eval (oracleArithInterpretation g) MvPolynomial.X i =
        (cs i).computePoly g
  | 0, _, i => i.elim0
  | N + 1, cs, i => by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · rw [parallelCircuits, Circuit.eval_append]
      have hlast : Fin.last N = Fin.natAdd N (0 : Fin 1) := by ext; simp
      rw [hlast, Fin.append_right]
      rfl
    · rw [parallelCircuits, Circuit.eval_append]
      have hcast : i'.castSucc = Fin.castAdd 1 i' := rfl
      rw [hcast, Fin.append_left]
      exact eval_parallelCircuits g (fun j : Fin N ↦ cs j.castSucc) i'

theorem outputDepths_parallelCircuits {F : Type u} {oracleArity n : ℕ} :
    ∀ {N : ℕ} (cs : Fin N → OracleCircuit F oracleArity n) (i : Fin N),
      (parallelCircuits cs).outputDepths i = (cs i).outputDepths 0
  | 0, _, i => i.elim0
  | N + 1, cs, i => by
    have h_app_od : ∀ {m₁ m₂ : ℕ} (c₁ : Circuit (oracleArithSignature F oracleArity) n m₁)
        (c₂ : Circuit (oracleArithSignature F oracleArity) n m₂),
        (c₁.append c₂).outputDepths =
          (c₁.program.append Wire.input c₂.program).wireDepths ∘
            Fin.append (fun i ↦ (c₁.outputs i).castAdd c₂.size)
              (fun j ↦ Program.appendedWire Wire.input (c₂.outputs j)) := fun _ _ ↦ rfl
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · rw [parallelCircuits, h_app_od]
      have hlast : Fin.last N = Fin.natAdd N (0 : Fin 1) := by ext; simp
      rw [hlast, Function.comp_apply, Fin.append_right]
      exact wireDepths_append_input _ _ _
    · rw [parallelCircuits, h_app_od]
      have hcast : i'.castSucc = Fin.castAdd 1 i' := rfl
      rw [hcast, Function.comp_apply, Fin.append_left]
      exact (wireDepths_append_castAdd _ _ _ _).trans
        (outputDepths_parallelCircuits (fun j : Fin N ↦ cs j.castSucc) i')

/-- Form a weighted linear combination `∑ i, coeffs i * computePoly (cs i)` by attaching a single
top addition gate to the parallel combination of `cs`. -/
def linearCombCircuit {F : Type u} [CommSemiring F] {oracleArity n N : ℕ}
    (coeffs : Fin N → F) (cs : Fin N → OracleCircuit F oracleArity n) :
    OracleCircuit F oracleArity n :=
  let P := parallelCircuits cs
  let topLine : Line (oracleArithSignature F oracleArity) n P.size :=
    ⟨OracleArithOp.add N coeffs 0, P.outputs⟩
  ⟨P.program.gate topLine, fun _ ↦ Wire.gate (Fin.last P.size)⟩

theorem computePoly_linearCombCircuit {F : Type u} [CommSemiring F] {oracleArity n N : ℕ}
    (g : MvPolynomial (Fin oracleArity) F) (coeffs : Fin N → F)
    (cs : Fin N → OracleCircuit F oracleArity n) :
    (linearCombCircuit coeffs cs).computePoly g =
      ∑ i : Fin N, MvPolynomial.C (coeffs i) * (cs i).computePoly g := by
  simp only [OracleCircuit.computePoly, linearCombCircuit, cslib_circuit_eval_eq,
    Function.comp_apply, Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval,
    oracleArithInterpretation, map_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  exact eval_parallelCircuits g cs i

theorem depth_linearCombCircuit_le {F : Type u} [CommSemiring F] {oracleArity n N Δ : ℕ}
    (coeffs : Fin N → F) (cs : Fin N → OracleCircuit F oracleArity n)
    (hΔ : ∀ i, (cs i).depth ≤ Δ) :
    (linearCombCircuit coeffs cs).depth ≤ Δ + 1 := by
  rw [Circuit.depth_le_iff]
  intro o
  simp only [linearCombCircuit, cslib_circuit_outputDepths_eq, Function.comp_apply,
    Program.wireDepths_gateWire, Program.depths_gate_last, Line.depth_le_add_one_iff]
  intro i
  have hi : (parallelCircuits cs).program.wireDepths ((parallelCircuits cs).outputs i) =
      (cs i).outputDepths 0 := outputDepths_parallelCircuits cs i
  have hle : (cs i).outputDepths 0 ≤ (cs i).depth := Circuit.outputDepths_le_depth (cs i) 0
  exact hi.le.trans (hle.trans (hΔ i))

theorem topGateIsAdd_linearCombCircuit {F : Type u} [CommSemiring F] {oracleArity n N : ℕ}
    (coeffs : Fin N → F) (cs : Fin N → OracleCircuit F oracleArity n) :
    (linearCombCircuit coeffs cs).TopGateIsAdd :=
  ⟨Fin.last _, N, coeffs, 0, rfl, by simp [linearCombCircuit]⟩

theorem size_linearCombCircuit {F : Type u} [CommSemiring F] {oracleArity n N : ℕ}
    (coeffs : Fin N → F) (cs : Fin N → OracleCircuit F oracleArity n) :
    (linearCombCircuit coeffs cs).size = (∑ i, (cs i).size) + 1 := by
  simp [linearCombCircuit, size_parallelCircuits]

theorem wireCount_linearCombCircuit {F : Type u} [CommSemiring F] {oracleArity n N : ℕ}
    (coeffs : Fin N → F) (cs : Fin N → OracleCircuit F oracleArity n) :
    programWireCount (linearCombCircuit coeffs cs).program =
      (∑ i, programWireCount (cs i).program) + N := by
  simp [linearCombCircuit, programWireCount, wireCount_parallelCircuits, OracleArithOp.arity]

theorem nonInputWireCount_linearCombCircuit_le {F : Type u} [CommSemiring F] {oracleArity n N : ℕ}
    (coeffs : Fin N → F) (cs : Fin N → OracleCircuit F oracleArity n) :
    programNonInputWireCount (linearCombCircuit coeffs cs).program ≤
      (∑ i, programNonInputWireCount (cs i).program) + N := by
  simp only [linearCombCircuit, programNonInputWireCount, nonInputWireCount_parallelCircuits,
    OracleArithOp.arity]
  have hle : (Finset.univ.filter fun j : Fin N ↦
      wireIsGate ((parallelCircuits cs).outputs j)).card ≤ N :=
    (Finset.card_filter_le _ _).trans (by simp)
  exact Nat.add_le_add_left hle _

/-- Extract the wire embedding of each constituent circuit inside `parallelCircuits`. -/
private theorem lines_parallelCircuits_wire {F : Type u} {oracleArity n : ℕ} :
    ∀ {N : ℕ} (cs : Fin N → OracleCircuit F oracleArity n) (i : Fin N),
      ∃ (embed : Wire n (cs i).size → Wire n (parallelCircuits cs).size),
        embed ((cs i).outputs 0) = (parallelCircuits cs).outputs i ∧
        (∀ w, (parallelCircuits cs).program.wireDepths (embed w) = (cs i).program.wireDepths w) ∧
        (∀ (_ : CommSemiring F) (g : MvPolynomial (Fin oracleArity) F) (w : Wire n (cs i).size),
          (parallelCircuits cs).program.trace (oracleArithInterpretation g) MvPolynomial.X
            (embed w) =
          (cs i).program.trace (oracleArithInterpretation g) MvPolynomial.X w)
  | 0, _, i => i.elim0
  | N + 1, cs, i => by
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine ⟨Program.appendedWire Wire.input, ?_, ?_, ?_⟩
      · simp only [parallelCircuits, cslib_circuit_append_outputs]
        have hlast : Fin.last N = Fin.natAdd N (0 : Fin 1) := by ext; simp
        rw [hlast, Fin.append_right]
      · intro w
        exact wireDepths_append_input _ _ w
      · intro _ g w
        simpa [parallelCircuits, cslib_circuit_append_program] using
          Program.trace_append_appendedWire
            (parallelCircuits (fun j : Fin N ↦ cs j.castSucc)).program
            Wire.input (oracleArithInterpretation g) MvPolynomial.X (cs (Fin.last N)).program w
    · obtain ⟨embed, hout, hdep, htr⟩ :=
        lines_parallelCircuits_wire (fun j : Fin N ↦ cs j.castSucc) i'
      refine ⟨fun w ↦ (embed w).castAdd (cs (Fin.last N)).size, ?_, ?_, ?_⟩
      · simp only [parallelCircuits, cslib_circuit_append_outputs]
        have hcast : i'.castSucc = Fin.castAdd 1 i' := rfl
        conv_rhs => rw [hcast, Fin.append_left]
        exact congrArg (Wire.castAdd (cs (Fin.last N)).size) hout
      · intro w
        exact (wireDepths_append_castAdd _ _ _ _).trans (hdep w)
      · intro h g w
        exact (Program.trace_append_castAdd _ _ _ _ _ _).trans (htr h g w)

private theorem line_eval_add {F : Type u} [CommSemiring F] {oracleArity n s : ℕ}
    (g : MvPolynomial (Fin oracleArity) F) (gateVals : Fin s → MvPolynomial (Fin n) F)
    (L : Line (oracleArithSignature F oracleArity) n s)
    {k : ℕ} {w : Fin k → F} {b : F} (hop : L.op = OracleArithOp.add k w b) :
    L.eval (oracleArithInterpretation g) MvPolynomial.X gateVals =
      MvPolynomial.C b + ∑ r : Fin k, MvPolynomial.C (w r) *
        Wire.elim MvPolynomial.X gateVals (L.wires (cast (by rw [hop]) r)) := by
  cases L with
  | mk op wires =>
    simp only at hop
    subst hop
    rfl

/-- Merged-top-addition-gate linear combination: when `N > 0` and every circuit `cs i` has a top
addition gate and depth at most `Δ`, their weighted linear combination is computed by a circuit of
depth at most `Δ` (without increasing depth) whose top gate is an addition gate. -/
theorem exists_linearCombCircuit_topAdd {F : Type u} [CommSemiring F] {oracleArity n N Δ : ℕ}
    (hN : 0 < N) (coeffs : Fin N → F) (cs : Fin N → OracleCircuit F oracleArity n)
    (hΔ : ∀ i, (cs i).depth ≤ Δ) (hadd : ∀ i, (cs i).TopGateIsAdd) :
    ∃ D : OracleCircuit F oracleArity n,
      (∀ g, D.computePoly g = ∑ i : Fin N, MvPolynomial.C (coeffs i) * (cs i).computePoly g) ∧
      D.depth ≤ Δ ∧
      D.TopGateIsAdd ∧
      D.size = (∑ i, (cs i).size) + 1 ∧
      programWireCount D.program ≤ 2 * (∑ i, programWireCount (cs i).program) := by
  classical
  choose j k w b hout hop using hadd
  choose embed _ hembed_dep hembed_tr using fun i ↦ lines_parallelCircuits_wire cs i
  let P := parallelCircuits cs
  let idxEquiv : (Σ i : Fin N, Fin (k i)) ≃ Fin (∑ i : Fin N, k i) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let mergedWeights : Fin (∑ i : Fin N, k i) → F := fun r ↦
    let p := idxEquiv.symm r
    coeffs p.1 * w p.1 p.2
  let mergedConst : F := ∑ i : Fin N, coeffs i * b i
  let argWire (i : Fin N) (r : Fin (k i)) : Wire n (cs i).size :=
    ((cs i).program.lines (j i)).wires (cast (by rw [hop i]) r)
  let mergedWires : Fin (∑ i : Fin N, k i) → Wire n P.size := fun r ↦
    let p := idxEquiv.symm r
    embed p.1 (argWire p.1 p.2)
  let topLine : Line (oracleArithSignature F oracleArity) n P.size :=
    ⟨OracleArithOp.add (∑ i : Fin N, k i) mergedWeights mergedConst, mergedWires⟩
  let D : OracleCircuit F oracleArity n :=
    ⟨P.program.gate topLine, fun _ ↦ Wire.gate (Fin.last P.size)⟩
  have hgate_eval : ∀ (g : MvPolynomial (Fin oracleArity) F) (i : Fin N),
      (cs i).computePoly g =
        MvPolynomial.C (b i) +
          ∑ r : Fin (k i), MvPolynomial.C (w i r) *
            (cs i).program.trace (oracleArithInterpretation g) MvPolynomial.X (argWire i r) := by
    intro g i
    have hline :=
      Program.lines_eval (cs i).program (oracleArithInterpretation g) MvPolynomial.X (j i)
    have hcomp : (cs i).computePoly g =
        (cs i).program.eval (oracleArithInterpretation g) MvPolynomial.X (j i) := by
      simp [OracleCircuit.computePoly, cslib_circuit_eval_eq, hout i]
    rw [hcomp, ← hline]
    exact line_eval_add g _ _ (hop i)
  have harg_depth : ∀ (i : Fin N) (r : Fin (k i)),
      (cs i).program.wireDepths (argWire i r) + 1 ≤ Δ := by
    intro i r
    have hle : (cs i).program.depths (j i) ≤ Δ := by
      have h1 : (cs i).outputDepths 0 ≤ (cs i).depth := Circuit.outputDepths_le_depth (cs i) 0
      simpa [cslib_circuit_outputDepths_eq, hout i] using h1.trans (hΔ i)
    have hlt : (cs i).program.wireDepths (argWire i r) < (cs i).program.depths (j i) := by
      rw [program_depths_eq_line_depth]
      exact line_wire_depth_lt_line_depth ((cs i).program.lines (j i)) _ _
    omega
  have hk_le : ∀ i : Fin N, k i ≤ programWireCount (cs i).program := by
    intro i
    have h1 : (oracleArithSignature F oracleArity).Arity ((cs i).program.lines (j i)).op = k i := by
      rw [hop i]
    rw [← h1]
    exact arity_le_programWireCount (cs i).program (j i)
  refine ⟨D, ?_, ?_, ⟨Fin.last P.size, _, mergedWeights, mergedConst, rfl, by simp [D, topLine]⟩,
    by simp [D, P, size_parallelCircuits], ?_⟩
  · intro g
    have hD_eval : D.computePoly g =
        MvPolynomial.C mergedConst +
          ∑ r : Fin (∑ i : Fin N, k i),
            MvPolynomial.C (mergedWeights r) *
              P.program.trace (oracleArithInterpretation g) MvPolynomial.X (mergedWires r) := by
      simp only [OracleCircuit.computePoly, D, cslib_circuit_eval_eq, Function.comp_apply,
        Program.trace, Wire.elim_gate, Program.eval_gate_last, topLine, Line.eval,
        oracleArithInterpretation]
    rw [hD_eval]
    have hsum_eq :
        ∑ r : Fin (∑ i : Fin N, k i),
          MvPolynomial.C (mergedWeights r) *
            P.program.trace (oracleArithInterpretation g) MvPolynomial.X (mergedWires r) =
        ∑ i : Fin N, ∑ r : Fin (k i),
          MvPolynomial.C (coeffs i * w i r) *
            (cs i).program.trace (oracleArithInterpretation g) MvPolynomial.X (argWire i r) := by
      rw [Fintype.sum_equiv idxEquiv.symm _ (fun p : Σ i : Fin N, Fin (k i) ↦
          MvPolynomial.C (coeffs p.1 * w p.1 p.2) *
            (cs p.1).program.trace (oracleArithInterpretation g) MvPolynomial.X (argWire p.1 p.2))]
      · rw [Fintype.sum_sigma]
      · intro r
        simp only [mergedWeights, mergedWires]
        rw [hembed_tr (idxEquiv.symm r).1 inferInstance g]
    rw [hsum_eq]
    simp_rw [hgate_eval g, mul_add, Finset.mul_sum, ← mul_assoc, ← map_mul, mergedConst, map_sum,
      Finset.sum_add_distrib]
  · rw [Circuit.depth_le_iff]
    intro o
    simp only [D, cslib_circuit_outputDepths_eq, Function.comp_apply, Program.wireDepths_gateWire,
      Program.depths_gate_last, topLine]
    cases Δ with
    | zero =>
      let i0 : Fin N := ⟨0, hN⟩
      have hpos : 0 < (cs i0).depth := by
        have h1 : (cs i0).outputDepths 0 ≤ (cs i0).depth := Circuit.outputDepths_le_depth (cs i0) 0
        have h2 : 0 < (cs i0).outputDepths 0 := by
          simp only [cslib_circuit_outputDepths_eq, Function.comp_apply, hout i0,
            Program.wireDepths_gateWire, program_depths_eq_line_depth]
          exact Line.depth_pos _ _
        exact lt_of_lt_of_le h2 h1
      have := hΔ i0
      omega
    | succ Δ' =>
      rw [Line.depth_le_add_one_iff]
      intro r
      simp only [mergedWires]
      rw [hembed_dep]
      have h := harg_depth (idxEquiv.symm r).1 (idxEquiv.symm r).2
      omega
  · simp only [D, P, programWireCount, topLine, OracleArithOp.arity, wireCount_parallelCircuits]
    have hsum_k : ∑ i : Fin N, k i ≤ ∑ i : Fin N, programWireCount (cs i).program :=
      Finset.sum_le_sum fun i _ ↦ hk_le i
    omega

/-! ### Scaling a top-addition-gate circuit and depth-2/depth-3 affine-oracle circuits -/

/-- Scale the output of a circuit `c` whose top gate is an addition gate by a scalar `a : F`,
preserving depth, gate count, wire count, and `TopGateIsAdd`. -/
theorem exists_scale_topAdd {F : Type u} [CommSemiring F] {oracleArity n : ℕ}
    (a : F) (c : OracleCircuit F oracleArity n) (hadd : c.TopGateIsAdd) :
    ∃ c' : OracleCircuit F oracleArity n,
      (∀ g, c'.computePoly g = MvPolynomial.C a * c.computePoly g) ∧
      c'.depth ≤ c.depth ∧
      c'.TopGateIsAdd ∧
      c'.size = c.size + 1 ∧
      programWireCount c'.program ≤ 2 * programWireCount c.program := by
  have h := exists_linearCombCircuit_topAdd (N := 1) (Δ := c.depth) Nat.one_pos
    (fun _ ↦ a) (fun _ ↦ c) (fun _ ↦ le_rfl) (fun _ ↦ hadd)
  obtain ⟨D, hcomp, hdep, htop, hsz, hwc⟩ := h
  exact ⟨D, fun g ↦ by simpa using hcomp g, hdep, htop, by simpa using hsz, by simpa using hwc⟩

/-- Construct a constant circuit of depth `1` and size `1` (wireCount `0`) with top addition gate
computing `C a`. -/
def constCircuit {F : Type u} {oracleArity n : ℕ} (a : F) : OracleCircuit F oracleArity n :=
  ⟨Program.empty.gate ⟨OracleArithOp.add 0 Fin.elim0 a, Fin.elim0⟩,
    fun _ ↦ Wire.gate (Fin.last 0)⟩

theorem computePoly_constCircuit {F : Type u} [CommSemiring F] {oracleArity n : ℕ}
    (g : MvPolynomial (Fin oracleArity) F) (a : F) :
    (constCircuit (oracleArity := oracleArity) (n := n) a).computePoly g = MvPolynomial.C a := by
  simp only [OracleCircuit.computePoly, constCircuit, cslib_circuit_eval_eq, Function.comp_apply,
    Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval, oracleArithInterpretation]
  simp

theorem depth_constCircuit {F : Type u} {oracleArity n : ℕ} (a : F) :
    (constCircuit (oracleArity := oracleArity) (n := n) a).depth ≤ 1 := by
  rw [Circuit.depth_le_iff]
  intro o
  simp only [constCircuit, cslib_circuit_outputDepths_eq, Function.comp_apply,
    Program.wireDepths_gateWire, Program.depths_gate_last, Line.depth_le_add_one_iff]
  intro i
  exact i.elim0

theorem topGateIsAdd_constCircuit {F : Type u} {oracleArity n : ℕ} (a : F) :
    (constCircuit (oracleArity := oracleArity) (n := n) a).TopGateIsAdd :=
  ⟨Fin.last 0, 0, Fin.elim0, a, rfl, rfl⟩

/-- Construct a layer of `k` addition gates reading only input wires, computing the affine forms
`consts j + ∑ i, coeffs j i * X i`. -/
def affineLayerProgram {F : Type u} {oracleArity n : ℕ} :
    ∀ (k : ℕ), (Fin k → Fin n → F) → (Fin k → F) →
      Program (oracleArithSignature F oracleArity) n k
  | 0, _, _ => .empty
  | k + 1, coeffs, consts =>
      (affineLayerProgram k (fun j ↦ coeffs j.castSucc) (fun j ↦ consts j.castSucc)).gate
        ⟨OracleArithOp.add n (coeffs (Fin.last k)) (consts (Fin.last k)), Wire.input⟩

theorem wireCount_affineLayerProgram {F : Type u} {oracleArity n : ℕ} :
    ∀ (k : ℕ) (coeffs : Fin k → Fin n → F) (consts : Fin k → F),
      programWireCount (affineLayerProgram (oracleArity := oracleArity) k coeffs consts) = k * n
  | 0, _, _ => by simp [affineLayerProgram, programWireCount]
  | k + 1, coeffs, consts => by
    simp only [affineLayerProgram, programWireCount, OracleArithOp.arity,
      wireCount_affineLayerProgram]
    ring

theorem nonInputWireCount_affineLayerProgram {F : Type u} {oracleArity n : ℕ} :
    ∀ (k : ℕ) (coeffs : Fin k → Fin n → F) (consts : Fin k → F),
      programNonInputWireCount (affineLayerProgram (oracleArity := oracleArity) k coeffs consts) = 0
  | 0, _, _ => rfl
  | k + 1, coeffs, consts => by
    simp [affineLayerProgram, programNonInputWireCount, nonInputWireCount_affineLayerProgram,
      wireIsGate]

theorem depths_affineLayerProgram {F : Type u} {oracleArity n : ℕ} :
    ∀ (k : ℕ) (coeffs : Fin k → Fin n → F) (consts : Fin k → F) (j : Fin k),
      (affineLayerProgram (oracleArity := oracleArity) k coeffs consts).depths j = 1
  | 0, _, _, j => j.elim0
  | k + 1, coeffs, consts, j => by
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [affineLayerProgram]
      refine le_antisymm ?_ (by
        rw [Program.depths_gate_last]
        exact Line.depth_pos _ _)
      rw [Program.depths_gate_last, Line.depth_le_add_one_iff]
      intro i
      exact le_rfl
    · simpa [affineLayerProgram] using depths_affineLayerProgram k _ _ j'

theorem eval_affineLayerProgram {F : Type u} [CommSemiring F] {oracleArity n : ℕ}
    (g : MvPolynomial (Fin oracleArity) F) :
    ∀ (k : ℕ) (coeffs : Fin k → Fin n → F) (consts : Fin k → F) (j : Fin k),
      (affineLayerProgram k coeffs consts).eval (oracleArithInterpretation g) MvPolynomial.X j =
        MvPolynomial.C (consts j) + ∑ i : Fin n, MvPolynomial.C (coeffs j i) * MvPolynomial.X i
  | 0, _, _, j => j.elim0
  | k + 1, coeffs, consts, j => by
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [affineLayerProgram, Program.eval_gate_last, Line.eval, oracleArithInterpretation]
      rfl
    · simpa [affineLayerProgram] using eval_affineLayerProgram g k _ _ j'

/-- A depth-2 `g`-oracle circuit computing `g(L_0(x), ..., L_{M-1}(x))` where each
`L_j(x) = consts j + ∑ i, coeffs j i * x_i`. -/
def depth2AffineOracleCircuit {F : Type u} [CommSemiring F] {oracleArity n : ℕ}
    (coeffs : Fin oracleArity → Fin n → F) (consts : Fin oracleArity → F) :
    OracleCircuit F oracleArity n :=
  let base := affineLayerProgram (oracleArity := oracleArity) oracleArity coeffs consts
  let topLine : Line (oracleArithSignature F oracleArity) n oracleArity :=
    ⟨OracleArithOp.oracle (fun _ ↦ 1), Wire.gate⟩
  ⟨base.gate topLine, fun _ ↦ Wire.gate (Fin.last oracleArity)⟩

theorem computePoly_depth2AffineOracleCircuit {F : Type u} [CommSemiring F] {oracleArity n : ℕ}
    (g : MvPolynomial (Fin oracleArity) F) (coeffs : Fin oracleArity → Fin n → F)
    (consts : Fin oracleArity → F) :
    (depth2AffineOracleCircuit coeffs consts).computePoly g =
      MvPolynomial.aeval
        (fun j ↦ MvPolynomial.C (consts j) +
          ∑ i : Fin n, MvPolynomial.C (coeffs j i) * MvPolynomial.X i) g := by
  simp only [OracleCircuit.computePoly, depth2AffineOracleCircuit, cslib_circuit_eval_eq,
    Function.comp_apply, Program.trace, Wire.elim_gate, Program.eval_gate_last, Line.eval,
    oracleArithInterpretation, map_one, one_mul]
  congr 2
  funext j
  exact eval_affineLayerProgram g oracleArity coeffs consts j

theorem depth_depth2AffineOracleCircuit {F : Type u} [CommSemiring F] {oracleArity n : ℕ}
    (coeffs : Fin oracleArity → Fin n → F) (consts : Fin oracleArity → F) :
    (depth2AffineOracleCircuit coeffs consts).depth ≤ 2 := by
  rw [Circuit.depth_le_iff]
  intro o
  simp only [depth2AffineOracleCircuit, cslib_circuit_outputDepths_eq, Function.comp_apply,
    Program.wireDepths_gateWire, Program.depths_gate_last, Line.depth_le_add_one_iff]
  intro j
  rw [depths_affineLayerProgram]

theorem size_depth2AffineOracleCircuit {F : Type u} [CommSemiring F] {oracleArity n : ℕ}
    (coeffs : Fin oracleArity → Fin n → F) (consts : Fin oracleArity → F) :
    (depth2AffineOracleCircuit coeffs consts).size = oracleArity + 1 := by
  rfl

theorem wireCount_depth2AffineOracleCircuit {F : Type u} [CommSemiring F] {oracleArity n : ℕ}
    (coeffs : Fin oracleArity → Fin n → F) (consts : Fin oracleArity → F) :
    programWireCount (depth2AffineOracleCircuit coeffs consts).program =
      oracleArity * n + oracleArity := by
  simp [depth2AffineOracleCircuit, programWireCount, wireCount_affineLayerProgram,
    OracleArithOp.arity]

theorem nonInputWireCount_depth2AffineOracleCircuit {F : Type u} [CommSemiring F]
    {oracleArity n : ℕ} (coeffs : Fin oracleArity → Fin n → F) (consts : Fin oracleArity → F) :
    programNonInputWireCount (depth2AffineOracleCircuit coeffs consts).program = oracleArity := by
  simp [depth2AffineOracleCircuit, programNonInputWireCount, nonInputWireCount_affineLayerProgram,
    OracleArithOp.arity, wireIsGate, Finset.card_univ, Fintype.card_fin]

/-- A canonical depth-3 `g`-oracle circuit of the form
`∑ a : Fin N, w a * g(L_{a,0}(x), ..., L_{a,M-1}(x))` where every `L_{a,j}` is an affine form
in `x`. This is the exact circuit shape produced by Theorem 42 and composed with affine
substitutions in Theorem 45. -/
def depth3AffineOracleCircuit {F : Type u} [CommSemiring F] {oracleArity n N : ℕ}
    (topWeights : Fin N → F)
    (coeffs : Fin N → Fin oracleArity → Fin n → F)
    (consts : Fin N → Fin oracleArity → F) : OracleCircuit F oracleArity n :=
  linearCombCircuit topWeights (fun a ↦ depth2AffineOracleCircuit (coeffs a) (consts a))

theorem computePoly_depth3AffineOracleCircuit {F : Type u} [CommSemiring F] {oracleArity n N : ℕ}
    (g : MvPolynomial (Fin oracleArity) F) (topWeights : Fin N → F)
    (coeffs : Fin N → Fin oracleArity → Fin n → F)
    (consts : Fin N → Fin oracleArity → F) :
    (depth3AffineOracleCircuit topWeights coeffs consts).computePoly g =
      ∑ a : Fin N, MvPolynomial.C (topWeights a) *
        MvPolynomial.aeval (fun j ↦ MvPolynomial.C (consts a j) +
          ∑ i : Fin n, MvPolynomial.C (coeffs a j i) * MvPolynomial.X i) g := by
  rw [depth3AffineOracleCircuit, computePoly_linearCombCircuit]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [computePoly_depth2AffineOracleCircuit]

theorem depth_depth3AffineOracleCircuit {F : Type u} [CommSemiring F] {oracleArity n N : ℕ}
    (topWeights : Fin N → F)
    (coeffs : Fin N → Fin oracleArity → Fin n → F)
    (consts : Fin N → Fin oracleArity → F) :
    (depth3AffineOracleCircuit topWeights coeffs consts).depth ≤ 3 :=
  depth_linearCombCircuit_le _ _ fun a ↦ depth_depth2AffineOracleCircuit (coeffs a) (consts a)

theorem topGateIsAdd_depth3AffineOracleCircuit {F : Type u} [CommSemiring F] {oracleArity n N : ℕ}
    (topWeights : Fin N → F)
    (coeffs : Fin N → Fin oracleArity → Fin n → F)
    (consts : Fin N → Fin oracleArity → F) :
    (depth3AffineOracleCircuit topWeights coeffs consts).TopGateIsAdd :=
  topGateIsAdd_linearCombCircuit _ _

theorem totalSize_depth3AffineOracleCircuit {F : Type u} [CommSemiring F] {oracleArity n N : ℕ}
    (topWeights : Fin N → F)
    (coeffs : Fin N → Fin oracleArity → Fin n → F)
    (consts : Fin N → Fin oracleArity → F) :
    (depth3AffineOracleCircuit topWeights coeffs consts).totalSize =
      N * (oracleArity * n + 2 * oracleArity + 2) + 1 := by
  simp only [OracleCircuit.totalSize, depth3AffineOracleCircuit, size_linearCombCircuit,
    wireCount_linearCombCircuit, size_depth2AffineOracleCircuit,
    wireCount_depth2AffineOracleCircuit, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  ring

theorem nonInputSize_depth3AffineOracleCircuit_le {F : Type u} [CommSemiring F]
    {oracleArity n N : ℕ} (topWeights : Fin N → F)
    (coeffs : Fin N → Fin oracleArity → Fin n → F)
    (consts : Fin N → Fin oracleArity → F) :
    (depth3AffineOracleCircuit topWeights coeffs consts).nonInputSize ≤
      N * (2 * oracleArity + 2) + 1 := by
  simp only [OracleCircuit.nonInputSize, depth3AffineOracleCircuit, size_linearCombCircuit,
    size_depth2AffineOracleCircuit, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  have hni := nonInputWireCount_linearCombCircuit_le topWeights
    (fun a ↦ depth2AffineOracleCircuit (coeffs a) (consts a))
  simp only [nonInputWireCount_depth2AffineOracleCircuit, Finset.sum_const, Finset.card_fin,
    smul_eq_mul] at hni
  nlinarith

/-- Substituting affine forms `x_i ↦ subConst i + ∑ k, subCoeff i k * y_k` into a
`depth3AffineOracleCircuit` yields a `depth3AffineOracleCircuit` in `ℓ` variables with the same
number `N` of oracle gates and depth `≤ 3`. -/
theorem aeval_affine_depth3AffineOracleCircuit {F : Type u} [CommSemiring F]
    {oracleArity n ℓ N : ℕ} (g : MvPolynomial (Fin oracleArity) F)
    (topWeights : Fin N → F)
    (coeffs : Fin N → Fin oracleArity → Fin n → F)
    (consts : Fin N → Fin oracleArity → F)
    (subCoeff : Fin n → Fin ℓ → F) (subConst : Fin n → F) :
    let coeffs' : Fin N → Fin oracleArity → Fin ℓ → F :=
      fun a j k ↦ ∑ i : Fin n, coeffs a j i * subCoeff i k
    let consts' : Fin N → Fin oracleArity → F :=
      fun a j ↦ consts a j + ∑ i : Fin n, coeffs a j i * subConst i
    MvPolynomial.aeval
      (fun i : Fin n ↦ MvPolynomial.C (subConst i) +
        ∑ k : Fin ℓ, MvPolynomial.C (subCoeff i k) * MvPolynomial.X k)
      ((depth3AffineOracleCircuit topWeights coeffs consts).computePoly g) =
    (depth3AffineOracleCircuit topWeights coeffs' consts').computePoly g := by
  intro coeffs' consts'
  rw [computePoly_depth3AffineOracleCircuit, computePoly_depth3AffineOracleCircuit, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  congr 1
  change ((MvPolynomial.aeval fun i : Fin n ↦ MvPolynomial.C (subConst i) +
      ∑ k : Fin ℓ, MvPolynomial.C (subCoeff i k) * MvPolynomial.X k).comp
    (MvPolynomial.aeval fun j : Fin oracleArity ↦ MvPolynomial.C (consts a j) +
      ∑ i : Fin n, MvPolynomial.C (coeffs a j i) * MvPolynomial.X i)) g = _
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, map_sum, map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    consts', coeffs']
  rw [← add_assoc]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc]

/-! ### Definition 25 and Lemma 26: Coefficient extraction via Lagrange interpolation -/

/-- **Definition 25**: for `f ∈ F[x̄][t]` and `i ∈ ℕ`, `coeffPoly i f ∈ F[x̄]` is the coefficient
of `t^i` in `f`. -/
@[expose] noncomputable def coeffPoly {F : Type u} [CommSemiring F] {n : ℕ} (i : ℕ)
    (f : Polynomial (MvPolynomial (Fin n) F)) : MvPolynomial (Fin n) F :=
  f.coeff i

theorem coeffPoly_eq {F : Type u} [CommSemiring F] {n : ℕ} (i : ℕ)
    (f : Polynomial (MvPolynomial (Fin n) F)) :
    coeffPoly i f = f.coeff i := rfl

/-- Every field `F` with `ENat.card F ≥ m` admits an injection `Fin m → F`. -/
theorem exists_inj_fin_of_le_enatCard {F : Type u} {m : ℕ} (hm : (m : ℕ∞) ≤ ENat.card F) :
    ∃ pts : Fin m → F, Function.Injective pts := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    have hk : (k : ℕ∞) ≤ ENat.card F := le_trans (by exact_mod_cast Nat.le_succ k) hm
    obtain ⟨pts, hpts⟩ := ih hk
    classical
    set s : Finset F := Finset.univ.image pts
    have hcard : (s.card : ℕ∞) < ENat.card F := by
      have hs : s.card = k := by
        rw [Finset.card_image_of_injective _ hpts, Finset.card_fin]
      rw [hs]
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hm
    obtain ⟨a, ha⟩ := Finset.exists_notMem_of_card_lt_enatCard hcard
    refine ⟨Fin.snoc pts a, ?_⟩
    intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
    · rfl
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd (hij ▸ Finset.mem_image_of_mem pts (Finset.mem_univ j')) ha
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
      exact absurd (hij.symm ▸ Finset.mem_image_of_mem pts (Finset.mem_univ i')) ha
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
      exact congrArg Fin.castSucc (hpts hij)

/-- Algebraic core of Lemma 26: given `d + 1` distinct points `pts : Fin (d + 1) → F` in a field
`F` and any `f ∈ (F[x̄])[t]` of degree at most `d`, there exist scalars `λ_j ∈ F` depending only on
`pts` and `i` such that `f.coeff i = ∑ j, C (λ_j) * f.eval (C (pts j))`. -/
theorem coeff_eq_sum_eval_lagrange {F : Type u} [Field F] {n d : ℕ}
    (pts : Fin (d + 1) → F) (hinj : Function.Injective pts)
    (f : Polynomial (MvPolynomial (Fin n) F)) (hf : f.natDegree ≤ d) (i : ℕ) :
    ∃ lam : Fin (d + 1) → F,
      f.coeff i = ∑ j : Fin (d + 1), MvPolynomial.C (lam j) * f.eval (MvPolynomial.C (pts j)) := by
  let R := MvPolynomial (Fin n) F
  let vR : Fin (d + 1) → R := fun j ↦ MvPolynomial.C (pts j)
  have hpair : ((Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1))).Pairwise
      fun a b ↦ IsUnit (vR a - vR b) := by
    intro a _ b _ hab
    have hne : pts a - pts b ≠ 0 := sub_ne_zero.2 fun h ↦ hab (hinj h)
    have hunit : IsUnit (pts a - pts b) := isUnit_iff_ne_zero.2 hne
    simpa only [vR, ← map_sub] using hunit.map (MvPolynomial.C : F →+* R)
  have hdeg : f.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le hf))
  have hinterp := Lagrange.eq_ringInterpolate (s := Finset.univ) (v := vR) hpair hdeg
  rw [Lagrange.ringInterpolate_apply] at hinterp
  -- Each Lagrange ringBasis polynomial over `R` is the `C`-image of the basis polynomial over `F`.
  have hbasis_map : ∀ j : Fin (d + 1),
      Lagrange.ringBasis (Finset.univ : Finset (Fin (d + 1))) vR j =
        Polynomial.map (MvPolynomial.C : F →+* R)
          (Lagrange.ringBasis (Finset.univ : Finset (Fin (d + 1))) pts j) := by
    intro j
    simp only [Lagrange.ringBasis, vR, Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hne : pts j - pts k ≠ 0 := sub_ne_zero.2 fun h ↦ (Finset.ne_of_mem_erase hk).symm (hinj h)
    have hu : IsUnit (pts j - pts k) := isUnit_iff_ne_zero.2 hne
    have huR : IsUnit (MvPolynomial.C (pts j - pts k) : R) := hu.map (MvPolynomial.C : F →+* R)
    congr 1
    rw [← map_sub]
    have hinv : Ring.inverse (MvPolynomial.C (pts j - pts k) : R) =
        MvPolynomial.C (Ring.inverse (pts j - pts k)) := by
      have hmul : (MvPolynomial.C (pts j - pts k) : R) *
          MvPolynomial.C (Ring.inverse (pts j - pts k)) = 1 := by
        rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
      have hmul' : (MvPolynomial.C (pts j - pts k) : R) *
          Ring.inverse (MvPolynomial.C (pts j - pts k) : R) = 1 :=
        Ring.mul_inverse_cancel _ huR
      exact huR.mul_left_cancel (hmul'.trans hmul.symm)
    rw [hinv]
  refine ⟨fun j ↦ (Lagrange.ringBasis (Finset.univ : Finset (Fin (d + 1))) pts j).coeff i, ?_⟩
  conv_lhs => rw [hinterp]
  have hsum_coeff :
      (∑ j : Fin (d + 1), Polynomial.C (f.eval (vR j)) *
        Lagrange.ringBasis Finset.univ vR j).coeff i =
      ∑ j : Fin (d + 1), (Polynomial.C (f.eval (vR j)) *
        Lagrange.ringBasis Finset.univ vR j).coeff i := by
    simp
  rw [hsum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul, hbasis_map j, Polynomial.coeff_map, mul_comm]

/-- **Lemma 26 (Coefficient extraction for oracle circuits, general depth `Δ → Δ + 1`)**:
if `f ∈ F[x̄][t]` has `t`-degree at most `d`, `|F| ≥ d + 1`, and for each `α ∈ F` there is a
`g`-oracle circuit `C_α` of size at most `s` and depth at most `Δ` computing `f(x̄, α)`, then for
every `i` there exists a `g`-oracle circuit `D_i` of depth at most `Δ + 1` and size at most
`(d + 1) * (s + 1) + 1` with top addition gate computing `coeff_{t^i}(f)`. -/
theorem lemma_26_coeff_extraction {F : Type u} [Field F] {oracleArity n d s Δ : ℕ}
    (g : MvPolynomial (Fin oracleArity) F) (f : Polynomial (MvPolynomial (Fin n) F))
    (hf : f.natDegree ≤ d) (hF : ((d + 1 : ℕ) : ℕ∞) ≤ ENat.card F)
    (hC : ∀ α : F, ∃ C : OracleCircuit F oracleArity n,
      C.computePoly g = f.eval (MvPolynomial.C α) ∧ C.totalSize ≤ s ∧ C.depth ≤ Δ)
    (i : ℕ) :
    ∃ D : OracleCircuit F oracleArity n,
      D.computePoly g = coeffPoly i f ∧
      D.depth ≤ Δ + 1 ∧
      D.TopGateIsAdd ∧
      D.totalSize ≤ (d + 1) * (s + 1) + 1 := by
  obtain ⟨pts, hinj⟩ := exists_inj_fin_of_le_enatCard hF
  obtain ⟨lam, hlam⟩ := coeff_eq_sum_eval_lagrange pts hinj f hf i
  choose cs hcs_eval hcs_sz hcs_dep using fun j : Fin (d + 1) ↦ hC (pts j)
  refine ⟨linearCombCircuit lam cs, ?_, depth_linearCombCircuit_le lam cs hcs_dep,
    topGateIsAdd_linearCombCircuit lam cs, ?_⟩
  · rw [computePoly_linearCombCircuit, coeffPoly, hlam]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hcs_eval j]
  · simp only [OracleCircuit.totalSize, size_linearCombCircuit, wireCount_linearCombCircuit]
    have hsum : ∑ j : Fin (d + 1), (cs j).size +
        ∑ j : Fin (d + 1), programWireCount (cs j).program ≤ (d + 1) * s := by
      rw [← Finset.sum_add_distrib]
      calc ∑ j : Fin (d + 1), ((cs j).size + programWireCount (cs j).program)
          ≤ ∑ _j : Fin (d + 1), s := Finset.sum_le_sum fun j _ ↦ hcs_sz j
        _ = (d + 1) * s := by simp
    nlinarith

/-- **Lemma 26 (Top-addition-gate depth-preserving refinement)**: if in addition the top gate of
each `C_α` is an addition gate, then `D_i` has depth at most `Δ` (not `Δ + 1`), top addition gate,
and size at most `2 * (d + 1) * s + 1`. -/
theorem lemma_26_coeff_extraction_topAdd {F : Type u} [Field F] {oracleArity n d s Δ : ℕ}
    (g : MvPolynomial (Fin oracleArity) F) (f : Polynomial (MvPolynomial (Fin n) F))
    (hf : f.natDegree ≤ d) (hF : ((d + 1 : ℕ) : ℕ∞) ≤ ENat.card F)
    (hC : ∀ α : F, ∃ C : OracleCircuit F oracleArity n,
      C.computePoly g = f.eval (MvPolynomial.C α) ∧ C.totalSize ≤ s ∧ C.depth ≤ Δ ∧
        C.TopGateIsAdd)
    (i : ℕ) :
    ∃ D : OracleCircuit F oracleArity n,
      D.computePoly g = coeffPoly i f ∧
      D.depth ≤ Δ ∧
      D.TopGateIsAdd ∧
      D.totalSize ≤ 2 * (d + 1) * s + 1 := by
  obtain ⟨pts, hinj⟩ := exists_inj_fin_of_le_enatCard hF
  obtain ⟨lam, hlam⟩ := coeff_eq_sum_eval_lagrange pts hinj f hf i
  choose cs hcs_eval hcs_sz hcs_dep hcs_add using fun j : Fin (d + 1) ↦ hC (pts j)
  obtain ⟨D, hD_comp, hD_dep, hD_add, hD_sz, hD_wc⟩ :=
    exists_linearCombCircuit_topAdd (Nat.succ_pos d) lam cs hcs_dep hcs_add
  refine ⟨D, ?_, hD_dep, hD_add, ?_⟩
  · rw [hD_comp g, coeffPoly, hlam]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hcs_eval j]
  · simp only [OracleCircuit.totalSize, hD_sz]
    set S₁ := ∑ i : Fin (d + 1), (cs i).size
    set S₂ := ∑ i : Fin (d + 1), programWireCount (cs i).program
    have hsum : S₁ + S₂ ≤ (d + 1) * s := by
      rw [← Finset.sum_add_distrib]
      calc ∑ i : Fin (d + 1), ((cs i).size + programWireCount (cs i).program)
          ≤ ∑ _i : Fin (d + 1), s := Finset.sum_le_sum fun i _ ↦ hcs_sz i
        _ = (d + 1) * s := by simp
    have hwc : programWireCount D.program ≤ 2 * S₂ := hD_wc
    nlinarith

/-! ### Base-change of `OracleCircuit` along ring homomorphisms and Definition 1 for circuits -/

/-- Map an `OracleArithOp` along a scalar function `φ : F → R`. -/
def oracleLineMap {F : Type u} {R : Type v} {oracleArity n g : ℕ} (φ : F → R) :
    Line (oracleArithSignature F oracleArity) n g →
    Line (oracleArithSignature R oracleArity) n g
  | ⟨.add k weights constTerm, wires⟩ => ⟨.add k (φ ∘ weights) (φ constTerm), wires⟩
  | ⟨.mul k scalar, wires⟩ => ⟨.mul k (φ scalar), wires⟩
  | ⟨.oracle weights, wires⟩ => ⟨.oracle (φ ∘ weights), wires⟩

/-- Map an `OracleCircuit` program along a scalar function `φ : F → R`. -/
def oracleProgramMap {F : Type u} {R : Type v} {oracleArity : ℕ} (φ : F → R) :
    ∀ {n g : ℕ}, Program (oracleArithSignature F oracleArity) n g →
      Program (oracleArithSignature R oracleArity) n g
  | _, _, .empty => .empty
  | _, _, .gate p line => .gate (oracleProgramMap φ p) (oracleLineMap φ line)

/-- Base-change an `OracleCircuit F` to an `OracleCircuit R` along `φ : F → R`. -/
def OracleCircuit.map {F : Type u} {R : Type v} {oracleArity inputCount : ℕ} (φ : F → R)
    (c : OracleCircuit F oracleArity inputCount) : OracleCircuit R oracleArity inputCount where
  size := c.size
  program := oracleProgramMap φ c.program
  outputs := c.outputs

theorem oracleProgramMap_wireCount {F : Type u} {R : Type v} {oracleArity : ℕ} (φ : F → R) :
    ∀ {n g : ℕ} (p : Program (oracleArithSignature F oracleArity) n g),
      programWireCount (oracleProgramMap φ p) = programWireCount p
  | _, _, .empty => rfl
  | _, _, .gate p ⟨op, _⟩ => by
    cases op <;>
      simp only [oracleProgramMap, oracleLineMap, programWireCount, oracleProgramMap_wireCount φ p]

theorem OracleCircuit.totalSize_map {F : Type u} {R : Type v} {oracleArity inputCount : ℕ}
    (φ : F → R) (c : OracleCircuit F oracleArity inputCount) :
    (c.map φ).totalSize = c.totalSize := by
  simp [OracleCircuit.totalSize, OracleCircuit.map, oracleProgramMap_wireCount]

theorem oracleProgramMap_wireDepths {F : Type u} {R : Type v} {oracleArity : ℕ} (φ : F → R) :
    ∀ {n g : ℕ} (p : Program (oracleArithSignature F oracleArity) n g),
      (oracleProgramMap φ p).wireDepths = p.wireDepths := by
  intro n g p
  induction p with
  | empty =>
    funext w
    cases w with
    | input _ => rfl
    | gate j => exact j.elim0
  | gate p line ih =>
    funext w
    cases w with
    | input _ => rfl
    | gate j =>
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · cases line with
        | mk op wires =>
          cases op <;>
          · simp only [oracleProgramMap, oracleLineMap, Program.wireDepths_gateWire,
              Program.depths_gate_last, Line.depth]
            congr 2
            funext d i
            rw [ih]
      · simp only [oracleProgramMap, Program.wireDepths_gateWire, Program.depths_gate_castSucc]
        exact congrFun ih (.gate j')

theorem OracleCircuit.outputDepths_map {F : Type u} {R : Type v} {oracleArity inputCount : ℕ}
    (φ : F → R) (c : OracleCircuit F oracleArity inputCount) :
    (c.map φ).outputDepths = c.outputDepths := by
  rw [cslib_circuit_outputDepths_eq, cslib_circuit_outputDepths_eq]
  dsimp only [OracleCircuit.map]
  rw [oracleProgramMap_wireDepths]

theorem OracleCircuit.depth_map {F : Type u} {R : Type v} {oracleArity inputCount : ℕ}
    (φ : F → R) (c : OracleCircuit F oracleArity inputCount) :
    (c.map φ).depth = c.depth := by
  apply Nat.le_antisymm
  · rw [Circuit.depth_le_iff]
    intro o
    rw [OracleCircuit.outputDepths_map]
    exact Circuit.outputDepths_le_depth c o
  · rw [Circuit.depth_le_iff]
    intro o
    rw [← OracleCircuit.outputDepths_map φ c]
    exact Circuit.outputDepths_le_depth (c.map φ) o

private theorem oracleLineMap_mapWires {F : Type u} {R : Type v} {oracleArity n g g' : ℕ}
    (φ : F → R) (f : Wire n g → Wire n g') (line : Line (oracleArithSignature F oracleArity) n g) :
    oracleLineMap φ (line.mapWires f) = (oracleLineMap φ line).mapWires f := by
  cases line with
  | mk op wires => cases op <;> rfl

private theorem oracleProgramMap_lines {F : Type u} {R : Type v} {oracleArity : ℕ} (φ : F → R) :
    ∀ {n g : ℕ} (p : Program (oracleArithSignature F oracleArity) n g) (j : Fin g),
      (oracleProgramMap φ p).lines j = oracleLineMap φ (p.lines j)
  | _, _, .empty, j => j.elim0
  | _, _, .gate p line, j => by
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [oracleProgramMap, Program.lines_gate_last, oracleLineMap_mapWires]
    · simp only [oracleProgramMap, Program.lines_gate_castSucc, oracleProgramMap_lines φ p j',
        oracleLineMap_mapWires]

theorem OracleCircuit.topGateIsAdd_map {F : Type u} {R : Type v} {oracleArity inputCount : ℕ}
    (φ : F → R) (c : OracleCircuit F oracleArity inputCount) (hadd : c.TopGateIsAdd) :
    (c.map φ).TopGateIsAdd := by
  obtain ⟨j, k, w, b, hout, hop⟩ := hadd
  refine ⟨j, k, φ ∘ w, φ b, hout, ?_⟩
  dsimp only [OracleCircuit.map]
  rw [oracleProgramMap_lines]
  cases h : c.program.lines j with
  | mk op wires =>
    simp only [h] at hop
    subst hop
    rfl

private theorem mvPolynomial_map_aeval_comp {F : Type u} {R : Type v}
    [CommSemiring F] [CommSemiring R] {σ τ : Type*} (φ : F →+* R)
    (v : σ → MvPolynomial τ F) (g : MvPolynomial σ F) :
    MvPolynomial.aeval (fun i ↦ MvPolynomial.map φ (v i)) (MvPolynomial.map φ g) =
      MvPolynomial.map φ (MvPolynomial.aeval v g) := by
  change ((MvPolynomial.aeval fun i ↦ MvPolynomial.map φ (v i)).toRingHom.comp
    (MvPolynomial.map φ)) g =
    ((MvPolynomial.map φ).comp (MvPolynomial.aeval v).toRingHom) g
  congr 1
  apply MvPolynomial.ringHom_ext <;> simp

theorem oracleProgramMap_trace {F : Type u} {R : Type v} [CommSemiring F] [CommSemiring R]
    {oracleArity inputCount : ℕ} (φ : F →+* R) (g : MvPolynomial (Fin oracleArity) F) :
    ∀ {n : ℕ} (p : Program (oracleArithSignature F oracleArity) inputCount n)
      (w : Wire inputCount n),
      (oracleProgramMap φ p).trace (oracleArithInterpretation (MvPolynomial.map φ g))
        MvPolynomial.X w =
      MvPolynomial.map φ (p.trace (oracleArithInterpretation g) MvPolynomial.X w) := by
  intro n p
  induction p with
  | empty =>
    intro w
    cases w with
    | input i => simp [Program.trace]
    | gate j => exact j.elim0
  | gate p line ih =>
    intro w
    cases w with
    | input i => simp [Program.trace]
    | gate j =>
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [oracleProgramMap, Program.trace, Wire.elim_gate, Program.eval_gate_last]
        cases line with
        | mk op wires =>
          cases op with
          | add k weights constTerm =>
            simp only [oracleLineMap, Line.eval, oracleArithInterpretation, Function.comp_apply,
              map_add, MvPolynomial.map_C, map_sum, map_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            exact ih (wires i)
          | mul k scalar =>
            simp only [oracleLineMap, Line.eval, oracleArithInterpretation, map_mul,
              MvPolynomial.map_C, map_prod]
            congr 1
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            exact ih (wires i)
          | oracle weights =>
            simp only [oracleLineMap, Line.eval, oracleArithInterpretation, Function.comp_apply]
            have h1 : ∀ i, MvPolynomial.C (φ (weights i)) *
                Wire.elim MvPolynomial.X
                  ((oracleProgramMap φ p).eval
                    (oracleArithInterpretation (MvPolynomial.map φ g)) MvPolynomial.X)
                  (wires i) =
                MvPolynomial.map φ (MvPolynomial.C (weights i) *
                  Wire.elim MvPolynomial.X
                    (p.eval (oracleArithInterpretation g) MvPolynomial.X) (wires i)) := by
              intro i
              rw [map_mul, MvPolynomial.map_C]
              congr 1
              exact ih (wires i)
            simp_rw [h1]
            exact mvPolynomial_map_aeval_comp φ _ g
      · simpa only [oracleProgramMap, Program.trace, Wire.elim_gate,
          Program.eval_gate_castSucc] using ih (.gate j')

theorem OracleCircuit.computePoly_map {F : Type u} {R : Type v} [CommSemiring F] [CommSemiring R]
    {oracleArity inputCount : ℕ} (φ : F →+* R) (g : MvPolynomial (Fin oracleArity) F)
    (c : OracleCircuit F oracleArity inputCount) :
    (c.map φ).computePoly (MvPolynomial.map φ g) = MvPolynomial.map φ (c.computePoly g) :=
  oracleProgramMap_trace φ g c.program (c.outputs 0)

/-- **Definition 1 (Circuit-level approximate computation)**: an oracle circuit `c` over `F(ε)`
(`RatFunc F`) approximately computes `g ∈ F[x₁, ..., x_n]` with respect to `gOracle ∈ F[y₁, ...]`
when `c.computePoly (gOracle.map RatFunc.C) - g ∈ ε · F[[ε]][x₁, ..., x_n]`. -/
@[expose] def OracleCircuit.ApproxComputes {F : Type u} [Field F] {oracleArity inputCount : ℕ}
    (c : OracleCircuit (RatFunc F) oracleArity inputCount)
    (gOracle : MvPolynomial (Fin oracleArity) F) (g : MvPolynomial (Fin inputCount) F) : Prop :=
  Papers.lipics_itcs_2026_49.ApproxComputes
    (c.computePoly (MvPolynomial.map (RatFunc.C : F →+* RatFunc F) gOracle)) g

theorem OracleCircuit.approxComputes_iff {F : Type u} [Field F] {oracleArity inputCount : ℕ}
    (c : OracleCircuit (RatFunc F) oracleArity inputCount)
    (gOracle : MvPolynomial (Fin oracleArity) F) (g : MvPolynomial (Fin inputCount) F) :
    c.ApproxComputes gOracle g ↔
      Papers.lipics_itcs_2026_49.ApproxComputes
        (c.computePoly (MvPolynomial.map (RatFunc.C : F →+* RatFunc F) gOracle)) g :=
  Iff.rfl

theorem OracleCircuit.approxComputes_map {F : Type u} [Field F] {oracleArity inputCount : ℕ}
    (c : OracleCircuit F oracleArity inputCount)
    (gOracle : MvPolynomial (Fin oracleArity) F) :
    (c.map (RatFunc.C : F →+* RatFunc F)).ApproxComputes gOracle (c.computePoly gOracle) := by
  rw [OracleCircuit.approxComputes_iff,
    OracleCircuit.computePoly_map (RatFunc.C : F →+* RatFunc F) gOracle c]
  exact Papers.lipics_itcs_2026_49.approxComputes_map_C (c.computePoly gOracle)

/-- Non-trivial witness for Definition 1 over `ℚ(ε)`: a depth-2 circuit using the singular scalar
`ε⁻¹ = (RatFunc.X)⁻¹` (`(1 / ε) * (ε * x₀ + ε²) = x₀ + ε`) approximately computes `x₀`. -/
theorem witness_approxComputes_pole_cancellation :
    let p₀ : Program (oracleArithSignature (RatFunc ℚ) 0) 1 1 :=
      Program.empty.gate
        ⟨OracleArithOp.add 1 (fun _ ↦ RatFunc.X) (RatFunc.X ^ 2), fun _ ↦ Wire.input 0⟩
    let p₁ : Program (oracleArithSignature (RatFunc ℚ) 0) 1 2 :=
      p₀.gate ⟨OracleArithOp.mul 1 (RatFunc.X)⁻¹, fun _ ↦ Wire.gate 0⟩
    let c : OracleCircuit (RatFunc ℚ) 0 1 := ⟨p₁, fun _ ↦ Wire.gate (Fin.last 1)⟩
    c.depth ≤ 2 ∧
    (c.program.lines (Fin.last 1)).op = OracleArithOp.mul 1 (RatFunc.X)⁻¹ ∧
    c.ApproxComputes (0 : MvPolynomial (Fin 0) ℚ) (MvPolynomial.X 0) := by
  intro p₀ p₁ c
  have hXne : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [Circuit.depth_le_iff]
    intro o
    simp only [c, cslib_circuit_outputDepths_eq, Function.comp_apply, Program.wireDepths_gateWire]
    have h0 : p₀.depths (Fin.last 0) ≤ 1 := by
      rw [Program.depths_gate_last, Line.depth_le_add_one_iff]
      intro i
      exact le_rfl
    have h1 : p₁.depths (Fin.last 1) ≤ 2 := by
      rw [Program.depths_gate_last, Line.depth_le_add_one_iff]
      intro i
      simp only [Program.wireDepths_gateWire]
      exact h0
    exact h1
  · simp only [c, p₁, Program.lines_gate_last, Line.mapWires_op]
  · have hcomp : c.computePoly (MvPolynomial.map RatFunc.C (0 : MvPolynomial (Fin 0) ℚ)) =
        MvPolynomial.C RatFunc.X + MvPolynomial.X 0 := by
      simp only [OracleCircuit.computePoly, c, p₁, p₀, cslib_circuit_eval_eq,
        Function.comp_apply, Program.trace, Wire.elim_gate]
      change (p₀.gate ⟨OracleArithOp.mul 1 (RatFunc.X)⁻¹, fun _ ↦ Wire.gate 0⟩).eval
          (oracleArithInterpretation 0) MvPolynomial.X (Fin.last 1) = _
      rw [Program.eval_gate_last]
      simp only [Line.eval, oracleArithInterpretation, Fin.prod_univ_one]
      change MvPolynomial.C (RatFunc.X)⁻¹ *
          (p₀.eval (oracleArithInterpretation 0) MvPolynomial.X (Fin.last 0)) = _
      rw [Program.eval_gate_last]
      simp only [Line.eval, oracleArithInterpretation, Fin.sum_univ_one, Function.comp_apply,
        Wire.elim_input]
      rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, pow_two, ← mul_assoc, inv_mul_cancel₀ hXne,
        one_mul, map_one, one_mul]
    rw [OracleCircuit.ApproxComputes, hcomp]
    refine ⟨1, ?_⟩
    simp only [map_add, MvPolynomial.map_C, MvPolynomial.map_X, add_sub_cancel_right, mul_one,
      ratFuncToLaurentSeries_X]

attribute [nolint defsWithUnderscore]
  ApproxComputes OracleArithOp.arity OracleCircuit OracleCircuit.ApproxComputes
  OracleCircuit.TopGateIsAdd OracleCircuit.computePoly OracleCircuit.map
  OracleCircuit.nonInputSize OracleCircuit.totalSize Program.HasBottomAddLayer affineLayerProgram
  coeffPoly constCircuit depth2AffineOracleCircuit depth3AffineOracleCircuit linearCombCircuit
  oracleArithInterpretation oracleArithSignature oracleLineMap oracleProgramMap parallelCircuits
  programNonInputWireCount programWireCount ratFuncToLaurentSeries wireIsGate

end Papers.lipics_itcs_2026_49
