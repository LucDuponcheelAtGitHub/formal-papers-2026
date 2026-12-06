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

public import CslibFrontier.Computability.Circuit.Balanced
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.Promise.Circuit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Foundations.Data.BitString.Basic
public import PaperLib.LinearAlgebra.AffineSpace.BinaryAffineIsolation

import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions: Circuit Encodings, Affine Circuits, Pruning, and Region Families

This module formalizes the foundational objects of Sebastian Ben Daniel,
*"Constant-Probability Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$"*
(`arXiv:2609.29302`):

1. **Bounded-fan-in Boolean circuit descriptions (`§2.1`)**: `CircuitDesc`, injective bitstring
   encoding `encCircuitDesc` supporting exact length padding `padTo`, canonical strict linear
   ordering, finite length slices `circuitDescsOfLength` of size at most `2 ^ L`, total
   polynomial-time decoders, and logarithmic description-length bounds.
2. **Binary affine circuits (`§2.1`)**: `solSetF2`, `IsAffineCircuit`, and `IsAffineCircuitOfDim`,
   bridging `BitString n` satisfying sets to `AffineSubspace (ZMod 2) (Fin n → ZMod 2)`.
3. **Randomized nonuniform polynomial-size pruning transformations (`Definition 2.1`)**:
   `PruningTransformation`, `isolationProb`, affine isolation guarantees, and the circuit
   unique-satisfiability promise problem `PromiseCircuitUSAT`.
4. **Region families (`Definition 3.2`)**: `RegionFamily` ($K_i$, $r_i$, $s_{\max}$,
   $f_{\mathcal F}$, $g$, $c'$, $c$, $\rho$).
-/

public section

namespace Papers.arxiv_2609_29302

open Cslib Cslib.Circuits Turing.MultiTapeTM PaperLib
open scoped BigOperators

/-! ### 1. Bounded-Fan-In Circuit Descriptions, Padding, Canonical Order, and Decoders -/

/-- A bounded-fan-in De Morgan Boolean circuit description with explicit ordered input arity and
trailing description padding bits (`§2.1`). Padding preserves the ordered variables and computed
Boolean function while allowing exact target description lengths `L`. -/
@[ext]
structure CircuitDesc where
  /-- Number of ordered Boolean input variables `n(H)`. -/
  arity : ℕ
  /-- Single-output bounded-fan-in De Morgan circuit on `arity` inputs. -/
  circuit : Circuit Boolean.signature arity 1
  /-- Trailing padding bits in the serialized description. -/
  pad : List Bool

namespace CircuitDesc

/-- Embedding of `CircuitDesc` into `(Σ n, Circuit Boolean.signature n 1) × List Bool`. -/
def toPair (H : CircuitDesc) : (Σ n, Circuit Boolean.signature n 1) × List Bool :=
  (⟨H.arity, H.circuit⟩, H.pad)

/-- `toPair` is injective. -/
theorem toPair_injective : Function.Injective toPair := by
  rintro ⟨n₁, c₁, p₁⟩ ⟨n₂, c₂, p₂⟩ h
  obtain ⟨hsig, hp⟩ := Prod.mk.inj h
  dsimp only at hsig hp
  subst hp
  obtain ⟨rfl, hc⟩ := Sigma.mk.inj_iff.mp hsig
  cases eq_of_heq hc
  rfl

/-- Injective binary encoding `⟨H⟩` of a `CircuitDesc`: the framed De Morgan circuit encoding
followed by raw padding bits. -/
def encCircuitDesc : CircuitDesc ↪ List Bool :=
  ⟨fun H => encPair (Boolean.encCircuit 1) encBits H.toPair,
    (encPair (Boolean.encCircuit 1) encBits).injective.comp toPair_injective⟩

/-- Unfolding formula for `encCircuitDesc` in terms of `arity`, `circuit.code`, and `pad`. -/
theorem encCircuitDesc_apply (H : CircuitDesc) :
    encCircuitDesc H =
      encPair (encPair encUnary Boolean.encCode) encBits ((H.arity, H.circuit.code), H.pad) := by
  simp [encCircuitDesc, toPair, Boolean.encCircuit_apply]

/-- Description length `L = |⟨H⟩|` of a circuit description `H`. -/
@[expose, implicit_reducible]
def descLength (H : CircuitDesc) : ℕ :=
  (encCircuitDesc H).length

/-- The bit-length of `encCircuitDesc H` equals `H.descLength`. -/
@[simp]
theorem length_encCircuitDesc (H : CircuitDesc) :
    (encCircuitDesc H).length = H.descLength := by
  rfl

/-- Collecting the `H.descLength` bits of `encCircuitDesc H` via `List.ofFn` recovers
`encCircuitDesc H`. -/
@[simp]
theorem ofFn_getElem_encCircuitDesc (H : CircuitDesc) :
    List.ofFn (fun i : Fin H.descLength =>
      (encCircuitDesc H)[i.val]'(i.isLt.trans_eq H.length_encCircuitDesc.symm)) =
      encCircuitDesc H :=
  List.ext_getElem (by simp) fun _ _ _ => by simp

/-- Exact description length of `{ arity := n, circuit := c, pad := pad }`. -/
theorem descLength_mk (n : ℕ) (c : Circuit Boolean.signature n 1) (pad : List Bool) :
    (CircuitDesc.mk n c pad).descLength =
      2 * (2 * n + 1 + (Boolean.encCode c.code).length) + 1 + pad.length := by
  rw [descLength, encCircuitDesc_apply, length_encPair, length_encPair, encUnary_apply,
    List.length_replicate, encBits_apply]

/-- Every length-`L` circuit description specifies at most `L` input variables (`n(H) ≤ L`). -/
theorem arity_le_descLength (H : CircuitDesc) : H.arity ≤ H.descLength := by
  have h1 : H.arity ≤
      (Boolean.encCircuit 1 (⟨H.arity, H.circuit⟩ : Σ n, Circuit Boolean.signature n 1)).length :=
    Boolean.le_length_encCircuit ⟨H.arity, H.circuit⟩
  have heq : encCircuitDesc H =
      encPair (Boolean.encCircuit 1) encBits (⟨H.arity, H.circuit⟩, H.pad) := by
    unfold encCircuitDesc toPair; rfl
  rw [descLength, heq, length_encPair, encBits_apply]
  dsimp only
  omega

/-- Every length-`L` circuit description has gate count at most `L`. -/
theorem size_le_descLength (H : CircuitDesc) : H.circuit.size ≤ H.descLength := by
  have h1 := Circuit.size_le_length_encCircuit Boolean.encOp
    (⟨H.arity, H.circuit⟩ : Σ n, Circuit Boolean.signature n 1)
  dsimp only at h1
  rw [Circuit.encCircuit_apply, ← Boolean.encCircuit_apply] at h1
  have heq : encCircuitDesc H =
      encPair (Boolean.encCircuit 1) encBits (⟨H.arity, H.circuit⟩, H.pad) := by
    unfold encCircuitDesc toPair; rfl
  rw [descLength, heq, length_encPair, encBits_apply]
  dsimp only
  omega

/-- Evaluate a circuit description `H` on a witness bitstring `x ∈ {0, 1}^{n(H)}`. -/
@[expose]
def eval (H : CircuitDesc) (x : BitString H.arity) : Bool :=
  H.circuit.eval Boolean.interpretation x 0

/-- Evaluating `{ arity := n, circuit := c, pad := pad }` on `x` evaluates `c` at output `0`. -/
@[simp]
theorem eval_mk (n : ℕ) (c : Circuit Boolean.signature n 1) (pad : List Bool)
    (x : BitString n) :
    (CircuitDesc.mk n c pad).eval x = c.eval Boolean.interpretation x 0 := by
  rfl

/-- `H.eval x` evaluates `H.circuit` on `x` at output wire `0`. -/
theorem eval_eq_circuit_eval (H : CircuitDesc) (x : BitString H.arity) :
    H.eval x = H.circuit.eval Boolean.interpretation x 0 := by
  rfl

/-- The satisfying assignment set `Sol(H) = {x ∈ {0, 1}^{n(H)} : H(x) = 1}`. -/
noncomputable def solSet (H : CircuitDesc) : Finset (BitString H.arity) :=
  Finset.univ.filter fun x => H.eval x = true

/-- Membership in `H.solSet` is `H.eval x = true`. -/
@[simp]
theorem mem_solSet {H : CircuitDesc} {x : BitString H.arity} :
    x ∈ H.solSet ↔ H.eval x = true := by
  simp [solSet]

/-- Equivalence `H ≡ H'` (`§2.1`): identical ordered input arity and identical computed Boolean
function. -/
def Equiv (H H' : CircuitDesc) : Prop :=
  ∃ h : H.arity = H'.arity, ∀ x : BitString H.arity, H.eval x = H'.eval (x ∘ Fin.cast h.symm)

/-- Pad a circuit description `H` with `false` bits up to target description length `L`. -/
@[expose, implicit_reducible]
def padTo (H : CircuitDesc) (L : ℕ) : CircuitDesc where
  arity := H.arity
  circuit := H.circuit
  pad := H.pad ++ List.replicate (L - H.descLength) false

/-- Padding preserves `arity`. -/
@[simp]
theorem arity_padTo (H : CircuitDesc) (L : ℕ) : (H.padTo L).arity = H.arity :=
  rfl

/-- Padding preserves `circuit`. -/
@[simp]
theorem circuit_padTo (H : CircuitDesc) (L : ℕ) : (H.padTo L).circuit = H.circuit :=
  rfl

/-- Padding appends `L - H.descLength` `false` bits directly to `encCircuitDesc H`. -/
theorem encCircuitDesc_padTo (H : CircuitDesc) (L : ℕ) :
    encCircuitDesc (H.padTo L) =
      encCircuitDesc H ++ List.replicate (L - H.descLength) false := by
  simp [padTo, encCircuitDesc, toPair, encPair_apply, List.append_assoc]

/-- Whenever `H.descLength ≤ L`, `(H.padTo L).descLength = L`. -/
theorem descLength_padTo {H : CircuitDesc} {L : ℕ} (h : H.descLength ≤ L) :
    (H.padTo L).descLength = L := by
  rw [descLength, encCircuitDesc_padTo, List.length_append, List.length_replicate, ← descLength]
  omega

/-- Padding preserves evaluation on all inputs. -/
@[simp]
theorem eval_padTo (H : CircuitDesc) (L : ℕ) (x : BitString H.arity) :
    (H.padTo L).eval x = H.eval x := by
  rfl

/-- Padding preserves `solSet`. -/
@[simp]
theorem solSet_padTo (H : CircuitDesc) (L : ℕ) : (H.padTo L).solSet = H.solSet := by
  unfold solSet
  rfl

/-- `H.padTo L ≡ H`. -/
theorem equiv_padTo (H : CircuitDesc) (L : ℕ) : Equiv (H.padTo L) H :=
  ⟨rfl, fun _ => rfl⟩

/-- Injective natural-number rank `(encCircuitDesc H).foldr Nat.bit 1` inducing the canonical
strict linear order on `CircuitDesc`. -/
def rank (H : CircuitDesc) : ℕ :=
  (encCircuitDesc H).foldr Nat.bit 1

/-- `rank` equals `ofBits (encCircuitDesc H ++ [true])`. -/
theorem rank_eq_ofBits (H : CircuitDesc) :
    H.rank = ofBits (encCircuitDesc H ++ [true]) := by
  change (encCircuitDesc H).foldr Nat.bit 1 = (encCircuitDesc H ++ [true]).foldr Nat.bit 0
  rw [List.foldr_append]
  rfl

/-- `rank` is injective on `CircuitDesc`. -/
theorem rank_injective : Function.Injective rank := by
  intro H₁ H₂ h
  have hbits := congrArg Nat.bits h
  rw [rank, rank, Nat.bits_foldr_bit_one, Nat.bits_foldr_bit_one] at hbits
  exact encCircuitDesc.injective (List.append_cancel_right hbits)

/-- Canonical `LinearOrder` on `CircuitDesc` pulled back from `rank`. -/
instance instLinearOrder : LinearOrder CircuitDesc :=
  LinearOrder.lift' rank rank_injective

end CircuitDesc

export CircuitDesc (encCircuitDesc)

/-- All `CircuitDesc` instances of exact description length `L`. Because `encCircuitDesc` embeds
them into `BitString L`, there are at most `2 ^ L` such descriptions. -/
noncomputable def circuitDescsOfLength (L : ℕ) : Finset CircuitDesc :=
  (@Finset.filter (BitString L) (fun v => ∃ H : CircuitDesc, encCircuitDesc H = List.ofFn v)
    (Classical.decPred _) Finset.univ).image fun v =>
      @dite _ (∃ H : CircuitDesc, encCircuitDesc H = List.ofFn v) (Classical.propDecidable _)
        (fun h => Classical.choose h)
        (fun _ => ⟨0, Formula.toCircuit (Formula.const false), []⟩)

/-- Membership in `circuitDescsOfLength L` holds iff `H.descLength = L`. -/
@[simp]
theorem mem_circuitDescsOfLength {L : ℕ} {H : CircuitDesc} :
    H ∈ circuitDescsOfLength L ↔ H.descLength = L := by
  simp only [circuitDescsOfLength, Finset.mem_image, @Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hv),
      CircuitDesc.descLength, Classical.choose_spec hv, List.length_ofFn]
  · intro hlen
    let v : BitString L := fun i => (encCircuitDesc H)[i.val]'(i.isLt.trans_eq hlen.symm)
    have hv : encCircuitDesc H = List.ofFn v :=
      List.ext_getElem (by rw [← CircuitDesc.descLength, hlen, List.length_ofFn]) fun i _ _ => by
        simp only [List.getElem_ofFn, v]
    have hex : ∃ H' : CircuitDesc, encCircuitDesc H' = List.ofFn v := ⟨H, hv⟩
    refine ⟨v, hex, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact encCircuitDesc.injective ((Classical.choose_spec hex).trans hv.symm)

/-- There are at most `2 ^ L` circuit descriptions of length `L`. -/
theorem card_circuitDescsOfLength_le (L : ℕ) : (circuitDescsOfLength L).card ≤ 2 ^ L := by
  dsimp only [circuitDescsOfLength]
  refine Finset.card_image_le.trans ?_
  refine (@Finset.card_filter_le _ Finset.univ _ (Classical.decPred _)).trans ?_
  simp

/-! ### Total Decoders and Logarithmic Circuit-Encoding Bound -/

/-- Decode a 4-bit unary prefix tag into a De Morgan operation `Boolean.Op`. -/
def decodeOpTag (t : Bool × Bool × Bool × Bool) : Boolean.Op :=
  if !t.1 then .const false
  else if !t.2.1 then .const true
  else if !t.2.2.1 then .not
  else if !t.2.2.2 then .and
  else .or

/-- Decode any bitstring into a De Morgan operation, inverting `Boolean.encOp`. -/
def decodeOpWord (w : List Bool) : Boolean.Op :=
  decodeOpTag (w.getD 0 false, w.getD 1 false, w.getD 2 false, w.getD 3 false)

private theorem decodeOpWord_encOp (op : Boolean.Op) : decodeOpWord (Boolean.encOp op) = op := by
  cases op with
  | const b => cases b <;> rfl
  | _ => rfl

/-- Total polynomial-time decoder for `Boolean.encOp`. -/
def opDecoder : Decoder Boolean.encOp where
  decode := decodeOpWord
  decode_enc := decodeOpWord_encOp
  computable := by
    have hbits : ComputableInPolyTime
        (fun w : List Bool => (w.getD 0 false, w.getD 1 false, w.getD 2 false, w.getD 3 false))
        encBits (encPair encBool (encPair encBool (encPair encBool encBool))) := by
      fun_prop
    exact ((ComputableInPolyTime.of_finite decodeOpTag).comp hbits).exists_degree

/-- Total polynomial-time decoder for `Boolean.encGate`. -/
def gateDecoder : Decoder Boolean.encGate :=
  .pair opDecoder (.list .nat)

/-- Total polynomial-time decoder for `Boolean.encCode`. -/
def codeDecoder : Decoder Boolean.encCode :=
  .pair (.list gateDecoder) (.list .nat)

/-- Total polynomial-time decoder for raw serialized `CircuitDesc` tuples
`((arity, code), pad)`. -/
def rawCircuitDescDecoder :
    Decoder (encPair (encPair encUnary Boolean.encCode) encBits) :=
  .pair (.pair .unary codeDecoder) .bits

/-- `rawCircuitDescDecoder` recovers `((H.arity, H.circuit.code), H.pad)` on `encCircuitDesc H`. -/
theorem decode_rawCircuitDescDecoder_encCircuitDesc (H : CircuitDesc) :
    rawCircuitDescDecoder.decode (encCircuitDesc H) = ((H.arity, H.circuit.code), H.pad) := by
  rw [CircuitDesc.encCircuitDesc_apply]
  exact rawCircuitDescDecoder.decode_enc _

private theorem length_unframe_le (v : List Bool) : (unframe v).length ≤ v.length := by
  match v with
  | true :: _ :: rest =>
    simp only [unframe, List.length_cons]
    have := length_unframe_le rest
    omega
  | [] | [true] | false :: _ => simp [unframe]

/-- The decoded arity `(rawCircuitDescDecoder.decode w).1.1` of any bitstring `w` is at most
`w.length`. -/
theorem fst_fst_decode_rawCircuitDescDecoder_le (w : List Bool) :
    (rawCircuitDescDecoder.decode w).1.1 ≤ w.length := by
  dsimp only [rawCircuitDescDecoder, Decoder.pair, Decoder.unary]
  exact (length_unframe_le _).trans (length_unframe_le w)

/-- Logarithmic bound on the serialized length of a De Morgan circuit code: because wire indices
are encoded in binary (`encNat`), every wire reference `< n + c.size` uses at most
`Nat.log 2 (n + c.size) + 1` bits. -/
theorem length_encCode_le_log {n m : ℕ} (c : Circuit Boolean.signature n m) :
    (Boolean.encCode c.code).length ≤
      2 * c.size * (23 + 8 * (Nat.log 2 (n + c.size) + 1)) + 1 +
        m * (2 * (Nat.log 2 (n + c.size) + 1) + 1) := by
  set L := Nat.log 2 (n + c.size) + 1
  have hlt_pow : n + c.size < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) (n + c.size)
  have hwire_bound : ∀ k < n + c.size, (encNat k).length ≤ L := by
    intro k hk
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (hk.trans hlt_pow)
  have hgates := Boolean.length_encList_encGate_le c (L := L) fun w =>
    hwire_bound w.toNat (Wire.toNat_lt w)
  have houtputs : (encList encNat c.code.2).length ≤ m * (2 * L + 1) := by
    have h := length_encList_le encNat c.code.2 (b := L) fun i hi => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hi
      exact hwire_bound (c.outputs j).toNat (Wire.toNat_lt (c.outputs j))
    simpa [Circuit.code] using h
  simp only [Boolean.encCode, length_encPair]
  nlinarith

/-- Logarithmic bound on the unpadded description length of
`{ arity := n, circuit := c, pad := [] }` (`O((n + c.size + 1) * (log₂(n + c.size) + 1))`). -/
theorem descLength_unpadded_le_log {n : ℕ} (c : Circuit Boolean.signature n 1) :
    (CircuitDesc.mk n c []).descLength ≤
      128 * (n + c.size + 1) * (Nat.log 2 (n + c.size) + 1) := by
  have hcode := length_encCode_le_log c
  rw [CircuitDesc.descLength_mk, List.length_nil]
  nlinarith

/-! ### 2. Binary Affine Circuits and Dimension (`§2.1`) -/

/-- Satisfying set of `H` transported to `Fin H.arity → ZMod 2` via
`PaperLib.BinaryAffine.bitVecAddEquivF2`. -/
noncomputable def CircuitDesc.solSetF2 (H : CircuitDesc) : Finset (Fin H.arity → ZMod 2) :=
  H.solSet.map (BinaryAffine.bitVecAddEquivF2 H.arity).toEquiv.toEmbedding

/-- Cardinality of `H.solSetF2` equals `H.solSet.card`. -/
@[simp]
theorem CircuitDesc.card_solSetF2 (H : CircuitDesc) : H.solSetF2.card = H.solSet.card :=
  Finset.card_map _

/-- Membership in `H.solSetF2`. -/
@[simp]
theorem CircuitDesc.mem_solSetF2 {H : CircuitDesc} {v : Fin H.arity → ZMod 2} :
    v ∈ H.solSetF2 ↔ (BinaryAffine.bitVecAddEquivF2 H.arity).symm v ∈ H.solSet := by
  simp only [CircuitDesc.solSetF2, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ by simpa using hx,
    fun hx => ⟨_, hx, (BinaryAffine.bitVecAddEquivF2 H.arity).apply_symm_apply v⟩⟩

/-- A circuit description `H` is an *affine circuit* (`§2.1`) if `Sol(H)` (viewed in
`Fin H.arity → ZMod 2`) is a nonempty affine subspace over `ZMod 2`. -/
@[expose]
def IsAffineCircuit (H : CircuitDesc) : Prop :=
  ∃ W : AffineSubspace (ZMod 2) (Fin H.arity → ZMod 2),
    (W : Set (Fin H.arity → ZMod 2)).Nonempty ∧
    (H.solSetF2 : Set (Fin H.arity → ZMod 2)) = (W : Set (Fin H.arity → ZMod 2))

/-- A circuit description `H` is an *affine circuit of dimension `s`* if `H.solSetF2` is an affine
`s`-flat of `Fin H.arity → ZMod 2`. -/
@[expose]
def IsAffineCircuitOfDim (H : CircuitDesc) (s : ℕ) : Prop :=
  BinaryAffine.IsAffineFlatOfDim H.arity s H.solSetF2

/-- Every affine circuit of dimension `s` is an affine circuit. -/
theorem IsAffineCircuitOfDim.isAffineCircuit {H : CircuitDesc} {s : ℕ}
    (h : IsAffineCircuitOfDim H s) : IsAffineCircuit H :=
  let ⟨W, hne, _, hset⟩ := h
  ⟨W, hne, hset⟩

/-- Every affine circuit has a well-defined dimension `s ≤ H.arity`. -/
theorem IsAffineCircuit.exists_dim {H : CircuitDesc} (h : IsAffineCircuit H) :
    ∃ s ≤ H.arity, IsAffineCircuitOfDim H s := by
  obtain ⟨W, hne, hset⟩ := h
  have hflat : IsAffineCircuitOfDim H (Module.finrank (ZMod 2) W.direction) :=
    ⟨W, hne, rfl, hset⟩
  exact ⟨_, hflat.le_dim, hflat⟩

/-- An affine circuit of dimension `s` has `2 ^ s` satisfying assignments. -/
theorem IsAffineCircuitOfDim.solSet_card_eq {H : CircuitDesc} {s : ℕ}
    (h : IsAffineCircuitOfDim H s) : H.solSet.card = 2 ^ s := by
  rw [← H.card_solSetF2]
  exact h.card_eq

/-- Every circuit with `1` satisfying assignment is an affine circuit of dimension `0`. -/
theorem isAffineCircuitOfDim_zero_of_card_eq_one {H : CircuitDesc} (h : H.solSet.card = 1) :
    IsAffineCircuitOfDim H 0 := by
  rw [IsAffineCircuitOfDim, BinaryAffine.isAffineFlatOfDim_zero_iff, H.card_solSetF2]
  exact h

/-- Every circuit with `1` satisfying assignment is an affine circuit. -/
theorem isAffineCircuit_of_card_eq_one {H : CircuitDesc} (h : H.solSet.card = 1) :
    IsAffineCircuit H :=
  (isAffineCircuitOfDim_zero_of_card_eq_one h).isAffineCircuit

/-- Every circuit with `2` satisfying assignments is an affine circuit of dimension `1`. -/
theorem isAffineCircuitOfDim_one_of_card_eq_two {H : CircuitDesc} (h : H.solSet.card = 2) :
    IsAffineCircuitOfDim H 1 := by
  rw [IsAffineCircuitOfDim, BinaryAffine.isAffineFlatOfDim_one_iff, H.card_solSetF2]
  exact h

/-- Every circuit with `2` satisfying assignments is an affine circuit. -/
theorem isAffineCircuit_of_card_eq_two {H : CircuitDesc} (h : H.solSet.card = 2) :
    IsAffineCircuit H :=
  (isAffineCircuitOfDim_one_of_card_eq_two h).isAffineCircuit

/-- Padding preserves `IsAffineCircuitOfDim`. -/
@[simp]
theorem isAffineCircuitOfDim_padTo {H : CircuitDesc} {s : ℕ} (L : ℕ) :
    IsAffineCircuitOfDim (H.padTo L) s ↔ IsAffineCircuitOfDim H s :=
  Iff.rfl

/-- Padding preserves `IsAffineCircuit`. -/
@[simp]
theorem isAffineCircuit_padTo {H : CircuitDesc} (L : ℕ) :
    IsAffineCircuit (H.padTo L) ↔ IsAffineCircuit H :=
  Iff.rfl

/-! ### 3. Randomized Nonuniform Pruning Transformations and `CircuitUSAT` (`§2.1`–`§2.3`) -/

/-- **Definition 2.1 (`def:pruning`)**: A randomized nonuniform polynomial-size pruning
transformation `ℐ = (ℐ_L)_L`. At each input-description length `L`, `circuit L` is a multi-output
De Morgan Boolean circuit mapping an `L`-bit input description and `seedLen L` random bits to an
`outLen L`-bit output description `ℐ(H; ρ)` on the same ordered variables satisfying
`Sol(ℐ(H; ρ)) ⊆ Sol(H)`, with `seedLen`, `outLen`, and circuit gate counts polynomially bounded in
`L`. -/
structure PruningTransformation where
  /-- Random-seed length `r(L)` at input description length `L`. -/
  seedLen : ℕ → ℕ
  /-- Output-description length `outLen(L)` at input description length `L`. -/
  outLen : ℕ → ℕ
  /-- Nonuniform circuit family `(ℐ_L)_L`. -/
  circuit : ∀ L : ℕ, Circuit Boolean.signature (L + seedLen L) (outLen L)
  /-- Polynomial bound on random-seed length. -/
  poly_seedLen : PolynomiallyBounded seedLen
  /-- Polynomial bound on output-description length. -/
  poly_outLen : PolynomiallyBounded outLen
  /-- Polynomial bound on gate count `(circuit L).size`. -/
  poly_size : PolynomiallyBounded fun L => (circuit L).size
  /-- All-input, all-seed syntactic validity, arity preservation, and pruning
  `Sol(ℐ(H; ρ)) ⊆ Sol(H)`. -/
  valid_output : ∀ (H : CircuitDesc) (ρ : BitString (seedLen H.descLength)),
    ∃ H' : CircuitDesc,
      encCircuitDesc H' =
        List.ofFn ((circuit H.descLength).eval Boolean.interpretation
          (Fin.append (fun i : Fin H.descLength => (encCircuitDesc H)[i.val]'(i.isLt)) ρ)) ∧
      ∃ har : H'.arity = H.arity,
        ∀ x : BitString H'.arity, H'.eval x = true → H.eval (x ∘ Fin.cast har.symm) = true

namespace PruningTransformation

/-- Raw output bitstring emitted by `I.circuit H.descLength` on input `H` and seed `ρ`. -/
def rawOut (I : PruningTransformation) (H : CircuitDesc)
    (ρ : BitString (I.seedLen H.descLength)) : List Bool :=
  List.ofFn ((I.circuit H.descLength).eval Boolean.interpretation
    (Fin.append (fun i : Fin H.descLength => (encCircuitDesc H)[i.val]'(i.isLt)) ρ))

/-- Explicit `List.ofFn` presentation of `I.rawOut H ρ`. -/
theorem rawOut_eq_ofFn (I : PruningTransformation) (H : CircuitDesc)
    (ρ : BitString (I.seedLen H.descLength)) :
    I.rawOut H ρ =
      List.ofFn ((I.circuit H.descLength).eval Boolean.interpretation
        (Fin.append
          (fun i : Fin H.descLength =>
            (encCircuitDesc H)[i.val]'(i.isLt.trans_eq H.length_encCircuitDesc.symm)) ρ)) := by
  unfold rawOut
  rfl

/-- The pruned circuit description `ℐ(H; ρ)` produced on input `H` and seed `ρ`. -/
noncomputable def apply (I : PruningTransformation) (H : CircuitDesc)
    (ρ : BitString (I.seedLen H.descLength)) : CircuitDesc :=
  Classical.choose (I.valid_output H ρ)

/-- `encCircuitDesc (I.apply H ρ)` equals the raw circuit output `I.rawOut H ρ`. -/
theorem encCircuitDesc_apply (I : PruningTransformation) (H : CircuitDesc)
    (ρ : BitString (I.seedLen H.descLength)) :
    encCircuitDesc (I.apply H ρ) = I.rawOut H ρ :=
  (Classical.choose_spec (I.valid_output H ρ)).1

/-- Output description length `(I.apply H ρ).descLength` equals `I.outLen H.descLength`. -/
theorem descLength_apply (I : PruningTransformation) (H : CircuitDesc)
    (ρ : BitString (I.seedLen H.descLength)) :
    (I.apply H ρ).descLength = I.outLen H.descLength := by
  rw [CircuitDesc.descLength, I.encCircuitDesc_apply, rawOut, List.length_ofFn]

/-- `I.apply H ρ` has the same ordered input arity as `H`. -/
theorem arity_apply (I : PruningTransformation) (H : CircuitDesc)
    (ρ : BitString (I.seedLen H.descLength)) :
    (I.apply H ρ).arity = H.arity :=
  (Classical.choose_spec (I.valid_output H ρ)).2.choose

/-- Evaluate `I.apply H ρ` directly on a `BitString H.arity` input. -/
noncomputable def evalOn (I : PruningTransformation) (H : CircuitDesc)
    (ρ : BitString (I.seedLen H.descLength)) (x : BitString H.arity) : Bool :=
  (I.apply H ρ).eval (x ∘ Fin.cast (I.arity_apply H ρ))

/-- `I.evalOn H ρ x` evaluates `I.apply H ρ` along `Fin.cast (I.arity_apply H ρ)`. -/
theorem evalOn_eq_eval (I : PruningTransformation) (H : CircuitDesc)
    (ρ : BitString (I.seedLen H.descLength)) (x : BitString H.arity) :
    I.evalOn H ρ x = (I.apply H ρ).eval (x ∘ Fin.cast (I.arity_apply H ρ)) := by
  unfold evalOn
  rfl

/-- The retained satisfying set `D_ℐ(H; ρ) = Sol(ℐ(H; ρ)) ⊆ {0, 1}^{n(H)}`. -/
noncomputable def solSetOn (I : PruningTransformation) (H : CircuitDesc)
    (ρ : BitString (I.seedLen H.descLength)) : Finset (BitString H.arity) :=
  Finset.univ.filter fun x => I.evalOn H ρ x = true

/-- Membership in `I.solSetOn H ρ`. -/
@[simp]
theorem mem_solSetOn {I : PruningTransformation} {H : CircuitDesc}
    {ρ : BitString (I.seedLen H.descLength)} {x : BitString H.arity} :
    x ∈ I.solSetOn H ρ ↔ I.evalOn H ρ x = true := by
  simp [solSetOn]

/-- All-input, all-seed pruning property: `D_ℐ(H; ρ) ⊆ Sol(H)`. -/
theorem solSetOn_subset (I : PruningTransformation) (H : CircuitDesc)
    (ρ : BitString (I.seedLen H.descLength)) :
    I.solSetOn H ρ ⊆ H.solSet := by
  intro x hx
  rw [mem_solSetOn, evalOn] at hx
  have hprune := (Classical.choose_spec (I.valid_output H ρ)).2.choose_spec
    (x ∘ Fin.cast (I.arity_apply H ρ)) hx
  have heq : (x ∘ Fin.cast (I.arity_apply H ρ)) ∘ Fin.cast (I.arity_apply H ρ).symm = x := by
    funext i; simp
  rw [CircuitDesc.mem_solSet, ← heq]
  exact hprune

/-- Cardinality of `I.solSetOn H ρ` equals `(I.apply H ρ).solSet.card`. -/
theorem card_solSetOn_eq (I : PruningTransformation) (H : CircuitDesc)
    (ρ : BitString (I.seedLen H.descLength)) :
    (I.solSetOn H ρ).card = (I.apply H ρ).solSet.card := by
  have har := I.arity_apply H ρ
  refine Finset.card_bij (fun x _ => x ∘ Fin.cast har) ?_ ?_ ?_
  · intro x hx
    rw [mem_solSetOn, evalOn] at hx
    exact CircuitDesc.mem_solSet.mpr hx
  · intro x₁ _ x₂ _ h
    funext i
    have := congrFun h (Fin.cast har.symm i)
    simpa using this
  · intro y hy
    refine ⟨y ∘ Fin.cast har.symm, ?_, ?_⟩
    · rw [mem_solSetOn, evalOn]
      have heq : (y ∘ Fin.cast har.symm) ∘ Fin.cast har = y := by funext i; simp
      rw [heq]
      exact CircuitDesc.mem_solSet.mp hy
    · funext j
      simp

/-- Isolation success probability `q_H = Pr_ρ[|D_ℐ(H; ρ)| = 1]` under a uniform seed
`ρ ∈ {0, 1}^{seedLen(|⟨H⟩|)}`. -/
noncomputable def isolationProb (I : PruningTransformation) (H : CircuitDesc) : ℝ :=
  (((Finset.univ : Finset (BitString (I.seedLen H.descLength))).filter fun ρ =>
    (I.solSetOn H ρ).card = 1).card : ℝ) / (2 : ℝ) ^ (I.seedLen H.descLength)

/-- Explicit counting ratio formula for `I.isolationProb H`. -/
theorem isolationProb_eq_card_div (I : PruningTransformation) (H : CircuitDesc) :
    I.isolationProb H =
      (((Finset.univ : Finset (BitString (I.seedLen H.descLength))).filter fun ρ =>
        (I.solSetOn H ρ).card = 1).card : ℝ) / (2 : ℝ) ^ (I.seedLen H.descLength) := by
  unfold isolationProb
  rfl

/-- `0 ≤ I.isolationProb H`. -/
theorem isolationProb_nonneg (I : PruningTransformation) (H : CircuitDesc) :
    0 ≤ I.isolationProb H := by
  unfold isolationProb
  positivity

/-- `I.isolationProb H ≤ 1`. -/
theorem isolationProb_le_one (I : PruningTransformation) (H : CircuitDesc) :
    I.isolationProb H ≤ 1 := by
  unfold isolationProb
  rw [div_le_one (by positivity)]
  have hle : ((Finset.univ : Finset (BitString (I.seedLen H.descLength))).filter fun ρ =>
      (I.solSetOn H ρ).card = 1).card ≤ 2 ^ (I.seedLen H.descLength) :=
    (Finset.card_filter_le _ _).trans_eq BitString.card
  exact_mod_cast hle

end PruningTransformation

/-- Eventual affine-input isolation guarantee `p(L)` (`Definition 2.1`): at all sufficiently large
description lengths `L ≥ L₀`, `I.isolationProb H ≥ p(L)` for every affine circuit `H` of length
`L`. -/
@[expose]
def HasAffineIsolationGuarantee (I : PruningTransformation) (p : ℕ → ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ H : CircuitDesc, L₀ ≤ H.descLength → IsAffineCircuit H →
    p H.descLength ≤ I.isolationProb H

/-- Eventual affine-input isolation guarantee `p(L)` restricted to affine circuits with at most
`W(L)` satisfying assignments (`Theorems 1.1, 1.2, 3.13, 3.15`). -/
@[expose]
def HasBoundedAffineIsolationGuarantee (I : PruningTransformation) (W p : ℕ → ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ H : CircuitDesc, L₀ ≤ H.descLength → IsAffineCircuit H →
    (H.solSet.card : ℝ) ≤ W H.descLength → p H.descLength ≤ I.isolationProb H

/-- Eventual affine-input isolation guarantee `p(L)` restricted to affine circuits whose witness
count lies in `S : Set ℕ` (`Propositions 2.2, 3.10, 3.11`). -/
@[expose]
def HasWitnessSetAffineIsolationGuarantee (I : PruningTransformation) (S : Set ℕ)
    (p : ℕ → ℝ) : Prop :=
  ∃ L₀ : ℕ, ∀ H : CircuitDesc, L₀ ≤ H.descLength → IsAffineCircuit H →
    H.solSet.card ∈ S → p H.descLength ≤ I.isolationProb H

/-- Eventual witness-length affine isolation guarantee `p_wit(n)` (`§1.1`, `§3.5`): at all
sufficiently large witness lengths `n ≥ n₀` (and description lengths `L ≥ L₀`), `I.isolationProb H
≥ p_wit(H.arity)` for every affine circuit `H`. -/
@[expose]
def HasWitnessLengthAffineIsolationGuarantee (I : PruningTransformation) (pWit : ℕ → ℝ) : Prop :=
  ∃ n₀ L₀ : ℕ, ∀ H : CircuitDesc, n₀ ≤ H.arity → L₀ ≤ H.descLength → IsAffineCircuit H →
    pWit H.arity ≤ I.isolationProb H

/-- A real margin `η : ℕ → ℝ` is eventually inverse-polynomially bounded below (`η(L) ≥ 1/poly(L)`
for `L ≥ L₀`). -/
@[expose]
def IsEventuallyInvPolyBoundedBelow (η : ℕ → ℝ) : Prop :=
  ∃ (k L₀ : ℕ), ∀ L : ℕ, L₀ ≤ L → (1 : ℝ) / (((L : ℝ) + 1) ^ k) ≤ η L

/-- Uniquely satisfiable circuit descriptions (`Yes`). -/
@[expose]
def YesCircuit : Set CircuitDesc :=
  {H | H.solSet.card = 1}

/-- Unsatisfiable circuit descriptions (`No`). -/
@[expose]
def NoCircuit : Set CircuitDesc :=
  {H | H.solSet.card = 0}

/-- Length-`ℓ` uniquely satisfiable circuit descriptions `Yes_ℓ`. -/
noncomputable def YesAt (ℓ : ℕ) : Finset CircuitDesc :=
  (circuitDescsOfLength ℓ).filter fun H => H.solSet.card = 1

/-- Length-`ℓ` unsatisfiable circuit descriptions `No_ℓ`. -/
noncomputable def NoAt (ℓ : ℕ) : Finset CircuitDesc :=
  (circuitDescsOfLength ℓ).filter fun H => H.solSet.card = 0

/-- Membership in `YesAt ℓ`. -/
@[simp]
theorem mem_YesAt {ℓ : ℕ} {H : CircuitDesc} :
    H ∈ YesAt ℓ ↔ H.descLength = ℓ ∧ H.solSet.card = 1 := by
  simp [YesAt]

/-- Membership in `NoAt ℓ`. -/
@[simp]
theorem mem_NoAt {ℓ : ℕ} {H : CircuitDesc} :
    H ∈ NoAt ℓ ↔ H.descLength = ℓ ∧ H.solSet.card = 0 := by
  simp [NoAt]

/-- `YesCircuit` and `NoCircuit` are disjoint. -/
theorem disjoint_YesCircuit_NoCircuit : Disjoint YesCircuit NoCircuit :=
  Set.disjoint_left.mpr fun _ hy hn => by
    change _ = 1 at hy
    change _ = 0 at hn
    omega

/-- The circuit unique-satisfiability promise problem `USAT = (Yes, No)` over encoded circuit
descriptions (`Lemma 2.3`). -/
@[expose]
def PromiseCircuitUSAT : Complexity.PromiseProblem (List Bool) where
  yes := encCircuitDesc '' YesCircuit
  no := encCircuitDesc '' NoCircuit
  disjoint := Set.disjoint_image_of_injective encCircuitDesc.injective disjoint_YesCircuit_NoCircuit

/-! ### 4. Region Families (`Definition 3.2`) -/

/-- **Definition 3.2 (`def:regions`)**: A region family `ℱ = (K_1, …, K_m)` of tag dimension
`d ≥ 1`, consisting of `m ≥ 1` nonempty affine subspaces of `Fin d → ZMod 2` (repetitions allowed),
each equipped with a fixed presentation `K_i = {t : λ_{i,a}(t) = β_{i,a} (1 ≤ a ≤ r_i)}` by
`r_i = d - dim K_i` linearly independent linear forms. -/
structure RegionFamily where
  /-- Tag dimension `d ≥ 1`. -/
  d : ℕ
  /-- Positivity of tag dimension (`1 ≤ d`). -/
  one_le_d : 1 ≤ d
  /-- Number of regions `m ≥ 1`. -/
  m : ℕ
  /-- Nonemptiness of the region sequence (`1 ≤ m`). -/
  one_le_m : 1 ≤ m
  /-- Underlying nonempty affine subspaces `K_1, …, K_m` of `Fin d → ZMod 2`. -/
  subspace : Fin m → AffineSubspace (ZMod 2) (Fin d → ZMod 2)
  /-- Every region `K_i` is nonempty. -/
  nonempty_subspace : ∀ i : Fin m, (subspace i : Set (Fin d → ZMod 2)).Nonempty
  /-- Presentation functionals `λ_{i,a}` for `1 ≤ a ≤ r_i = d - dim K_i`. -/
  lam : ∀ i : Fin m,
    Fin (d - Module.finrank (ZMod 2) (subspace i).direction) →
      ((Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2)
  /-- Presentation right-hand sides `β_{i,a} ∈ ZMod 2`. -/
  beta : ∀ i : Fin m,
    Fin (d - Module.finrank (ZMod 2) (subspace i).direction) → ZMod 2
  /-- Linear independence of `(λ_{i,a})_a` for every `i`. -/
  linearIndependent_lam : ∀ i : Fin m, LinearIndependent (ZMod 2) (lam i)
  /-- Exact cutout law `t ∈ K_i ↔ ∀ a, λ_{i,a}(t) = β_{i,a}`. -/
  mem_subspace_iff : ∀ (i : Fin m) (t : Fin d → ZMod 2),
    t ∈ subspace i ↔ ∀ a, lam i a t = beta i a

namespace RegionFamily

/-- Canonical linear-equation presentation of a nonempty binary affine subspace. -/
noncomputable def subspacePres {d : ℕ}
    (W : AffineSubspace (ZMod 2) (Fin d → ZMod 2))
    (hne : (W : Set (Fin d → ZMod 2)).Nonempty) :
    (Σ' (lam : Fin (d - Module.finrank (ZMod 2) W.direction) → ((Fin d → ZMod 2) →ₗ[ZMod 2] ZMod 2))
      (beta : Fin (d - Module.finrank (ZMod 2) W.direction) → ZMod 2),
      LinearIndependent (ZMod 2) lam ∧
      ∀ t : Fin d → ZMod 2, t ∈ W ↔ ∀ a, lam a t = beta a) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let h := BinaryAffine.exists_linearIndependent_presentation W hne
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose_spec (Classical.choose_spec h)⟩

/-- Construct a `RegionFamily` from any nonempty sequence of nonempty affine subspaces of
`Fin d → ZMod 2` (`d ≥ 1`, `m ≥ 1`) by equipping each subspace with a linearly independent equation
presentation (`PaperLib.BinaryAffine.exists_linearIndependent_presentation`). -/
@[expose]
noncomputable def ofSubspaces {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (K : Fin m → AffineSubspace (ZMod 2) (Fin d → ZMod 2))
    (hne : ∀ i, (K i : Set (Fin d → ZMod 2)).Nonempty) : RegionFamily where
  d := d
  one_le_d := hd
  m := m
  one_le_m := hm
  subspace := K
  nonempty_subspace := hne
  lam i := (subspacePres (K i) (hne i)).1
  beta i := (subspacePres (K i) (hne i)).2.1
  linearIndependent_lam i := (subspacePres (K i) (hne i)).2.2.1
  mem_subspace_iff i := (subspacePres (K i) (hne i)).2.2.2

/-- Dimension `dim K_i` of region `i`. -/
@[expose, implicit_reducible]
noncomputable def dim (F : RegionFamily) (i : Fin F.m) : ℕ :=
  Module.finrank (ZMod 2) (F.subspace i).direction

/-- Codimension `r_i = d - dim K_i` of region `i`. -/
@[expose, implicit_reducible]
noncomputable def codim (F : RegionFamily) (i : Fin F.m) : ℕ :=
  F.d - F.dim i

/-- `F.codim i` equals `F.d - F.dim i`. -/
theorem codim_eq_sub (F : RegionFamily) (i : Fin F.m) : F.codim i = F.d - F.dim i := by
  rfl

/-- Every region has `F.dim i ≤ F.d`. -/
theorem dim_le_d (F : RegionFamily) (i : Fin F.m) : F.dim i ≤ F.d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa [dim, Module.finrank_fintype_fun_eq_card] using
    Submodule.finrank_le (F.subspace i).direction

/-- Point `Finset` `K_i ⊆ Fin F.d → ZMod 2` of region `i`. -/
noncomputable def regionFinset (F : RegionFamily) (i : Fin F.m) : Finset (Fin F.d → ZMod 2) :=
  BinaryAffine.affineFinset (F.subspace i)

/-- Membership in `F.regionFinset i` is membership in `F.subspace i`. -/
@[simp]
theorem mem_regionFinset {F : RegionFamily} {i : Fin F.m} {t : Fin F.d → ZMod 2} :
    t ∈ F.regionFinset i ↔ t ∈ F.subspace i := by
  simp [regionFinset]

/-- Membership in `(RegionFamily.ofSubspaces hd hm K hne).regionFinset i`. -/
theorem mem_regionFinset_ofSubspaces {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (K : Fin m → AffineSubspace (ZMod 2) (Fin d → ZMod 2))
    (hne : ∀ i, (K i : Set (Fin d → ZMod 2)).Nonempty) {i : Fin m} {t : Fin d → ZMod 2} :
    t ∈ (RegionFamily.ofSubspaces hd hm K hne).regionFinset i ↔ t ∈ K i :=
  mem_regionFinset (F := RegionFamily.ofSubspaces hd hm K hne)

/-- `F.regionFinset i` is an affine flat of dimension `F.dim i`. -/
theorem isAffineFlatOfDim_regionFinset (F : RegionFamily) (i : Fin F.m) :
    BinaryAffine.IsAffineFlatOfDim F.d (F.dim i) (F.regionFinset i) :=
  ⟨F.subspace i, F.nonempty_subspace i, rfl, by ext t; simp⟩

/-- Cardinality `|K_i| = 2 ^ (dim K_i)`. -/
theorem card_regionFinset (F : RegionFamily) (i : Fin F.m) :
    (F.regionFinset i).card = 2 ^ F.dim i :=
  (F.isAffineFlatOfDim_regionFinset i).card_eq

/-- Maximum region dimension `s_max = max_i dim K_i`. -/
noncomputable def sMax (F : RegionFamily) : ℕ :=
  (Finset.univ : Finset (Fin F.m)).sup' ⟨⟨0, F.one_le_m⟩, Finset.mem_univ _⟩ F.dim

/-- Every region dimension is bounded by `F.sMax`. -/
theorem dim_le_sMax (F : RegionFamily) (i : Fin F.m) : F.dim i ≤ F.sMax :=
  Finset.le_sup' F.dim (Finset.mem_univ i)

/-- `F.sMax ≤ F.d`. -/
theorem sMax_le_d (F : RegionFamily) : F.sMax ≤ F.d :=
  Finset.sup'_le _ _ fun i _ => F.dim_le_d i

/-- `F.sMax ≤ B` iff `F.dim i ≤ B` for every `i : Fin F.m`. -/
theorem sMax_le_iff (F : RegionFamily) {B : ℕ} :
    F.sMax ≤ B ↔ ∀ i : Fin F.m, F.dim i ≤ B :=
  ⟨fun hB i => (F.dim_le_sMax i).trans hB, fun hall => Finset.sup'_le _ _ fun i _ => hall i⟩

/-- Regional singleton-intersection frequency `f_ℱ(T) = (1/m) |{i : |T ∩ K_i| = 1}|`. -/
noncomputable def singletonFreq (F : RegionFamily) (T : Finset (Fin F.d → ZMod 2)) : ℝ :=
  (((Finset.univ : Finset (Fin F.m)).filter fun i =>
    (T ∩ F.regionFinset i).card = 1).card : ℝ) / (F.m : ℝ)

/-- Explicit counting ratio formula for `F.singletonFreq T`. -/
theorem singletonFreq_eq_card_div (F : RegionFamily) (T : Finset (Fin F.d → ZMod 2)) :
    F.singletonFreq T =
      (((Finset.univ : Finset (Fin F.m)).filter fun i =>
        (T ∩ F.regionFinset i).card = 1).card : ℝ) / (F.m : ℝ) := by
  unfold singletonFreq
  rfl

/-- `0 ≤ F.singletonFreq T`. -/
theorem singletonFreq_nonneg (F : RegionFamily) (T : Finset (Fin F.d → ZMod 2)) :
    0 ≤ F.singletonFreq T := by
  unfold singletonFreq
  positivity

/-- `F.singletonFreq T ≤ 1`. -/
theorem singletonFreq_le_one (F : RegionFamily) (T : Finset (Fin F.d → ZMod 2)) :
    F.singletonFreq T ≤ 1 := by
  unfold singletonFreq
  have hm : (0 : ℝ) < F.m := Nat.cast_pos.mpr F.one_le_m
  rw [div_le_one hm]
  have hle : ((Finset.univ : Finset (Fin F.m)).filter fun i =>
      (T ∩ F.regionFinset i).card = 1).card ≤ F.m :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin F.m)
  exact_mod_cast hle

/-- Maximum singleton-tag regional frequency `g = max_t f_ℱ({t})`. -/
noncomputable def g (F : RegionFamily) : ℝ :=
  (Finset.univ : Finset (Fin F.d → ZMod 2)).sup' ⟨0, Finset.mem_univ _⟩
    fun t => F.singletonFreq {t}

/-- All nonsingleton tag subsets `T ⊆ Fin d → ZMod 2` (`|T| ≠ 1`). -/
noncomputable def nonsingletonTagSets (d : ℕ) : Finset (Finset (Fin d → ZMod 2)) :=
  Finset.univ.filter fun T => T.card ≠ 1

/-- Maximum nonsingleton regional frequency `c' = max_{|T| ≠ 1} f_ℱ(T)`. -/
noncomputable def c' (F : RegionFamily) : ℝ :=
  (nonsingletonTagSets F.d).sup' ⟨∅, by simp [nonsingletonTagSets]⟩ F.singletonFreq

/-- Overall regional singleton-frequency threshold `c = max {g, c'}`. -/
noncomputable def c (F : RegionFamily) : ℝ :=
  max F.g F.c'

/-- Explicit `max` presentation of `F.c`. -/
theorem c_eq_max (F : RegionFamily) : F.c = max F.g F.c' := by
  unfold c
  rfl

/-- Symmetric scalar threshold `ρ(ℱ) = max {g, c' / (1 + c' - g)}` (`Remark 3.9`, `Lemma 4.3`). -/
noncomputable def symmetricThreshold (F : RegionFamily) : ℝ :=
  max F.g (F.c' / (1 + F.c' - F.g))

/-- Explicit `max` presentation of `F.symmetricThreshold`. -/
theorem symmetricThreshold_eq_max (F : RegionFamily) :
    F.symmetricThreshold = max F.g (F.c' / (1 + F.c' - F.g)) := by
  unfold symmetricThreshold
  rfl

/-- For every tag `t`, `F.singletonFreq {t} ≤ F.g`. -/
theorem singletonFreq_singleton_le_g (F : RegionFamily) (t : Fin F.d → ZMod 2) :
    F.singletonFreq {t} ≤ F.g :=
  Finset.le_sup' (fun t => F.singletonFreq {t}) (Finset.mem_univ t)

/-- For every nonsingleton tag set `T` (`T.card ≠ 1`), `F.singletonFreq T ≤ F.c'`. -/
theorem singletonFreq_le_c'_of_card_ne_one (F : RegionFamily) {T : Finset (Fin F.d → ZMod 2)}
    (hT : T.card ≠ 1) : F.singletonFreq T ≤ F.c' :=
  Finset.le_sup' F.singletonFreq (by simp [nonsingletonTagSets, hT])

/-- For every tag set `T`, `F.singletonFreq T ≤ F.c`. -/
theorem singletonFreq_le_c (F : RegionFamily) (T : Finset (Fin F.d → ZMod 2)) :
    F.singletonFreq T ≤ F.c := by
  rcases eq_or_ne T.card 1 with h1 | hne
  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp h1
    exact (F.singletonFreq_singleton_le_g t).trans (le_max_left _ _)
  · exact (F.singletonFreq_le_c'_of_card_ne_one hne).trans (le_max_right _ _)

/-- `0 ≤ F.g` and `F.g ≤ 1`. -/
theorem g_bounds (F : RegionFamily) : 0 ≤ F.g ∧ F.g ≤ 1 :=
  ⟨(F.singletonFreq_nonneg {0}).trans (F.singletonFreq_singleton_le_g 0),
    Finset.sup'_le _ _ fun t _ => F.singletonFreq_le_one {t}⟩

/-- `0 ≤ F.c'` and `F.c' ≤ 1`. -/
theorem c'_bounds (F : RegionFamily) : 0 ≤ F.c' ∧ F.c' ≤ 1 :=
  ⟨(F.singletonFreq_nonneg ∅).trans (F.singletonFreq_le_c'_of_card_ne_one (by simp)),
    Finset.sup'_le _ _ fun T _ => F.singletonFreq_le_one T⟩

/-- `F.g ≤ B` iff `F.singletonFreq {t} ≤ B` for every tag `t : Fin F.d → ZMod 2`. -/
theorem g_le_iff (F : RegionFamily) {B : ℝ} :
    F.g ≤ B ↔ ∀ t : Fin F.d → ZMod 2, F.singletonFreq {t} ≤ B :=
  ⟨fun hB t => (F.singletonFreq_singleton_le_g t).trans hB,
    fun hall => Finset.sup'_le _ _ fun t _ => hall t⟩

/-- `F.c' ≤ B` iff `F.singletonFreq T ≤ B` for every `T` with `T.card ≠ 1`. -/
theorem c'_le_iff (F : RegionFamily) {B : ℝ} :
    F.c' ≤ B ↔ ∀ T : Finset (Fin F.d → ZMod 2), T.card ≠ 1 → F.singletonFreq T ≤ B :=
  ⟨fun hB _ hT => (F.singletonFreq_le_c'_of_card_ne_one hT).trans hB,
    fun hall => Finset.sup'_le _ _ fun T hT => hall T (Finset.mem_filter.mp hT).2⟩

/-- `F.c ≤ B` iff `F.singletonFreq T ≤ B` for every `T ⊆ Fin F.d → ZMod 2`. -/
theorem c_le_iff (F : RegionFamily) {B : ℝ} :
    F.c ≤ B ↔ ∀ T : Finset (Fin F.d → ZMod 2), F.singletonFreq T ≤ B := by
  constructor
  · intro hB T
    exact (F.singletonFreq_le_c T).trans hB
  · intro hall
    exact max_le (Finset.sup'_le _ _ fun t _ => hall {t})
      (Finset.sup'_le _ _ fun T _ => hall T)

end RegionFamily

end Papers.arxiv_2609_29302
