module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juul Sanders, Sebastiaan Brand, Arend-Jan
   Quist, Tim Coopmans, "Faster algorithm for achieving minimal-size quantum decision diagrams",
   arXiv:2606.24789, https://arxiv.org/abs/2606.24789. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Order.Basic
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Pauli-LIMDDs and High Determinism (`arXiv:2606.24789`)

This module formalizes the foundational definitions from Section 2 (`sec:prelims`) and
Section 3.1 (`sec:hd-problem-statement`) of Juul Sanders, Sebastiaan Brand, Arend-Jan Quist, and
Tim Coopmans, *Faster algorithm for achieving minimal-size quantum decision diagrams*
(`arXiv:2606.24789`), built directly on the canonical multi-qubit Pauli group `PauliOp`,
computational-basis Hilbert space `QubitHilbert`, and `StabilizerCode` from
`PaperLib.InformationTheory.Coding.StabilizerCode.Defs`.

## Main definitions

* `Papers.arxiv_2606_24789.PauliWord`: unsigned $n$-qubit Pauli words with faithful embedding
  `PauliWord.toPauliOp` into `InformationTheory.Coding.PauliOp (Fin n)`.
* `Papers.arxiv_2606_24789.PauliWord.revbin`, `Papers.arxiv_2606_24789.PauliWord.revbinZMod`:
  the reverse binary representation `(x_n, ..., x_1, z_n, ..., z_1)` from Section 2.1.
* `Papers.arxiv_2606_24789.PauliLim`: Pauli local invertible maps $\lambda P$ with matrix and
  linear actions, multiplication, inversion, and `PauliEquiv` equivalence of $n$-qubit states.
* `Papers.arxiv_2606_24789.polarArg`, `Papers.arxiv_2606_24789.PauliLim.vec`, and the
  `LinearOrder (PauliLim n)` instance implementing Definition 1 (`def:vectorization`).
* `Papers.arxiv_2606_24789.stateStabilizer`, `Papers.arxiv_2606_24789.stateStabilizerCode`:
  the stabilizer subgroup $\mathrm{Stab}(\lvert\phi\rangle)$ of a nonzero $n$-qubit state,
  realized as a canonical `StabilizerCode (Fin n)`.
* `Papers.arxiv_2606_24789.shannonVec`, `Papers.arxiv_2606_24789.consPauliOp`,
  `Papers.arxiv_2606_24789.consPauliLim`: Shannon decomposition
  $\lvert 0\rangle \otimes \lvert\psi_0\rangle + \lvert 1\rangle \otimes \lvert\psi_1\rangle$
  and single-qubit tensor-prefix Pauli operators.
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix

namespace Papers.arxiv_2606_24789

/-! ### 1. Basic `ZMod 2` / `ZMod 4` helpers -/

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by revert a; decide

private lemma bool_to_zmod2_inj : Function.Injective (fun a : ZMod 2 ↦ decide (a = 1)) := by
  decide

private lemma fin_cons_add {n : ℕ} (a b : ZMod 2) (f g : Fin n → ZMod 2) :
    (Fin.cons a f : Fin (n + 1) → ZMod 2) + Fin.cons b g = Fin.cons (a + b) (f + g) := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp

/-- Convert a `ZMod 2` bit to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def zmod2ToBool (a : ZMod 2) : Bool := decide (a = 1)

@[simp] theorem zmod2ToBool_zero : zmod2ToBool 0 = false := by decide

@[simp] theorem zmod2ToBool_one : zmod2ToBool 1 = true := by decide

theorem zmod2ToBool_injective : Function.Injective zmod2ToBool := bool_to_zmod2_inj

/-- Convert a `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem boolToZMod2_false : boolToZMod2 false = 0 := by rfl

@[simp] theorem boolToZMod2_true : boolToZMod2 true = 1 := by rfl

@[simp] theorem boolToZMod2_zmod2ToBool (a : ZMod 2) : boolToZMod2 (zmod2ToBool a) = a := by
  revert a; decide

@[simp] theorem zmod2ToBool_boolToZMod2 (b : Bool) : zmod2ToBool (boolToZMod2 b) = b := by
  revert b; decide

/-! ### 2. Unsigned $n$-qubit Pauli words and reverse binary encoding -/

/-- An unsigned $n$-qubit Pauli word $P_1 \otimes \dots \otimes P_n$, encoded by its bit-flip
vector `xVec` and phase-flip vector `zVec` under $I \simeq (0,0)$, $Z \simeq (0,1)$,
$X \simeq (1,0)$, $Y \simeq (1,1)$ (`main.tex` Section 2.1). -/
@[ext]
structure PauliWord (n : ℕ) where
  /-- Bit-flip ($X$) exponent vector on qubits `0, ..., n - 1`. -/
  xVec : Fin n → ZMod 2
  /-- Phase-flip ($Z$) exponent vector on qubits `0, ..., n - 1`. -/
  zVec : Fin n → ZMod 2

namespace PauliWord

/-- The $n$-qubit identity Pauli word $I_n$. -/
instance instZero (n : ℕ) : Zero (PauliWord n) := ⟨⟨0, 0⟩⟩

/-- Componentwise XOR (Pauli word product modulo phase). -/
instance instAdd (n : ℕ) : Add (PauliWord n) := ⟨fun P Q ↦ ⟨P.xVec + Q.xVec, P.zVec + Q.zVec⟩⟩

/-- Additive inverse on `PauliWord n` (involution in characteristic 2). -/
instance instNeg (n : ℕ) : Neg (PauliWord n) := ⟨fun P ↦ P⟩

@[simp] theorem xVec_zero (n : ℕ) : (0 : PauliWord n).xVec = 0 := by rfl

@[simp] theorem zVec_zero (n : ℕ) : (0 : PauliWord n).zVec = 0 := by rfl

@[simp] theorem xVec_add {n : ℕ} (P Q : PauliWord n) : (P + Q).xVec = P.xVec + Q.xVec := by rfl

@[simp] theorem zVec_add {n : ℕ} (P Q : PauliWord n) : (P + Q).zVec = P.zVec + Q.zVec := by rfl

@[simp] theorem neg_eq_self {n : ℕ} (P : PauliWord n) : -P = P := by rfl

/-- Decidable equality on `PauliWord n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (PauliWord n) := fun P Q ↦
  decidable_of_iff (P.xVec = Q.xVec ∧ P.zVec = Q.zVec) (by rw [PauliWord.ext_iff])

/-- Canonical equivalence `PauliWord n ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2)`. -/
def equivProd (n : ℕ) : PauliWord n ≃ (Fin n → ZMod 2) × (Fin n → ZMod 2) where
  toFun P := (P.xVec, P.zVec)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite-type instance on `PauliWord n`. -/
instance instFintype (n : ℕ) : Fintype (PauliWord n) := Fintype.ofEquiv _ (equivProd n).symm

/-- `PauliWord n` forms an additive commutative group of exponent 2. -/
instance instAddCommGroup (n : ℕ) : AddCommGroup (PauliWord n) where
  add_assoc P Q R := by ext i <;> simp [add_assoc]
  zero_add P := by ext i <;> simp
  add_zero P := by ext i <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel P := by ext i <;> exact zmod2_add_self _
  add_comm P Q := by ext i <;> simp [add_comm]

@[simp] theorem add_self {n : ℕ} (P : PauliWord n) : P + P = 0 := by
  cases P; ext i <;> exact zmod2_add_self _

/-- Single-qubit Pauli word constructor from `(x, z) : ZMod 2 × ZMod 2`. -/
def single (x z : ZMod 2) : PauliWord 1 := ⟨fun _ ↦ x, fun _ ↦ z⟩

@[simp] theorem single_xVec (x z : ZMod 2) (i : Fin 1) : (single x z).xVec i = x := by rfl

@[simp] theorem single_zVec (x z : ZMod 2) (i : Fin 1) : (single x z).zVec i = z := by rfl

/-- Single-qubit identity word $I$. -/
def pI : PauliWord 1 := single 0 0

/-- Single-qubit Pauli-$X$ word. -/
def pX : PauliWord 1 := single 1 0

/-- Single-qubit Pauli-$Z$ word. -/
def pZ : PauliWord 1 := single 0 1

/-- Single-qubit Pauli-$Y$ word. -/
def pY : PauliWord 1 := single 1 1

@[simp] theorem pI_xVec (i : Fin 1) : pI.xVec i = 0 := by rfl
@[simp] theorem pI_zVec (i : Fin 1) : pI.zVec i = 0 := by rfl
@[simp] theorem pX_xVec (i : Fin 1) : pX.xVec i = 1 := by rfl
@[simp] theorem pX_zVec (i : Fin 1) : pX.zVec i = 0 := by rfl
@[simp] theorem pZ_xVec (i : Fin 1) : pZ.xVec i = 0 := by rfl
@[simp] theorem pZ_zVec (i : Fin 1) : pZ.zVec i = 1 := by rfl
@[simp] theorem pY_xVec (i : Fin 1) : pY.xVec i = 1 := by rfl
@[simp] theorem pY_zVec (i : Fin 1) : pY.zVec i = 1 := by rfl

/-- Prepend a single-qubit Pauli `(x, z)` as qubit `0` before an $n$-qubit Pauli word. -/
def cons {n : ℕ} (x z : ZMod 2) (P : PauliWord n) : PauliWord (n + 1) :=
  ⟨Fin.cons x P.xVec, Fin.cons z P.zVec⟩

@[simp] theorem cons_xVec_zero {n : ℕ} (x z : ZMod 2) (P : PauliWord n) :
    (cons x z P).xVec 0 = x := by rfl

@[simp] theorem cons_zVec_zero {n : ℕ} (x z : ZMod 2) (P : PauliWord n) :
    (cons x z P).zVec 0 = z := by rfl

@[simp] theorem cons_xVec_succ {n : ℕ} (x z : ZMod 2) (P : PauliWord n) (i : Fin n) :
    (cons x z P).xVec i.succ = P.xVec i := by rfl

@[simp] theorem cons_zVec_succ {n : ℕ} (x z : ZMod 2) (P : PauliWord n) (i : Fin n) :
    (cons x z P).zVec i.succ = P.zVec i := by rfl

/-- Embed an unsigned Pauli word $P \in \mathrm{Pauli}_n$ into `PauliOp (Fin n)` via
`PauliOp.ofLocalFactors 0`, so local $(0,0),(1,0),(0,1),(1,1)$ map to $I, X, Z, Y = iXZ$. -/
def toPauliOp {n : ℕ} (P : PauliWord n) : PauliOp (Fin n) :=
  PauliOp.ofLocalFactors 0 (fun q ↦ (P.xVec q, P.zVec q))

@[simp] theorem toPauliOp_xVec {n : ℕ} (P : PauliWord n) : P.toPauliOp.xVec = P.xVec := by
  cases P; rw [toPauliOp, PauliOp.ofLocalFactors_def]

@[simp] theorem toPauliOp_zVec {n : ℕ} (P : PauliWord n) : P.toPauliOp.zVec = P.zVec := by
  cases P; rw [toPauliOp, PauliOp.ofLocalFactors_def]

@[simp] theorem toPauliOp_phase {n : ℕ} (P : PauliWord n) :
    P.toPauliOp.phase = ∑ q : Fin n, ((P.xVec q * P.zVec q).val : ZMod 4) := by
  cases P; rw [toPauliOp, PauliOp.ofLocalFactors_def, zero_add]

@[simp] theorem toPauliOp_zero (n : ℕ) : (0 : PauliWord n).toPauliOp = 1 := by
  ext q
  · rw [toPauliOp_phase, xVec_zero]; simp
  · rw [toPauliOp_xVec, xVec_zero]; rfl
  · rw [toPauliOp_zVec, zVec_zero]; rfl

@[simp] theorem toPauliOp_mul_self {n : ℕ} (P : PauliWord n) :
    P.toPauliOp * P.toPauliOp = 1 := by
  cases P; exact PauliOp.ofLocalFactors_zero_mul_self _

@[simp] theorem toPauliOp_inv {n : ℕ} (P : PauliWord n) : P.toPauliOp⁻¹ = P.toPauliOp :=
  inv_eq_of_mul_eq_one_right P.toPauliOp_mul_self

theorem toPauliOp_injective (n : ℕ) : Function.Injective (toPauliOp (n := n)) := by
  intro P Q hPQ
  ext q
  · have h := congrFun (congrArg PauliOp.xVec hPQ) q
    simpa using h
  · have h := congrFun (congrArg PauliOp.zVec hPQ) q
    simpa using h

/-- Extract the underlying unsigned Pauli word $\mathsf{word}(P)$ of any `PauliOp (Fin n)`. -/
def ofPauliOp {n : ℕ} (P : PauliOp (Fin n)) : PauliWord n := ⟨P.xVec, P.zVec⟩

@[simp] theorem xVec_ofPauliOp {n : ℕ} (P : PauliOp (Fin n)) : (ofPauliOp P).xVec = P.xVec := by
  rfl

@[simp] theorem zVec_ofPauliOp {n : ℕ} (P : PauliOp (Fin n)) : (ofPauliOp P).zVec = P.zVec := by
  rfl

@[simp] theorem ofPauliOp_toPauliOp {n : ℕ} (P : PauliWord n) : ofPauliOp P.toPauliOp = P := by
  cases P; ext q <;> simp [ofPauliOp]

@[simp] theorem ofPauliOp_one (n : ℕ) : ofPauliOp (1 : PauliOp (Fin n)) = 0 := by
  ext q <;> simp [ofPauliOp]

@[simp] theorem ofPauliOp_negOne (n : ℕ) : ofPauliOp (PauliOp.negOne (ι := Fin n)) = 0 := by
  ext q <;> simp [ofPauliOp]

@[simp] theorem ofPauliOp_mul {n : ℕ} (P Q : PauliOp (Fin n)) :
    ofPauliOp (P * Q) = ofPauliOp P + ofPauliOp Q := by
  ext q <;> simp [ofPauliOp]

@[simp] theorem ofPauliOp_inv {n : ℕ} (P : PauliOp (Fin n)) :
    ofPauliOp P⁻¹ = ofPauliOp P := by
  ext q <;> simp [ofPauliOp]

/-- The local-factor phase exponent `α : ZMod 4` of a `PauliOp (Fin n)` relative to its unsigned
Pauli word, so that `P = PauliOp.ofLocalFactors (localPhase P) (fun q ↦ (P.xVec q, P.zVec q))` and
`P.toMatrix = (I ^ (localPhase P).val) • (ofPauliOp P).toPauliOp.toMatrix`. -/
def localPhase {n : ℕ} (P : PauliOp (Fin n)) : ZMod 4 :=
  P.phase - ∑ q : Fin n, ((P.xVec q * P.zVec q).val : ZMod 4)

@[simp] theorem localPhase_one (n : ℕ) : localPhase (1 : PauliOp (Fin n)) = 0 := by
  simp [localPhase]

@[simp] theorem localPhase_negOne (n : ℕ) : localPhase (PauliOp.negOne (ι := Fin n)) = 2 := by
  simp [localPhase]

@[simp] theorem localPhase_toPauliOp {n : ℕ} (P : PauliWord n) :
    localPhase P.toPauliOp = 0 := by
  cases P; simp [localPhase]

/-- Decomposition of any `PauliOp (Fin n)` into a global phase `i^(localPhase P)` times its
unsigned Pauli word `(ofPauliOp P).toPauliOp`. -/
theorem eq_phase_mul_word {n : ℕ} (P : PauliOp (Fin n)) :
    P = PauliOp.mk (localPhase P) 0 0 * (ofPauliOp P).toPauliOp := by
  ext q
  · simp [localPhase, ofPauliOp]
  · simp [ofPauliOp]
  · simp [ofPauliOp]

/-- The matrix of `PauliOp.mk α 0 0` is `(I ^ α.val) • 1`. -/
theorem toMatrix_scalar {n : ℕ} (α : ZMod 4) :
    (PauliOp.mk (ι := Fin n) α 0 0).toMatrix = (Complex.I ^ α.val) • (1 : Matrix _ _ ℂ) := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [PauliOp.toMatrix_apply]
  · simp [PauliOp.toMatrix_apply, huv]

/-- Matrix decomposition `P.toMatrix = (I ^ (localPhase P).val) • (ofPauliOp P).toPauliOp.toMatrix`.
-/
theorem toMatrix_eq_phase_smul_word {n : ℕ} (P : PauliOp (Fin n)) :
    P.toMatrix = (Complex.I ^ (localPhase P).val) • (ofPauliOp P).toPauliOp.toMatrix := by
  conv_lhs => rw [eq_phase_mul_word P, PauliOp.toMatrix_mul, toMatrix_scalar, Matrix.smul_mul,
    Matrix.one_mul]

/-- Linear-map decomposition of `P.toLin` via `localPhase P` and `ofPauliOp P`. -/
theorem toLin_eq_phase_smul_word {n : ℕ} (P : PauliOp (Fin n)) :
    P.toLin = (Complex.I ^ (localPhase P).val) • (ofPauliOp P).toPauliOp.toLin := by
  rw [PauliOp.toLin_def, toMatrix_eq_phase_smul_word, map_smul, ← PauliOp.toLin_def]

/-- A `PauliOp` has real sign ($\pm 1$) iff its `localPhase` is `0` or `2`. -/
def IsSignedWord {n : ℕ} (P : PauliOp (Fin n)) : Prop :=
  localPhase P = 0 ∨ localPhase P = 2

theorem isSignedWord_iff {n : ℕ} (P : PauliOp (Fin n)) :
    IsSignedWord P ↔ localPhase P = 0 ∨ localPhase P = 2 := Iff.rfl

theorem isSignedWord_iff_mul_self_eq_one {n : ℕ} (P : PauliOp (Fin n)) :
    IsSignedWord P ↔ P * P = 1 := by
  have hsq : P * P = PauliOp.mk (2 * localPhase P) 0 0 := by
    conv_lhs => rw [eq_phase_mul_word P]
    have hcomm : Commute (PauliOp.mk (localPhase P) 0 0) (ofPauliOp P).toPauliOp := by
      rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def]
      simp
    calc (PauliOp.mk (localPhase P) 0 0 * (ofPauliOp P).toPauliOp) *
          (PauliOp.mk (localPhase P) 0 0 * (ofPauliOp P).toPauliOp)
        = (PauliOp.mk (localPhase P) 0 0 * PauliOp.mk (localPhase P) 0 0) *
          ((ofPauliOp P).toPauliOp * (ofPauliOp P).toPauliOp) := by
          rw [mul_assoc, ← mul_assoc (ofPauliOp P).toPauliOp, ← hcomm.eq, mul_assoc, ← mul_assoc]
      _ = PauliOp.mk (2 * localPhase P) 0 0 := by
          rw [toPauliOp_mul_self, mul_one]
          ext <;> simp [two_mul]
  rw [hsq, IsSignedWord]
  constructor
  · rintro (h | h)
    · ext <;> simp [h]
    · ext
      · simp only [PauliOp.phase_one, h]; decide
      · simp
      · simp
  · intro h
    have hph : 2 * localPhase P = 0 := congrArg PauliOp.phase h
    have hdec : ∀ α : ZMod 4, 2 * α = 0 → α = 0 ∨ α = 2 := by decide
    exact hdec (localPhase P) hph

/-- Reverse binary vector `revbinZMod P = (x_n, ..., x_1, z_n, ..., z_1) : Fin (2 * n) → ZMod 2`
(`main.tex` Section 2.1, line 333). -/
def revbinZMod {n : ℕ} (P : PauliWord n) : Fin (2 * n) → ZMod 2 := fun j ↦
  if h : j.val < n then
    P.xVec ⟨n - 1 - j.val, by omega⟩
  else
    P.zVec ⟨2 * n - 1 - j.val, by omega⟩

theorem revbinZMod_apply {n : ℕ} (P : PauliWord n) (j : Fin (2 * n)) :
    P.revbinZMod j = if h : j.val < n then P.xVec ⟨n - 1 - j.val, by omega⟩
      else P.zVec ⟨2 * n - 1 - j.val, by omega⟩ := by rfl

/-- Reverse binary vector `revbin P : Fin (2 * n) → Bool` (`0 ↦ false`, `1 ↦ true`). -/
def revbin {n : ℕ} (P : PauliWord n) : Fin (2 * n) → Bool := fun j ↦ zmod2ToBool (P.revbinZMod j)

theorem revbin_apply {n : ℕ} (P : PauliWord n) (j : Fin (2 * n)) :
    P.revbin j = zmod2ToBool (P.revbinZMod j) := by rfl

@[simp] theorem revbinZMod_zero (n : ℕ) : (0 : PauliWord n).revbinZMod = 0 := by
  ext j; simp only [revbinZMod, Pi.zero_apply, xVec_zero, zVec_zero]; split_ifs <;> rfl

@[simp] theorem revbin_zero (n : ℕ) : (0 : PauliWord n).revbin = fun _ ↦ false := by
  ext j; simp only [revbin, revbinZMod, xVec_zero, zVec_zero]; split_ifs <;> rfl

@[simp] theorem revbinZMod_add {n : ℕ} (P Q : PauliWord n) :
    (P + Q).revbinZMod = P.revbinZMod + Q.revbinZMod := by
  ext j; simp only [revbinZMod, Pi.add_apply]; split_ifs <;> rfl

theorem revbinZMod_smul {n : ℕ} (c : ZMod 2) (P : PauliWord n) :
    (PauliWord.mk (c • P.xVec) (c • P.zVec)).revbinZMod = c • P.revbinZMod := by
  cases P; ext j; simp only [revbinZMod, Pi.smul_apply]; split_ifs <;> rfl

/-- `revbinZMod` is injective on `PauliWord n`. -/
theorem revbinZMod_injective (n : ℕ) : Function.Injective (revbinZMod (n := n)) := by
  intro P Q hPQ
  ext q
  · have hx := congrFun hPQ ⟨n - 1 - q.val, by omega⟩
    simp only [revbinZMod, show n - 1 - q.val < n by omega, ↓reduceDIte] at hx
    have hidx : (⟨n - 1 - (n - 1 - q.val), by omega⟩ : Fin n) = q := by
      apply Fin.ext; dsimp; omega
    simpa [hidx] using hx
  · have hz := congrFun hPQ ⟨2 * n - 1 - q.val, by omega⟩
    simp only [revbinZMod, show ¬ (2 * n - 1 - q.val < n) by omega, ↓reduceDIte] at hz
    have hidx : (⟨2 * n - 1 - (2 * n - 1 - q.val), by omega⟩ : Fin n) = q := by
      apply Fin.ext; dsimp; omega
    simpa [hidx] using hz

theorem revbin_injective (n : ℕ) : Function.Injective (revbin (n := n)) := fun _ _ h ↦
  revbinZMod_injective n (funext fun j ↦ zmod2ToBool_injective (congrFun h j))

/-- Inverse of `revbinZMod`: reconstruct a `PauliWord n` from its reverse binary vector. -/
def ofRevbinZMod {n : ℕ} (v : Fin (2 * n) → ZMod 2) : PauliWord n :=
  ⟨fun q ↦ v ⟨n - 1 - q.val, by omega⟩, fun q ↦ v ⟨2 * n - 1 - q.val, by omega⟩⟩

@[simp] theorem revbinZMod_ofRevbinZMod {n : ℕ} (v : Fin (2 * n) → ZMod 2) :
    (ofRevbinZMod v).revbinZMod = v := by
  ext j
  simp only [revbinZMod, ofRevbinZMod]
  split_ifs with h
  · congr 1; apply Fin.ext; dsimp; omega
  · congr 1; apply Fin.ext; dsimp; omega

@[simp] theorem ofRevbinZMod_revbinZMod {n : ℕ} (P : PauliWord n) :
    ofRevbinZMod P.revbinZMod = P :=
  revbinZMod_injective n (revbinZMod_ofRevbinZMod P.revbinZMod)

theorem revbinZMod_bijective (n : ℕ) : Function.Bijective (revbinZMod (n := n)) :=
  ⟨revbinZMod_injective n, fun v ↦ ⟨ofRevbinZMod v, revbinZMod_ofRevbinZMod v⟩⟩

/-- Reverse binary vector of a signed Pauli word `(-1)^s P` (`main.tex` line 340):
concatenation of `revbin P` and the sign bit `s`. -/
def revbinSigned {n : ℕ} (s : Bool) (P : PauliWord n) : Fin (2 * n + 1) → Bool := fun j ↦
  if h : j.val < 2 * n then P.revbin ⟨j.val, h⟩ else s

end PauliWord

/-! ### 3. Polar angle in $[0, 2\pi)$ and Pauli-LIM total order (`def:vectorization`) -/

/-- Polar angle of a complex number in $[0, 2\pi)$, with `polarArg 0 = 0` (`main.tex` line 497). -/
def polarArg (z : ℂ) : ℝ :=
  if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi

theorem polarArg_nonneg (z : ℂ) : 0 ≤ polarArg z := by
  unfold polarArg
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]

theorem polarArg_lt_two_pi (z : ℂ) : polarArg z < 2 * Real.pi := by
  unfold polarArg
  split_ifs with h
  · linarith [Complex.arg_le_pi z, Real.pi_pos]
  · linarith [not_le.mp h]

@[simp] theorem polarArg_zero : polarArg 0 = 0 := by simp [polarArg]

@[simp] theorem polarArg_one : polarArg 1 = 0 := by simp [polarArg]

@[simp] theorem polarArg_neg_one : polarArg (-1) = Real.pi := by
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  simp [polarArg, Complex.arg_neg_one, hpi]

@[simp] theorem polarArg_I : polarArg Complex.I = Real.pi / 2 := by
  have hpi : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  simp [polarArg, Complex.arg_I, hpi]

@[simp] theorem polarArg_neg_I : polarArg (-Complex.I) = 3 * Real.pi / 2 := by
  have hpi : ¬ (0 ≤ -(Real.pi / 2)) := by linarith [Real.pi_pos]
  simp only [polarArg, Complex.arg_neg_I, hpi, ↓reduceIte]
  ring

theorem polarArg_ofReal_pos {r : ℝ} (hr : 0 ≤ r) : polarArg (r : ℂ) = 0 := by
  simp [polarArg, Complex.arg_ofReal_of_nonneg hr]

theorem polarArg_ofReal_neg {r : ℝ} (hr : r < 0) : polarArg (r : ℂ) = Real.pi := by
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  simp [polarArg, Complex.arg_ofReal_of_neg hr, hpi]

/-- Every complex number satisfies `‖z‖ * exp (polarArg z * I) = z`. -/
theorem norm_mul_exp_polarArg (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp (polarArg z * Complex.I) = z := by
  unfold polarArg
  split_ifs with h
  · exact Complex.norm_mul_exp_arg_mul_I z
  · have hexp : Complex.exp (((z.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp (z.arg * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [hexp]
    exact Complex.norm_mul_exp_arg_mul_I z

/-- Injectivity of the polar pair `z ↦ (‖z‖, polarArg z)`. -/
theorem ext_norm_polarArg {z w : ℂ} (hn : ‖z‖ = ‖w‖) (ha : polarArg z = polarArg w) : z = w := by
  rw [← norm_mul_exp_polarArg z, ← norm_mul_exp_polarArg w, hn, ha]

/-! ### 4. Pauli-LIMs, matrix/linear actions, and `def:vectorization` total order -/

/-- An $n$-qubit Pauli-LIM $\lambda \cdot P$ with complex scalar `scalar` and unsigned Pauli word
`word` (`main.tex` Section 2.2, line 390). -/
@[ext]
structure PauliLim (n : ℕ) where
  /-- Complex scalar coefficient $\lambda \in \mathbb{C}$. -/
  scalar : ℂ
  /-- Unsigned $n$-qubit Pauli word $P \in \mathrm{Pauli}_n$. -/
  word : PauliWord n

namespace PauliLim

/-- Identity Pauli-LIM $1 \cdot I_n$. -/
instance instOne (n : ℕ) : One (PauliLim n) := ⟨⟨1, 0⟩⟩

/-- Zero Pauli-LIM $0 \cdot I_n$. -/
instance instZero (n : ℕ) : Zero (PauliLim n) := ⟨⟨0, 0⟩⟩

@[simp] theorem scalar_one (n : ℕ) : (1 : PauliLim n).scalar = 1 := by rfl

@[simp] theorem word_one (n : ℕ) : (1 : PauliLim n).word = 0 := by rfl

@[simp] theorem scalar_zero (n : ℕ) : (0 : PauliLim n).scalar = 0 := by rfl

@[simp] theorem word_zero (n : ℕ) : (0 : PauliLim n).word = 0 := by rfl

/-- Embed a `PauliOp (Fin n)` as a `PauliLim n` with scalar `I ^ (localPhase P).val`. -/
def ofPauliOp {n : ℕ} (P : PauliOp (Fin n)) : PauliLim n :=
  ⟨Complex.I ^ (PauliWord.localPhase P).val, PauliWord.ofPauliOp P⟩

@[simp] theorem scalar_ofPauliOp {n : ℕ} (P : PauliOp (Fin n)) :
    (ofPauliOp P).scalar = Complex.I ^ (PauliWord.localPhase P).val := by rfl

@[simp] theorem word_ofPauliOp {n : ℕ} (P : PauliOp (Fin n)) :
    (ofPauliOp P).word = PauliWord.ofPauliOp P := by rfl

theorem scalar_ofPauliOp_ne_zero {n : ℕ} (P : PauliOp (Fin n)) :
    (ofPauliOp P).scalar ≠ 0 := by
  rw [scalar_ofPauliOp]; exact pow_ne_zero _ Complex.I_ne_zero

/-- Embed an unsigned `PauliWord n` as a `PauliLim n` with scalar `1`. -/
def ofWord {n : ℕ} (P : PauliWord n) : PauliLim n := ⟨1, P⟩

@[simp] theorem scalar_ofWord {n : ℕ} (P : PauliWord n) : (ofWord P).scalar = 1 := by rfl

@[simp] theorem word_ofWord {n : ℕ} (P : PauliWord n) : (ofWord P).word = P := by rfl

/-- Scalar multiplication on `PauliLim n`. -/
instance instSMul (n : ℕ) : SMul ℂ (PauliLim n) := ⟨fun c L ↦ ⟨c * L.scalar, L.word⟩⟩

@[simp] theorem scalar_smul {n : ℕ} (c : ℂ) (L : PauliLim n) :
    (c • L).scalar = c * L.scalar := by rfl

@[simp] theorem word_smul {n : ℕ} (c : ℂ) (L : PauliLim n) :
    (c • L).word = L.word := by rfl

theorem smul_smul_pauliLim {n : ℕ} (a b : ℂ) (L : PauliLim n) :
    a • (b • L) = (a * b) • L := by
  cases L; ext <;> simp [mul_assoc]

/-- Product of two Pauli-LIMs matching matrix multiplication. -/
instance instMul (n : ℕ) : Mul (PauliLim n) where
  mul L₁ L₂ :=
    let prodOp := L₁.word.toPauliOp * L₂.word.toPauliOp
    ⟨L₁.scalar * L₂.scalar * Complex.I ^ (PauliWord.localPhase prodOp).val, L₁.word + L₂.word⟩

@[simp] theorem word_mul {n : ℕ} (L₁ L₂ : PauliLim n) :
    (L₁ * L₂).word = L₁.word + L₂.word := by rfl

/-- Inverse of a Pauli-LIM (meaningful when `L.scalar ≠ 0`). -/
instance instInv (n : ℕ) : Inv (PauliLim n) := ⟨fun L ↦ ⟨L.scalar⁻¹, L.word⟩⟩

@[simp] theorem scalar_inv {n : ℕ} (L : PauliLim n) : L⁻¹.scalar = L.scalar⁻¹ := by rfl

@[simp] theorem word_inv {n : ℕ} (L : PauliLim n) : L⁻¹.word = L.word := by rfl

/-- Computational-basis matrix of a Pauli-LIM. -/
def toMatrix {n : ℕ} (L : PauliLim n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  L.scalar • L.word.toPauliOp.toMatrix

theorem toMatrix_eq_smul {n : ℕ} (L : PauliLim n) :
    L.toMatrix = L.scalar • L.word.toPauliOp.toMatrix := by rfl

/-- Linear operator of a Pauli-LIM on `QubitHilbert (Fin n)`. -/
def toLin {n : ℕ} (L : PauliLim n) : QubitHilbert (Fin n) →ₗ[ℂ] QubitHilbert (Fin n) :=
  L.scalar • L.word.toPauliOp.toLin

theorem toLin_eq_smul {n : ℕ} (L : PauliLim n) :
    L.toLin = L.scalar • L.word.toPauliOp.toLin := by rfl

@[simp] theorem toMatrix_one (n : ℕ) : (1 : PauliLim n).toMatrix = 1 := by
  rw [toMatrix, scalar_one, word_one]; simp

@[simp] theorem toMatrix_zero (n : ℕ) : (0 : PauliLim n).toMatrix = 0 := by
  rw [toMatrix, scalar_zero, word_zero]; simp

@[simp] theorem toLin_one (n : ℕ) : (1 : PauliLim n).toLin = LinearMap.id := by
  rw [toLin, scalar_one, word_one]; simp

@[simp] theorem toLin_zero (n : ℕ) : (0 : PauliLim n).toLin = 0 := by
  rw [toLin, scalar_zero, word_zero]; simp

@[simp] theorem toMatrix_smul {n : ℕ} (c : ℂ) (L : PauliLim n) :
    (c • L).toMatrix = c • L.toMatrix := by
  cases L; simp [toMatrix, mul_smul]

@[simp] theorem toLin_smul {n : ℕ} (c : ℂ) (L : PauliLim n) :
    (c • L).toLin = c • L.toLin := by
  cases L; simp [toLin, mul_smul]

@[simp] theorem toMatrix_ofPauliOp {n : ℕ} (P : PauliOp (Fin n)) :
    (ofPauliOp P).toMatrix = P.toMatrix := by
  simp only [ofPauliOp, toMatrix, ← PauliWord.toMatrix_eq_phase_smul_word]

@[simp] theorem toLin_ofPauliOp {n : ℕ} (P : PauliOp (Fin n)) :
    (ofPauliOp P).toLin = P.toLin := by
  simp only [ofPauliOp, toLin, ← PauliWord.toLin_eq_phase_smul_word]

theorem toMatrix_mul {n : ℕ} (L₁ L₂ : PauliLim n) :
    (L₁ * L₂).toMatrix = L₁.toMatrix * L₂.toMatrix := by
  have hw : PauliWord.ofPauliOp (L₁.word.toPauliOp * L₂.word.toPauliOp) = L₁.word + L₂.word := by
    simp
  change (L₁.scalar * L₂.scalar *
      Complex.I ^ (PauliWord.localPhase (L₁.word.toPauliOp * L₂.word.toPauliOp)).val) •
      (L₁.word + L₂.word).toPauliOp.toMatrix =
    (L₁.scalar • L₁.word.toPauliOp.toMatrix) * (L₂.scalar • L₂.word.toPauliOp.toMatrix)
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← PauliOp.toMatrix_mul,
    PauliWord.toMatrix_eq_phase_smul_word (L₁.word.toPauliOp * L₂.word.toPauliOp), smul_smul, hw]

theorem toLin_mul {n : ℕ} (L₁ L₂ : PauliLim n) :
    (L₁ * L₂).toLin = L₁.toLin ∘ₗ L₂.toLin := by
  have hw : PauliWord.ofPauliOp (L₁.word.toPauliOp * L₂.word.toPauliOp) = L₁.word + L₂.word := by
    simp
  change (L₁.scalar * L₂.scalar *
      Complex.I ^ (PauliWord.localPhase (L₁.word.toPauliOp * L₂.word.toPauliOp)).val) •
      (L₁.word + L₂.word).toPauliOp.toLin =
    (L₁.scalar • L₁.word.toPauliOp.toLin) ∘ₗ (L₂.scalar • L₂.word.toPauliOp.toLin)
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← PauliOp.toLin_mul,
    PauliWord.toLin_eq_phase_smul_word (L₁.word.toPauliOp * L₂.word.toPauliOp), smul_smul, hw]

theorem scalar_mul_ne_zero {n : ℕ} {L₁ L₂ : PauliLim n} (h₁ : L₁.scalar ≠ 0) (h₂ : L₂.scalar ≠ 0) :
    (L₁ * L₂).scalar ≠ 0 := by
  change L₁.scalar * L₂.scalar * Complex.I ^ _ ≠ 0
  exact mul_ne_zero (mul_ne_zero h₁ h₂) (pow_ne_zero _ Complex.I_ne_zero)

/-- Distinct nonzero Pauli-LIMs have distinct matrices. -/
theorem eq_of_toMatrix_eq {n : ℕ} {L₁ L₂ : PauliLim n} (h₁ : L₁.scalar ≠ 0) (h₂ : L₂.scalar ≠ 0)
    (hm : L₁.toMatrix = L₂.toMatrix) : L₁ = L₂ := by
  have htr : ((L₁.word.toPauliOp * L₂.word.toPauliOp).toMatrix).trace =
      (L₂.scalar * L₁.scalar⁻¹) * (2 ^ n : ℂ) := by
    have hmul : L₁.word.toPauliOp.toMatrix * L₂.word.toPauliOp.toMatrix =
        (L₂.scalar * L₁.scalar⁻¹) • (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) := by
      have h1 : L₁.word.toPauliOp.toMatrix = L₁.scalar⁻¹ • L₁.toMatrix := by
        simp [toMatrix, inv_smul_smul₀ h₁]
      rw [h1, hm, toMatrix, Matrix.smul_mul, Matrix.smul_mul, smul_smul, ← PauliOp.toMatrix_mul,
        PauliWord.toPauliOp_mul_self, PauliOp.toMatrix_one, mul_comm]
    rw [PauliOp.toMatrix_mul, hmul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [PauliOp.trace_toMatrix] at htr
  have hne : (L₂.scalar * L₁.scalar⁻¹) * (2 ^ n : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h₂ (inv_ne_zero h₁)) (pow_ne_zero _ two_ne_zero)
  have hxz : (L₁.word.toPauliOp * L₂.word.toPauliOp).xVec = 0 ∧
      (L₁.word.toPauliOp * L₂.word.toPauliOp).zVec = 0 := by
    by_contra hnot
    simp only [hnot, ↓reduceIte] at htr
    exact hne htr.symm
  have hword : L₁.word = L₂.word := by
    ext q
    · have hq := congrFun hxz.1 q
      simp only [PauliOp.xVec_mul, PauliWord.toPauliOp_xVec, Pi.add_apply, Pi.zero_apply] at hq
      have hadd := congrArg (· + L₂.word.xVec q) hq
      simpa [add_assoc, zmod2_add_self] using hadd
    · have hq := congrFun hxz.2 q
      simp only [PauliOp.zVec_mul, PauliWord.toPauliOp_zVec, Pi.add_apply, Pi.zero_apply] at hq
      have hadd := congrArg (· + L₂.word.zVec q) hq
      simpa [add_assoc, zmod2_add_self] using hadd
  have hsc : L₁.scalar = L₂.scalar := by
    rw [hword, PauliWord.toPauliOp_mul_self] at htr
    simp only [PauliOp.xVec_one, PauliOp.zVec_one, and_self, ↓reduceIte, PauliOp.phase_one,
      ZMod.val_zero, pow_zero, one_mul, Fintype.card_fin] at htr
    have h2n : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h1 := mul_right_cancel₀ h2n (by simpa using htr.symm : L₂.scalar * L₁.scalar⁻¹ * 2 ^ n =
      1 * 2 ^ n)
    calc L₁.scalar = 1 * L₁.scalar := (one_mul _).symm
      _ = (L₂.scalar * L₁.scalar⁻¹) * L₁.scalar := by rw [h1]
      _ = L₂.scalar := by rw [mul_assoc, inv_mul_cancel₀ h₁, mul_one]
  exact PauliLim.ext hsc hword

theorem mul_inv_cancel_of_ne_zero {n : ℕ} {L : PauliLim n} (hL : L.scalar ≠ 0) :
    L * L⁻¹ = 1 := by
  apply eq_of_toMatrix_eq
  · exact scalar_mul_ne_zero hL (inv_ne_zero hL)
  · exact one_ne_zero
  · rw [toMatrix_mul, toMatrix_one, toMatrix, toMatrix, scalar_inv, word_inv,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hL, one_smul,
      ← PauliOp.toMatrix_mul, PauliWord.toPauliOp_mul_self, PauliOp.toMatrix_one]

theorem inv_mul_cancel_of_ne_zero {n : ℕ} {L : PauliLim n} (hL : L.scalar ≠ 0) :
    L⁻¹ * L = 1 := by
  apply eq_of_toMatrix_eq
  · exact scalar_mul_ne_zero (inv_ne_zero hL) hL
  · exact one_ne_zero
  · rw [toMatrix_mul, toMatrix_one, toMatrix, toMatrix, scalar_inv, word_inv,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hL, one_smul,
      ← PauliOp.toMatrix_mul, PauliWord.toPauliOp_mul_self, PauliOp.toMatrix_one]

theorem norm_scalar_mul {n : ℕ} (L₁ L₂ : PauliLim n) :
    ‖(L₁ * L₂).scalar‖ = ‖L₁.scalar‖ * ‖L₂.scalar‖ := by
  change ‖L₁.scalar * L₂.scalar * Complex.I ^ _‖ = ‖L₁.scalar‖ * ‖L₂.scalar‖
  simp

@[simp] theorem ofPauliOp_mul {n : ℕ} (P Q : PauliOp (Fin n)) :
    ofPauliOp (P * Q) = ofPauliOp P * ofPauliOp Q := by
  apply eq_of_toMatrix_eq
  · exact pow_ne_zero _ Complex.I_ne_zero
  · exact scalar_mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ Complex.I_ne_zero)
  · rw [toMatrix_mul, toMatrix_ofPauliOp, toMatrix_ofPauliOp, toMatrix_ofPauliOp,
      PauliOp.toMatrix_mul]

/-- The tuple `vec (r e^{iθ} P) = (revbin P, r, θ)` used to define the lexicographic total order
on Pauli-LIMs (`main.tex`, Definition 1, `def:vectorization`). -/
def vec {n : ℕ} (L : PauliLim n) : Lex (Fin (2 * n) → Bool) ×ₗ (ℝ ×ₗ ℝ) :=
  toLex (toLex L.word.revbin, toLex (‖L.scalar‖, polarArg L.scalar))

theorem vec_injective (n : ℕ) : Function.Injective (vec (n := n)) := by
  intro L₁ L₂ h
  have h1 : L₁.word.revbin = L₂.word.revbin := congrArg (fun x ↦ ofLex (ofLex x).1) h
  have h2 : ‖L₁.scalar‖ = ‖L₂.scalar‖ := congrArg (fun x ↦ (ofLex (ofLex x).2).1) h
  have h3 : polarArg L₁.scalar = polarArg L₂.scalar := congrArg (fun x ↦ (ofLex (ofLex x).2).2) h
  exact PauliLim.ext (ext_norm_polarArg h2 h3) (PauliWord.revbin_injective n h1)

/-- **Definition 1 (`def:vectorization`, Pauli-LIM total order)**: `L₁ < L₂` iff `vec L₁ < vec L₂`
in left-to-right lexicographic order on `(revbin P, ‖λ‖, polarArg λ)`. -/
instance instLinearOrder (n : ℕ) : LinearOrder (PauliLim n) :=
  LinearOrder.lift' (vec (n := n)) (vec_injective n)

theorem lt_iff_vec_lt {n : ℕ} {L₁ L₂ : PauliLim n} : L₁ < L₂ ↔ L₁.vec < L₂.vec := Iff.rfl

theorem le_iff_vec_le {n : ℕ} {L₁ L₂ : PauliLim n} : L₁ ≤ L₂ ↔ L₁.vec ≤ L₂.vec := Iff.rfl

/-- Strict comparison on Pauli words dominates scalar comparison in `def:vectorization`. -/
theorem lt_of_revbin_lt {n : ℕ} {L₁ L₂ : PauliLim n}
    (h : toLex L₁.word.revbin < toLex L₂.word.revbin) : L₁ < L₂ := by
  rw [lt_iff_vec_lt, vec, vec, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

/-- Monotonicity of `toLex ∘ revbin ∘ word` with respect to the Pauli-LIM total order. -/
theorem revbin_le_of_le {n : ℕ} {L₁ L₂ : PauliLim n} (h : L₁ ≤ L₂) :
    toLex L₁.word.revbin ≤ toLex L₂.word.revbin :=
  Prod.Lex.monotone_fst L₁.vec L₂.vec h

/-- Componentwise criterion for `L₁ ≤ L₂` in `def:vectorization`. -/
theorem le_of_components {n : ℕ} {L₁ L₂ : PauliLim n}
    (hw : toLex L₁.word.revbin ≤ toLex L₂.word.revbin)
    (hn : toLex L₁.word.revbin = toLex L₂.word.revbin → ‖L₁.scalar‖ ≤ ‖L₂.scalar‖)
    (ha : toLex L₁.word.revbin = toLex L₂.word.revbin → ‖L₁.scalar‖ = ‖L₂.scalar‖ →
      polarArg L₁.scalar ≤ polarArg L₂.scalar) : L₁ ≤ L₂ := by
  rw [le_iff_vec_le, vec, vec, Prod.Lex.toLex_le_toLex']
  refine ⟨hw, fun hweq ↦ ?_⟩
  rw [Prod.Lex.toLex_le_toLex']
  exact ⟨hn hweq, fun hneq ↦ ha hweq hneq⟩

/-- `0 = ⟨0, 0⟩` is the global minimum of `PauliLim n` under `def:vectorization`. -/
theorem zero_le {n : ℕ} (L : PauliLim n) : (0 : PauliLim n) ≤ L := by
  rw [le_iff_vec_le, vec, vec, Prod.Lex.toLex_le_toLex']
  refine ⟨?_, fun _ ↦ ?_⟩
  · change toLex (0 : PauliWord n).revbin ≤ toLex L.word.revbin
    have hbot : toLex (0 : PauliWord n).revbin = ⊥ := by
      apply eq_bot_iff.mpr
      change toLex (0 : PauliWord n).revbin ≤ toLex (fun _ ↦ false)
      have heq : (0 : PauliWord n).revbin = fun _ ↦ false := by
        ext j; simp [PauliWord.revbin]
      rw [heq]
    rw [hbot]; exact bot_le
  · rw [Prod.Lex.toLex_le_toLex']
    exact ⟨by simp, fun _ ↦ by simp [polarArg_nonneg]⟩

/-- Two $n$-qubit states are Pauli-equivalent iff one is the image of the other under an invertible
Pauli-LIM (`main.tex` Section 2.2–2.3). -/
def PauliEquiv {n : ℕ} (ψ φ : QubitHilbert (Fin n)) : Prop :=
  ∃ L : PauliLim n, L.scalar ≠ 0 ∧ L.toLin ψ = φ

theorem pauliEquiv_iff {n : ℕ} {ψ φ : QubitHilbert (Fin n)} :
    PauliEquiv ψ φ ↔ ∃ L : PauliLim n, L.scalar ≠ 0 ∧ L.toLin ψ = φ := Iff.rfl

theorem pauliEquiv_refl {n : ℕ} (ψ : QubitHilbert (Fin n)) : PauliEquiv ψ ψ :=
  ⟨1, one_ne_zero, by simp⟩

theorem pauliEquiv_symm {n : ℕ} {ψ φ : QubitHilbert (Fin n)} (h : PauliEquiv ψ φ) :
    PauliEquiv φ ψ := by
  rcases h with ⟨L, hL, rfl⟩
  refine ⟨L⁻¹, inv_ne_zero hL, ?_⟩
  change (L⁻¹.toLin ∘ₗ L.toLin) ψ = ψ
  rw [← toLin_mul, inv_mul_cancel_of_ne_zero hL, toLin_one, LinearMap.id_apply]

theorem pauliEquiv_trans {n : ℕ} {ψ φ χ : QubitHilbert (Fin n)}
    (h₁ : PauliEquiv ψ φ) (h₂ : PauliEquiv φ χ) : PauliEquiv ψ χ := by
  rcases h₁ with ⟨L₁, hL₁, rfl⟩
  rcases h₂ with ⟨L₂, hL₂, rfl⟩
  refine ⟨L₂ * L₁, scalar_mul_ne_zero hL₂ hL₁, ?_⟩
  rw [toLin_mul, LinearMap.comp_apply]

theorem toLin_ne_zero_of_ne_zero {n : ℕ} {L : PauliLim n} (hL : L.scalar ≠ 0)
    {ψ : QubitHilbert (Fin n)} (hψ : ψ ≠ 0) : L.toLin ψ ≠ 0 := by
  intro h0
  apply hψ
  have h1 : (L⁻¹.toLin ∘ₗ L.toLin) ψ = 0 := by simp [h0]
  rw [← toLin_mul, inv_mul_cancel_of_ne_zero hL, toLin_one, LinearMap.id_apply] at h1
  exact h1

theorem pauliEquiv_ne_zero_iff {n : ℕ} {ψ φ : QubitHilbert (Fin n)} (h : PauliEquiv ψ φ) :
    ψ ≠ 0 ↔ φ ≠ 0 :=
  ⟨fun hψ ↦ let ⟨_, hL, hEq⟩ := h; hEq ▸ toLin_ne_zero_of_ne_zero hL hψ,
   fun hφ ↦ let ⟨_, hL, hEq⟩ := pauliEquiv_symm h; hEq ▸ toLin_ne_zero_of_ne_zero hL hφ⟩

/-- If a Pauli-LIM `L` stabilizes a nonzero vector `ψ`, then `L.scalar ∈ {1, -1}`
(`main.tex` lines 714 and 1004). -/
theorem scalar_eq_one_or_neg_one_of_toLin_eq_self {n : ℕ} {L : PauliLim n}
    {ψ : QubitHilbert (Fin n)} (hψ : ψ ≠ 0) (hfix : L.toLin ψ = ψ) :
    L.scalar = 1 ∨ L.scalar = -1 := by
  have hsq : L.toLin (L.toLin ψ) = ψ := by rw [hfix, hfix]
  have hmul : (L.scalar * L.scalar) • ψ = ψ := by
    have hcomp : L.word.toPauliOp.toLin (L.word.toPauliOp.toLin ψ) = ψ := by
      change (L.word.toPauliOp.toLin ∘ₗ L.word.toPauliOp.toLin) ψ = ψ
      rw [← PauliOp.toLin_mul, PauliWord.toPauliOp_mul_self, PauliOp.toLin_one, LinearMap.id_apply]
    calc (L.scalar * L.scalar) • ψ
        = (L.scalar * L.scalar) • L.word.toPauliOp.toLin (L.word.toPauliOp.toLin ψ) := by
          rw [hcomp]
      _ = L.toLin (L.toLin ψ) := by simp [toLin, smul_smul]
      _ = ψ := hsq
  have hsc : L.scalar * L.scalar = 1 := by
    have hsub : (L.scalar * L.scalar - 1) • ψ = 0 := by
      rw [sub_smul, one_smul, hmul, sub_self]
    rcases smul_eq_zero.mp hsub with h | h
    · exact sub_eq_zero.mp h
    · exact (hψ h).elim
  exact sq_eq_one_iff.mp (by simpa [sq] using hsc)

theorem norm_scalar_eq_one_of_toLin_eq_self {n : ℕ} {L : PauliLim n}
    {ψ : QubitHilbert (Fin n)} (hψ : ψ ≠ 0) (hfix : L.toLin ψ = ψ) :
    ‖L.scalar‖ = 1 := by
  rcases scalar_eq_one_or_neg_one_of_toLin_eq_self hψ hfix with h | h <;> simp [h]

end PauliLim

/-! ### 5. Stabilizer group of a nonzero $n$-qubit state -/

private lemma toLin_negOne_eq {n : ℕ} :
    (PauliOp.negOne (ι := Fin n)).toLin = (-1 : ℂ) • LinearMap.id := by
  rw [PauliOp.toLin_def, PauliOp.toMatrix_negOne, ← neg_one_smul ℂ (1 : Matrix _ _ ℂ), map_smul,
    ← PauliOp.toMatrix_one (ι := Fin n), ← PauliOp.toLin_def, PauliOp.toLin_one]

/-- Any `PauliOp` fixing a nonzero state `ψ` automatically has `localPhase ∈ {0, 2}` (real sign
$\pm 1$) and satisfies `P * P = 1`. -/
theorem isSignedWord_of_toLin_eq_self {n : ℕ} {P : PauliOp (Fin n)} {ψ : QubitHilbert (Fin n)}
    (hψ : ψ ≠ 0) (hfix : P.toLin ψ = ψ) : PauliWord.IsSignedWord P := by
  have hL : (PauliLim.ofPauliOp P).toLin ψ = ψ := by simpa [PauliLim.toLin_ofPauliOp] using hfix
  have hsc := PauliLim.scalar_eq_one_or_neg_one_of_toLin_eq_self hψ hL
  change Complex.I ^ (PauliWord.localPhase P).val = 1 ∨
    Complex.I ^ (PauliWord.localPhase P).val = -1 at hsc
  rw [PauliWord.IsSignedWord]
  rcases zmod4_cases (PauliWord.localPhase P) with h | h | h | h
  · exact Or.inl h
  · exfalso; rw [h] at hsc
    have hv : (1 : ZMod 4).val = 1 := rfl
    rw [hv, pow_one] at hsc
    rcases hsc with h1 | h1
    · have him := congrArg Complex.im h1; simp at him
    · have him := congrArg Complex.im h1; simp at him
  · exact Or.inr h
  · exfalso; rw [h] at hsc
    have hv : (3 : ZMod 4).val = 3 := rfl
    rw [hv] at hsc
    have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq, pow_one, neg_one_mul]
    rw [hI3] at hsc
    rcases hsc with h1 | h1
    · have him := congrArg Complex.im h1; simp at him
    · have him := congrArg Complex.im h1; simp at him

private lemma pauliOp_anticomm {n : ℕ} {P Q : PauliOp (Fin n)}
    (h1 : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 1) :
    P * Q = PauliOp.negOne * (Q * P) := by
  ext q
  · simp only [PauliOp.phase_mul, PauliOp.phase_negOne, PauliOp.zVec_negOne, Pi.zero_apply,
      zero_mul, sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
    have hdiff : ((∑ q : Fin n, P.zVec q * Q.xVec q).val : ZMod 4) * 2 =
        2 + ((∑ q : Fin n, Q.zVec q * P.xVec q).val : ZMod 4) * 2 := by
      have hsum :
          (∑ q : Fin n, P.zVec q * Q.xVec q) + (∑ q : Fin n, Q.zVec q * P.xVec q) = 1 := by
        rw [← Finset.sum_add_distrib]
        rw [PauliOp.symplecticInner_def] at h1
        simpa [add_comm, mul_comm] using h1
      have hcas : ∀ a b : ZMod 2, a + b = 1 →
          (a.val : ZMod 4) * 2 = 2 + (b.val : ZMod 4) * 2 := by decide
      exact hcas _ _ hsum
    linear_combination hdiff
  · simp [add_comm]
  · simp [add_comm]

/-- Any two Pauli operators fixing a nonzero state `ψ` commute (`main.tex` line 337). -/
theorem commute_of_toLin_eq_self {n : ℕ} {P Q : PauliOp (Fin n)} {ψ : QubitHilbert (Fin n)}
    (hψ : ψ ≠ 0) (hP : P.toLin ψ = ψ) (hQ : Q.toLin ψ = ψ) : Commute P Q := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero]
  by_contra hne
  have hanti : P * Q = PauliOp.negOne * (Q * P) :=
    pauliOp_anticomm ((zmod2_eq_zero_or_one _).mp hne)
  have hPQ : (P * Q).toLin ψ = ψ := by rw [PauliOp.toLin_mul, LinearMap.comp_apply, hQ, hP]
  have hQP : (Q * P).toLin ψ = ψ := by rw [PauliOp.toLin_mul, LinearMap.comp_apply, hP, hQ]
  rw [hanti, PauliOp.toLin_mul, LinearMap.comp_apply, hQP, toLin_negOne_eq,
    LinearMap.smul_apply, LinearMap.id_apply, neg_one_smul] at hPQ
  have h2 : (2 : ℂ) • ψ = 0 := by
    have : ψ + ψ = 0 := by
      calc ψ + ψ = -ψ + ψ := by rw [hPQ]
        _ = 0 := neg_add_cancel ψ
    simpa [two_smul] using this
  rcases smul_eq_zero.mp h2 with h0 | h0
  · norm_num at h0
  · exact hψ h0

/-- The stabilizer subgroup $\mathrm{Stab}(\lvert\psi\rangle)$ of an $n$-qubit state `ψ`
(`main.tex` Section 2.1, line 337). For nonzero `ψ`, every element is automatically a signed
Pauli word ($\pm P$, `isSignedWord_of_toLin_eq_self`). -/
def stateStabilizer {n : ℕ} (ψ : QubitHilbert (Fin n)) : Subgroup (PauliOp (Fin n)) where
  carrier := {P : PauliOp (Fin n) | P.toLin ψ = ψ}
  mul_mem' {P Q} hP hQ := by
    rw [Set.mem_ofPred_eq] at hP hQ ⊢
    rw [PauliOp.toLin_mul, LinearMap.comp_apply, hQ, hP]
  one_mem' := by simp
  inv_mem' {P} hP := by
    rw [Set.mem_ofPred_eq] at hP ⊢
    calc P⁻¹.toLin ψ = P⁻¹.toLin (P.toLin ψ) := by rw [hP]
      _ = (P⁻¹ * P).toLin ψ := by rw [PauliOp.toLin_mul, LinearMap.comp_apply]
      _ = ψ := by rw [inv_mul_cancel, PauliOp.toLin_one, LinearMap.id_apply]

@[simp] theorem mem_stateStabilizer_iff {n : ℕ} {ψ : QubitHilbert (Fin n)} {P : PauliOp (Fin n)} :
    P ∈ stateStabilizer ψ ↔ P.toLin ψ = ψ := Iff.rfl

/-- For any nonzero state `ψ`, `stateStabilizer ψ` is a canonical `StabilizerCode (Fin n)` from
`PaperLib.InformationTheory.Coding.StabilizerCode.Defs` (abelian, excluding `-I`). -/
def stateStabilizerCode {n : ℕ} (ψ : QubitHilbert (Fin n)) (hψ : ψ ≠ 0) :
    StabilizerCode (Fin n) where
  stabilizer := stateStabilizer ψ
  comm_stabilizer _ _ hP hQ := commute_of_toLin_eq_self hψ hP hQ
  negOne_notMem h := by
    change (PauliOp.negOne (ι := Fin n)).toLin ψ = ψ at h
    rw [toLin_negOne_eq, LinearMap.smul_apply, LinearMap.id_apply, neg_one_smul] at h
    have h2 : (2 : ℂ) • ψ = 0 := by
      have : ψ + ψ = 0 := by calc ψ + ψ = -ψ + ψ := by rw [h]
        _ = 0 := neg_add_cancel ψ
      simpa [two_smul] using this
    rcases smul_eq_zero.mp h2 with h0 | h0
    · norm_num at h0
    · exact hψ h0

@[simp] theorem stateStabilizerCode_stabilizer {n : ℕ} (ψ : QubitHilbert (Fin n)) (hψ : ψ ≠ 0) :
    (stateStabilizerCode ψ hψ).stabilizer = stateStabilizer ψ := by rfl

/-- Any Pauli-LIM stabilizing a nonzero state `ψ` lies in `stateStabilizer ψ` (as a `PauliOp`). -/
theorem exists_mem_stateStabilizer_of_pauliLim_fix {n : ℕ} {L : PauliLim n}
    {ψ : QubitHilbert (Fin n)} (hψ : ψ ≠ 0) (hfix : L.toLin ψ = ψ) :
    ∃ g ∈ stateStabilizer ψ, PauliLim.ofPauliOp g = L := by
  rcases PauliLim.scalar_eq_one_or_neg_one_of_toLin_eq_self hψ hfix with h1 | h1
  · refine ⟨L.word.toPauliOp, ?_, ?_⟩
    · rw [mem_stateStabilizer_iff]; simpa [PauliLim.toLin, h1] using hfix
    · ext <;> simp [PauliLim.ofPauliOp, h1]
  · refine ⟨PauliOp.negOne * L.word.toPauliOp, ?_, ?_⟩
    · rw [mem_stateStabilizer_iff, PauliOp.toLin_mul, LinearMap.comp_apply, toLin_negOne_eq]
      simpa [PauliLim.toLin, h1] using hfix
    · rw [PauliLim.ofPauliOp_mul]
      ext q
      · change Complex.I ^ (PauliWord.localPhase (PauliOp.negOne (ι := Fin n))).val *
            Complex.I ^ (PauliWord.localPhase L.word.toPauliOp).val *
            Complex.I ^ (PauliWord.localPhase ((PauliWord.ofPauliOp PauliOp.negOne).toPauliOp *
              (PauliWord.ofPauliOp L.word.toPauliOp).toPauliOp)).val = L.scalar
        have hv2 : (2 : ZMod 4).val = 2 := rfl
        simp [hv2, Complex.I_sq, h1]
      · simp [PauliLim.ofPauliOp]
      · simp [PauliLim.ofPauliOp]

/-! ### 6. Shannon decomposition and single-qubit tensor prefixes -/

/-- Branch-0 embedding $\lvert 0 \rangle \otimes \lvert \psi_0 \rangle$ in
`QubitHilbert (Fin (n + 1))`. -/
def ket0Tensor {n : ℕ} (ψ₀ : QubitHilbert (Fin n)) : QubitHilbert (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1) → ZMod 2) ℂ).symm fun x ↦
    if x 0 = 0 then ψ₀ (Fin.tail x) else 0

/-- Branch-1 embedding $\lvert 1 \rangle \otimes \lvert \psi_1 \rangle$ in
`QubitHilbert (Fin (n + 1))`. -/
def ket1Tensor {n : ℕ} (ψ₁ : QubitHilbert (Fin n)) : QubitHilbert (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1) → ZMod 2) ℂ).symm fun x ↦
    if x 0 = 1 then ψ₁ (Fin.tail x) else 0

/-- Shannon decomposition $\lvert 0\rangle \otimes \lvert \psi_0\rangle +
\lvert 1\rangle \otimes \lvert \psi_1\rangle$ (`main.tex` Section 2.1, line 307). -/
def shannonVec {n : ℕ} (ψ₀ ψ₁ : QubitHilbert (Fin n)) : QubitHilbert (Fin (n + 1)) :=
  ket0Tensor ψ₀ + ket1Tensor ψ₁

/-- Low ($0$-branch) subvector of an $(n+1)$-qubit state. -/
def lowBranch {n : ℕ} (ψ : QubitHilbert (Fin (n + 1))) : QubitHilbert (Fin n) :=
  (EuclideanSpace.equiv (Fin n → ZMod 2) ℂ).symm fun y ↦ ψ (Fin.cons 0 y)

/-- High ($1$-branch) subvector of an $(n+1)$-qubit state. -/
def highBranch {n : ℕ} (ψ : QubitHilbert (Fin (n + 1))) : QubitHilbert (Fin n) :=
  (EuclideanSpace.equiv (Fin n → ZMod 2) ℂ).symm fun y ↦ ψ (Fin.cons 1 y)

@[simp] theorem shannonVec_apply_cons_zero {n : ℕ} (ψ₀ ψ₁ : QubitHilbert (Fin n))
    (y : Fin n → ZMod 2) : shannonVec ψ₀ ψ₁ (Fin.cons 0 y) = ψ₀ y := by
  simp [shannonVec, ket0Tensor, ket1Tensor]

@[simp] theorem shannonVec_apply_cons_one {n : ℕ} (ψ₀ ψ₁ : QubitHilbert (Fin n))
    (y : Fin n → ZMod 2) : shannonVec ψ₀ ψ₁ (Fin.cons 1 y) = ψ₁ y := by
  simp [shannonVec, ket0Tensor, ket1Tensor]

@[simp] theorem lowBranch_shannonVec {n : ℕ} (ψ₀ ψ₁ : QubitHilbert (Fin n)) :
    lowBranch (shannonVec ψ₀ ψ₁) = ψ₀ := by
  ext y; simp [lowBranch]

@[simp] theorem highBranch_shannonVec {n : ℕ} (ψ₀ ψ₁ : QubitHilbert (Fin n)) :
    highBranch (shannonVec ψ₀ ψ₁) = ψ₁ := by
  ext y; simp [highBranch]

/-- Every $(n+1)$-qubit state decomposes as `shannonVec (lowBranch ψ) (highBranch ψ)`. -/
theorem shannon_decomp {n : ℕ} (ψ : QubitHilbert (Fin (n + 1))) :
    ψ = shannonVec (lowBranch ψ) (highBranch ψ) := by
  ext x
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rcases zmod2_cases (x 0) with h0 | h1
  · rw [← hcons, h0, shannonVec_apply_cons_zero]; simp [lowBranch]
  · rw [← hcons, h1, shannonVec_apply_cons_one]; simp [highBranch]

theorem shannonVec_inj {n : ℕ} {ψ₀ ψ₁ φ₀ φ₁ : QubitHilbert (Fin n)}
    (h : shannonVec ψ₀ ψ₁ = shannonVec φ₀ φ₁) : ψ₀ = φ₀ ∧ ψ₁ = φ₁ :=
  ⟨by simpa using congrArg lowBranch h, by simpa using congrArg highBranch h⟩

theorem shannonVec_ne_zero_iff {n : ℕ} (ψ₀ ψ₁ : QubitHilbert (Fin n)) :
    shannonVec ψ₀ ψ₁ ≠ 0 ↔ ψ₀ ≠ 0 ∨ ψ₁ ≠ 0 := by
  have h0 : (0 : QubitHilbert (Fin (n + 1))) = shannonVec 0 0 := by
    ext x
    have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    rcases zmod2_cases (x 0) with hx | hx <;> rw [← hcons, hx] <;> simp
  constructor
  · intro hne; by_contra hall; push Not at hall; exact hne (by rw [hall.1, hall.2, ← h0])
  · intro hor heq; rw [h0] at heq
    rcases shannonVec_inj heq with ⟨rfl, rfl⟩
    exact hor.elim (fun h ↦ h rfl) (fun h ↦ h rfl)

/-- Tensor-prefix a single-qubit Pauli `(x₁, z₁)` (with no extra phase beyond `Y = iXZ`) onto an
$n$-qubit `PauliOp`. -/
def consPauliOp {n : ℕ} (x₁ z₁ : ZMod 2) (P : PauliOp (Fin n)) : PauliOp (Fin (n + 1)) :=
  ⟨P.phase + ((x₁ * z₁).val : ZMod 4), Fin.cons x₁ P.xVec, Fin.cons z₁ P.zVec⟩

@[simp] theorem consPauliOp_xVec {n : ℕ} (x₁ z₁ : ZMod 2) (P : PauliOp (Fin n)) :
    (consPauliOp x₁ z₁ P).xVec = Fin.cons x₁ P.xVec := by rfl

@[simp] theorem consPauliOp_zVec {n : ℕ} (x₁ z₁ : ZMod 2) (P : PauliOp (Fin n)) :
    (consPauliOp x₁ z₁ P).zVec = Fin.cons z₁ P.zVec := by rfl

@[simp] theorem consPauliOp_phase {n : ℕ} (x₁ z₁ : ZMod 2) (P : PauliOp (Fin n)) :
    (consPauliOp x₁ z₁ P).phase = P.phase + ((x₁ * z₁).val : ZMod 4) := by rfl

@[simp] theorem ofPauliOp_consPauliOp {n : ℕ} (x₁ z₁ : ZMod 2) (P : PauliOp (Fin n)) :
    PauliWord.ofPauliOp (consPauliOp x₁ z₁ P) = PauliWord.cons x₁ z₁ (PauliWord.ofPauliOp P) := by
  ext q <;> rfl

@[simp] theorem localPhase_consPauliOp {n : ℕ} (x₁ z₁ : ZMod 2) (P : PauliOp (Fin n)) :
    PauliWord.localPhase (consPauliOp x₁ z₁ P) = PauliWord.localPhase P := by
  simp only [PauliWord.localPhase, consPauliOp_phase, consPauliOp_xVec, consPauliOp_zVec,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

@[simp] theorem consPauliOp_word {n : ℕ} (x₁ z₁ : ZMod 2) (P : PauliWord n) :
    consPauliOp x₁ z₁ P.toPauliOp = (PauliWord.cons x₁ z₁ P).toPauliOp := by
  cases P
  ext q
  · simp only [consPauliOp_phase, PauliWord.toPauliOp_phase, PauliWord.cons,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  · simp [PauliWord.cons]
  · simp [PauliWord.cons]

/-- Tensor-prefix a single-qubit Pauli `(x₁, z₁)` onto a `PauliLim n`. -/
def consPauliLim {n : ℕ} (x₁ z₁ : ZMod 2) (L : PauliLim n) : PauliLim (n + 1) :=
  ⟨L.scalar, PauliWord.cons x₁ z₁ L.word⟩

@[simp] theorem consPauliLim_scalar {n : ℕ} (x₁ z₁ : ZMod 2) (L : PauliLim n) :
    (consPauliLim x₁ z₁ L).scalar = L.scalar := by rfl

@[simp] theorem consPauliLim_word {n : ℕ} (x₁ z₁ : ZMod 2) (L : PauliLim n) :
    (consPauliLim x₁ z₁ L).word = PauliWord.cons x₁ z₁ L.word := by rfl

private lemma toLin_apply_eq_sum {n : ℕ} (P : PauliOp (Fin n)) (ψ : QubitHilbert (Fin n))
    (u : Fin n → ZMod 2) :
    P.toLin ψ u = (Complex.I ^ P.phase.val) *
      (∏ q : Fin n, (-1 : ℂ) ^ (P.zVec q * (u + P.xVec) q).val) * ψ (u + P.xVec) := by
  rw [PauliOp.toLin_def]
  change (Matrix.mulVec P.toMatrix ψ.ofLp) u = _
  rw [Matrix.mulVec, dotProduct]
  have hsingle : (∑ v : Fin n → ZMod 2, P.toMatrix u v * ψ.ofLp v) =
      P.toMatrix u (u + P.xVec) * ψ.ofLp (u + P.xVec) := by
    refine Finset.sum_eq_single (u + P.xVec) (fun v _ hv ↦ ?_) (fun h ↦ (h (mem_univ _)).elim)
    have hne : u ≠ v + P.xVec := by
      intro heq; apply hv; ext q
      have hq := congrFun heq q
      simp only [Pi.add_apply] at hq ⊢
      rw [hq, add_assoc, zmod2_add_self, add_zero]
    simp [PauliOp.toMatrix_apply, hne]
  rw [hsingle, PauliOp.toMatrix_apply]
  have hu : u = u + P.xVec + P.xVec := by ext q; simp [add_assoc, zmod2_add_self]
  rw [ite_eq_left_iff.mpr fun hne ↦ (hne hu).elim]

/-- Action of `I ⊗ P` on a Shannon-decomposed vector. -/
theorem consPauliOp_I_toLin_shannon {n : ℕ} (P : PauliOp (Fin n))
    (ψ₀ ψ₁ : QubitHilbert (Fin n)) :
    (consPauliOp 0 0 P).toLin (shannonVec ψ₀ ψ₁) = shannonVec (P.toLin ψ₀) (P.toLin ψ₁) := by
  ext x
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rw [← hcons, toLin_apply_eq_sum]
  rcases zmod2_cases (x 0) with hx | hx
  · rw [hx, shannonVec_apply_cons_zero, toLin_apply_eq_sum]
    rw [consPauliOp_xVec, fin_cons_add, add_zero, shannonVec_apply_cons_zero, Fin.prod_univ_succ]
    simp [consPauliOp_phase, consPauliOp_zVec]
  · rw [hx, shannonVec_apply_cons_one, toLin_apply_eq_sum]
    rw [consPauliOp_xVec, fin_cons_add, add_zero, shannonVec_apply_cons_one, Fin.prod_univ_succ]
    simp [consPauliOp_phase, consPauliOp_zVec]

/-- Action of `Z ⊗ P` on a Shannon-decomposed vector. -/
theorem consPauliOp_Z_toLin_shannon {n : ℕ} (P : PauliOp (Fin n))
    (ψ₀ ψ₁ : QubitHilbert (Fin n)) :
    (consPauliOp 0 1 P).toLin (shannonVec ψ₀ ψ₁) = shannonVec (P.toLin ψ₀) (-(P.toLin ψ₁)) := by
  ext x
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rw [← hcons, toLin_apply_eq_sum]
  rcases zmod2_cases (x 0) with hx | hx
  · rw [hx, shannonVec_apply_cons_zero, toLin_apply_eq_sum]
    rw [consPauliOp_xVec, fin_cons_add, add_zero, shannonVec_apply_cons_zero, Fin.prod_univ_succ]
    simp [consPauliOp_phase, consPauliOp_zVec]
  · rw [hx, shannonVec_apply_cons_one, PiLp.neg_apply, toLin_apply_eq_sum]
    rw [consPauliOp_xVec, fin_cons_add, add_zero, shannonVec_apply_cons_one, Fin.prod_univ_succ]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp [consPauliOp_phase, consPauliOp_zVec, hv1]

/-- Action of `X ⊗ P` on a Shannon-decomposed vector. -/
theorem consPauliOp_X_toLin_shannon {n : ℕ} (P : PauliOp (Fin n))
    (ψ₀ ψ₁ : QubitHilbert (Fin n)) :
    (consPauliOp 1 0 P).toLin (shannonVec ψ₀ ψ₁) = shannonVec (P.toLin ψ₁) (P.toLin ψ₀) := by
  ext x
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rw [← hcons, toLin_apply_eq_sum]
  rcases zmod2_cases (x 0) with hx | hx
  · rw [hx, shannonVec_apply_cons_zero, toLin_apply_eq_sum]
    rw [consPauliOp_xVec, fin_cons_add, zero_add, shannonVec_apply_cons_one, Fin.prod_univ_succ]
    simp [consPauliOp_phase, consPauliOp_zVec]
  · rw [hx, shannonVec_apply_cons_one, toLin_apply_eq_sum]
    rw [consPauliOp_xVec, fin_cons_add, zmod2_add_self, shannonVec_apply_cons_zero,
      Fin.prod_univ_succ]
    simp [consPauliOp_phase, consPauliOp_zVec]

private lemma I_pow_zmod4_add_one (α : ZMod 4) :
    (Complex.I : ℂ) ^ (α + 1).val = Complex.I ^ α.val * Complex.I := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h2 : (2 : ZMod 4).val = 2 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have h11 : ((1 : ZMod 4) + 1).val = 2 := by decide
  have h21 : ((2 : ZMod 4) + 1).val = 3 := by decide
  have h31 : ((3 : ZMod 4) + 1).val = 0 := by decide
  rcases zmod4_cases α with rfl | rfl | rfl | rfl
  · simp [h1]
  · rw [h11, h1, pow_one, Complex.I_sq, Complex.I_mul_I]
  · rw [h21, h2, Complex.I_sq, show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq, pow_one]
  · rw [h31, h3, pow_zero, show (3 : ℕ) = 2 + 1 by rfl, pow_add, Complex.I_sq, pow_one,
      neg_one_mul, neg_mul, Complex.I_mul_I, neg_neg]

/-- Action of `Y ⊗ P` on a Shannon-decomposed vector:
`(Y ⊗ P)(|0⟩ ⊗ ψ₀ + |1⟩ ⊗ ψ₁) = |0⟩ ⊗ (-i P ψ₁) + |1⟩ ⊗ (i P ψ₀)`. -/
theorem consPauliOp_Y_toLin_shannon {n : ℕ} (P : PauliOp (Fin n))
    (ψ₀ ψ₁ : QubitHilbert (Fin n)) :
    (consPauliOp 1 1 P).toLin (shannonVec ψ₀ ψ₁) =
      shannonVec ((-Complex.I) • P.toLin ψ₁) (Complex.I • P.toLin ψ₀) := by
  ext x
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rw [← hcons, toLin_apply_eq_sum]
  rcases zmod2_cases (x 0) with hx | hx
  · rw [hx, shannonVec_apply_cons_zero, PiLp.smul_apply, smul_eq_mul, toLin_apply_eq_sum]
    rw [consPauliOp_xVec, fin_cons_add, zero_add, shannonVec_apply_cons_one, Fin.prod_univ_succ]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp only [consPauliOp_phase, consPauliOp_zVec, mul_one, hv1, Nat.cast_one,
      I_pow_zmod4_add_one, Fin.cons_zero, Fin.cons_succ, pow_one]
    ring
  · rw [hx, shannonVec_apply_cons_one, PiLp.smul_apply, smul_eq_mul, toLin_apply_eq_sum]
    rw [consPauliOp_xVec, fin_cons_add, zmod2_add_self, shannonVec_apply_cons_zero,
      Fin.prod_univ_succ]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    simp only [consPauliOp_phase, consPauliOp_zVec, mul_one, hv1, Nat.cast_one,
      I_pow_zmod4_add_one, Fin.cons_zero, Fin.cons_succ, mul_zero, ZMod.val_zero, pow_zero,
      one_mul]
    ring

/-- Action of `consPauliLim` with $I, Z, X, Y$ on a Shannon-decomposed vector. -/
theorem consPauliLim_I_toLin_shannon {n : ℕ} (L : PauliLim n) (ψ₀ ψ₁ : QubitHilbert (Fin n)) :
    (consPauliLim 0 0 L).toLin (shannonVec ψ₀ ψ₁) = shannonVec (L.toLin ψ₀) (L.toLin ψ₁) := by
  simp only [consPauliLim, PauliLim.toLin, ← consPauliOp_word, LinearMap.smul_apply,
    consPauliOp_I_toLin_shannon]
  ext x
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rcases zmod2_cases (x 0) with hx | hx <;> rw [← hcons, hx] <;> simp

theorem consPauliLim_Z_toLin_shannon {n : ℕ} (L : PauliLim n) (ψ₀ ψ₁ : QubitHilbert (Fin n)) :
    (consPauliLim 0 1 L).toLin (shannonVec ψ₀ ψ₁) = shannonVec (L.toLin ψ₀) (-(L.toLin ψ₁)) := by
  simp only [consPauliLim, PauliLim.toLin, ← consPauliOp_word, LinearMap.smul_apply,
    consPauliOp_Z_toLin_shannon]
  ext x
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rcases zmod2_cases (x 0) with hx | hx <;> rw [← hcons, hx] <;> simp

theorem consPauliLim_X_toLin_shannon {n : ℕ} (L : PauliLim n) (ψ₀ ψ₁ : QubitHilbert (Fin n)) :
    (consPauliLim 1 0 L).toLin (shannonVec ψ₀ ψ₁) = shannonVec (L.toLin ψ₁) (L.toLin ψ₀) := by
  simp only [consPauliLim, PauliLim.toLin, ← consPauliOp_word, LinearMap.smul_apply,
    consPauliOp_X_toLin_shannon]
  ext x
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rcases zmod2_cases (x 0) with hx | hx <;> rw [← hcons, hx] <;> simp

theorem consPauliLim_Y_toLin_shannon {n : ℕ} (L : PauliLim n) (ψ₀ ψ₁ : QubitHilbert (Fin n)) :
    (consPauliLim 1 1 L).toLin (shannonVec ψ₀ ψ₁) =
      shannonVec ((-Complex.I) • L.toLin ψ₁) (Complex.I • L.toLin ψ₀) := by
  simp only [consPauliLim, PauliLim.toLin, ← consPauliOp_word, LinearMap.smul_apply,
    consPauliOp_Y_toLin_shannon]
  ext x
  have hcons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  rcases zmod2_cases (x 0) with hx | hx
  · rw [← hcons, hx]; simp; ring
  · rw [← hcons, hx]; simp; ring

/-- Decompose any $(n+1)$-qubit `PauliLim` into its top-qubit `(x₁, z₁)` and tail `PauliLim n`. -/
theorem pauliLim_eq_cons {n : ℕ} (L : PauliLim (n + 1)) :
    L = consPauliLim (L.word.xVec 0) (L.word.zVec 0)
      ⟨L.scalar, ⟨Fin.tail L.word.xVec, Fin.tail L.word.zVec⟩⟩ := by
  ext q
  · rfl
  · exact (congrFun (Fin.cons_self_tail L.word.xVec) q).symm
  · exact (congrFun (Fin.cons_self_tail L.word.zVec) q).symm

/-- Decompose any $(n+1)$-qubit `PauliOp` into `consPauliOp` of its top qubit and tail `PauliOp`. -/
theorem pauliOp_eq_cons {n : ℕ} (P : PauliOp (Fin (n + 1))) :
    P = consPauliOp (P.xVec 0) (P.zVec 0)
      ⟨P.phase - ((P.xVec 0 * P.zVec 0).val : ZMod 4), Fin.tail P.xVec, Fin.tail P.zVec⟩ := by
  ext q
  · simp [consPauliOp_phase]
  · exact (congrFun (Fin.cons_self_tail P.xVec) q).symm
  · exact (congrFun (Fin.cons_self_tail P.zVec) q).symm

/-! ### 7. Commutation sign $\sigma(P, Q) \in \{+1, -1\}$ and single-qubit gate identities -/

/-- Commutation sign $\sigma(P, Q) \in \{1, -1\}$ (`main.tex` line 665): `1` if `P` and `Q` commute,
`-1` if they anticommute. -/
def commSign {n : ℕ} (P Q : PauliOp (Fin n)) : ℂ :=
  if PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0 then 1 else -1

/-- Boolean commutation bit (`false` = commute, `true` = anticommute). -/
def commBit {n : ℕ} (P Q : PauliOp (Fin n)) : Bool :=
  decide (PauliOp.symplecticInner P.symplecticVec Q.symplecticVec ≠ 0)

theorem commSign_eq_ite {n : ℕ} (P Q : PauliOp (Fin n)) :
    commSign P Q = if PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0 then 1 else -1 :=
  by rfl

theorem commBit_eq_decide {n : ℕ} (P Q : PauliOp (Fin n)) :
    commBit P Q = decide (PauliOp.symplecticInner P.symplecticVec Q.symplecticVec ≠ 0) := by rfl

@[simp] theorem commBit_one_left {n : ℕ} (Q : PauliOp (Fin n)) :
    commBit (1 : PauliOp (Fin n)) Q = false := by
  simp [commBit, PauliOp.symplecticInner_def]

theorem commBit_mul_left {n : ℕ} (P₁ P₂ Q : PauliOp (Fin n)) :
    commBit (P₁ * P₂) Q = xor (commBit P₁ Q) (commBit P₂ Q) := by
  have hadd : PauliOp.symplecticInner (P₁ * P₂).symplecticVec Q.symplecticVec =
      PauliOp.symplecticInner P₁.symplecticVec Q.symplecticVec +
        PauliOp.symplecticInner P₂.symplecticVec Q.symplecticVec := by
    rw [PauliOp.symplecticVec_mul, ← PauliOp.symplecticBilin_apply,
      ← PauliOp.symplecticBilin_apply, ← PauliOp.symplecticBilin_apply,
      map_add, LinearMap.add_apply]
  simp only [commBit, hadd]
  rcases zmod2_cases (PauliOp.symplecticInner P₁.symplecticVec Q.symplecticVec) with h1 | h1 <;>
    rcases zmod2_cases (PauliOp.symplecticInner P₂.symplecticVec Q.symplecticVec) with h2 | h2 <;>
    simp [h1, h2, zmod2_add_self]

theorem commSign_eq_one_or_neg_one {n : ℕ} (P Q : PauliOp (Fin n)) :
    commSign P Q = 1 ∨ commSign P Q = -1 := by
  unfold commSign; split_ifs <;> simp

theorem commSign_symm {n : ℕ} (P Q : PauliOp (Fin n)) : commSign P Q = commSign Q P := by
  simp only [commSign, PauliOp.symplecticInner_comm]

theorem commSign_mul_left {n : ℕ} (P₁ P₂ Q : PauliOp (Fin n)) :
    commSign (P₁ * P₂) Q = commSign P₁ Q * commSign P₂ Q := by
  unfold commSign
  have hadd : PauliOp.symplecticInner (P₁ * P₂).symplecticVec Q.symplecticVec =
      PauliOp.symplecticInner P₁.symplecticVec Q.symplecticVec +
        PauliOp.symplecticInner P₂.symplecticVec Q.symplecticVec := by
    rw [PauliOp.symplecticVec_mul, ← PauliOp.symplecticBilin_apply,
      ← PauliOp.symplecticBilin_apply, ← PauliOp.symplecticBilin_apply,
      map_add, LinearMap.add_apply]
  rw [hadd]
  rcases zmod2_cases (PauliOp.symplecticInner P₁.symplecticVec Q.symplecticVec) with h1 | h1 <;>
    rcases zmod2_cases (PauliOp.symplecticInner P₂.symplecticVec Q.symplecticVec) with h2 | h2 <;>
    simp [h1, h2, zmod2_add_self]

/-- Commutation law: `P * Q = (if commSign P Q = 1 then 1 else negOne) * (Q * P)` and in matrices
`P.toMatrix * Q.toMatrix = commSign P Q • (Q.toMatrix * P.toMatrix)`. -/
theorem pauliOp_mul_comm_sign {n : ℕ} (P Q : PauliOp (Fin n)) :
    P * Q = (if PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0 then 1
      else PauliOp.negOne) * (Q * P) := by
  by_cases h : PauliOp.symplecticInner P.symplecticVec Q.symplecticVec = 0
  · simp only [h, ↓reduceIte, one_mul]
    exact (PauliOp.commute_iff_symplecticInner_eq_zero P Q).mpr h
  · simp only [h, ↓reduceIte]
    exact pauliOp_anticomm ((zmod2_eq_zero_or_one _).mp h)

theorem toLin_mul_commSign {n : ℕ} (P Q : PauliOp (Fin n)) :
    (P * Q).toLin = commSign P Q • (Q * P).toLin := by
  rw [pauliOp_mul_comm_sign P Q]
  unfold commSign
  split_ifs
  · simp
  · rw [PauliOp.toLin_mul, toLin_negOne_eq, LinearMap.smul_comp, LinearMap.id_comp]

/-- Single-qubit phase gate $P(\theta) = \mathrm{diag}(1, e^{i\theta})$ (`main.tex` line 320). -/
def phaseGate (θ : ℝ) : Matrix (Fin 1 → ZMod 2) (Fin 1 → ZMod 2) ℂ :=
  Matrix.diagonal fun x ↦ if x 0 = 0 then 1 else Complex.exp (θ * Complex.I)

/-- XP-group specialization at $N = 2$ (`main.tex` line 467): $P(\pi) = Z$, $P(\pi) X = i Y$, and
$X X = I$. -/
theorem xp_group_two_identities :
    phaseGate Real.pi = PauliWord.pZ.toPauliOp.toMatrix ∧
    phaseGate Real.pi * PauliWord.pX.toPauliOp.toMatrix =
      Complex.I • PauliWord.pY.toPauliOp.toMatrix ∧
    PauliWord.pX.toPauliOp.toMatrix * PauliWord.pX.toPauliOp.toMatrix = 1 := by
  have hpi : phaseGate Real.pi = PauliWord.pZ.toPauliOp.toMatrix := by
    ext u v
    have hu : u = fun _ ↦ u 0 := funext fun i ↦ congrArg u (Subsingleton.elim i 0)
    have hv : v = fun _ ↦ v 0 := funext fun i ↦ congrArg v (Subsingleton.elim i 0)
    rw [hu, hv]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod2_cases (u 0) with h0 | h0 <;> rcases zmod2_cases (v 0) with h1 | h1 <;>
      rw [h0, h1]
    · simp only [phaseGate, PauliWord.pZ, PauliWord.single, PauliOp.toMatrix_apply,
        Matrix.diagonal_apply, PauliWord.toPauliOp_xVec, PauliWord.toPauliOp_zVec,
        PauliWord.toPauliOp_phase, univ_unique, Fin.default_eq_zero, Fin.isValue,
        sum_singleton, prod_singleton, mul_zero, ZMod.val_zero, pow_zero, mul_one,
        Complex.exp_pi_mul_I, ↓reduceIte]
      have heq0 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) + (fun _ ↦ 0) = fun _ ↦ 0 := by decide
      rw [heq0]; simp
    · simp only [phaseGate, PauliWord.pZ, PauliWord.single, PauliOp.toMatrix_apply,
        Matrix.diagonal_apply, PauliWord.toPauliOp_xVec]
      have hne : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ fun _ ↦ (1 : ZMod 2) := by decide
      have hne2 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) ≠ (fun _ ↦ (1 : ZMod 2)) + fun _ ↦ 0 := by decide
      simp [hne, hne2]
    · simp only [phaseGate, PauliWord.pZ, PauliWord.single, PauliOp.toMatrix_apply,
        Matrix.diagonal_apply, PauliWord.toPauliOp_xVec]
      have hne : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≠ fun _ ↦ (0 : ZMod 2) := by decide
      have hne2 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) ≠ (fun _ ↦ (0 : ZMod 2)) + fun _ ↦ 0 := by decide
      simp [hne, hne2]
    · simp only [phaseGate, PauliWord.pZ, PauliWord.single, PauliOp.toMatrix_apply,
        Matrix.diagonal_apply, PauliWord.toPauliOp_xVec, PauliWord.toPauliOp_zVec,
        PauliWord.toPauliOp_phase, univ_unique, Fin.default_eq_zero, Fin.isValue,
        sum_singleton, prod_singleton, ZMod.val_zero, mul_one,
        Complex.exp_pi_mul_I, hv1, pow_one]
      have hne01 : (1 : ZMod 2) ≠ 0 := by decide
      have heq1 : (fun _ : Fin 1 ↦ (1 : ZMod 2)) + (fun _ ↦ 0) = fun _ ↦ 1 := by decide
      rw [heq1]; simp [hne01]
  refine ⟨hpi, ?_, ?_⟩
  · rw [hpi, ← PauliOp.toMatrix_mul]
    have hzx : PauliWord.pZ.toPauliOp * PauliWord.pX.toPauliOp =
        PauliOp.mk 1 0 0 * PauliWord.pY.toPauliOp := by
      ext q
      · simp only [PauliOp.phase_mul, PauliWord.toPauliOp_phase, PauliWord.pZ, PauliWord.pX,
          PauliWord.pY, PauliWord.single, PauliWord.toPauliOp_zVec, PauliWord.toPauliOp_xVec,
          univ_unique, Fin.default_eq_zero, Fin.isValue, sum_singleton, Pi.zero_apply,
          zero_mul, ZMod.val_zero, Nat.cast_zero, mul_zero, add_zero]
        decide
      · simp [PauliWord.pZ, PauliWord.pX, PauliWord.pY, PauliWord.single]
      · simp [PauliWord.pZ, PauliWord.pX, PauliWord.pY, PauliWord.single]
    rw [hzx, PauliOp.toMatrix_mul, PauliWord.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]
    have hv1 : (1 : ZMod 4).val = 1 := rfl
    simp [hv1]
  · rw [← PauliOp.toMatrix_mul, PauliWord.toPauliOp_mul_self, PauliOp.toMatrix_one]

end Papers.arxiv_2606_24789
