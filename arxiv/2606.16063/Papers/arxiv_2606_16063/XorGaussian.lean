module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Contested Cluster
   Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint
   Satisfaction", arXiv:2606.16063, https://arxiv.org/abs/2606.16063. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryGaussian
public import Papers.arxiv_2606_16063.PolyEnum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Executable Polynomial-Time Gauss–Jordan Free-Coordinate Exposer for XORSAT

Formalizes the variable-size XORSAT instance carrier `XorInstance`, its binary encoding
`encodeXor`, the RREF invariant for `PaperLib.Computability.binaryGaussJordanRun`, and the
explicit polynomial-time free-coordinate selector extractor `xorFreeCols` and affine decoder
`xorDecoderRaw` (`main.tex:385-393`).
-/

public section

namespace Papers.arxiv_2606_16063

open _root_.Computability
open PaperLib.Computability

section XorInstanceCarrier

/-- Variable-size XORSAT linear system `A x = b` over `𝔽₂ = ZMod 2`. -/
structure XorInstance where
  /-- Number of Boolean variables. -/
  numVars : ℕ
  /-- Number of parity equations. -/
  numEqs : ℕ
  /-- Parity coefficient matrix entries (`true ↔ 1`, `false ↔ 0`). -/
  coeff : Fin numEqs → Fin numVars → Bool
  /-- Right-hand side parity vector entries (`true ↔ 1`, `false ↔ 0`). -/
  rhs : Fin numEqs → Bool

@[ext]
theorem XorInstance.ext {s₁ s₂ : XorInstance}
    (hv : s₁.numVars = s₂.numVars) (he : s₁.numEqs = s₂.numEqs)
    (hc : HEq s₁.coeff s₂.coeff) (hr : HEq s₁.rhs s₂.rhs) : s₁ = s₂ := by
  cases s₁; cases s₂
  simp only at hv he hc hr
  subst hv; subst he; cases hc; cases hr; rfl

/-- Totalized coefficient lookup on `XorInstance` (`false` out of bounds). -/
def XorInstance.coeffAt (sys : XorInstance) (r c : ℕ) : Bool :=
  if h : r < sys.numEqs ∧ c < sys.numVars then sys.coeff ⟨r, h.1⟩ ⟨c, h.2⟩ else false

/-- Totalized right-hand side lookup on `XorInstance` (`false` out of bounds). -/
def XorInstance.rhsAt (sys : XorInstance) (r : ℕ) : Bool :=
  if h : r < sys.numEqs then sys.rhs ⟨r, h⟩ else false

/-- Binary encoding of `sys : XorInstance`: `numEqs` and `numVars` in unary followed by the
row-major augmented matrix `[A | rhs]`. -/
def encodeXor (sys : XorInstance) : List Bool :=
  encodeUnaryBool sys.numEqs ++ encodeUnaryBool sys.numVars ++
    (List.finRange sys.numEqs).flatMap fun r ↦
      (List.finRange sys.numVars).map (fun c ↦ sys.coeff r c) ++ [sys.rhs r]

private lemma length_xorRow (sys : XorInstance) (r : Fin sys.numEqs) :
    ((List.finRange sys.numVars).map (fun c ↦ sys.coeff r c) ++ [sys.rhs r]).length =
      sys.numVars + 1 := by
  simp

private lemma getElem?_flatMap_const_local {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: as, 0, j, hj => by
    simp only [List.flatMap_cons, List.getElem?_cons_zero, Option.bind_some, Nat.zero_mul,
      Nat.zero_add]
    rw [List.getElem?_append_left (by rw [hf a]; exact hj)]
  | a :: as, k + 1, j, hj => by
    simp only [List.flatMap_cons, List.getElem?_cons_succ]
    have hle : (f a).length ≤ (k + 1) * m + j := by
      rw [hf a, Nat.succ_mul]; omega
    rw [List.getElem?_append_right hle]
    have hidx : (k + 1) * m + j - (f a).length = k * m + j := by
      rw [hf a, Nat.succ_mul]; omega
    rw [hidx]
    exact getElem?_flatMap_const_local hf as k j hj

private lemma length_flatMap_const_local {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) (L : List α) :
    (L.flatMap f).length = L.length * m := by
  induction L with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, hf a, ih, Nat.succ_mul, Nat.add_comm]

theorem length_encodeXor (sys : XorInstance) :
    (encodeXor sys).length =
      (sys.numEqs + 1) + (sys.numVars + 1) + sys.numEqs * (sys.numVars + 1) := by
  simp only [encodeXor, List.length_append, length_encodeUnaryBool,
    length_flatMap_const_local (length_xorRow sys), List.length_finRange, Nat.add_assoc]

private lemma encodeXor_inj_same_dims {nv ne : ℕ}
    {c₁ c₂ : Fin ne → Fin nv → Bool} {r₁ r₂ : Fin ne → Bool}
    (h : ((List.finRange ne).flatMap fun r ↦
          (List.finRange nv).map (fun c ↦ c₁ r c) ++ [r₁ r]) =
        ((List.finRange ne).flatMap fun r ↦
          (List.finRange nv).map (fun c ↦ c₂ r c) ++ [r₂ r])) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  let s₁ : XorInstance := ⟨nv, ne, c₁, r₁⟩
  let s₂ : XorInstance := ⟨nv, ne, c₂, r₂⟩
  constructor
  · funext r c
    have hidx := congrArg (fun L : List Bool ↦ L[r.1 * (nv + 1) + c.1]?) h
    have hL1 := getElem?_flatMap_const_local (length_xorRow s₁) (List.finRange ne) r.1 c.1
      (by dsimp [s₁]; exact Nat.lt_succ_of_lt c.2)
    have hL2 := getElem?_flatMap_const_local (length_xorRow s₂) (List.finRange ne) r.1 c.1
      (by dsimp [s₂]; exact Nat.lt_succ_of_lt c.2)
    have hr : (List.finRange ne)[r.1]? = some r := by simp
    dsimp only [s₁, s₂] at hL1 hL2
    rw [hL1, hL2] at hidx
    simp only [hr, Option.bind_some] at hidx
    rw [List.getElem?_append_left (by simp [c.2]), List.getElem?_append_left (by simp [c.2]),
      List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hidx
    simpa using hidx
  · funext r
    have hidx := congrArg (fun L : List Bool ↦ L[r.1 * (nv + 1) + nv]?) h
    have hL1 := getElem?_flatMap_const_local (length_xorRow s₁) (List.finRange ne) r.1 nv
      (by dsimp [s₁]; exact Nat.lt_succ_self _)
    have hL2 := getElem?_flatMap_const_local (length_xorRow s₂) (List.finRange ne) r.1 nv
      (by dsimp [s₂]; exact Nat.lt_succ_self _)
    have hr : (List.finRange ne)[r.1]? = some r := by simp
    dsimp only [s₁, s₂] at hL1 hL2
    rw [hL1, hL2] at hidx
    simp only [hr, Option.bind_some] at hidx
    rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp)] at hidx
    simpa using hidx

/-- `encodeXor` is injective on `XorInstance`. -/
theorem encodeXor_injective : Function.Injective encodeXor := by
  intro s₁ s₂ h
  rcases s₁ with ⟨nv₁, ne₁, c₁, r₁⟩
  rcases s₂ with ⟨nv₂, ne₂, c₂, r₂⟩
  simp only [encodeXor, List.append_assoc] at h
  obtain ⟨rfl, h1⟩ := encodeUnaryBool_append_inj h
  obtain ⟨rfl, h2⟩ := encodeUnaryBool_append_inj h1
  obtain ⟨rfl, rfl⟩ := encodeXor_inj_same_dims h2
  rfl

private lemma getD_encodeXor_lt_numEqs (sys : XorInstance) {j : ℕ} (hj : j < sys.numEqs) :
    (encodeXor sys).getD j false = true := by
  rw [encodeXor, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp; omega), ← List.getD_eq_getElem?_getD]
  exact getD_encodeUnaryBool_lt hj

private lemma getD_encodeXor_numEqs (sys : XorInstance) :
    (encodeXor sys).getD sys.numEqs false = false := by
  rw [encodeXor, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp), ← List.getD_eq_getElem?_getD]
  exact getD_encodeUnaryBool_eq sys.numEqs

private lemma getD_encodeXor_numVars_lt (sys : XorInstance) {j : ℕ} (hj : j < sys.numVars) :
    (encodeXor sys).getD (sys.numEqs + 1 + j) false = true := by
  rw [encodeXor, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  have hsub : sys.numEqs + 1 + j - (encodeUnaryBool sys.numEqs).length = j := by simp
  rw [hsub, List.getElem?_append_left (by simp; omega), ← List.getD_eq_getElem?_getD]
  exact getD_encodeUnaryBool_lt hj

private lemma getD_encodeXor_numVars_eq (sys : XorInstance) :
    (encodeXor sys).getD (sys.numEqs + 1 + sys.numVars) false = false := by
  rw [encodeXor, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  have hsub : sys.numEqs + 1 + sys.numVars - (encodeUnaryBool sys.numEqs).length = sys.numVars := by
    simp
  rw [hsub, List.getElem?_append_left (by simp), ← List.getD_eq_getElem?_getD]
  exact getD_encodeUnaryBool_eq sys.numVars

private lemma length_filter_lt_range {k m : ℕ} (h : k ≤ m) :
    ((List.range m).filter fun i ↦ decide (i < k)).length = k := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_singleton]
    by_cases hlt : m < k
    · obtain rfl : k = m + 1 := by omega
      rw [decide_eq_true hlt, Bool.cond_true, List.length_singleton,
        List.filter_eq_self.mpr fun i hi ↦
          decide_eq_true (Nat.lt_succ_of_lt (List.mem_range.mp hi)),
        List.length_range]
    · rw [decide_eq_false hlt, Bool.cond_false, List.length_nil, Nat.add_zero]
      by_cases heq : m = k
      · subst heq
        rw [List.filter_eq_self.mpr fun i hi ↦ decide_eq_true (List.mem_range.mp hi),
          List.length_range]
      · exact ih (by omega)

private lemma numEqs_eq_count (sys : XorInstance) :
    sys.numEqs = ((List.range (encodeXor sys).length).filter fun i ↦
      (List.range (i + 1)).all fun j ↦ (encodeXor sys).getD j false).length := by
  have hpred : ∀ i ∈ List.range (encodeXor sys).length,
      ((List.range (i + 1)).all fun j ↦ (encodeXor sys).getD j false) =
        decide (i < sys.numEqs) := by
    intro i _
    by_cases hlt : i < sys.numEqs
    · rw [decide_eq_true hlt, List.all_eq_true]
      intro j hj
      exact getD_encodeXor_lt_numEqs sys
        (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (List.mem_range.mp hj)) hlt)
    · rw [decide_eq_false hlt, Bool.eq_false_iff]
      intro hall
      rw [List.all_eq_true] at hall
      have hfalse := hall sys.numEqs (List.mem_range.mpr (by omega))
      rw [getD_encodeXor_numEqs] at hfalse
      cases hfalse
  rw [List.filter_congr hpred]
  exact (length_filter_lt_range (by rw [length_encodeXor]; omega)).symm

private lemma numVars_eq_count (sys : XorInstance) :
    sys.numVars = ((List.range (encodeXor sys).length).filter fun i ↦
      (List.range (i + 1)).all fun j ↦
        (encodeXor sys).getD (sys.numEqs + 1 + j) false).length := by
  have hpred : ∀ i ∈ List.range (encodeXor sys).length,
      ((List.range (i + 1)).all fun j ↦
        (encodeXor sys).getD (sys.numEqs + 1 + j) false) = decide (i < sys.numVars) := by
    intro i _
    by_cases hlt : i < sys.numVars
    · rw [decide_eq_true hlt, List.all_eq_true]
      intro j hj
      exact getD_encodeXor_numVars_lt sys
        (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (List.mem_range.mp hj)) hlt)
    · rw [decide_eq_false hlt, Bool.eq_false_iff]
      intro hall
      rw [List.all_eq_true] at hall
      have hfalse := hall sys.numVars (List.mem_range.mpr (by omega))
      rw [getD_encodeXor_numVars_eq] at hfalse
      cases hfalse
  rw [List.filter_congr hpred]
  exact (length_filter_lt_range (by rw [length_encodeXor]; omega)).symm

private lemma coeffAt_eq_getD (sys : XorInstance) (r c : ℕ) :
    sys.coeffAt r c =
      if r < sys.numEqs ∧ c < sys.numVars then
        (encodeXor sys).getD (sys.numEqs + 1 + sys.numVars + 1 + r * (sys.numVars + 1) + c) false
      else false := by
  by_cases h : r < sys.numEqs ∧ c < sys.numVars
  · unfold XorInstance.coeffAt
    split_ifs
    rw [encodeXor, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp; omega)]
    have hsub : sys.numEqs + 1 + sys.numVars + 1 + r * (sys.numVars + 1) + c -
        (encodeUnaryBool sys.numEqs ++ encodeUnaryBool sys.numVars).length =
        r * (sys.numVars + 1) + c := by
      simp; omega
    rw [hsub, getElem?_flatMap_const_local (length_xorRow sys) (List.finRange sys.numEqs)
      r c (by omega)]
    rw [List.getElem?_eq_getElem (by simp [h.1]), Option.bind_some,
      List.getElem?_append_left (by simp [h.2]),
      List.getElem?_eq_getElem (by simp [h.2]), Option.getD_some]
    simp
  · unfold XorInstance.coeffAt
    split_ifs
    rfl

private lemma rhsAt_eq_getD (sys : XorInstance) (r : ℕ) :
    sys.rhsAt r =
      if r < sys.numEqs then
        (encodeXor sys).getD
          (sys.numEqs + 1 + sys.numVars + 1 + r * (sys.numVars + 1) + sys.numVars) false
      else false := by
  by_cases h : r < sys.numEqs
  · unfold XorInstance.rhsAt
    split_ifs
    rw [encodeXor, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp; omega)]
    have hsub : sys.numEqs + 1 + sys.numVars + 1 + r * (sys.numVars + 1) + sys.numVars -
        (encodeUnaryBool sys.numEqs ++ encodeUnaryBool sys.numVars).length =
        r * (sys.numVars + 1) + sys.numVars := by
      simp; omega
    rw [hsub, getElem?_flatMap_const_local (length_xorRow sys) (List.finRange sys.numEqs)
      r sys.numVars (Nat.lt_succ_self _)]
    rw [List.getElem?_eq_getElem (by simp [h]), Option.bind_some,
      List.getElem?_append_right (by simp)]
    simp
  · unfold XorInstance.rhsAt
    split_ifs
    rfl

section XorPolyExtractors

private abbrev CU {α αΓ : Type} (ea : α → List αΓ) (f : α → ℕ) :=
  ComputableInPolyTime ea unaryUnit f
private abbrev CB {α αΓ : Type} (ea : α → List αΓ) (f : α → Bool) :=
  ComputableInPolyTime ea encodeBool f
private abbrev CL {α αΓ : Type} (ea : α → List αΓ) (f : α → List Bool) :=
  ComputableInPolyTime ea (id : List Bool → List Bool) f

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pfstU {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    ComputableInPolyTime (encodeProdList ea unaryUnit) ea Prod.fst :=
  computableInPolyTime_fst ea unaryUnit
private lemma psndU {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    CU (encodeProdList ea unaryUnit) Prod.snd :=
  computableInPolyTime_snd ea unaryUnit
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b
private lemma psucc {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ} (hf : CU ea f) :
    CU ea (fun x ↦ f x + 1) :=
  (hf.comp computableInPolyTime_succ_unary).of_eq fun _ ↦ rfl
private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CU ea f) (hg : CU ea g) : CU ea (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CU ea f) (hg : CU ea g) : CU ea (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CU ea f) (hg : CU ea g) : CU ea (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CU ea f) (hg : CU ea g) : CU ea (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CU ea f) (hg : CU ea g) : CU ea (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CU ea f) (hg : CU ea g) : CB ea (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : CU ea f) (hg : CU ea g) : CB ea (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : CL ea f) (hg : CU ea g) : CB ea (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pxor {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : CB ea f) (hg : CB ea g) : CB ea (fun x ↦ xor (f x) (g x)) :=
  (hf.beq_bool hg).not.of_eq fun x ↦ by cases f x <;> cases g x <;> rfl

/-- Viewing `encodeXor sys` directly as a bit string is computable in polynomial time. -/
theorem computableInPolyTime_encodeXor_id :
    ComputableInPolyTime encodeXor (id : List Bool → List Bool) encodeXor :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-- Extracting `sys.numEqs` in unary is computable in polynomial time. -/
theorem computableInPolyTime_xorNumEqs :
    ComputableInPolyTime encodeXor unaryUnit (fun sys ↦ sys.numEqs) := by
  have hlen : CU encodeXor (fun sys ↦ (encodeXor sys).length) :=
    computableInPolyTime_encodeXor_id.comp
      (computableInPolyTime_length (id : List Bool → List Bool))
  have hall : CB (encodeProdList encodeXor unaryUnit)
      (fun p ↦ (List.range (p.2 + 1)).all fun j ↦ (encodeXor p.1).getD j false) :=
    (psucc psndU).forall_lt
      (pgetD ((pfstU.comp pfstU).comp computableInPolyTime_encodeXor_id) psndU)
  exact (hlen.count_lt hall).of_eq fun sys ↦ (numEqs_eq_count sys).symm

/-- Extracting `sys.numVars` in unary is computable in polynomial time. -/
theorem computableInPolyTime_xorNumVars :
    ComputableInPolyTime encodeXor unaryUnit (fun sys ↦ sys.numVars) := by
  have hlen : CU encodeXor (fun sys ↦ (encodeXor sys).length) :=
    computableInPolyTime_encodeXor_id.comp
      (computableInPolyTime_length (id : List Bool → List Bool))
  have hall : CB (encodeProdList encodeXor unaryUnit)
      (fun p ↦ (List.range (p.2 + 1)).all fun j ↦
        (encodeXor p.1).getD (p.1.numEqs + 1 + j) false) :=
    (psucc psndU).forall_lt
      (pgetD ((pfstU.comp pfstU).comp computableInPolyTime_encodeXor_id)
        (padd (psucc ((pfstU.comp pfstU).comp computableInPolyTime_xorNumEqs)) psndU))
  exact (hlen.count_lt hall).of_eq fun sys ↦ (numVars_eq_count sys).symm

/-- Extracting `sys.coeffAt r c` is computable in polynomial time. -/
theorem computableInPolyTime_xorCoeffAt :
    ComputableInPolyTime (encodeProdList encodeXor (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun p : XorInstance × ℕ × ℕ ↦ p.1.coeffAt p.2.1 p.2.2) := by
  let enc := encodeProdList encodeXor (encodeProdList unaryUnit unaryUnit)
  have hsys : CL enc (fun p ↦ encodeXor p.1) := pfst.comp computableInPolyTime_encodeXor_id
  have hE : CU enc (fun p ↦ p.1.numEqs) := pfst.comp computableInPolyTime_xorNumEqs
  have hV : CU enc (fun p ↦ p.1.numVars) := pfst.comp computableInPolyTime_xorNumVars
  have hr : CU enc (fun p ↦ p.2.1) := psnd.comp pfstU
  have hc : CU enc (fun p ↦ p.2.2) := psnd.comp psndU
  have hidx := padd (padd (padd (psucc hE) (psucc hV)) (pmul hr (psucc hV))) hc
  exact (ComputableInPolyTime.ite ((plt hr hE).and (plt hc hV)) (pgetD hsys hidx)
    (pconst false)).of_eq fun p ↦ by
      simp only [coeffAt_eq_getD, Bool.and_eq_true, decide_eq_true_eq, Nat.add_assoc]

/-- Extracting `sys.rhsAt r` is computable in polynomial time. -/
theorem computableInPolyTime_xorRhsAt :
    ComputableInPolyTime (encodeProdList encodeXor unaryUnit) encodeBool
      (fun p : XorInstance × ℕ ↦ p.1.rhsAt p.2) := by
  let enc := encodeProdList encodeXor unaryUnit
  have hsys : CL enc (fun p ↦ encodeXor p.1) := pfstU.comp computableInPolyTime_encodeXor_id
  have hE : CU enc (fun p ↦ p.1.numEqs) := pfstU.comp computableInPolyTime_xorNumEqs
  have hV : CU enc (fun p ↦ p.1.numVars) := pfstU.comp computableInPolyTime_xorNumVars
  have hr : CU enc (fun p ↦ p.2) := psndU
  have hidx := padd (padd (padd (psucc hE) (psucc hV)) (pmul hr (psucc hV))) hV
  exact (ComputableInPolyTime.ite (plt hr hE) (pgetD hsys hidx) (pconst false)).of_eq fun p ↦ by
    simp only [rhsAt_eq_getD, decide_eq_true_eq, Nat.add_assoc]

end XorPolyExtractors

end XorInstanceCarrier

section GaussJordanRREF

private def gjEntry (st : List Bool) (cols r j : ℕ) : Bool :=
  st.getD (r * (cols + 1) + j) false

private def gjUsed (st : List Bool) (rows cols r : ℕ) : Bool :=
  st.getD (rows * (cols + 1) + r) false

private def gjPivotCand (rows cols c : ℕ) (st : List Bool) (p : ℕ) : Bool :=
  decide (c < cols) && !(gjUsed st rows cols p) && gjEntry st cols p c

private def gjFirstPivot (rows cols c : ℕ) (st : List Bool) (p : ℕ) : Bool :=
  gjPivotCand rows cols c st p && (List.range p).all fun q ↦ !(gjPivotCand rows cols c st q)

private def gjXorPivot (rows cols c : ℕ) (st : List Bool) (r j : ℕ) : Bool :=
  (List.range rows).any fun p ↦
    gjFirstPivot rows cols c st p && !(decide (p = r)) &&
      gjEntry st cols r c && gjEntry st cols p j

private lemma getD_map_range_local {n : ℕ} (f : ℕ → Bool) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i false = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi]), Option.getD_some,
    List.getElem_map, List.getElem_range]

private lemma entry_idx_lt_local {rows cols r j : ℕ} (hr : r < rows) (hj : j ≤ cols) :
    r * (cols + 1) + j < rows * (cols + 1) := by
  have h1 : r * (cols + 1) + j < (r + 1) * (cols + 1) := by rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hr)

private lemma entry_idx_div_mod_local {cols r j : ℕ} (hj : j ≤ cols) :
    (r * (cols + 1) + j) / (cols + 1) = r ∧ (r * (cols + 1) + j) % (cols + 1) = j := by
  have hc : 0 < cols + 1 := Nat.succ_pos cols
  have hlt : j < cols + 1 := Nat.lt_succ_of_le hj
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm (r * (cols + 1)) j, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hlt,
      Nat.zero_add]
  · rw [Nat.add_comm (r * (cols + 1)) j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private lemma gjEntry_init_local {rows cols : ℕ} (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool)
    {r j : ℕ} (hr : r < rows) (hj : j ≤ cols) :
    gjEntry (binaryGaussJordanInit rows cols coeff rhs) cols r j =
      if j < cols then coeff r j else rhs r := by
  have hlt := entry_idx_lt_local hr hj
  have htot : r * (cols + 1) + j < rows * (cols + 1) + rows := by omega
  obtain ⟨hdiv, hmod⟩ := entry_idx_div_mod_local (r := r) hj
  rw [gjEntry, binaryGaussJordanInit_def, getD_map_range_local _ htot]
  simp only [hlt, ite_true]
  rw [hdiv, hmod]

private lemma gjUsed_init_local {rows cols : ℕ} (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool)
    {r : ℕ} (hr : r < rows) :
    gjUsed (binaryGaussJordanInit rows cols coeff rhs) rows cols r = false := by
  have htot : rows * (cols + 1) + r < rows * (cols + 1) + rows := by omega
  rw [gjUsed, binaryGaussJordanInit_def, getD_map_range_local _ htot]
  simp

private lemma gjEntry_step_local {rows cols c : ℕ} (st : List Bool)
    {r j : ℕ} (hr : r < rows) (hj : j ≤ cols) :
    gjEntry (binaryGaussJordanStep rows cols c st) cols r j =
      xor (gjEntry st cols r j) (gjXorPivot rows cols c st r j) := by
  have hlt := entry_idx_lt_local hr hj
  have htot : r * (cols + 1) + j < rows * (cols + 1) + rows := by omega
  obtain ⟨hdiv, hmod⟩ := entry_idx_div_mod_local (r := r) hj
  rw [gjEntry, binaryGaussJordanStep_def, getD_map_range_local _ htot]
  simp only [hlt, ite_true]
  rw [hdiv, hmod]
  rfl

private lemma gjUsed_step_local {rows cols c : ℕ} (st : List Bool) {r : ℕ} (hr : r < rows) :
    gjUsed (binaryGaussJordanStep rows cols c st) rows cols r =
      (gjUsed st rows cols r || gjFirstPivot rows cols c st r) := by
  have htot : rows * (cols + 1) + r < rows * (cols + 1) + rows := by omega
  rw [gjUsed, binaryGaussJordanStep_def, getD_map_range_local _ htot]
  have hge : ¬ (rows * (cols + 1) + r < rows * (cols + 1)) := by omega
  simp [hge, gjUsed, gjFirstPivot, gjPivotCand, gjEntry]

private lemma exists_unique_gjFirstPivot_local {rows cols c : ℕ} {st : List Bool}
    (h : ∃ p < rows, gjPivotCand rows cols c st p = true) :
    ∃ p₀ < rows, gjPivotCand rows cols c st p₀ = true ∧
      ∀ p < rows, gjFirstPivot rows cols c st p = decide (p = p₀) := by
  classical
  let p₀ := Nat.find h
  have hp₀ : p₀ < rows ∧ gjPivotCand rows cols c st p₀ = true := Nat.find_spec h
  refine ⟨p₀, hp₀.1, hp₀.2, fun p hp ↦ ?_⟩
  rcases lt_trichotomy p p₀ with hlt | rfl | hgt
  · have hfal : gjPivotCand rows cols c st p = false :=
      Bool.eq_false_iff.mpr fun ht ↦ Nat.find_min h hlt ⟨hp, ht⟩
    simp [gjFirstPivot, hfal, Nat.ne_of_lt hlt]
  · have hall : (List.range p₀).all (fun q ↦ !(gjPivotCand rows cols c st q)) = true := by
      rw [List.all_eq_true]; intro q hq
      simp only [List.mem_range] at hq
      simp [Bool.eq_false_iff.mpr fun ht ↦ Nat.find_min h hq ⟨hq.trans hp₀.1, ht⟩]
    simp [gjFirstPivot, hp₀.2, hall]
  · have hmem : p₀ ∈ List.range p := List.mem_range.mpr hgt
    have hnall : (List.range p).all (fun q ↦ !(gjPivotCand rows cols c st q)) = false := by
      rw [Bool.eq_false_iff]; intro hall; rw [List.all_eq_true] at hall
      have := hall p₀ hmem; simp [hp₀.2] at this
    simp [gjFirstPivot, hnall, Nat.ne_of_gt hgt]

private lemma gjFirstPivot_eq_false_of_none_local {rows cols c : ℕ} {st : List Bool}
    (h : ¬ ∃ p < rows, gjPivotCand rows cols c st p = true) {p : ℕ} (hp : p < rows) :
    gjFirstPivot rows cols c st p = false := by
  simp [gjFirstPivot, Bool.eq_false_iff.mpr fun hc ↦ h ⟨p, hp, hc⟩]

private lemma gjXorPivot_of_none_local {rows cols c : ℕ} {st : List Bool}
    (h : ¬ ∃ p < rows, gjPivotCand rows cols c st p = true) (r j : ℕ) :
    gjXorPivot rows cols c st r j = false := by
  rw [gjXorPivot, List.any_eq_false]
  intro p hp
  simp [gjFirstPivot_eq_false_of_none_local h (List.mem_range.mp hp)]

private lemma gjXorPivot_of_unique_local {rows cols c p₀ : ℕ} {st : List Bool} (hp₀ : p₀ < rows)
    (huniq : ∀ p < rows, gjFirstPivot rows cols c st p = decide (p = p₀)) (r j : ℕ) :
    gjXorPivot rows cols c st r j =
      (!(decide (r = p₀)) && gjEntry st cols r c && gjEntry st cols p₀ j) := by
  rw [gjXorPivot, Bool.eq_iff_iff, List.any_eq_true]
  simp only [List.mem_range, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨p, hp, ⟨⟨⟨hfp, hne⟩, hrc⟩, hpj⟩⟩
    rw [huniq p hp, decide_eq_true_eq] at hfp; subst hfp; exact ⟨⟨Ne.symm hne, hrc⟩, hpj⟩
  · rintro ⟨⟨hrp, hrc⟩, hpj⟩
    exact ⟨p₀, hp₀, ⟨⟨⟨by rw [huniq p₀ hp₀]; simp, Ne.symm hrp⟩, hrc⟩, hpj⟩⟩

private def gjRowSum {rows : ℕ} (st : List Bool) (cols : ℕ) (x : Fin cols → ZMod 2)
    (r : Fin rows) : ZMod 2 :=
  ∑ c : Fin cols, boolToZMod2 (gjEntry st cols r.1 c.1) * x c

private def GJInv (rows cols k : ℕ) (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool)
    (st : List Bool) : Prop :=
  st.length = rows * (cols + 1) + rows ∧
  (∀ x : Fin cols → ZMod 2,
    (∀ r : Fin rows, ∑ c : Fin cols, boolToZMod2 (coeff r.1 c.1) * x c = boolToZMod2 (rhs r.1)) ↔
      (∀ r : Fin rows, gjRowSum st cols x r = boolToZMod2 (gjEntry st cols r.1 cols))) ∧
  (∀ r < rows, gjUsed st rows cols r = true →
    ∃ p < k, gjEntry st cols r p = true ∧
      (∀ j < p, gjEntry st cols r j = false) ∧
      (∀ r' < rows, r' ≠ r → gjEntry st cols r' p = false)) ∧
  (∀ r < rows, gjUsed st rows cols r = false → ∀ j < k, gjEntry st cols r j = false)

private lemma gjRowSum_congr {rows cols : ℕ} {st₁ st₂ : List Bool} {x : Fin cols → ZMod 2}
    {r : Fin rows} (h : ∀ j < cols, gjEntry st₁ cols r.1 j = gjEntry st₂ cols r.1 j) :
    gjRowSum st₁ cols x r = gjRowSum st₂ cols x r :=
  Finset.sum_congr rfl fun c _ ↦ by rw [h c.1 c.2]

private lemma gjRowSum_xor {rows cols : ℕ} {st₁ st₂ : List Bool} {x : Fin cols → ZMod 2}
    {r p₀ : Fin rows}
    (h : ∀ j < cols,
      gjEntry st₁ cols r.1 j = xor (gjEntry st₂ cols r.1 j) (gjEntry st₂ cols p₀.1 j)) :
    gjRowSum st₁ cols x r = gjRowSum st₂ cols x r + gjRowSum st₂ cols x p₀ := by
  simp only [gjRowSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ by rw [h c.1 c.2, boolToZMod2_xor, add_mul]

private lemma gjInv_init (rows cols : ℕ) (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool) :
    GJInv rows cols 0 coeff rhs (binaryGaussJordanInit rows cols coeff rhs) := by
  let st₀ := binaryGaussJordanInit rows cols coeff rhs
  have hsum : ∀ (x : Fin cols → ZMod 2) (r : Fin rows),
      gjRowSum st₀ cols x r = ∑ c : Fin cols, boolToZMod2 (coeff r.1 c.1) * x c := fun x r ↦
    Finset.sum_congr rfl fun c _ ↦ by
      rw [gjEntry_init_local coeff rhs r.2 (Nat.le_of_lt c.2)]; simp [c.2]
  have hrhs : ∀ r : Fin rows, gjEntry st₀ cols r.1 cols = rhs r.1 := fun r ↦ by
    rw [gjEntry_init_local coeff rhs r.2 le_rfl]; simp
  refine ⟨length_binaryGaussJordanInit rows cols coeff rhs, fun x ↦ ?_, ?_, ?_⟩
  · constructor <;> intro hx r
    · rw [hsum x r, hrhs r]; exact hx r
    · have h := hx r; rwa [hsum x r, hrhs r] at h
  · intro r hr hused; rw [gjUsed_init_local coeff rhs hr] at hused; cases hused
  · intro r _ _ j hj; exact absurd hj (Nat.not_lt_zero j)

private lemma gjEntry_step_pivot_col_local {rows cols k p₀ r : ℕ} {st : List Bool}
    (hk : k < cols) (hp₀ : p₀ < rows) (hr : r < rows)
    (hp₀_entry : gjEntry st cols p₀ k = true)
    (huniq : ∀ p < rows, gjFirstPivot rows cols k st p = decide (p = p₀)) :
    gjEntry (binaryGaussJordanStep rows cols k st) cols r k = decide (r = p₀) := by
  rw [gjEntry_step_local st hr (Nat.le_of_lt hk), gjXorPivot_of_unique_local hp₀ huniq r k]
  by_cases h : r = p₀
  · simp [h, hp₀_entry]
  · cases gjEntry st cols r k <;> simp [h, hp₀_entry]

private lemma gjInv_step_of_pivot {rows cols k : ℕ} {coeff : ℕ → ℕ → Bool}
    {rhs : ℕ → Bool} {st : List Bool} (hk : k < cols)
    (hsol : ∀ x : Fin cols → ZMod 2,
      (∀ r : Fin rows, ∑ c : Fin cols, boolToZMod2 (coeff r.1 c.1) * x c =
        boolToZMod2 (rhs r.1)) ↔
        (∀ r : Fin rows, gjRowSum st cols x r = boolToZMod2 (gjEntry st cols r.1 cols)))
    (hused : ∀ r < rows, gjUsed st rows cols r = true →
      ∃ p < k, gjEntry st cols r p = true ∧
        (∀ j < p, gjEntry st cols r j = false) ∧
        (∀ r' < rows, r' ≠ r → gjEntry st cols r' p = false))
    (hunused : ∀ r < rows, gjUsed st rows cols r = false → ∀ j < k, gjEntry st cols r j = false)
    (hpiv : ∃ p < rows, gjPivotCand rows cols k st p = true) :
    GJInv rows cols (k + 1) coeff rhs (binaryGaussJordanStep rows cols k st) := by
  let st' := binaryGaussJordanStep rows cols k st
  obtain ⟨p₀, hp₀, hp₀_cand, huniq⟩ := exists_unique_gjFirstPivot_local hpiv
  simp only [gjPivotCand, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp₀_cand
  obtain ⟨⟨_, hp₀_unused⟩, hp₀_entry⟩ := hp₀_cand
  have hx_entry : ∀ r < rows, ∀ j ≤ cols, gjEntry st' cols r j =
      if (!(decide (r = p₀)) && gjEntry st cols r k) = true then
        xor (gjEntry st cols r j) (gjEntry st cols p₀ j)
      else gjEntry st cols r j := fun r hr j hj ↦ by
    rw [gjEntry_step_local st hr hj, gjXorPivot_of_unique_local hp₀ huniq r j]
    cases (!(decide (r = p₀)) && gjEntry st cols r k) <;> simp
  have hlt_k : ∀ r < rows, ∀ j < k, gjEntry st' cols r j = gjEntry st cols r j :=
    fun r hr j hj ↦ by
      rw [gjEntry_step_local st hr (Nat.le_of_lt (hj.trans hk)),
        gjXorPivot_of_unique_local hp₀ huniq r j, hunused p₀ hp₀ hp₀_unused j hj]; simp
  refine ⟨length_binaryGaussJordanStep rows cols k st, ?_, ?_, ?_⟩
  · intro x; rw [hsol x]
    have hrow_xor : ∀ r : Fin rows, (!(decide (r.1 = p₀)) && gjEntry st cols r.1 k) = true →
        gjRowSum st' cols x r = gjRowSum st cols x r + gjRowSum st cols x ⟨p₀, hp₀⟩ ∧
        gjEntry st' cols r.1 cols = xor (gjEntry st cols r.1 cols) (gjEntry st cols p₀ cols) :=
      fun r ha ↦ ⟨gjRowSum_xor fun j hj ↦ by
        rw [hx_entry r.1 r.2 j (Nat.le_of_lt hj), ite_eq_left_iff.mpr fun hn ↦ absurd ha hn],
        by rw [hx_entry r.1 r.2 cols le_rfl, ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]⟩
    have hrow_keep : ∀ r : Fin rows, ¬((!(decide (r.1 = p₀)) && gjEntry st cols r.1 k) = true) →
        gjRowSum st' cols x r = gjRowSum st cols x r ∧
        gjEntry st' cols r.1 cols = gjEntry st cols r.1 cols :=
      fun r ha ↦ ⟨gjRowSum_congr fun j hj ↦ by
        rw [hx_entry r.1 r.2 j (Nat.le_of_lt hj), ite_eq_right_iff.mpr fun hp ↦ absurd hp ha],
        by rw [hx_entry r.1 r.2 cols le_rfl, ite_eq_right_iff.mpr fun hp ↦ absurd hp ha]⟩
    constructor
    · intro hst r
      by_cases ha : (!(decide (r.1 = p₀)) && gjEntry st cols r.1 k) = true
      · rcases hrow_xor r ha with ⟨hs, hr⟩; rw [hs, hr, boolToZMod2_xor, hst r, hst ⟨p₀, hp₀⟩]
      · rcases hrow_keep r ha with ⟨hs, hr⟩; rw [hs, hr]; exact hst r
    · intro hst' r
      have hp₀_k := hrow_keep ⟨p₀, hp₀⟩ (by simp)
      have hp₀_eq : gjRowSum st cols x ⟨p₀, hp₀⟩ = boolToZMod2 (gjEntry st cols p₀ cols) := by
        have h := hst' ⟨p₀, hp₀⟩; rwa [hp₀_k.1, hp₀_k.2] at h
      by_cases ha : (!(decide (r.1 = p₀)) && gjEntry st cols r.1 k) = true
      · rcases hrow_xor r ha with ⟨hs, hr⟩
        have h := hst' r; rw [hs, hr, boolToZMod2_xor, hp₀_eq] at h; exact add_right_cancel h
      · rcases hrow_keep r ha with ⟨hs, hr⟩; have h := hst' r; rwa [hs, hr] at h
  · intro r hr hused'
    rw [gjUsed_step_local st hr, huniq r hr] at hused'
    by_cases hrp : r = p₀
    · rw [hrp]; refine ⟨k, Nat.lt_succ_self k, ?_, ?_, ?_⟩
      · simpa using gjEntry_step_pivot_col_local hk hp₀ hp₀ hp₀_entry huniq
      · intro j hj; rw [hlt_k p₀ hp₀ j hj]; exact hunused p₀ hp₀ hp₀_unused j hj
      · intro r' hr' hne
        simpa [hne] using gjEntry_step_pivot_col_local hk hp₀ hr' hp₀_entry huniq
    · obtain ⟨p, hpk, hpr, hjp, hcol⟩ := hused r hr (by simpa [hrp] using hused')
      exact ⟨p, Nat.lt_succ_of_lt hpk, by rwa [hlt_k r hr p hpk],
        fun j hj ↦ by rw [hlt_k r hr j (hj.trans hpk)]; exact hjp j hj,
        fun r' hr' hne ↦ by rw [hlt_k r' hr' p hpk]; exact hcol r' hr' hne⟩
  · intro r hr hunused' j hj
    rw [gjUsed_step_local st hr, huniq r hr, Bool.or_eq_false_iff] at hunused'
    have hne : r ≠ p₀ := by simpa using hunused'.2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjeq
    · rw [gjEntry_step_local st hr (Nat.le_of_lt (hjk.trans hk)),
        gjXorPivot_of_unique_local hp₀ huniq r j, hunused p₀ hp₀ hp₀_unused j hjk]
      simpa using hunused r hr hunused'.1 j hjk
    · rw [hjeq]
      simpa [hne] using gjEntry_step_pivot_col_local hk hp₀ hr hp₀_entry huniq

private lemma gjInv_step_of_no_pivot {rows cols k : ℕ} {coeff : ℕ → ℕ → Bool}
    {rhs : ℕ → Bool} {st : List Bool} (hk : k < cols)
    (hsol : ∀ x : Fin cols → ZMod 2,
      (∀ r : Fin rows, ∑ c : Fin cols, boolToZMod2 (coeff r.1 c.1) * x c =
        boolToZMod2 (rhs r.1)) ↔
        (∀ r : Fin rows, gjRowSum st cols x r = boolToZMod2 (gjEntry st cols r.1 cols)))
    (hused : ∀ r < rows, gjUsed st rows cols r = true →
      ∃ p < k, gjEntry st cols r p = true ∧
        (∀ j < p, gjEntry st cols r j = false) ∧
        (∀ r' < rows, r' ≠ r → gjEntry st cols r' p = false))
    (hunused : ∀ r < rows, gjUsed st rows cols r = false → ∀ j < k, gjEntry st cols r j = false)
    (hpiv : ¬ ∃ p < rows, gjPivotCand rows cols k st p = true) :
    GJInv rows cols (k + 1) coeff rhs (binaryGaussJordanStep rows cols k st) := by
  let st' := binaryGaussJordanStep rows cols k st
  have hsame : ∀ r < rows, ∀ j ≤ cols, gjEntry st' cols r j = gjEntry st cols r j :=
    fun r hr j hj ↦ by rw [gjEntry_step_local st hr hj, gjXorPivot_of_none_local hpiv r j]; simp
  refine ⟨length_binaryGaussJordanStep rows cols k st, ?_, ?_, ?_⟩
  · intro x; rw [hsol x]
    have hrow : ∀ r : Fin rows, gjRowSum st' cols x r = gjRowSum st cols x r ∧
        gjEntry st' cols r.1 cols = gjEntry st cols r.1 cols := fun r ↦
      ⟨gjRowSum_congr fun j hj ↦ hsame r.1 r.2 j (Nat.le_of_lt hj), hsame r.1 r.2 cols le_rfl⟩
    constructor <;> intro h r
    · rw [(hrow r).1, (hrow r).2]; exact h r
    · have hr := h r; rwa [(hrow r).1, (hrow r).2] at hr
  · intro r hr hused'
    rw [gjUsed_step_local st hr, gjFirstPivot_eq_false_of_none_local hpiv hr, Bool.or_false]
      at hused'
    obtain ⟨p, hpk, hpr, hjp, hcol⟩ := hused r hr hused'
    exact ⟨p, Nat.lt_succ_of_lt hpk, by rwa [hsame r hr p (Nat.le_of_lt (hpk.trans hk))],
      fun j hj ↦ by rw [hsame r hr j (Nat.le_of_lt ((hj.trans hpk).trans hk))]; exact hjp j hj,
      fun r' hr' hne ↦ by
        rw [hsame r' hr' p (Nat.le_of_lt (hpk.trans hk))]; exact hcol r' hr' hne⟩
  · intro r hr hunused' j hj
    rw [gjUsed_step_local st hr, gjFirstPivot_eq_false_of_none_local hpiv hr, Bool.or_false]
      at hunused'
    rw [hsame r hr j (by omega : j ≤ cols)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjeq
    · exact hunused r hr hunused' j hjk
    · rw [hjeq]; by_contra htrue
      exact hpiv ⟨r, hr, by simp [gjPivotCand, hk, hunused', Bool.eq_true_of_not_eq_false htrue]⟩

private lemma gjInv_prefix (rows cols : ℕ) (coeff : ℕ → ℕ → Bool) (rhs : ℕ → Bool) :
    ∀ k ≤ cols, GJInv rows cols k coeff rhs
      (iterUnary (fun p ↦ binaryGaussJordanStep rows cols p.1.2 p.2)
        (fun _ ↦ binaryGaussJordanInit rows cols coeff rhs) () k) := by
  intro k hk
  induction k with
  | zero => rw [iterUnary_zero]; exact gjInv_init rows cols coeff rhs
  | succ k ih =>
    rw [iterUnary_succ]
    obtain ⟨_, hsol, hused, hunused⟩ := ih (Nat.le_of_lt hk)
    let st := iterUnary (fun p ↦ binaryGaussJordanStep rows cols p.1.2 p.2)
      (fun _ ↦ binaryGaussJordanInit rows cols coeff rhs) () k
    by_cases hpiv : ∃ p < rows, gjPivotCand rows cols k st p = true
    · exact gjInv_step_of_pivot hk hsol hused hunused hpiv
    · exact gjInv_step_of_no_pivot hk hsol hused hunused hpiv

/-- Executable Gauss–Jordan state for `sys : XorInstance`. -/
def xorGJState (sys : XorInstance) : List Bool :=
  binaryGaussJordanRun sys.numEqs sys.numVars sys.coeffAt sys.rhsAt

/-- `gjIsPivot st rows cols r p` holds iff row `r < rows` is used and `p < cols` is its leading
`1` entry. -/
def gjIsPivot (st : List Bool) (rows cols r p : ℕ) : Bool :=
  decide (r < rows) && decide (p < cols) &&
    gjUsed st rows cols r && gjEntry st cols r p &&
    (List.range p).all fun j ↦ !(gjEntry st cols r j)

/-- `gjIsPivotCol st rows cols p` holds iff column `p` is the pivot column of some row. -/
def gjIsPivotCol (st : List Bool) (rows cols p : ℕ) : Bool :=
  (List.range rows).any fun r ↦ gjIsPivot st rows cols r p

/-- Free-variable column set `S(sys) ⊆ Fin sys.numVars` exposed by Gauss–Jordan elimination. -/
def xorFreeCols (sys : XorInstance) : Finset (Fin sys.numVars) :=
  Finset.univ.filter fun c ↦ !(gjIsPivotCol (xorGJState sys) sys.numEqs sys.numVars c.1)

private def xorDecodeBits (sys : XorInstance) (τList : List Bool) : List Bool :=
  let st := xorGJState sys
  (List.range sys.numVars).map fun c ↦
    if !(gjIsPivotCol st sys.numEqs sys.numVars c) then
      τList.getD c false
    else
      (List.range sys.numEqs).any fun r ↦
        gjIsPivot st sys.numEqs sys.numVars r c &&
          xor (gjEntry st sys.numVars r sys.numVars)
            (decide (((List.range sys.numVars).filter fun j ↦
              !(decide (j = c)) && gjEntry st sys.numVars r j && τList.getD j false).length %
                2 = 1))

private lemma getD_encodeSelectorAssign_mem {n : ℕ} (S : Finset (Fin n)) (τ : S → Bool)
    (v : Fin n) (hv : v ∈ S) :
    (encodeSelectorAssign S τ).getD v.1 false = τ ⟨v, hv⟩ := by
  rw [getD_encodeSelectorAssign S τ v.2]
  split_ifs with h'
  · exact congrArg τ (Subtype.ext (Fin.ext rfl))
  · exact absurd hv h'

/-- Explicit polynomial-time Gauss–Jordan decoder (`none` when inconsistent; otherwise assigns
free coordinates from `τList` and determines every pivot coordinate as the parity of its RREF
row). -/
def xorDecoderRaw (p : XorInstance × List Bool) : Option (List Bool) :=
  let sys := p.1
  let τList := p.2
  if binaryGaussJordanConsistent sys.numEqs sys.numVars (xorGJState sys) then
    some (xorDecodeBits sys τList)
  else
    none

/-- `xorDecoderRaw (sys, τList)` returns `none` iff Gauss–Jordan elimination certifies
inconsistency. -/
theorem xorDecoderRaw_eq_none_iff (sys : XorInstance) (τList : List Bool) :
    xorDecoderRaw (sys, τList) = none ↔
      binaryGaussJordanConsistent sys.numEqs sys.numVars (xorGJState sys) = false := by
  by_cases h : binaryGaussJordanConsistent sys.numEqs sys.numVars (xorGJState sys) = true
  · simp [xorDecoderRaw, h]
  · simp only [Bool.not_eq_true] at h
    simp [xorDecoderRaw, h]

private lemma gjIsPivot_unique_row {rows cols : ℕ} {st : List Bool}
    (hused : ∀ r < rows, gjUsed st rows cols r = true →
      ∃ p < cols, gjEntry st cols r p = true ∧
        (∀ j < p, gjEntry st cols r j = false) ∧
        (∀ r' < rows, r' ≠ r → gjEntry st cols r' p = false))
    {r₁ r₂ c : ℕ} (h1 : gjIsPivot st rows cols r₁ c = true)
    (h2 : gjIsPivot st rows cols r₂ c = true) : r₁ = r₂ := by
  simp only [gjIsPivot, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  obtain ⟨⟨⟨⟨hr₁, hc⟩, hu₁⟩, he₁⟩, hmin₁⟩ := h1
  obtain ⟨⟨⟨⟨hr₂, _⟩, _⟩, he₂⟩, _⟩ := h2
  obtain ⟨p₁, _, hp₁_e, hp₁_min, hp₁_col⟩ := hused r₁ hr₁ hu₁
  have hpc : p₁ = c := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [List.all_eq_true] at hmin₁
      have hfal := hmin₁ p₁ (List.mem_range.mpr hlt)
      simp [hp₁_e] at hfal
    · have hfal := hp₁_min c hgt
      rw [he₁] at hfal; cases hfal
  subst hpc
  by_contra hne_r
  have := hp₁_col r₂ hr₂ (Ne.symm hne_r)
  rw [he₂] at this; cases this

private lemma gjIsPivot_not_pivotCol_other {rows cols : ℕ} {st : List Bool}
    (hused : ∀ r < rows, gjUsed st rows cols r = true →
      ∃ p < cols, gjEntry st cols r p = true ∧
        (∀ j < p, gjEntry st cols r j = false) ∧
        (∀ r' < rows, r' ≠ r → gjEntry st cols r' p = false))
    {r c j : ℕ} (hpiv : gjIsPivot st rows cols r c = true)
    (hj : j < cols) (hne : j ≠ c) (hmem : gjEntry st cols r j = true) :
    gjIsPivotCol st rows cols j = false := by
  rw [gjIsPivotCol, Bool.eq_false_iff]
  intro hany
  rw [List.any_eq_true] at hany
  rcases hany with ⟨r', hr', hpiv'⟩
  rw [List.mem_range] at hr'
  simp only [gjIsPivot, Bool.and_eq_true, decide_eq_true_eq] at hpiv hpiv'
  obtain ⟨⟨⟨⟨hr, _⟩, hu⟩, he⟩, hmin⟩ := hpiv
  obtain ⟨⟨⟨⟨_, _⟩, hu'⟩, he'⟩, hmin'⟩ := hpiv'
  by_cases hrr : r' = r
  · subst hrr
    rcases lt_trichotomy c j with hlt | rfl | hgt
    · rw [List.all_eq_true] at hmin'
      have hfal := hmin' c (List.mem_range.mpr hlt)
      simp [he] at hfal
    · exact hne rfl
    · rw [List.all_eq_true] at hmin
      have hfal := hmin j (List.mem_range.mpr hgt)
      simp [hmem] at hfal
  · obtain ⟨p', _, hp'_e, hp'_min, hp'_col⟩ := hused r' hr' hu'
    have hp'j : p' = j := by
      by_contra hne_p
      rcases lt_or_gt_of_ne hne_p with hlt | hgt
      · rw [List.all_eq_true] at hmin'
        have hfal := hmin' p' (List.mem_range.mpr hlt)
        simp [hp'_e] at hfal
      · have := hp'_min j hgt; rw [he'] at this; cases this
    subst hp'j
    have hzero := hp'_col r hr (Ne.symm hrr)
    rw [hmem] at hzero; cases hzero

private lemma nat_cast_zmod2_eq_boolToZMod2 (n : ℕ) :
    (n : ZMod 2) = boolToZMod2 (decide (n % 2 = 1)) := by
  have hcast : (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  rw [hcast]
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm, boolToZMod2]

private lemma filter_range_zmod2 (P : ℕ → Bool) :
    ∀ k : ℕ, (((List.range k).filter P).length : ZMod 2) =
      ∑ j ∈ Finset.range k, boolToZMod2 (P j)
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_singleton,
      Finset.sum_range_succ, Nat.cast_add, filter_range_zmod2 P k]
    cases P k <;> simp [boolToZMod2]

private lemma filter_count_zmod2 {n : ℕ} (P : ℕ → Bool) :
    boolToZMod2 (decide (((List.range n).filter P).length % 2 = 1)) =
      ∑ j : Fin n, boolToZMod2 (P j.1) := by
  rw [← nat_cast_zmod2_eq_boolToZMod2, filter_range_zmod2 P n]
  exact (Fin.sum_univ_eq_sum_range (fun j ↦ boolToZMod2 (P j)) n).symm

theorem xorDecoderRaw_sound_and_recover (sys : XorInstance) :
    let st := xorGJState sys
    (binaryGaussJordanConsistent sys.numEqs sys.numVars st = true ↔
      ∃ x : Fin sys.numVars → ZMod 2,
        ∀ r : Fin sys.numEqs,
          ∑ c : Fin sys.numVars, boolToZMod2 (sys.coeff r c) * x c = boolToZMod2 (sys.rhs r)) ∧
    (∀ (τ : xorFreeCols sys → Bool) (xs : List Bool),
      xorDecoderRaw (sys, encodeSelectorAssign (xorFreeCols sys) τ) = some xs →
      xs.length = sys.numVars ∧
      (∀ r : Fin sys.numEqs,
        ∑ c : Fin sys.numVars, boolToZMod2 (sys.coeff r c) * boolToZMod2 (xs.getD c.1 false) =
          boolToZMod2 (sys.rhs r)) ∧
      (∀ v : xorFreeCols sys, xs.getD v.1.1 false = τ v)) ∧
    (∀ (x : Fin sys.numVars → Bool),
      (∀ r : Fin sys.numEqs,
        ∑ c : Fin sys.numVars, boolToZMod2 (sys.coeff r c) * boolToZMod2 (x c) =
          boolToZMod2 (sys.rhs r)) →
      ∃ xs : List Bool,
        xorDecoderRaw (sys, encodeSelectorAssign (xorFreeCols sys) (fun v ↦ x v.1)) = some xs ∧
        ∀ c : Fin sys.numVars, xs.getD c.1 false = x c) := by
  classical
  let st := xorGJState sys
  have hinv := gjInv_prefix sys.numEqs sys.numVars sys.coeffAt sys.rhsAt sys.numVars le_rfl
  change GJInv sys.numEqs sys.numVars sys.numVars sys.coeffAt sys.rhsAt st at hinv
  rcases hinv with ⟨_, hsol, hused, hunused⟩
  have hsys_eq : ∀ x : Fin sys.numVars → ZMod 2,
      (∀ r : Fin sys.numEqs,
        ∑ c : Fin sys.numVars, boolToZMod2 (sys.coeffAt r.1 c.1) * x c =
          boolToZMod2 (sys.rhsAt r.1)) ↔
      (∀ r : Fin sys.numEqs,
        ∑ c : Fin sys.numVars, boolToZMod2 (sys.coeff r c) * x c = boolToZMod2 (sys.rhs r)) := by
    intro x
    constructor <;> intro h r <;> have hr := h r
    · simpa [XorInstance.coeffAt, XorInstance.rhsAt, r.2, Fin.isLt] using hr
    · simpa [XorInstance.coeffAt, XorInstance.rhsAt, r.2, Fin.isLt] using hr
  have hcons_iff : binaryGaussJordanConsistent sys.numEqs sys.numVars st = true ↔
      ∃ x : Fin sys.numVars → ZMod 2,
        ∀ r : Fin sys.numEqs,
          ∑ c : Fin sys.numVars, boolToZMod2 (sys.coeff r c) * x c = boolToZMod2 (sys.rhs r) := by
    rw [show st = binaryGaussJordanRun sys.numEqs sys.numVars sys.coeffAt sys.rhsAt from rfl,
      binaryGaussJordanConsistent_eq_true_iff]
    exact exists_congr hsys_eq
  have hcons_rows : binaryGaussJordanConsistent sys.numEqs sys.numVars st = true →
      ∀ r < sys.numEqs, gjUsed st sys.numEqs sys.numVars r = false →
        gjEntry st sys.numVars r sys.numVars = false := by
    intro h r hr hu
    rw [binaryGaussJordanConsistent_def, List.all_eq_true] at h
    have hmem := h r (List.mem_range.mpr hr)
    change (gjUsed st sys.numEqs sys.numVars r || !(gjEntry st sys.numVars r sys.numVars)) = true
      at hmem
    rw [hu, Bool.false_or, Bool.not_eq_true'] at hmem
    exact hmem
  refine ⟨hcons_iff, ?_, ?_⟩
  · intro τ xs hdec
    dsimp only [xorDecoderRaw] at hdec
    change (if binaryGaussJordanConsistent sys.numEqs sys.numVars st then
        some (xorDecodeBits sys (encodeSelectorAssign (xorFreeCols sys) τ)) else none) = some xs
      at hdec
    split_ifs at hdec with hcons
    obtain rfl := Option.some.inj hdec
    let τL := encodeSelectorAssign (xorFreeCols sys) τ
    have hlen : (xorDecodeBits sys τL).length = sys.numVars := by
      simp [xorDecodeBits]
    have hfree : ∀ v : xorFreeCols sys, (xorDecodeBits sys τL).getD v.1.1 false = τ v := by
      intro v
      rw [xorDecodeBits, getD_map_range_local _ v.1.2]
      have hv_free : gjIsPivotCol st sys.numEqs sys.numVars v.1.1 = false := by
        simpa only [xorFreeCols, Finset.mem_filter, Finset.mem_univ, true_and,
          Bool.not_eq_true'] using v.2
      change (if !(gjIsPivotCol st sys.numEqs sys.numVars v.1.1) then _ else _) = _
      rw [hv_free, Bool.not_false, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact getD_encodeSelectorAssign_mem (xorFreeCols sys) τ v.1 v.2
    refine ⟨hlen, ?_, hfree⟩
    rw [← hsys_eq, hsol]
    intro r
    by_cases hu : gjUsed st sys.numEqs sys.numVars r.1 = false
    · have hrhs : gjEntry st sys.numVars r.1 sys.numVars = false := hcons_rows hcons r.1 r.2 hu
      rw [hrhs]
      simp only [gjRowSum, boolToZMod2_false]
      exact Finset.sum_eq_zero fun c _ ↦ by
        rw [hunused r.1 r.2 hu c.1 c.2, boolToZMod2_false, zero_mul]
    · have hu_true : gjUsed st sys.numEqs sys.numVars r.1 = true := Bool.eq_true_of_not_eq_false hu
      obtain ⟨p, hp, hp_e, hp_min, hp_col⟩ := hused r.1 r.2 hu_true
      have hpiv_rp : gjIsPivot st sys.numEqs sys.numVars r.1 p = true := by
        simp only [gjIsPivot, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range, Bool.not_eq_true']
        exact ⟨⟨⟨⟨r.2, hp⟩, hu_true⟩, hp_e⟩, fun j hj ↦ hp_min j hj⟩
      have hpivCol_p : gjIsPivotCol st sys.numEqs sys.numVars p = true := by
        rw [gjIsPivotCol, List.any_eq_true]
        exact ⟨r.1, List.mem_range.mpr r.2, hpiv_rp⟩
      have hxp : boolToZMod2 ((xorDecodeBits sys τL).getD p false) =
          boolToZMod2 (gjEntry st sys.numVars r.1 sys.numVars) +
            ∑ j : Fin sys.numVars,
              (if j.1 = p then 0 else
                boolToZMod2 (gjEntry st sys.numVars r.1 j.1) *
                  boolToZMod2 (τL.getD j.1 false)) := by
        rw [xorDecodeBits, getD_map_range_local _ hp]
        change boolToZMod2 (if !(gjIsPivotCol st sys.numEqs sys.numVars p) then _ else _) = _
        rw [hpivCol_p, Bool.not_true, ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true]
        have hany : ((List.range sys.numEqs).any fun r' ↦
            gjIsPivot st sys.numEqs sys.numVars r' p &&
              xor (gjEntry st sys.numVars r' sys.numVars)
                (decide (((List.range sys.numVars).filter fun j ↦
                  !(decide (j = p)) && gjEntry st sys.numVars r' j &&
                    τL.getD j false).length % 2 = 1))) =
            xor (gjEntry st sys.numVars r.1 sys.numVars)
              (decide (((List.range sys.numVars).filter fun j ↦
                !(decide (j = p)) && gjEntry st sys.numVars r.1 j &&
                  τL.getD j false).length % 2 = 1)) := by
          rw [Bool.eq_iff_iff, List.any_eq_true]
          constructor
          · rintro ⟨r', hr', h⟩
            rw [Bool.and_eq_true] at h
            obtain rfl := gjIsPivot_unique_row hused h.1 hpiv_rp
            exact h.2
          · intro hval
            exact ⟨r.1, List.mem_range.mpr r.2, by rw [Bool.and_eq_true]; exact ⟨hpiv_rp, hval⟩⟩
        rw [hany, boolToZMod2_xor, filter_count_zmod2]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjp : j.1 = p <;> simp [hjp]
      have hsplit : gjRowSum st sys.numVars
          (fun c ↦ boolToZMod2 ((xorDecodeBits sys τL).getD c.1 false)) r =
          boolToZMod2 ((xorDecodeBits sys τL).getD p false) +
            ∑ j : Fin sys.numVars,
              (if j.1 = p then 0 else
                boolToZMod2 (gjEntry st sys.numVars r.1 j.1) *
                  boolToZMod2 (τL.getD j.1 false)) := by
        rw [gjRowSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨p, hp⟩ : Fin sys.numVars))]
        have hhead : boolToZMod2 (gjEntry st sys.numVars r.1 p) *
            boolToZMod2 ((xorDecodeBits sys τL).getD p false) =
            boolToZMod2 ((xorDecodeBits sys τL).getD p false) := by
          rw [hp_e, boolToZMod2_true, one_mul]
        rw [hhead]; congr 1
        have hrhs : (∑ j : Fin sys.numVars,
            if j.1 = p then 0 else
              boolToZMod2 (gjEntry st sys.numVars r.1 j.1) * boolToZMod2 (τL.getD j.1 false)) =
            ∑ j ∈ (Finset.univ : Finset (Fin sys.numVars)).erase ⟨p, hp⟩,
              boolToZMod2 (gjEntry st sys.numVars r.1 j.1) * boolToZMod2 (τL.getD j.1 false) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨p, hp⟩ : Fin sys.numVars))]
          simp only [ite_true, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          split_ifs with h
          · exact absurd (Fin.ext h) (Finset.mem_erase.mp hj).1
          · rfl
        rw [hrhs]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne_jp : j.1 ≠ p := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        by_cases hmem : gjEntry st sys.numVars r.1 j.1 = true
        · have hjfree := gjIsPivot_not_pivotCol_other hused hpiv_rp j.2 hne_jp hmem
          rw [xorDecodeBits, getD_map_range_local _ j.2]
          change boolToZMod2 (gjEntry st sys.numVars r.1 j.1) * boolToZMod2
              (if !(gjIsPivotCol st sys.numEqs sys.numVars j.1) then τL.getD j.1 false else _) = _
          rw [hjfree, Bool.not_false, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · have hfal : gjEntry st sys.numVars r.1 j.1 = false := Bool.eq_false_of_not_eq_true hmem
          simp [hfal]
      rw [hsplit, hxp, add_assoc]
      have hself : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> decide
      rw [hself, add_zero]
  · intro x hx
    have hcons : binaryGaussJordanConsistent sys.numEqs sys.numVars st = true :=
      hcons_iff.mpr ⟨fun c ↦ boolToZMod2 (x c), hx⟩
    have hx_gj : ∀ r : Fin sys.numEqs,
        gjRowSum st sys.numVars (fun c ↦ boolToZMod2 (x c)) r =
          boolToZMod2 (gjEntry st sys.numVars r.1 sys.numVars) :=
      (hsol _).mp ((hsys_eq _).mpr hx)
    let τL := encodeSelectorAssign (xorFreeCols sys) (fun v ↦ x v.1)
    refine ⟨xorDecodeBits sys τL, ?_, ?_⟩
    · dsimp only [xorDecoderRaw]
      change (if binaryGaussJordanConsistent sys.numEqs sys.numVars st then
          some (xorDecodeBits sys τL) else none) = some (xorDecodeBits sys τL)
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hcons hn]
    · intro c
      rw [xorDecodeBits, getD_map_range_local _ c.2]
      by_cases hpivCol : gjIsPivotCol st sys.numEqs sys.numVars c.1 = true
      · change (if !(gjIsPivotCol st sys.numEqs sys.numVars c.1) then _ else _) = _
        rw [hpivCol, Bool.not_true, ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true]
        rw [gjIsPivotCol, List.any_eq_true] at hpivCol
        obtain ⟨r0, hr0, hpiv_r0⟩ := hpivCol
        rw [List.mem_range] at hr0
        have hany : ((List.range sys.numEqs).any fun r' ↦
            gjIsPivot st sys.numEqs sys.numVars r' c.1 &&
              xor (gjEntry st sys.numVars r' sys.numVars)
                (decide (((List.range sys.numVars).filter fun j ↦
                  !(decide (j = c.1)) && gjEntry st sys.numVars r' j &&
                    τL.getD j false).length % 2 = 1))) =
            xor (gjEntry st sys.numVars r0 sys.numVars)
              (decide (((List.range sys.numVars).filter fun j ↦
                !(decide (j = c.1)) && gjEntry st sys.numVars r0 j &&
                  τL.getD j false).length % 2 = 1)) := by
          rw [Bool.eq_iff_iff, List.any_eq_true]
          constructor
          · rintro ⟨r', _, h⟩
            rw [Bool.and_eq_true] at h
            obtain rfl := gjIsPivot_unique_row hused h.1 hpiv_r0
            exact h.2
          · intro hval
            exact ⟨r0, List.mem_range.mpr hr0, by rw [Bool.and_eq_true]; exact ⟨hpiv_r0, hval⟩⟩
        rw [hany]
        apply boolToZMod2_injective
        rw [boolToZMod2_xor, filter_count_zmod2]
        have hr0_eq := hx_gj ⟨r0, hr0⟩
        rw [gjRowSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)] at hr0_eq
        have hp_entry : gjEntry st sys.numVars r0 c.1 = true := by
          simp only [gjIsPivot, Bool.and_eq_true] at hpiv_r0; exact hpiv_r0.1.2
        rw [hp_entry, boolToZMod2_true, one_mul] at hr0_eq
        have hsum_eq : ∑ j : Fin sys.numVars,
            boolToZMod2 (!(decide (j.1 = c.1)) && gjEntry st sys.numVars r0 j.1 &&
              τL.getD j.1 false) =
            ∑ j ∈ Finset.univ.erase c, boolToZMod2 (gjEntry st sys.numVars r0 j.1) *
              boolToZMod2 (x j) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
          simp only [decide_true, Bool.not_true, Bool.false_and, boolToZMod2_false, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne_jc : j.1 ≠ c.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          by_cases hmem : gjEntry st sys.numVars r0 j.1 = true
          · have hjfree := gjIsPivot_not_pivotCol_other hused hpiv_r0 j.2 hne_jc hmem
            have hj_mem : j ∈ xorFreeCols sys := by simpa [xorFreeCols, st] using hjfree
            have hget := getD_encodeSelectorAssign_mem (xorFreeCols sys) (fun v ↦ x v.1) j hj_mem
            change boolToZMod2 (!(decide (j.1 = c.1)) && gjEntry st sys.numVars r0 j.1 &&
              τL.getD j.1 false) = _
            rw [hget]
            simp [hne_jc, hmem]
          · have hfal : gjEntry st sys.numVars r0 j.1 = false := Bool.eq_false_of_not_eq_true hmem
            simp [hfal]
        rw [hsum_eq, ← hr0_eq]
        have hself : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> decide
        rw [add_assoc, add_comm (∑ j ∈ Finset.univ.erase c, _), ← add_assoc,
          add_assoc (boolToZMod2 (x c)), hself, add_zero]
      · have hfal : gjIsPivotCol st sys.numEqs sys.numVars c.1 = false :=
          Bool.eq_false_of_not_eq_true hpivCol
        have hc_mem : c ∈ xorFreeCols sys := by simpa [xorFreeCols, st] using hfal
        change (if !(gjIsPivotCol st sys.numEqs sys.numVars c.1) then _ else _) = _
        rw [hfal, Bool.not_false, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact getD_encodeSelectorAssign_mem (xorFreeCols sys) (fun v ↦ x v.1) c hc_mem

private def GJAgreeCols (rows cols : ℕ) (st₁ st₂ : List Bool) : Prop :=
  (∀ r < rows, gjUsed st₁ rows cols r = gjUsed st₂ rows cols r) ∧
  (∀ r < rows, ∀ j < cols, gjEntry st₁ cols r j = gjEntry st₂ cols r j)

private lemma gjPivotCand_congr {rows cols c : ℕ} {st₁ st₂ : List Bool} (hc : c < cols)
    (hag : GJAgreeCols rows cols st₁ st₂) {p : ℕ} (hp : p < rows) :
    gjPivotCand rows cols c st₁ p = gjPivotCand rows cols c st₂ p := by
  simp only [gjPivotCand, hag.1 p hp, hag.2 p hp c hc]

private lemma gjFirstPivot_congr {rows cols c : ℕ} {st₁ st₂ : List Bool} (hc : c < cols)
    (hag : GJAgreeCols rows cols st₁ st₂) {p : ℕ} (hp : p < rows) :
    gjFirstPivot rows cols c st₁ p = gjFirstPivot rows cols c st₂ p := by
  rw [gjFirstPivot, gjFirstPivot, gjPivotCand_congr hc hag hp]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor <;> intro h q hq <;>
    simpa only [gjPivotCand_congr hc hag (lt_trans hq hp)] using h q hq

private lemma gjXorPivot_congr {rows cols c : ℕ} {st₁ st₂ : List Bool} (hc : c < cols)
    (hag : GJAgreeCols rows cols st₁ st₂) {r j : ℕ} (hr : r < rows) (hj : j < cols) :
    gjXorPivot rows cols c st₁ r j = gjXorPivot rows cols c st₂ r j := by
  rw [gjXorPivot, gjXorPivot, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range]
  refine exists_congr fun p ↦ and_congr_right fun hp ↦ ?_
  rw [gjFirstPivot_congr hc hag hp, hag.2 r hr c hc, hag.2 p hp j hj]

/-- The free-column selector set `xorFreeCols sys` depends only on the coefficient matrix `coeff`,
not on `rhs` (in particular, it equals `xorFreeCols` of the homogeneous system `A x = 0`). -/
theorem xorFreeCols_zeroRhs (sys : XorInstance) :
    xorFreeCols ⟨sys.numVars, sys.numEqs, sys.coeff, fun _ ↦ false⟩ = xorFreeCols sys := by
  let sys0 : XorInstance := ⟨sys.numVars, sys.numEqs, sys.coeff, fun _ ↦ false⟩
  have hag : ∀ k ≤ sys.numVars, GJAgreeCols sys.numEqs sys.numVars
      (iterUnary (fun p ↦ binaryGaussJordanStep sys0.numEqs sys0.numVars p.1.2 p.2)
        (fun _ ↦ binaryGaussJordanInit sys0.numEqs sys0.numVars sys0.coeffAt sys0.rhsAt) () k)
      (iterUnary (fun p ↦ binaryGaussJordanStep sys.numEqs sys.numVars p.1.2 p.2)
        (fun _ ↦ binaryGaussJordanInit sys.numEqs sys.numVars sys.coeffAt sys.rhsAt) () k) := by
    intro k hk
    induction k with
    | zero =>
      rw [iterUnary_zero, iterUnary_zero]
      refine ⟨fun r hr ↦ ?_, fun r hr j hj ↦ ?_⟩
      · rw [gjUsed_init_local _ _ hr, gjUsed_init_local _ _ hr]
      · rw [gjEntry_init_local _ _ hr (Nat.le_of_lt hj),
          gjEntry_init_local _ _ hr (Nat.le_of_lt hj)]
        simp [hj, sys0, XorInstance.coeffAt]
    | succ k ih =>
      have hk_lt : k < sys.numVars := hk
      have ih' := ih (Nat.le_of_lt hk)
      rw [iterUnary_succ, iterUnary_succ]
      change GJAgreeCols sys.numEqs sys.numVars (binaryGaussJordanStep sys.numEqs sys.numVars k _)
        (binaryGaussJordanStep sys.numEqs sys.numVars k _)
      refine ⟨fun r hr ↦ ?_, fun r hr j hj ↦ ?_⟩
      · rw [gjUsed_step_local _ hr, gjUsed_step_local _ hr,
          ih'.1 r hr, gjFirstPivot_congr hk_lt ih' hr]
      · rw [gjEntry_step_local _ hr (Nat.le_of_lt hj),
          gjEntry_step_local _ hr (Nat.le_of_lt hj),
          ih'.2 r hr j hj, gjXorPivot_congr hk_lt ih' hr hj]
  have hag_end := hag sys.numVars le_rfl
  change GJAgreeCols sys.numEqs sys.numVars (xorGJState sys0) (xorGJState sys) at hag_end
  have hpiv : ∀ c : Fin sys.numVars, ∀ r < sys.numEqs,
      gjIsPivot (xorGJState sys0) sys.numEqs sys.numVars r c.1 =
        gjIsPivot (xorGJState sys) sys.numEqs sys.numVars r c.1 := by
    intro c r hr
    simp only [gjIsPivot, hag_end.1 r hr, hag_end.2 r hr c.1 c.2]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
    constructor <;> intro h j hj <;>
      simpa only [hag_end.2 r hr j (lt_trans hj c.2)] using h j hj
  ext c
  simp only [xorFreeCols, Finset.mem_filter, Finset.mem_univ, true_and, gjIsPivotCol,
    Bool.not_eq_true']
  have hany : ((List.range sys.numEqs).any fun r ↦
        gjIsPivot (xorGJState sys0) sys.numEqs sys.numVars r c.1) =
      ((List.range sys.numEqs).any fun r ↦
        gjIsPivot (xorGJState sys) sys.numEqs sys.numVars r c.1) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range]
    exact exists_congr fun r ↦ and_congr_right fun hr ↦ by rw [hpiv c r hr]
  change ((List.range sys.numEqs).any fun r ↦
      gjIsPivot (xorGJState sys0) sys.numEqs sys.numVars r c.1) = false ↔ _
  rw [hany]

section GaussJordanPolyTime

private lemma p_gjEntry {α αΓ : Type} {ea : α → List αΓ} {fst : α → List Bool} {fcols fr fj : α → ℕ}
    (hst : CL ea fst) (hcols : CU ea fcols) (hr : CU ea fr) (hj : CU ea fj) :
    CB ea (fun x ↦ gjEntry (fst x) (fcols x) (fr x) (fj x)) :=
  pgetD hst (padd (pmul hr (psucc hcols)) hj)

private lemma p_gjUsed {α αΓ : Type} {ea : α → List αΓ} {fst : α → List Bool}
    {frows fcols fr : α → ℕ} (hst : CL ea fst) (hrows : CU ea frows) (hcols : CU ea fcols)
    (hr : CU ea fr) : CB ea (fun x ↦ gjUsed (fst x) (frows x) (fcols x) (fr x)) :=
  pgetD hst (padd (pmul hrows (psucc hcols)) hr)

private lemma p_gjPivotCand {α αΓ : Type} {ea : α → List αΓ} {frows fcols fc fp : α → ℕ}
    {fst : α → List Bool} (hrows : CU ea frows) (hcols : CU ea fcols) (hc : CU ea fc)
    (hst : CL ea fst) (hp : CU ea fp) :
    CB ea (fun x ↦ gjPivotCand (frows x) (fcols x) (fc x) (fst x) (fp x)) :=
  ((plt hc hcols).and (p_gjUsed hst hrows hcols hp).not).and (p_gjEntry hst hcols hp hc)

private lemma p_gjFirstPivot {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {frows fcols fc fp : α → ℕ} {fst : α → List Bool} (hrows : CU ea frows) (hcols : CU ea fcols)
    (hc : CU ea fc) (hst : CL ea fst) (hp : CU ea fp) :
    CB ea (fun x ↦ gjFirstPivot (frows x) (fcols x) (fc x) (fst x) (fp x)) :=
  (p_gjPivotCand hrows hcols hc hst hp).and
    (hp.forall_lt (p_gjPivotCand (pfstU.comp hrows) (pfstU.comp hcols) (pfstU.comp hc)
      (pfstU.comp hst) psndU).not)

private lemma p_gjXorPivot {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {frows fcols fc fr fj : α → ℕ} {fst : α → List Bool} (hrows : CU ea frows) (hcols : CU ea fcols)
    (hc : CU ea fc) (hst : CL ea fst) (hr : CU ea fr) (hj : CU ea fj) :
    CB ea (fun x ↦ gjXorPivot (frows x) (fcols x) (fc x) (fst x) (fr x) (fj x)) :=
  (hrows.exists_lt
    ((((p_gjFirstPivot (pfstU.comp hrows) (pfstU.comp hcols) (pfstU.comp hc) (pfstU.comp hst)
      psndU).and (peq psndU (pfstU.comp hr)).not).and
      (p_gjEntry (pfstU.comp hst) (pfstU.comp hcols) (pfstU.comp hr) (pfstU.comp hc))).and
      (p_gjEntry (pfstU.comp hst) (pfstU.comp hcols) psndU (pfstU.comp hj)))).of_eq
    fun _ ↦ rfl

/-- Computing the Gauss–Jordan state `xorGJState sys` is computable in polynomial time. -/
theorem computableInPolyTime_xorGJState :
    ComputableInPolyTime encodeXor (id : List Bool → List Bool) xorGJState := by
  let hrows := computableInPolyTime_xorNumEqs
  let hcols := computableInPolyTime_xorNumVars
  let hinit : CL encodeXor (fun sys ↦ binaryGaussJordanInit sys.numEqs sys.numVars
      sys.coeffAt sys.rhsAt) := by
    let enc := encodeProdList encodeXor unaryUnit
    have hbound := padd (pmul hrows (psucc hcols)) hrows
    have hrows' : CU enc (fun p : XorInstance × ℕ ↦ p.1.numEqs) := pfstU.comp hrows
    have hcols' : CU enc (fun p : XorInstance × ℕ ↦ p.1.numVars) := pfstU.comp hcols
    have hcols1 := psucc hcols'; have hrc := pmul hrows' hcols1
    have hr := pdiv (psndU (ea := encodeXor)) hcols1
    have hj := pmod (psndU (ea := encodeXor)) hcols1
    have hco := (pfstU.prodMk (hr.prodMk hj)).comp computableInPolyTime_xorCoeffAt
    have hrh := (pfstU.prodMk hr).comp computableInPolyTime_xorRhsAt
    have hbit := ComputableInPolyTime.ite (plt psndU hrc)
      (ComputableInPolyTime.ite (plt hj hcols') hco hrh) (pconst false)
    exact (hbound.build_bool_list hbit).of_eq fun sys ↦ by
      simp only [binaryGaussJordanInit_def, decide_eq_true_eq, Function.comp_apply]
  let stepFn : (XorInstance × ℕ) × List Bool → List Bool := fun q ↦
    binaryGaussJordanStep q.1.1.numEqs q.1.1.numVars q.1.2 q.2
  have hstep : CL (encodeProdList (encodeProdList encodeXor unaryUnit) (id : List Bool → List Bool))
      stepFn := by
    let enc0 := encodeProdList (encodeProdList encodeXor unaryUnit) (id : List Bool → List Bool)
    let enc := encodeProdList enc0 unaryUnit
    have hrows0 : CU enc0 (fun q : (XorInstance × ℕ) × List Bool ↦ q.1.1.numEqs) :=
      (pfst.comp pfstU).comp hrows
    have hcols0 : CU enc0 (fun q : (XorInstance × ℕ) × List Bool ↦ q.1.1.numVars) :=
      (pfst.comp pfstU).comp hcols
    have hbound := padd (pmul hrows0 (psucc hcols0)) hrows0
    have hrows' : CU enc (fun p ↦ p.1.1.1.numEqs) := pfstU.comp hrows0
    have hcols' : CU enc (fun p ↦ p.1.1.1.numVars) := pfstU.comp hcols0
    have hc' : CU enc (fun p ↦ p.1.1.2) := pfstU.comp (pfst.comp psndU)
    have hst' : CL enc (fun p ↦ p.1.2) := pfstU.comp psnd
    have hidx : CU enc (fun p ↦ p.2) := psndU
    have hcols1 := psucc hcols'; have hrc := pmul hrows' hcols1
    have hr := pdiv hidx hcols1; have hj := pmod hidx hcols1
    have hEntryBit := pxor (p_gjEntry hst' hcols' hr hj) (p_gjXorPivot hrows' hcols' hc' hst' hr hj)
    have hUsedBit := (p_gjUsed hst' hrows' hcols' (psub hidx hrc)).or
      (p_gjFirstPivot hrows' hcols' hc' hst' (psub hidx hrc))
    exact (hbound.build_bool_list
        (ComputableInPolyTime.ite (plt hidx hrc) hEntryBit hUsedBit)).of_eq fun q ↦ by
      simp only [stepFn, binaryGaussJordanStep_def, gjEntry, gjXorPivot, gjFirstPivot,
        gjPivotCand, gjUsed, decide_eq_true_eq]
  rcases hrows.exists_output_length_poly with ⟨Br, hBr⟩
  rcases hcols.exists_output_length_poly with ⟨Bc, hBc⟩
  let S : Polynomial ℕ := Br * (Bc + 1) + Br
  have hiter_eq : ∀ (sys : XorInstance) (k : ℕ),
      iterUnary stepFn (fun x ↦ binaryGaussJordanInit x.numEqs x.numVars x.coeffAt x.rhsAt)
        sys k =
      iterUnary (fun p ↦ binaryGaussJordanStep sys.numEqs sys.numVars p.1.2 p.2)
        (fun _ ↦ binaryGaussJordanInit sys.numEqs sys.numVars sys.coeffAt sys.rhsAt) () k := by
    intro sys k
    induction k with
    | zero => rw [iterUnary_zero, iterUnary_zero]
    | succ k ih => simp only [iterUnary_succ, ih]; rfl
  refine (hcols.iterate_unary hinit hstep S fun sys j _ ↦ ?_).of_eq fun sys ↦ by
    rw [xorGJState, binaryGaussJordanRun_def, hiter_eq]
  have hlen : (iterUnary stepFn
      (fun x ↦ binaryGaussJordanInit x.numEqs x.numVars x.coeffAt x.rhsAt) sys j).length =
      sys.numEqs * (sys.numVars + 1) + sys.numEqs := by
    cases j with
    | zero => rw [iterUnary_zero]; exact length_binaryGaussJordanInit _ _ _ _
    | succ j => rw [iterUnary_succ]; exact length_binaryGaussJordanStep _ _ j _
  have hr_le : sys.numEqs ≤ Br.eval (encodeXor sys).length := by
    simpa [length_unaryUnit] using hBr sys
  have hc_le : sys.numVars ≤ Bc.eval (encodeXor sys).length := by
    simpa [length_unaryUnit] using hBc sys
  rw [hlen]; simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one]
  exact Nat.add_le_add (Nat.mul_le_mul hr_le (Nat.add_le_add_right hc_le 1)) hr_le

private lemma p_gjIsPivot {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {hst : α → List Bool} {frows fcols fr fp : α → ℕ}
    (h1 : CL ea hst) (h2 : CU ea frows) (h3 : CU ea fcols) (h4 : CU ea fr) (h5 : CU ea fp) :
    CB ea (fun x ↦ gjIsPivot (hst x) (frows x) (fcols x) (fr x) (fp x)) :=
  ((((plt h4 h2).and (plt h5 h3)).and (p_gjUsed h1 h2 h3 h4)).and
    (p_gjEntry h1 h3 h4 h5)).and
    (h5.forall_lt (p_gjEntry (pfstU.comp h1) (pfstU.comp h3) (pfstU.comp h4) psndU).not)

private lemma p_gjIsPivotCol {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {hst : α → List Bool} {frows fcols fp : α → ℕ}
    (h1 : CL ea hst) (h2 : CU ea frows) (h3 : CU ea fcols) (h4 : CU ea fp) :
    CB ea (fun x ↦ gjIsPivotCol (hst x) (frows x) (fcols x) (fp x)) :=
  h2.exists_lt
    (p_gjIsPivot (pfstU.comp h1) (pfstU.comp h2) (pfstU.comp h3) psndU (pfstU.comp h4))

/-- Preprocessing `sys ↦ encodeSelectorSet (xorFreeCols sys)` is computable in polynomial time. -/
theorem computableInPolyTime_xorFreeCols :
    ComputableInPolyTime encodeXor (id : List Bool → List Bool)
      (fun sys ↦ encodeSelectorSet (xorFreeCols sys)) := by
  have hpiv : CB (encodeProdList encodeXor unaryUnit)
      (fun p : XorInstance × ℕ ↦
        !(gjIsPivotCol (xorGJState p.1) p.1.numEqs p.1.numVars p.2)) :=
    (p_gjIsPivotCol (pfstU.comp computableInPolyTime_xorGJState)
      (pfstU.comp computableInPolyTime_xorNumEqs)
      (pfstU.comp computableInPolyTime_xorNumVars) psndU).not
  refine (computableInPolyTime_xorNumVars.build_bool_list hpiv).of_eq fun sys ↦ ?_
  exact encodeSelectorSet_eq_map_range (xorFreeCols sys)
    (fun c ↦ !(gjIsPivotCol (xorGJState sys) sys.numEqs sys.numVars c))
    fun c hc ↦ by simp [xorFreeCols]

/-- Decoding `xorDecoderRaw` is computable in polynomial time. -/
theorem computableInPolyTime_xorDecoderRaw :
    ComputableInPolyTime (encodeProdList encodeXor (id : List Bool → List Bool))
      encodeOptBits xorDecoderRaw := by
  let enc := encodeProdList encodeXor (id : List Bool → List Bool)
  have hst : CL enc (fun p : XorInstance × List Bool ↦ xorGJState p.1) :=
    pfst.comp computableInPolyTime_xorGJState
  have hE : CU enc (fun p : XorInstance × List Bool ↦ p.1.numEqs) :=
    pfst.comp computableInPolyTime_xorNumEqs
  have hV : CU enc (fun p : XorInstance × List Bool ↦ p.1.numVars) :=
    pfst.comp computableInPolyTime_xorNumVars
  have hτ : CL enc (fun p : XorInstance × List Bool ↦ p.2) := psnd
  have hcons : CB enc (fun p : XorInstance × List Bool ↦
      binaryGaussJordanConsistent p.1.numEqs p.1.numVars (xorGJState p.1)) :=
    (hE.forall_lt ((p_gjUsed (pfstU.comp hst) (pfstU.comp hE) (pfstU.comp hV) psndU).or
      (p_gjEntry (pfstU.comp hst) (pfstU.comp hV) psndU (pfstU.comp hV)).not)).of_eq
      fun p ↦ by simp [binaryGaussJordanConsistent_def, gjUsed, gjEntry]
  have hbits : CL enc (fun p : XorInstance × List Bool ↦ xorDecodeBits p.1 p.2) := by
    let encC := encodeProdList enc unaryUnit
    have hc_free := (p_gjIsPivotCol (pfstU.comp hst) (pfstU.comp hE) (pfstU.comp hV) psndU).not
    have hc_τ := pgetD (pfstU.comp hτ) psndU
    let encR := encodeProdList encC unaryUnit
    have hcnt : CU encR (fun q : ((XorInstance × List Bool) × ℕ) × ℕ ↦
        ((List.range q.1.1.1.numVars).filter fun j ↦
          !(decide (j = q.1.2)) && gjEntry (xorGJState q.1.1.1) q.1.1.1.numVars q.2 j &&
            q.1.1.2.getD j false).length) :=
      (pfstU.comp (pfstU.comp hV)).count_lt
        (((peq psndU (pfstU.comp (pfstU.comp psndU))).not.and
          (p_gjEntry (pfstU.comp (pfstU.comp (pfstU.comp hst)))
            (pfstU.comp (pfstU.comp (pfstU.comp hV))) (pfstU.comp psndU) psndU)).and
          (pgetD (pfstU.comp (pfstU.comp (pfstU.comp hτ))) psndU))
    have hr_val : CB encR (fun q : ((XorInstance × List Bool) × ℕ) × ℕ ↦
        gjIsPivot (xorGJState q.1.1.1) q.1.1.1.numEqs q.1.1.1.numVars q.2 q.1.2 &&
          xor (gjEntry (xorGJState q.1.1.1) q.1.1.1.numVars q.2 q.1.1.1.numVars)
            (decide (((List.range q.1.1.1.numVars).filter fun j ↦
              !(decide (j = q.1.2)) && gjEntry (xorGJState q.1.1.1) q.1.1.1.numVars q.2 j &&
                q.1.1.2.getD j false).length % 2 = 1))) :=
      (p_gjIsPivot (pfstU.comp (pfstU.comp hst)) (pfstU.comp (pfstU.comp hE))
        (pfstU.comp (pfstU.comp hV)) psndU (pfstU.comp psndU)).and
        (pxor (p_gjEntry (pfstU.comp (pfstU.comp hst)) (pfstU.comp (pfstU.comp hV)) psndU
            (pfstU.comp (pfstU.comp hV)))
          (peq (pmod hcnt (pconst 2)) (pconst 1)))
    exact (hV.build_bool_list
      (ComputableInPolyTime.ite hc_free hc_τ ((pfstU.comp hE).exists_lt hr_val))).of_eq fun p ↦ by
        rfl
  have hsome : CL enc (fun p : XorInstance × List Bool ↦ true :: xorDecodeBits p.1 p.2) :=
    ((pconst true).prodMk hbits).comp computableInPolyTime_list_cons
  have hraw : CL enc (fun p : XorInstance × List Bool ↦ encodeOptBits (xorDecoderRaw p)) :=
    (ComputableInPolyTime.ite hcons hsome (pconst [false])).of_eq fun p ↦ by
      dsimp only [xorDecoderRaw]
      split_ifs <;> rfl
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := M.outputsFun }⟩

end GaussJordanPolyTime

end GaussJordanRREF

end Papers.arxiv_2606_16063
