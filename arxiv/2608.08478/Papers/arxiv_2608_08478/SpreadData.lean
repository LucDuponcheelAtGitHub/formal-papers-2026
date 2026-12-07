module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitendra Prajapati, "A counterexample to
   the Etzion-Silberstein conjecture", arXiv:2608.08478 (v2), https://arxiv.org/abs/2608.08478v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Kernel-Checked Classification Data for Binary `[4 × 4, 4, 4]` Spread Codes

This module defines a pure Boolean column-packed representation `BMat4` of `4 × 4` binary
matrices and provides kernel-checked (`decide`, zero `native_decide`) finite-search completeness
and left--right equivalence certificates for all binary `[4 × 4, 4, 4]` spread codes normalized
to contain the identity matrix and one of three canonical matrices (`0x4298`, `0x4a18`, `0xc832`).

## Main declarations

* `Papers.arxiv_2608_08478.Vec4`, `Papers.arxiv_2608_08478.BMat4`: pure Boolean 4-vectors and
  column-packed `4 × 4` binary matrices with XOR, matrix-vector product, multiplication, and
  invertibility predicate `BMat4.isInv`.
* `Papers.arxiv_2608_08478.spreadBasisMat`, `Papers.arxiv_2608_08478.spreadComb`,
  `Papers.arxiv_2608_08478.memSpreadSpan`: the three reference spread-code bases and spans.
* `Papers.arxiv_2608_08478.spreadBasis_all_inv`: every nonzero linear combination of each
  reference spread basis is invertible.
* `Papers.arxiv_2608_08478.exists_cert_of_spread`: every normalized spread containing `I` and
  `canonMat idx` admits invertible `L, R` mapping its four basis matrices into one of the three
  reference spread codes.

## Source correspondence

* Supports the full unconditional classification of binary `[4 × 4, 4, 4]` spread codes cited in
  `main.tex` (`arXiv:2608.08478v2`), Section 4 (lines 207--234).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08478

/-- A 4-bit Boolean vector representing an element of `Fin 4 → ZMod 2`. -/
structure Vec4 where
  /-- Coordinate 0. -/
  b0 : Bool
  /-- Coordinate 1. -/
  b1 : Bool
  /-- Coordinate 2. -/
  b2 : Bool
  /-- Coordinate 3. -/
  b3 : Bool
  deriving DecidableEq

namespace Vec4

/-- The zero vector in `Vec4`. -/
def zero : Vec4 := ⟨false, false, false, false⟩

/-- Standard basis vector `e₀`. -/
def e0 : Vec4 := ⟨true, false, false, false⟩

/-- Standard basis vector `e₁`. -/
def e1 : Vec4 := ⟨false, true, false, false⟩

/-- Standard basis vector `e₂`. -/
def e2 : Vec4 := ⟨false, false, true, false⟩

/-- Standard basis vector `e₃`. -/
def e3 : Vec4 := ⟨false, false, false, true⟩

/-- Componentwise XOR (addition over `ZMod 2`). -/
def xor (u v : Vec4) : Vec4 :=
  ⟨u.b0 ^^ v.b0, u.b1 ^^ v.b1, u.b2 ^^ v.b2, u.b3 ^^ v.b3⟩

@[simp] theorem zero_b0 : zero.b0 = false := by rfl
@[simp] theorem zero_b1 : zero.b1 = false := by rfl
@[simp] theorem zero_b2 : zero.b2 = false := by rfl
@[simp] theorem zero_b3 : zero.b3 = false := by rfl

@[simp] theorem e0_b0 : e0.b0 = true := by rfl
@[simp] theorem e0_b1 : e0.b1 = false := by rfl
@[simp] theorem e0_b2 : e0.b2 = false := by rfl
@[simp] theorem e0_b3 : e0.b3 = false := by rfl

@[simp] theorem e1_b0 : e1.b0 = false := by rfl
@[simp] theorem e1_b1 : e1.b1 = true := by rfl
@[simp] theorem e1_b2 : e1.b2 = false := by rfl
@[simp] theorem e1_b3 : e1.b3 = false := by rfl

@[simp] theorem e2_b0 : e2.b0 = false := by rfl
@[simp] theorem e2_b1 : e2.b1 = false := by rfl
@[simp] theorem e2_b2 : e2.b2 = true := by rfl
@[simp] theorem e2_b3 : e2.b3 = false := by rfl

@[simp] theorem e3_b0 : e3.b0 = false := by rfl
@[simp] theorem e3_b1 : e3.b1 = false := by rfl
@[simp] theorem e3_b2 : e3.b2 = false := by rfl
@[simp] theorem e3_b3 : e3.b3 = true := by rfl

@[simp] theorem xor_b0 (u v : Vec4) : (u.xor v).b0 = (u.b0 ^^ v.b0) := by rfl
@[simp] theorem xor_b1 (u v : Vec4) : (u.xor v).b1 = (u.b1 ^^ v.b1) := by rfl
@[simp] theorem xor_b2 (u v : Vec4) : (u.xor v).b2 = (u.b2 ^^ v.b2) := by rfl
@[simp] theorem xor_b3 (u v : Vec4) : (u.xor v).b3 = (u.b3 ^^ v.b3) := by rfl

end Vec4

/-- A column-packed `4 × 4` Boolean matrix representing an element of
`Matrix (Fin 4) (Fin 4) (ZMod 2)`. -/
structure BMat4 where
  /-- Column 0. -/
  c0 : Vec4
  /-- Column 1. -/
  c1 : Vec4
  /-- Column 2. -/
  c2 : Vec4
  /-- Column 3. -/
  c3 : Vec4
  deriving DecidableEq

namespace BMat4

/-- The `4 × 4` identity matrix in `BMat4`. -/
def id : BMat4 := ⟨Vec4.e0, Vec4.e1, Vec4.e2, Vec4.e3⟩

/-- Entrywise XOR (matrix addition over `ZMod 2`). -/
def xor (A B : BMat4) : BMat4 :=
  ⟨A.c0.xor B.c0, A.c1.xor B.c1, A.c2.xor B.c2, A.c3.xor B.c3⟩

/-- Matrix-vector product `A *ᵥ v` over `ZMod 2`. -/
def mulVec (A : BMat4) (v : Vec4) : Vec4 :=
  let t0 := if v.b0 then A.c0 else Vec4.zero
  let t1 := if v.b1 then A.c1 else Vec4.zero
  let t2 := if v.b2 then A.c2 else Vec4.zero
  let t3 := if v.b3 then A.c3 else Vec4.zero
  (t0.xor t1).xor (t2.xor t3)

/-- Matrix multiplication `A * B` over `ZMod 2`. -/
def mul (A B : BMat4) : BMat4 :=
  ⟨A.mulVec B.c0, A.mulVec B.c1, A.mulVec B.c2, A.mulVec B.c3⟩

/-- Column-1 linear independence check given column 0. -/
def ok1 (c0 c1 : Vec4) : Bool :=
  c1 != Vec4.zero && c1 != c0

/-- Column-2 linear independence check given columns 0 and 1. -/
def ok2 (c0 c1 c2 : Vec4) : Bool :=
  c2 != Vec4.zero && c2 != c0 && c2 != c1 && c2 != c0.xor c1

/-- Column-3 linear independence check given columns 0, 1, and 2. -/
def ok3 (c0 c1 c2 c3 : Vec4) : Bool :=
  let s01 := c0.xor c1
  let s02 := c0.xor c2
  let s12 := c1.xor c2
  let s012 := s01.xor c2
  c3 != Vec4.zero && c3 != c0 && c3 != c1 && c3 != s01 &&
    c3 != c2 && c3 != s02 && c3 != s12 && c3 != s012

/-- Invertibility test on `BMat4`: the four columns are linearly independent over `ZMod 2`. -/
def isInv (A : BMat4) : Bool :=
  A.c0 != Vec4.zero && ok1 A.c0 A.c1 && ok2 A.c0 A.c1 A.c2 && ok3 A.c0 A.c1 A.c2 A.c3

/-- Decode a 16-bit integer (bit `4 * i + j` = entry `(i, j)`) into `BMat4`. -/
def ofUInt16 (w : UInt16) : BMat4 :=
  let bit (k : Nat) : Bool := ((w.toNat >>> k) &&& 1) == 1
  ⟨⟨bit 0, bit 4, bit 8, bit 12⟩,
   ⟨bit 1, bit 5, bit 9, bit 13⟩,
   ⟨bit 2, bit 6, bit 10, bit 14⟩,
   ⟨bit 3, bit 7, bit 11, bit 15⟩⟩

@[simp] theorem id_c0 : id.c0 = Vec4.e0 := by rfl
@[simp] theorem id_c1 : id.c1 = Vec4.e1 := by rfl
@[simp] theorem id_c2 : id.c2 = Vec4.e2 := by rfl
@[simp] theorem id_c3 : id.c3 = Vec4.e3 := by rfl

@[simp] theorem xor_c0 (A B : BMat4) : (A.xor B).c0 = A.c0.xor B.c0 := by rfl
@[simp] theorem xor_c1 (A B : BMat4) : (A.xor B).c1 = A.c1.xor B.c1 := by rfl
@[simp] theorem xor_c2 (A B : BMat4) : (A.xor B).c2 = A.c2.xor B.c2 := by rfl
@[simp] theorem xor_c3 (A B : BMat4) : (A.xor B).c3 = A.c3.xor B.c3 := by rfl

theorem mulVec_def (A : BMat4) (v : Vec4) :
    A.mulVec v =
      ((if v.b0 then A.c0 else Vec4.zero).xor (if v.b1 then A.c1 else Vec4.zero)).xor
        ((if v.b2 then A.c2 else Vec4.zero).xor (if v.b3 then A.c3 else Vec4.zero)) := by rfl

@[simp] theorem mul_c0 (A B : BMat4) : (A.mul B).c0 = A.mulVec B.c0 := by rfl
@[simp] theorem mul_c1 (A B : BMat4) : (A.mul B).c1 = A.mulVec B.c1 := by rfl
@[simp] theorem mul_c2 (A B : BMat4) : (A.mul B).c2 = A.mulVec B.c2 := by rfl
@[simp] theorem mul_c3 (A B : BMat4) : (A.mul B).c3 = A.mulVec B.c3 := by rfl

theorem isInv_def (A : BMat4) :
    A.isInv = (A.c0 != Vec4.zero && ok1 A.c0 A.c1 &&
      ok2 A.c0 A.c1 A.c2 && ok3 A.c0 A.c1 A.c2 A.c3) := by rfl

theorem ok1_def (c0 c1 : Vec4) : ok1 c0 c1 = (c1 != Vec4.zero && c1 != c0) := by rfl

theorem ok2_def (c0 c1 c2 : Vec4) :
    ok2 c0 c1 c2 = (c2 != Vec4.zero && c2 != c0 && c2 != c1 && c2 != c0.xor c1) := by rfl

theorem ok3_def (c0 c1 c2 c3 : Vec4) :
    ok3 c0 c1 c2 c3 =
      (c3 != Vec4.zero && c3 != c0 && c3 != c1 && c3 != c0.xor c1 &&
        c3 != c2 && c3 != c0.xor c2 && c3 != c1.xor c2 && c3 != (c0.xor c1).xor c2) := by rfl

theorem ofUInt16_def (w : UInt16) :
    ofUInt16 w =
      ⟨⟨((w.toNat >>> 0) &&& 1) == 1, ((w.toNat >>> 4) &&& 1) == 1,
        ((w.toNat >>> 8) &&& 1) == 1, ((w.toNat >>> 12) &&& 1) == 1⟩,
       ⟨((w.toNat >>> 1) &&& 1) == 1, ((w.toNat >>> 5) &&& 1) == 1,
        ((w.toNat >>> 9) &&& 1) == 1, ((w.toNat >>> 13) &&& 1) == 1⟩,
       ⟨((w.toNat >>> 2) &&& 1) == 1, ((w.toNat >>> 6) &&& 1) == 1,
        ((w.toNat >>> 10) &&& 1) == 1, ((w.toNat >>> 14) &&& 1) == 1⟩,
       ⟨((w.toNat >>> 3) &&& 1) == 1, ((w.toNat >>> 7) &&& 1) == 1,
        ((w.toNat >>> 11) &&& 1) == 1, ((w.toNat >>> 15) &&& 1) == 1⟩⟩ := by rfl

end BMat4

private abbrev v0 : Vec4 := ⟨false, false, false, false⟩
private abbrev v1 : Vec4 := ⟨true, false, false, false⟩
private abbrev v2 : Vec4 := ⟨false, true, false, false⟩
private abbrev v3 : Vec4 := ⟨true, true, false, false⟩
private abbrev v4 : Vec4 := ⟨false, false, true, false⟩
private abbrev v5 : Vec4 := ⟨true, false, true, false⟩
private abbrev v6 : Vec4 := ⟨false, true, true, false⟩
private abbrev v7 : Vec4 := ⟨true, true, true, false⟩
private abbrev v8 : Vec4 := ⟨false, false, false, true⟩
private abbrev v9 : Vec4 := ⟨true, false, false, true⟩
private abbrev vA : Vec4 := ⟨false, true, false, true⟩
private abbrev vB : Vec4 := ⟨true, true, false, true⟩
private abbrev vC : Vec4 := ⟨false, false, true, true⟩
private abbrev vD : Vec4 := ⟨true, false, true, true⟩
private abbrev vE : Vec4 := ⟨false, true, true, true⟩
private abbrev vF : Vec4 := ⟨true, true, true, true⟩

private def allVec4 : List Vec4 :=
  [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, vA, vB, vC, vD, vE, vF]

private theorem mem_allVec4 (v : Vec4) : v ∈ allVec4 := by
  rcases v with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- The three canonical matrices `A₀` (`0x4298`), `A₁` (`0x4a18`), and `A₂` (`0xc832`). -/
def canonMat : Fin 3 → BMat4
  | ⟨0, _⟩ => ⟨v2, v4, v8, v3⟩
  | ⟨1, _⟩ => ⟨v2, v4, v8, v5⟩
  | ⟨2, _⟩ => ⟨v2, v3, v8, vC⟩

/-- Each `canonMat` matches its `UInt16` encoding. -/
theorem canonMat_eq_ofUInt16 :
    canonMat 0 = BMat4.ofUInt16 0x4298 ∧
    canonMat 1 = BMat4.ofUInt16 0x4a18 ∧
    canonMat 2 = BMat4.ofUInt16 0xc832 := by
  decide

/-- Column 0 of every canonical matrix is `e₁`. -/
theorem canonMat_c0 (idx : Fin 3) : (canonMat idx).c0 = Vec4.e1 := by
  rcases idx with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ => rfl

/-- The four columns of `canonMat 2` (`diag(C₂, C₂)`). -/
theorem canonMat_two_cols :
    (canonMat 2).c0 = Vec4.e1 ∧
    (canonMat 2).c1 = Vec4.e0.xor Vec4.e1 ∧
    (canonMat 2).c2 = Vec4.e3 ∧
    (canonMat 2).c3 = Vec4.e2.xor Vec4.e3 := by
  decide

/-- Any `4 × 4` companion matrix `M` over `ZMod 2` with both `M` and `M + I` invertible is one of
the four matrices `canonMat 0`, `canonMat 1`, `0xc218`, or `0xca98`. -/
theorem companion_four_cases (c3 : Vec4)
    (h1 : (BMat4.mk Vec4.e1 Vec4.e2 Vec4.e3 c3).isInv = true)
    (h2 : ((BMat4.mk Vec4.e1 Vec4.e2 Vec4.e3 c3).xor BMat4.id).isInv = true) :
    BMat4.mk Vec4.e1 Vec4.e2 Vec4.e3 c3 = canonMat 0 ∨
    BMat4.mk Vec4.e1 Vec4.e2 Vec4.e3 c3 = canonMat 1 ∨
    BMat4.mk Vec4.e1 Vec4.e2 Vec4.e3 c3 = BMat4.ofUInt16 0xc218 ∨
    BMat4.mk Vec4.e1 Vec4.e2 Vec4.e3 c3 = BMat4.ofUInt16 0xca98 := by
  rcases c3 with ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3
  all_goals first
    | exact Or.inl (by decide)
    | exact Or.inr (Or.inl (by decide))
    | exact Or.inr (Or.inr (Or.inl (by decide)))
    | exact Or.inr (Or.inr (Or.inr (by decide)))
    | (exfalso; revert h1 h2; decide)


/-- The four `BMat4` basis matrices of the three reference spread codes (`0 = field`, `1 = II`,
`2 = III`). -/
def spreadBasisMat : Fin 3 → Fin 4 → BMat4
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨v3, v5, v1, vB⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨v6, v1, vB, v3⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨v7, vB, v3, v6⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨vC, v3, v6, v7⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨v5, vF, v1, v6⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨v1, v2, v4, v8⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨v7, vC, v9, vA⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨vB, v7, v6, v3⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨v2, vF, v5, v1⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨vF, v7, v9, v2⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨v1, v2, v4, v8⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨v8, v9, v2, v4⟩

/-- Linear combination of the four basis matrices of reference spread class `cls`. -/
def spreadComb (cls : Fin 3) (a0 a1 a2 a3 : Bool) : BMat4 :=
  let t0 := if a0 then spreadBasisMat cls 0 else ⟨v0, v0, v0, v0⟩
  let t1 := if a1 then spreadBasisMat cls 1 else ⟨v0, v0, v0, v0⟩
  let t2 := if a2 then spreadBasisMat cls 2 else ⟨v0, v0, v0, v0⟩
  let t3 := if a3 then spreadBasisMat cls 3 else ⟨v0, v0, v0, v0⟩
  (t0.xor t1).xor (t2.xor t3)

theorem spreadComb_def (cls : Fin 3) (a0 a1 a2 a3 : Bool) :
    spreadComb cls a0 a1 a2 a3 =
      ((if a0 then spreadBasisMat cls 0 else ⟨Vec4.zero, Vec4.zero, Vec4.zero, Vec4.zero⟩).xor
       (if a1 then spreadBasisMat cls 1 else ⟨Vec4.zero, Vec4.zero, Vec4.zero, Vec4.zero⟩)).xor
      ((if a2 then spreadBasisMat cls 2 else ⟨Vec4.zero, Vec4.zero, Vec4.zero, Vec4.zero⟩).xor
       (if a3 then spreadBasisMat cls 3 else ⟨Vec4.zero, Vec4.zero, Vec4.zero, Vec4.zero⟩)) := by
  rfl

private abbrev mkM (c0 c1 c2 c3 : Vec4) : BMat4 := ⟨c0, c1, c2, c3⟩

private def spreadList0 : List BMat4 := [
  mkM v0 v0 v0 v0, mkM vC v3 v6 v7, mkM v7 vB v3 v6, mkM vB v8 v5 v1,
  mkM v6 v1 vB v3, mkM vA v2 vD v4, mkM v1 vA v8 v5, mkM vD v9 vE v2,
  mkM v3 v5 v1 vB, mkM vF v6 v7 vC, mkM v4 vE v2 vD, mkM v8 vD v4 vA,
  mkM v5 v4 vA v8, mkM v9 v7 vC vF, mkM v2 vF v9 vE, mkM vE vC vF v9
]

private def spreadList1 : List BMat4 := [
  mkM v0 v0 v0 v0, mkM vB v7 v6 v3, mkM v7 vC v9 vA, mkM vC vB vF v9,
  mkM v1 v2 v4 v8, mkM vA v5 v2 vB, mkM v6 vE vD v2, mkM vD v9 vB v1,
  mkM v5 vF v1 v6, mkM vE v8 v7 v5, mkM v2 v3 v8 vC, mkM v9 v4 vE vF,
  mkM v4 vD v5 vE, mkM vF vA v3 vD, mkM v3 v1 vC v4, mkM v8 v6 vA v7
]

private def spreadList2 : List BMat4 := [
  mkM v0 v0 v0 v0, mkM v8 v9 v2 v4, mkM v1 v2 v4 v8, mkM v9 vB v6 vC,
  mkM vF v7 v9 v2, mkM v7 vE vB v6, mkM vE v5 vD vA, mkM v6 vC vF vE,
  mkM v2 vF v5 v1, mkM vA v6 v7 v5, mkM v3 vD v1 v9, mkM vB v4 v3 vD,
  mkM vD v8 vC v3, mkM v5 v1 vE v7, mkM vC vA v8 vB, mkM v4 v3 vA vF
]

private def spreadList : Fin 3 → List BMat4
  | ⟨0, _⟩ => spreadList0
  | ⟨1, _⟩ => spreadList1
  | ⟨2, _⟩ => spreadList2

/-- Decidable membership in the 16-element span of reference spread class `cls`. -/
def memSpreadSpan (cls : Fin 3) (M : BMat4) : Bool :=
  (spreadList cls).contains M

private theorem spreadList_eq_combs (cls : Fin 3) :
    spreadList cls =
      ([false, true].flatMap fun a0 =>
       [false, true].flatMap fun a1 =>
       [false, true].flatMap fun a2 =>
       [false, true].map fun a3 =>
         spreadComb cls a0 a1 a2 a3) := by
  rcases cls with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ => rfl

/-- `memSpreadSpan cls M = true` iff `M` is a Boolean linear combination of the four basis
matrices of class `cls`. -/
theorem memSpreadSpan_eq_true_iff (cls : Fin 3) (M : BMat4) :
    memSpreadSpan cls M = true ↔ ∃ a0 a1 a2 a3 : Bool, spreadComb cls a0 a1 a2 a3 = M := by
  rw [memSpreadSpan, List.contains_iff_mem, spreadList_eq_combs]
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a0, _, a1, _, a2, _, a3, _, h⟩
    exact ⟨a0, a1, a2, a3, h⟩
  · rintro ⟨a0, a1, a2, a3, h⟩
    exact ⟨a0, by cases a0 <;> simp, a1, by cases a1 <;> simp,
      a2, by cases a2 <;> simp, a3, by cases a3 <;> simp, h⟩

/-- Every basis matrix of the three reference spreads matches its `UInt16` encoding. -/
theorem spreadBasisMat_eq_ofUInt16 :
    spreadBasisMat 0 0 = BMat4.ofUInt16 0x829f ∧
    spreadBasisMat 0 1 = BMat4.ofUInt16 0x41de ∧
    spreadBasisMat 0 2 = BMat4.ofUInt16 0x29f7 ∧
    spreadBasisMat 0 3 = BMat4.ofUInt16 0x1dea ∧
    spreadBasisMat 1 0 = BMat4.ofUInt16 0x2ba7 ∧
    spreadBasisMat 1 1 = BMat4.ofUInt16 0x8421 ∧
    spreadBasisMat 1 2 = BMat4.ofUInt16 0xe395 ∧
    spreadBasisMat 1 3 = BMat4.ofUInt16 0x16fb ∧
    spreadBasisMat 2 0 = BMat4.ofUInt16 0x263e ∧
    spreadBasisMat 2 1 = BMat4.ofUInt16 0x53b7 ∧
    spreadBasisMat 2 2 = BMat4.ofUInt16 0x8421 ∧
    spreadBasisMat 2 3 = BMat4.ofUInt16 0x3842 := by
  decide

/-- Every nonzero linear combination of each reference spread basis is invertible. -/
theorem spreadBasis_all_inv (cls : Fin 3) (a0 a1 a2 a3 : Bool)
    (h : (a0 || a1 || a2 || a3) = true) :
    (spreadComb cls a0 a1 a2 a3).isInv = true := by
  rcases cls with ⟨n, hn⟩
  match n, hn with
  | 0, _ | 1, _ | 2, _ =>
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> simp_all <;> decide

/-- Explicit LR-equivalence reducing companion matrix `0xc218` to `canonMat 0`. -/
theorem canonA1_lr :
    (BMat4.ofUInt16 0x2491).isInv = true ∧
    (BMat4.ofUInt16 0x1248).isInv = true ∧
    ((BMat4.ofUInt16 0x2491).mul (BMat4.ofUInt16 0xc218)).mul (BMat4.ofUInt16 0x1248) =
      BMat4.id ∧
    ((BMat4.ofUInt16 0x2491).mul BMat4.id).mul (BMat4.ofUInt16 0x1248) = canonMat 0 := by
  decide

/-- Explicit LR-equivalence reducing `comp(1,1,1,1) + I` (`0xca98 ^^^ 0x8421`) to `canonMat 0`. -/
theorem comp1111_lr :
    (BMat4.ofUInt16 0xe481).isInv = true ∧
    (BMat4.ofUInt16 0x92f8).isInv = true ∧
    ((BMat4.ofUInt16 0xe481).mul ((BMat4.ofUInt16 0xca98).xor BMat4.id)).mul
      (BMat4.ofUInt16 0x92f8) = BMat4.id ∧
    ((BMat4.ofUInt16 0xe481).mul BMat4.id).mul (BMat4.ofUInt16 0x92f8) = canonMat 0 := by
  decide

/-- Invertibility of the four translates `X`, `X + I`, `X + A`, `X + A + I`. -/
def isSpread3 (A X : BMat4) : Bool :=
  X.isInv && (X.xor BMat4.id).isInv && (X.xor A).isInv &&
    ((X.xor A).xor BMat4.id).isInv

/-- Unfolding characterization of `isSpread3`. -/
theorem isSpread3_eq_true_iff (A X : BMat4) :
    isSpread3 A X = true ↔
      X.isInv = true ∧ (X.xor BMat4.id).isInv = true ∧
      (X.xor A).isInv = true ∧ ((X.xor A).xor BMat4.id).isInv = true := by
  simp only [isSpread3, Bool.and_eq_true, and_assoc]

private def ok1Four (A : BMat4) (c0 c1 : Vec4) : Bool :=
  BMat4.ok1 c0 c1 &&
  BMat4.ok1 (c0.xor Vec4.e0) (c1.xor Vec4.e1) &&
  BMat4.ok1 (c0.xor A.c0) (c1.xor A.c1) &&
  BMat4.ok1 ((c0.xor A.c0).xor Vec4.e0) ((c1.xor A.c1).xor Vec4.e1)

private def ok2Four (A : BMat4) (c0 c1 c2 : Vec4) : Bool :=
  BMat4.ok2 c0 c1 c2 &&
  BMat4.ok2 (c0.xor Vec4.e0) (c1.xor Vec4.e1) (c2.xor Vec4.e2) &&
  BMat4.ok2 (c0.xor A.c0) (c1.xor A.c1) (c2.xor A.c2) &&
  BMat4.ok2 ((c0.xor A.c0).xor Vec4.e0) ((c1.xor A.c1).xor Vec4.e1)
    ((c2.xor A.c2).xor Vec4.e2)

private def ok3Four (A : BMat4) (c0 c1 c2 c3 : Vec4) : Bool :=
  BMat4.ok3 c0 c1 c2 c3 &&
  BMat4.ok3 (c0.xor Vec4.e0) (c1.xor Vec4.e1) (c2.xor Vec4.e2) (c3.xor Vec4.e3) &&
  BMat4.ok3 (c0.xor A.c0) (c1.xor A.c1) (c2.xor A.c2) (c3.xor A.c3) &&
  BMat4.ok3 ((c0.xor A.c0).xor Vec4.e0) ((c1.xor A.c1).xor Vec4.e1)
    ((c2.xor A.c2).xor Vec4.e2) ((c3.xor A.c3).xor Vec4.e3)

private theorem okFour_of_isSpread3 (A X : BMat4) (h : isSpread3 A X = true) :
    ok1Four A X.c0 X.c1 = true ∧
    ok2Four A X.c0 X.c1 X.c2 = true ∧
    ok3Four A X.c0 X.c1 X.c2 X.c3 = true := by
  simp only [isSpread3, BMat4.isInv, BMat4.xor, BMat4.id, ok1Four, ok2Four, ok3Four,
    Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨_, h1a⟩, h2a⟩, h3a⟩, ⟨⟨⟨_, h1b⟩, h2b⟩, h3b⟩⟩,
    ⟨⟨⟨_, h1c⟩, h2c⟩, h3c⟩⟩, ⟨⟨⟨_, h1d⟩, h2d⟩, h3d⟩⟩
  exact ⟨⟨⟨⟨h1a, h1b⟩, h1c⟩, h1d⟩, ⟨⟨⟨h2a, h2b⟩, h2c⟩, h2d⟩, ⟨⟨⟨h3a, h3b⟩, h3c⟩, h3d⟩⟩

private def checkColList (A : BMat4) (c0 : Vec4) (valid : List BMat4) : Bool :=
  allVec4.all fun c1 =>
    if ok1Four A c0 c1 then
      allVec4.all fun c2 =>
        if ok2Four A c0 c1 c2 then
          allVec4.all fun c3 =>
            if ok3Four A c0 c1 c2 c3 then
              valid.contains ⟨c0, c1, c2, c3⟩
            else true
        else true
    else true

private theorem mem_of_checkColList (A : BMat4) (c0 : Vec4) (valid : List BMat4)
    (hchk : checkColList A c0 valid = true) (X : BMat4) (hc0 : X.c0 = c0)
    (hsp : isSpread3 A X = true) : X ∈ valid := by
  rcases okFour_of_isSpread3 A X hsp with ⟨h1, h2, h3⟩
  rcases X with ⟨xc0, c1, c2, c3⟩
  dsimp only at hc0 h1 h2 h3
  subst hc0
  rw [checkColList, List.all_eq_true] at hchk
  have hc1 := hchk c1 (mem_allVec4 c1)
  simp only [h1, ↓reduceIte, List.all_eq_true] at hc1
  have hc2 := hc1 c2 (mem_allVec4 c2)
  simp only [h2, ↓reduceIte, List.all_eq_true] at hc2
  have hc3 := hc2 c3 (mem_allVec4 c3)
  simp only [h3, ↓reduceIte, List.contains_iff_mem] at hc3
  exact hc3

private structure CCert where
  C : BMat4
  cls : Fin 3
  L : BMat4
  R : BMat4

private abbrev mkB (c1 c2 c3 : Vec4) : BMat4 := ⟨v4, c1, c2, c3⟩
private abbrev mkC (c1 c2 c3 : Vec4) : BMat4 := ⟨v8, c1, c2, c3⟩
private abbrev cc (c1 c2 c3 : Vec4) (cls : Fin 3)
    (l0 l1 l2 l3 r0 r1 r2 r3 : Vec4) : CCert :=
  ⟨⟨v8, c1, c2, c3⟩, cls, ⟨l0, l1, l2, l3⟩, ⟨r0, r1, r2, r3⟩⟩

private def validC0 : List BMat4 := [
  mkC v1 v3 vE, mkC v1 v5 vF, mkC v1 v6 v4, mkC v1 v6 v5, mkC v1 vF v5,
  mkC v1 vF vD, mkC v3 v1 vF, mkC v3 v6 vC, mkC v5 v1 v7, mkC v5 vE v7,
  mkC v7 v5 v6, mkC v7 vA vE, mkC v9 vA v5, mkC v9 vA v7, mkC v9 vB v6,
  mkC v9 vE vC, mkC vA v1 vF, mkC vA v3 v5, mkC vA v9 vF, mkC vA vF v6,
  mkC vC v1 vE, mkC vC v9 v7, mkC vC vB v5, mkC vC vF v5, mkC vF v6 v4,
  mkC vF vA vE, mkC vF vB v6, mkC vF vB vD
]

private def validC1 : List BMat4 := [
  mkC v1 v3 v7, mkC v1 v5 vE, mkC v1 vA v4, mkC v1 vA vE, mkC v1 vF v4,
  mkC v1 vF vC, mkC v3 v1 v7, mkC v3 v6 v4, mkC v3 vA v4, mkC v3 vA vC,
  mkC v3 vE v7, mkC v3 vE vC, mkC v5 v1 v2, mkC v5 v6 v2, mkC v5 v6 v9,
  mkC v5 vE vA, mkC v7 v5 v3, mkC v7 v9 vA, mkC v7 v9 vB, mkC v7 vA v9,
  mkC v9 vA vC, mkC v9 vA vE, mkC v9 vB v4, mkC v9 vE vC, mkC vA v1 vE,
  mkC vA v3 vC, mkC vA v9 v7, mkC vA vF v4, mkC vC v1 v2, mkC vC v5 v3,
  mkC vC v5 vB, mkC vC v9 vA, mkC vC vB v2, mkC vC vF v9, mkC vF v1 v3,
  mkC vF v1 vA, mkC vF v6 v2, mkC vF vA v3, mkC vF vB v2, mkC vF vB v9
]

private def validC2 : List BMat4 := [
  mkC v4 v1 v3, mkC v4 v3 v2, mkC v4 v6 v9, mkC v4 v6 vD, mkC v4 vA v5,
  mkC v4 vA vD, mkC v4 vE v5, mkC v4 vE v9, mkC v5 v1 v7, mkC v5 v1 vE,
  mkC v5 v6 v7, mkC v5 v6 v9, mkC v5 v9 v3, mkC v5 vB v2, mkC v5 vF v9,
  mkC v5 vF vE, mkC v6 v1 vB, mkC v6 v3 vA, mkC v6 v5 v2, mkC v6 v5 v7,
  mkC v6 vA v7, mkC v6 vA vD, mkC v6 vF v2, mkC v6 vF vD, mkC v7 v3 v5,
  mkC v7 v3 vE, mkC v7 v5 v3, mkC v7 v5 vE, mkC v7 v9 vB, mkC v7 vB vA,
  mkC v7 vE v3, mkC v7 vE v5, mkC vC v5 vA, mkC vC v6 vB, mkC vC v9 vE,
  mkC vC vB vD, mkC vC vE v7, mkC vC vF v5, mkC vD v1 vA, mkC vD v3 vA,
  mkC vD v9 vB, mkC vD vA vB, mkC vD vE v9, mkC vD vF v9, mkC vE v9 v2,
  mkC vE v9 v3, mkC vE vA v5, mkC vE vA v7, mkC vE vB v9, mkC vE vB vA,
  mkC vF v1 vB, mkC vF v3 v9, mkC vF v5 vE, mkC vF v6 vD, mkC vF vA v3,
  mkC vF vB v2
]

private def groups0 : List (BMat4 × List CCert) := [
  (mkB v8 v3 v1, [cc v5 v1 v7 2 v8 v7 v3 v2 v3 v2 vD v8]),
  (mkB v8 v3 v6, [cc v3 v6 vC 0 vF v7 v3 v1 vE v6 vF v3]),
  (mkB v8 v9 v6, [cc vF v6 v4 2 v8 v1 v3 v7 v9 v8 v3 v6]),
  (mkB v8 vF vA, [cc v9 vA v5 2 v7 v9 v2 v4 vE v1 v2 v4]),
  (mkB v9 v2 v1, [cc vA vF v6 1 vB v3 v4 v5 vB vF v1 vC, cc vC v9 v7 1 vE vB v3 v4 v5 vD v2 vB]),
  (mkB v9 v2 v7, [cc v7 v5 v6 2 v5 vB v3 v4 v9 vD v8 v6]),
  (mkB v9 v6 v7, []),
  (mkB v9 v7 v2, []),
  (mkB vA v3 v1, []),
  (mkB vA vD v2, [cc v1 vF vD 2 vD v3 v8 v7 v3 v5 v1 v9, cc vF v6 v4 2 v2 v9 v6 v7 vB vF vE v3]),
  (mkB vA vD vF, []),
  (mkB vA vF v9, []),
  (mkB vB v3 v2, []),
  (mkB vB v9 v7, []),
  (mkB vB vA v2, []),
  (mkB vB vA v9, [cc v3 v1 vF 2 v9 v2 v1 v5 v4 v2 vC v5, cc vA vF v6 2 vA v3 v4 v5 v1 vA v6 v8]),
  (mkB vC v3 v2, [cc v9 vE vC 2 vA v6 v2 v3 v7 vA vF v1]),
  (mkB vC v5 vA, [cc v9 vE vC 2 v9 v7 v6 v2 v4 vB v5 v3, cc vF vB vD 2 v3 vB v4 v2 vF vD vE vB]),
  (mkB vC v7 v9, [
    cc v1 v5 vF 2 vE v8 v3 v7 vD v3 v8 v7, cc v7 v5 v6 2 vA v3 v5 v2 v7 v1 v9 vB,
    cc v9 vA v7 2 v6 v9 v5 v4 v7 v1 vD v4, cc vF vA vE 1 vF v8 v2 v4 v5 vD v9 vF
  ]),
  (mkB vC v9 v7, [cc v9 vB v6 2 vA v3 v1 v6 vF vA vD v1]),
  (mkB vC v9 vF, []),
  (mkB vC vD v2, []),
  (mkB vD v3 v6, [cc vA v9 vF 2 vC vA v7 v4 v7 vB v8 v9]),
  (mkB vD v5 vF, [cc vA vF v6 2 v9 v1 v7 v5 v9 vF v3 vD, cc vC vB v5 2 vA v8 v7 v3 v6 v4 v9 v3]),
  (mkB vD v6 vE, [
    cc v3 v1 vF 2 v5 v9 v7 v1 vF vC v4 v1, cc v5 v1 v7 2 v5 vA v4 v3 v9 vB v3 v6,
    cc vA v9 vF 2 vA v7 v1 v5 v6 v7 v9 vD, cc vC v9 v7 1 v5 v8 v7 v1 v3 vA vF v8
  ]),
  (mkB vD vA vF, []),
  (mkB vD vF v1, []),
  (mkB vD vF vE, [cc vA v1 vF 2 vA v4 v1 v3 v4 vC v2 vD]),
  (mkB vE v5 v6, [cc v9 vA v7 2 v9 v5 v4 v6 vF v2 v5 vB]),
  (mkB vE v5 v7, [
    cc v9 vA v5 2 v8 v3 v7 v6 vF v8 v4 vA, cc v9 vB v6 2 v9 v2 v4 v7 v6 vB v7 v9,
    cc vF vA vE 1 vB v1 v6 v4 v5 vD v1 v2, cc vF vB vD 2 vA v1 v6 v4 v5 v1 vD v3
  ]),
  (mkB vF vA v9, [cc v1 v5 vF 2 vA v7 v4 v6 vA vC v4 vD, cc vA v1 vF 2 vF vA v3 v4 v2 v7 vC v3]),
  (mkB vF vD v7, [cc v7 vA vE 2 vB v4 v6 v7 v3 v8 v7 v6, cc vA vF v6 2 v8 v2 v6 v5 v4 v7 vB v5])
]

private def groups1a : List (BMat4 × List CCert) := [
  (mkB v8 v3 v1, [cc v3 v1 v7 2 v8 v7 v3 v6 vC vA v9 v2, cc v5 v6 v2 2 v8 v6 v7 v5 vE vA vD v5]),
  (mkB v8 v3 v6, [cc v5 v1 v2 2 v8 v2 v7 v1 v8 v2 vE v1]),
  (mkB v8 v9 vB, [cc vF v6 v2 2 vA v1 v7 v2 vC v2 vF v4]),
  (mkB v8 vF v1, [cc v9 vA vE 2 vB v1 v4 v2 vD vB vF vA]),
  (mkB v9 v2 v1, [cc v1 v3 v7 2 vA v1 v6 v3 vD v6 v9 vA]),
  (mkB v9 v2 v7, []),
  (mkB v9 v6 vC, [cc v7 v9 vB 2 v8 v1 v4 v2 v5 v9 v1 vB]),
  (mkB v9 v7 vF, [cc v7 vA v9 2 v8 v4 v1 v7 vC v3 v9 vD]),
  (mkB vA v3 vC, [cc vF v1 vA 2 vB v3 v5 v2 v5 v4 v7 vB]),
  (mkB vA v5 v2, [
    cc v1 vA v4 1 vA v3 v5 v1 v3 vC vD v5, cc v1 vF vC 2 vA v1 v6 v2 v1 v4 v6 vE,
    cc v9 vB v4 2 vA v3 v6 v1 v4 v5 v7 vF, cc v9 vE vC 2 vA v2 v6 v3 v5 v1 v3 vB
  ]),
  (mkB vA v5 v7, [cc v1 vA vE 2 vA v6 v1 v3 vE v8 v1 vB, cc v1 vF v4 2 v9 v7 v4 v2 v2 v3 v9 vC]),
  (mkB vA vD v2, [cc v1 vF v4 2 vB v3 v1 v6 v6 vF vA v4, cc v9 vA vC 2 v8 v9 v3 v4 vA v1 v9 v4]),
  (mkB vA vD vF, [cc v9 vA vE 2 v8 v2 v5 v3 v6 vD v9 vC]),
  (mkB vA vF v7, [cc v1 vA v4 2 vB v3 v5 v1 vD vE vB vA, cc v7 vA v9 2 v9 vB v7 v4 vD vB v4 v7]),
  (mkB vB v3 v9, [cc vA v1 vE 2 v3 v8 v2 v7 v5 v4 v9 v2]),
  (mkB vB v5 v2, [cc v3 vA v4 2 vA v6 v1 v3 v6 vF v5 v2, cc v3 vE vC 2 v9 v1 v4 v7 v3 v1 vE v4]),
  (mkB vB v5 v6, [
    cc v3 vA vC 1 v3 v9 v1 v4 vA v2 v7 v4, cc v3 vE v7 2 v1 vA v2 v7 v9 vB vE vF,
    cc vC vB v2 2 vA v4 v6 v3 v1 v4 vA vC, cc vC vF v9 2 v3 v8 v1 v4 vA v7 v2 v3
  ]),
  (mkB vB v9 vE, [cc v3 v6 v4 2 vB v7 v5 v3 v5 v4 vD vF, cc v5 v6 v9 2 v9 v3 v6 v1 v3 v4 vC v6]),
  (mkB vB vA v2, [cc vC v5 vB 2 v8 v3 v4 v1 v9 v3 vE v5]),
  (mkB vB vA v9, [cc v3 v1 v7 2 v3 v8 v6 v7 v8 v6 v3 v4, cc vC v5 v3 2 v8 v5 v6 v2 v6 v3 vE vF])
]

private def groups1b : List (BMat4 × List CCert) := [
  (mkB vC v3 v9, [cc v7 v9 vA 2 v3 v8 v6 v7 v1 v7 vC vE, cc vF v1 v3 2 vA v1 v5 v6 vF vD vE v6]),
  (mkB vC v5 vF, [
    cc v1 vF vC 2 v8 vA v4 v7 v9 v8 vE v3, cc v7 vA v9 1 v8 v9 v6 v4 v2 v8 v5 v6,
    cc v9 vE vC 2 v3 v9 v7 v1 v6 vD v7 v3, cc vF vB v9 2 v9 v7 v1 v4 v3 vC v9 vB
  ]),
  (mkB vC v7 v9, [cc v9 vA vE 2 v9 v3 v7 v1 vB v6 v2 v7, cc vF vA v3 2 v1 v9 v2 v6 v5 vE v1 v2]),
  (mkB vC vD v2, [cc vF vA v3 2 vA v3 v6 v7 vF v3 vE vA]),
  (mkB vD v3 vB, [cc v3 vE vC 2 vB v3 v1 v6 v7 v1 v8 vD, cc vC v1 v2 2 v6 v5 v8 v7 vB v3 vE vC]),
  (mkB vD v5 vB, [
    cc v3 vA vC 1 v8 v3 v6 v1 v7 v9 v3 v8, cc v5 vE vA 2 v8 v3 v5 v1 v8 vA vC v1,
    cc vA vF v4 2 vB v2 v4 v3 vA v2 v4 v9, cc vC vB v2 2 v9 v1 v7 v2 v2 v8 vE v3
  ]),
  (mkB vD v6 vE, [cc vA v9 v7 2 v9 v2 v6 v3 v8 v7 vA v1, cc vC v9 vA 2 v1 v8 v2 v5 vC vF v7 vD]),
  (mkB vD vA vF, [cc vC v5 vB 2 v2 v9 v3 v7 v3 vC v4 vE]),
  (mkB vE v5 v6, [cc v9 vA vC 2 vA v6 v1 v3 v8 v7 v4 v9, cc vF vB v2 2 vD vB v4 v3 vA v5 v7 v4]),
  (mkB vE v5 v7, [cc v9 vA vE 1 v9 v3 v4 v1 v9 vE v3 v6, cc vF vA v3 1 v2 v9 v3 v4 v7 v9 v6 vC]),
  (mkB vE v9 v6, [cc vF v6 v2 2 vB v3 v5 v4 v3 vF vE v8]),
  (mkB vE v9 vB, [cc v5 v6 v2 2 v1 v8 v7 v3 vD v1 v7 v4, cc vF vB v2 2 v3 v8 v6 v7 v9 v1 vF vA]),
  (mkB vE vF v7, [cc v3 vA v4 2 v6 v9 v1 v4 v6 v2 v9 v8, cc vF v1 v3 2 vB v3 v1 v6 v1 vE v2 v9]),
  (mkB vE vF vC, [cc vF vA v3 2 v2 v8 v3 v4 v7 v6 v9 vA]),
  (mkB vF v6 v1, [cc v7 v9 vB 2 v3 v9 v1 v7 v4 v5 v9 v6]),
  (mkB vF v6 vC, [cc v7 v9 vA 2 vB v6 v3 v7 v3 v5 v9 v4, cc vC v1 v2 2 v8 v6 v7 v5 vA v9 v6 v7]),
  (mkB vF v7 v2, [cc v1 vA v4 2 vB v2 v5 v3 vF v6 v3 v2]),
  (mkB vF v7 v9, [cc v1 vA vE 2 v5 v9 v7 v4 v4 v6 v7 vD, cc vC v5 v3 2 v8 v6 v7 v5 v4 v3 vB v2]),
  (mkB vF vA v9, [cc v1 v5 vE 2 vA v2 v7 v3 vE vF v7 vD, cc v7 v5 v3 2 v1 vB v2 v4 v1 v4 v8 v7]),
  (mkB vF vD v7, [cc v1 vA v4 2 vB v1 v5 v2 v7 vC v9 v8, cc v7 vA v9 2 v3 v8 v4 v1 vD v6 v7 vF])
]

private def groups2a : List (BMat4 × List CCert) := [
  (mkB v8 v6 vB, [cc vC vB vD 0 vA v3 v7 v2 vC v6 v1 v9]),
  (mkB v8 v7 v9, [cc vC v9 vE 0 v9 v3 v5 v2 v4 vE v3 vB]),
  (mkB v8 v9 vE, [cc vC vE v7 0 vC v1 v5 v2 v4 v6 vF v7]),
  (mkB v8 vA vF, [cc vC vF v5 0 v9 v3 v2 v7 vC vA v3 v7]),
  (mkB v8 vD v6, [cc vC v6 vB 0 vD v1 v7 v2 vC vE v5 vD]),
  (mkB v8 vF v5, [cc vC v5 vA 0 vC v1 v2 v7 vC vE vB vF]),
  (mkB v9 v5 vE, [cc vE vA v7 1 v6 vD v8 v4 v4 v1 vD vF, cc vF vA v3 1 v9 v3 v4 v1 v8 vA v4 v9]),
  (mkB v9 v5 vF, [cc vE vA v5 1 v8 v4 v2 v1 v1 v6 v5 vE, cc vF vB v2 1 v7 v2 v9 v4 v7 v6 vE v4]),
  (mkB v9 v6 v5, [cc vE vB vA 1 vB v6 v2 v1 v8 v4 v6 vD, cc vF v1 vB 1 v3 v6 v9 v4 vF v2 v5 v9]),
  (mkB v9 v6 v7, [cc vE vB v9 1 v9 v7 v8 v4 v4 v7 vB v2, cc vF v3 v9 1 v3 v9 v5 v1 v8 v9 vC vA]),
  (mkB v9 v7 v1, [cc vE v9 v2 1 vB v6 v8 v4 v4 v2 vE vD, cc vF v5 vE 1 vA v3 v1 v4 v4 v6 v8 v7]),
  (mkB v9 v7 v2, [cc vE v9 v3 1 v9 v7 v2 v1 v7 v5 vB v1, cc vF v6 vD 1 vA v2 v9 v4 v3 vA v1 vD]),
  (mkB vA v2 v7, [cc vD vF v9 1 v9 v3 v5 v4 vC vE v8 vD, cc vF v3 v9 1 v9 v7 v8 v4 vC vE v6 v1]),
  (mkB vA v3 v6, [cc vD vE v9 1 vC v3 v9 v4 v1 vB v3 v4, cc vF v1 vB 1 vB v6 v2 v1 vD v2 v9 vA])
]

private def groups2b : List (BMat4 × List CCert) := [
  (mkB vA v5 v2, [cc vD vA vB 1 vA v3 v5 v1 v8 vA vC vB, cc vF vA v3 1 v6 vD v8 v4 vC v3 vB vA]),
  (mkB vA v6 v1, [cc vD v9 vB 1 v5 v3 v9 v4 vD v3 v6 vA, cc vF vB v2 1 v8 v4 v2 v1 v3 vD vF v9]),
  (mkB vA vD vB, [cc vD v3 vA 1 v5 v7 v9 v4 v5 v7 vF v4, cc vF v6 vD 1 v9 v7 v2 v1 v8 v4 vE v9]),
  (mkB vA vF v9, [cc vD v1 vA 1 v3 v9 v4 v5 vC vD v4 vE, cc vF v5 vE 1 vB v6 v8 v4 vC v1 v9 vB]),
  (mkB vB v2 v5, [cc vD v3 vA 1 v9 v7 v2 v1 v9 vA vD v2, cc vE v9 v3 1 v6 v5 v9 v4 vE v1 v7 vB]),
  (mkB vB v3 v5, [cc vD v1 vA 1 vB v6 v8 v4 vF vA v8 v4, cc vE v9 v2 1 v9 v3 v1 v5 v4 v6 vC v5]),
  (mkB vB v5 v6, [cc vD vA vB 1 v6 vD v8 v4 vE v9 v8 v4, cc vE vA v7 1 v3 v9 v1 v4 v4 v5 v8 v6]),
  (mkB vB v7 v6, [cc vD v9 vB 1 v8 v4 v2 v1 v8 v4 v2 v1, cc vE vA v5 1 v2 v8 v9 v4 v2 v9 v3 vF]),
  (mkB vB v9 v7, [cc vD vE v9 1 vB v6 v2 v1 vB v1 v7 v5, cc vE vB vA 1 v2 v5 v9 v4 v6 v5 vD v4]),
  (mkB vB vA v7, [cc vD vF v9 1 v9 v7 v8 v4 v5 vF v8 v4, cc vE vB v9 1 vA v3 v4 v5 vC vE v4 vF]),
  (mkB vC v2 v1, [
    cc v4 v3 v2 1 vA v5 v2 v1 vD vA vB v3, cc v5 vF vE 2 vA v6 v3 v2 v2 v3 v7 vB,
    cc v6 vF v2 2 vA v6 v2 v1 v3 v1 v5 v9, cc v7 v3 vE 2 vA v6 v1 v3 v1 v2 v6 vA
  ]),
  (mkB vC v3 v2, [
    cc v4 v1 v3 1 vA v5 v2 v1 v7 vD v9 v8, cc v5 v9 v3 2 vB v5 v2 v1 v7 v9 vD v1,
    cc v6 v1 vB 2 vB v5 v1 v3 v5 vA vE v2, cc v7 v9 vB 2 vB v5 v3 v2 v6 vB vF v3
  ]),
  (mkB vC v5 vB, [cc v4 vA vD 1 vA v5 v2 v1 v5 vE v1 v6, cc v4 vE v5 1 vE v6 v9 v4 vB vE v6 v4]),
  (mkB vC v5 vF, [
    cc v4 vA v5 1 v6 vD v8 v4 vA v8 v5 vB, cc v4 vE v9 2 v8 v7 v9 v4 vE v7 v2 vD,
    cc v5 vB v2 2 v1 v3 v8 v7 v7 v9 v8 vB, cc v5 vF vE 2 v9 v4 v1 v3 v9 vE vA v6
  ])
]

private def groups2c : List (BMat4 × List CCert) := [
  (mkB vC v9 v7, [
    cc v4 v6 vD 2 v8 v7 v9 v4 v9 vE v1 vB, cc v4 vE v9 1 v9 v7 v8 v4 v9 v1 vE v5,
    cc v7 v3 vE 2 v9 v4 v2 v1 vB vD v9 v5, cc v7 vB vA 2 v3 v2 v8 v7 vB vD vC vF
  ]),
  (mkB vC v9 vF, [cc v4 v6 v9 1 vC v7 v9 v4 v9 vF vE v2, cc v4 vE v5 1 vA v5 v2 v1 v8 v4 vA v5]),
  (mkB vC vD v7, [cc v4 v6 v9 1 vA v5 v2 v1 vF v9 v3 vD, cc v4 vA vD 1 v6 v8 v9 v4 vA vD v5 v4]),
  (mkB vC vD vB, [
    cc v4 v6 vD 1 vB v6 v8 v4 vB v8 v6 v9, cc v4 vA v5 2 v8 v7 v9 v4 v7 v9 v3 v6,
    cc v6 v3 vA 2 v2 v1 v8 v7 vF v5 v4 v7, cc v6 vF v2 2 v9 v4 v3 v2 vA vF vB v7
  ]),
  (mkB vD v2 v5, [
    cc v4 v3 v2 2 vA v6 v1 v3 v2 v3 vB vF, cc v5 v9 v3 2 v2 v1 v8 v7 vA vF vC vE,
    cc v6 v3 vA 1 v2 v1 v8 v4 v6 v8 vD vF, cc v7 v9 vB 2 v3 v2 v9 v4 v5 vA v9 vB
  ]),
  (mkB vD v3 v6, [
    cc v4 vE v9 2 v3 v2 v8 v7 vD v6 v4 v5, cc v5 v1 v7 2 vB v5 v1 v3 vF v5 v9 v1,
    cc v6 v1 vB 1 v2 v1 v8 v4 vE v6 v7 v2, cc v7 vE v5 2 v2 v1 v9 v4 v7 v9 vB vA
  ]),
  (mkB vD v5 vB, [
    cc v6 vA vD 1 v6 vD v8 v4 v2 vA v3 vE, cc v6 vF v2 2 v8 v7 v1 v3 vD v6 v2 vE,
    cc v7 vB vA 2 v1 v3 v9 v4 v6 vB vA v9, cc v7 vE v5 2 v9 v4 v8 v7 vB vD v8 v7
  ]),
  (mkB vD v5 vE, [cc v6 vA v7 1 v2 v1 v8 v4 v4 v9 v5 vB, cc v6 vF vD 1 v8 v6 v4 v1 v8 v6 v4 v1]),
  (mkB vD vA v1, [
    cc v5 v1 v7 2 v9 v4 v3 v2 v5 vA v6 vE, cc v5 vB v2 2 vA v6 v2 v1 v2 v3 vF v7,
    cc v6 v5 v7 2 v8 v7 v1 v3 vB vD v1 v9, cc v6 vF v2 1 vB v6 v2 v1 v3 v5 v1 v8
  ]),
  (mkB vD vA vB, [cc v6 v5 v2 1 vB v7 v5 v1 v8 v6 vC vF, cc v6 vF vD 1 v2 v1 v8 v4 v2 v1 v8 v4]),
  (mkB vD vF v1, [cc v6 v5 v2 1 v2 v1 v8 v4 vC v7 vF v6, cc v6 vA v7 1 v6 v8 v1 v4 v4 v9 v8 v2]),
  (mkB vD vF vE, [
    cc v4 v1 v3 2 vB v5 v3 v2 vB vD v5 v1, cc v4 vE v9 2 v9 v4 v2 v1 vD v6 vE vA,
    cc v6 v5 v7 1 v9 v7 v2 v1 v1 vE v3 vB, cc v6 vA vD 2 v8 v7 v1 v3 v6 vB v3 v7
  ]),
  (mkB vE v2 v9, [
    cc v6 v3 vA 2 vA v6 v1 v3 v3 v1 vD v5, cc v6 v5 v7 2 v9 v4 v2 v1 v6 vB v7 vF,
    cc v7 v3 vE 1 v8 v4 v2 v1 vB v9 vD v8, cc v7 v5 v3 2 v8 v7 v3 v2 v9 vE v2 vA
  ]),
  (mkB vE v2 vF, [cc v7 v3 v5 1 v3 v2 v8 v4 v3 v2 v8 v4, cc v7 v5 vE 1 vB v7 v1 v4 v4 vE v8 vB])
]

private def groups2d : List (BMat4 × List CCert) := [
  (mkB vE v6 v5, [
    cc v4 v3 v2 2 vA v6 v3 v2 v3 v1 v9 vD, cc v5 v9 v3 2 v1 v3 v9 v4 vD v6 v5 v7,
    cc v6 v1 vB 2 v3 v2 v8 v7 v6 vB v8 vA, cc v7 vB vA 1 v3 v2 v8 v4 v7 v8 vE vD
  ]),
  (mkB vE v7 v6, [
    cc v4 vA v5 2 v1 v3 v8 v7 v9 vE vC vD, cc v5 v6 v9 2 v3 v2 v9 v4 vF v5 v7 v6,
    cc v6 v5 v7 2 vB v5 v3 v2 vD v6 vA v2, cc v7 v9 vB 1 v3 v2 v8 v4 vF v7 v5 v3
  ]),
  (mkB vE v9 v2, [cc v7 v3 v5 1 v8 v6 v1 v5 v4 vE vC v1, cc v7 vE v3 1 v3 v2 v8 v4 v4 vA v6 v9]),
  (mkB vE v9 vF, [
    cc v5 v6 v9 2 v9 v4 v8 v7 v6 vB v4 vE, cc v5 vB v2 2 v2 v1 v9 v4 vE v7 v6 v5,
    cc v7 v3 vE 2 v8 v7 v3 v2 vE v7 v3 vF, cc v7 vE v5 1 vB v6 v8 v4 v3 vB v1 vF
  ]),
  (mkB vE vF v2, [
    cc v4 v1 v3 2 vB v5 v2 v1 v9 vE v6 v2, cc v4 vA v5 2 v9 v4 v1 v3 vE v7 vF vB,
    cc v7 v5 v3 1 vB v6 v2 v1 v5 v6 vF v7, cc v7 vE v5 2 v8 v7 v3 v2 v7 v9 v1 v5
  ]),
  (mkB vE vF v9, [cc v7 v5 vE 1 v3 v2 v8 v4 vC v5 vD v7, cc v7 vE v3 1 v6 v8 v4 v5 vC v5 v4 v2]),
  (mkB vF v3 v9, [cc v5 v1 vE 1 v1 v3 v8 v4 vC v6 vE v5, cc v5 v6 v7 1 v6 v8 v5 v1 v8 vD vC v2]),
  (mkB vF v3 vE, [
    cc v4 v1 v3 2 vB v5 v1 v3 vA vF v7 v3, cc v4 v6 vD 2 v9 v4 v3 v2 vF v5 vD v9,
    cc v5 v1 v7 1 v8 v4 v2 v1 v9 v2 v7 vF, cc v5 v6 v9 2 v8 v7 v2 v1 v5 vA v2 v6
  ]),
  (mkB vF v6 v1, [
    cc v4 v3 v2 2 vA v6 v2 v1 v1 v2 vA vE, cc v5 vB v2 1 v1 v3 v8 v4 v5 v8 vF vE,
    cc v6 v1 vB 2 v2 v1 v9 v4 v9 vE vD vF, cc v7 v9 vB 2 v1 v3 v8 v7 vE v7 v4 v6
  ]),
  (mkB vF v7 v2, [
    cc v4 v6 vD 2 v2 v1 v8 v7 v5 vA v8 v9, cc v5 v9 v3 1 v1 v3 v8 v4 vD v5 v6 v1,
    cc v6 vA vD 2 v1 v3 v9 v4 vB vD vF vE, cc v7 v5 v3 2 vB v5 v2 v1 vE v7 vB v3
  ]),
  (mkB vF vA v7, [cc v5 v1 vE 1 vB v7 v4 v5 vC vA v4 v7, cc v5 vF v9 1 v1 v3 v8 v4 v1 v3 v8 v4]),
  (mkB vF vA v9, [
    cc v5 v1 v7 2 v8 v7 v2 v1 vA vF v3 vB, cc v5 vF vE 1 v9 v7 v2 v1 vF v1 v5 v8,
    cc v7 v5 v3 2 v9 v4 v1 v3 v7 v9 v5 vD, cc v7 vB vA 2 vA v6 v3 v2 v1 v2 vE v6
  ]),
  (mkB vF vD v7, [
    cc v5 v6 v9 1 v9 v7 v8 v4 v1 v8 v3 v6, cc v5 vF vE 2 v8 v7 v2 v1 vF v5 v1 vD,
    cc v6 v3 vA 2 v3 v2 v9 v4 vA vF vE vD, cc v6 vA vD 2 v9 v4 v8 v7 vD v6 vC v9
  ]),
  (mkB vF vD vE, [cc v5 v6 v7 1 v1 v3 v8 v4 v4 vB v7 vA, cc v5 vF v9 1 v8 v6 v5 v4 vC vA v8 v1])
]

private def groups1 : List (BMat4 × List CCert) := groups1a ++ groups1b
private def groups2 : List (BMat4 × List CCert) := groups2a ++ groups2b ++ groups2c ++ groups2d

private def checkCCert (A B C : BMat4) (e : CCert) : Bool :=
  e.C == C && e.L.isInv && e.R.isInv &&
    memSpreadSpan e.cls ((e.L.mul BMat4.id).mul e.R) &&
    memSpreadSpan e.cls ((e.L.mul A).mul e.R) &&
    memSpreadSpan e.cls ((e.L.mul B).mul e.R) &&
    memSpreadSpan e.cls ((e.L.mul C).mul e.R)

private def isSpread3Fast (A X : BMat4) : Bool :=
  ok1Four A X.c0 X.c1 && ok2Four A X.c0 X.c1 X.c2 && ok3Four A X.c0 X.c1 X.c2 X.c3

private theorem isSpread3Fast_of_isSpread3 (A X : BMat4) (h : isSpread3 A X = true) :
    isSpread3Fast A X = true := by
  rcases okFour_of_isSpread3 A X h with ⟨h1, h2, h3⟩
  simp [isSpread3Fast, h1, h2, h3]

private def checkGroups (A : BMat4) (vC : List BMat4)
    (gs : List (BMat4 × List CCert)) : Bool :=
  gs.all fun (B, cs) =>
    vC.all fun C =>
      if isSpread3Fast A (B.xor C) then
        cs.any (checkCCert A B C)
      else true

private theorem checkColList_B0 :
    checkColList (canonMat 0) Vec4.e2 (groups0.map Prod.fst) = true := by decide
private theorem checkColList_C0 :
    checkColList (canonMat 0) Vec4.e3 validC0 = true := by decide
private theorem checkColList_B1 :
    checkColList (canonMat 1) Vec4.e2 (groups1.map Prod.fst) = true := by decide
private theorem checkColList_C1 :
    checkColList (canonMat 1) Vec4.e3 validC1 = true := by decide
private theorem checkColList_B2 :
    checkColList (canonMat 2) Vec4.e2 (groups2.map Prod.fst) = true := by decide
private theorem checkColList_C2 :
    checkColList (canonMat 2) Vec4.e3 validC2 = true := by decide

private theorem checkGroups_0 : checkGroups (canonMat 0) validC0 groups0 = true := by decide
private theorem checkGroups_1a : checkGroups (canonMat 1) validC1 groups1a = true := by decide
private theorem checkGroups_1b : checkGroups (canonMat 1) validC1 groups1b = true := by decide
private theorem checkGroups_2a : checkGroups (canonMat 2) validC2 groups2a = true := by decide
private theorem checkGroups_2b : checkGroups (canonMat 2) validC2 groups2b = true := by decide
private theorem checkGroups_2c : checkGroups (canonMat 2) validC2 groups2c = true := by decide
private theorem checkGroups_2d : checkGroups (canonMat 2) validC2 groups2d = true := by decide

private theorem checkGroups_append (A : BMat4) (vC : List BMat4)
    (g1 g2 : List (BMat4 × List CCert))
    (h1 : checkGroups A vC g1 = true) (h2 : checkGroups A vC g2 = true) :
    checkGroups A vC (g1 ++ g2) = true := by
  rw [checkGroups, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

private theorem exists_of_checkGroups (A : BMat4) (vC : List BMat4)
    (gs : List (BMat4 × List CCert)) (hchk : checkGroups A vC gs = true) {B C : BMat4}
    (hB : B ∈ gs.map Prod.fst) (hC : C ∈ vC) (hBC : isSpread3 A (B.xor C) = true) :
    ∃ (cls : Fin 3) (L R : BMat4),
      L.isInv = true ∧ R.isInv = true ∧
      memSpreadSpan cls ((L.mul BMat4.id).mul R) = true ∧
      memSpreadSpan cls ((L.mul A).mul R) = true ∧
      memSpreadSpan cls ((L.mul B).mul R) = true ∧
      memSpreadSpan cls ((L.mul C).mul R) = true := by
  rw [List.mem_map] at hB
  rcases hB with ⟨⟨B', cs⟩, hmem, rfl⟩
  rw [checkGroups, List.all_eq_true] at hchk
  have h1 := hchk (B', cs) hmem
  rw [List.all_eq_true] at h1
  have h2 := h1 C hC
  have hfast := isSpread3Fast_of_isSpread3 A (B'.xor C) hBC
  simp only [hfast, ↓reduceIte, List.any_eq_true] at h2
  rcases h2 with ⟨e, _, he⟩
  simp only [checkCCert, Bool.and_eq_true] at he
  rcases he with ⟨⟨⟨⟨⟨⟨_, hL⟩, hR⟩, hI⟩, hA⟩, hBm⟩, hCm⟩
  exact ⟨e.cls, e.L, e.R, hL, hR, hI, hA, hBm, hCm⟩

/-- Complete kernel-checked certificate theorem: any normalized spread containing `I`,
`canonMat idx`, `B` (col 0 = `e₂`), and `C` (col 0 = `e₃`) admits invertible `L, R` mapping
all four generators into one of the three reference spread codes. -/
theorem exists_cert_of_spread (idx : Fin 3) (B C : BMat4)
    (hBc0 : B.c0 = Vec4.e2) (hCc0 : C.c0 = Vec4.e3)
    (hB : isSpread3 (canonMat idx) B = true)
    (hC : isSpread3 (canonMat idx) C = true)
    (hBC : isSpread3 (canonMat idx) (B.xor C) = true) :
    ∃ (cls : Fin 3) (L R : BMat4),
      L.isInv = true ∧ R.isInv = true ∧
      memSpreadSpan cls ((L.mul BMat4.id).mul R) = true ∧
      memSpreadSpan cls ((L.mul (canonMat idx)).mul R) = true ∧
      memSpreadSpan cls ((L.mul B).mul R) = true ∧
      memSpreadSpan cls ((L.mul C).mul R) = true := by
  rcases idx with ⟨n, hn⟩
  match n, hn with
  | 0, _ =>
    exact exists_of_checkGroups _ _ _ checkGroups_0
      (mem_of_checkColList _ _ _ checkColList_B0 B hBc0 hB)
      (mem_of_checkColList _ _ _ checkColList_C0 C hCc0 hC) hBC
  | 1, _ =>
    exact exists_of_checkGroups _ _ _
      (checkGroups_append _ _ _ _ checkGroups_1a checkGroups_1b)
      (mem_of_checkColList _ _ _ checkColList_B1 B hBc0 hB)
      (mem_of_checkColList _ _ _ checkColList_C1 C hCc0 hC) hBC
  | 2, _ =>
    exact exists_of_checkGroups _ _ _
      (checkGroups_append _ _ _ _
        (checkGroups_append _ _ _ _
          (checkGroups_append _ _ _ _ checkGroups_2a checkGroups_2b) checkGroups_2c)
        checkGroups_2d)
      (mem_of_checkColList _ _ _ checkColList_B2 B hBc0 hB)
      (mem_of_checkColList _ _ _ checkColList_C2 C hCc0 hC) hBC

end Papers.arxiv_2608_08478

