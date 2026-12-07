module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Bhardwaj, Hritiz Gogoi, Vishnu
   Narayanan, "Max-$k$-Cut via Node Features", arXiv:2608.08499,
   https://arxiv.org/abs/2608.08499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08499.ElliptopeCounterexampleData
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Max-$k$-Cut via Node Features: Soundness of the $E_8$ Rigidity Certificate

Lifts the kernel `rfl` verifications from `ElliptopeCounterexampleData` to real linear
injectivity of the $464 \times 464$ rigidity system, together with vector norm, inner-product,
and active-edge lemmas for the $58$-vector $E_8$ configuration.

## Main declarations

- `CertEq`, `certEq`, `evalCertEq`: the $464$ verified rigidity equations on
  `Fin 58 → Fin 8 → R`.
- `cert_v_norm`, `cert_v_dot_ge`, `cert_v01_dot`, `cert_edge_dot`: integer norm and
  inner-product properties of the $58$-vector $E_8$ configuration.
- `cert_evalCertEq_eq_zero_imp`: full-rank injectivity over `ℝ`, proved by lifting
  unit-lower/upper triangularity of `L * U = M` from `ZMod 5` to `ℤ` and `ℝ`.

## Source correspondence

- Counterexample to the $k \ge 3$ reverse direction of Observation 3 (`main.tex:269--271`).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2608_08499

open scoped BigOperators

private abbrev SRow := List Nat

private def basisNat : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 5 | 5 => 10 | 6 => 12 | _ => 34

section SparseMod5Checkers

/-- List element lookup returning `0` out of bounds. -/
private def getNat (c : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => match c with | 0 => x | c + 1 => getNat c xs

/-- Column permutation lookup for column `j < 464`. -/
private def getColPerm (j : Nat) : Nat :=
  getNat (j % 8) (bget colPermTree 0 58 (j / 8))

/-- Equation code lookup for row `i < 464`. -/
private def getEqSpec (i : Nat) : Nat :=
  getNat (i % 8) (bget eqSpecTree 0 58 (i / 8))

private def unpack5 (n : Nat) (acc : SRow) : SRow :=
  let e0 := n % 2321
  let n1 := n / 2321
  let e1 := n1 % 2321
  let n2 := n1 / 2321
  let e2 := n2 % 2321
  let n3 := n2 / 2321
  let e3 := n3 % 2321
  let e4 := n3 / 2321
  let a4 := if e4 == 0 then acc else (e4 - 1) :: acc
  let a3 := if e3 == 0 then a4 else (e3 - 1) :: a4
  let a2 := if e2 == 0 then a3 else (e2 - 1) :: a3
  let a1 := if e1 == 0 then a2 else (e1 - 1) :: a2
  if e0 == 0 then a1 else (e0 - 1) :: a1

/-- Unpacks a base-$2321$ packed sparse row into an `SRow`. -/
private def unpackRow : List Nat → SRow
  | [] => []
  | n :: ns => unpack5 n (unpackRow ns)

/-- Sparse row saxpy `xs + m * ys` mod $5$ with explicit fuel. -/
private def addMulB (fuel m : Nat) (xs ys : SRow) : Bool × SRow :=
  match fuel, xs, ys with
  | 0, _, _ => (false, [])
  | _ + 1, xs, [] => (true, xs)
  | fuel + 1, [], y :: ys =>
      let r := addMulB fuel m [] ys
      let nv := (m * (y % 5)) % 5
      (r.1, if nv == 0 then r.2 else ((y / 5) * 5 + nv) :: r.2)
  | fuel + 1, x :: xs, y :: ys =>
      let c1 := x / 5
      let c2 := y / 5
      if c1 < c2 then
        let r := addMulB fuel m xs (y :: ys)
        (r.1, x :: r.2)
      else if c2 < c1 then
        let r := addMulB fuel m (x :: xs) ys
        let nv := (m * (y % 5)) % 5
        (r.1, if nv == 0 then r.2 else (c2 * 5 + nv) :: r.2)
      else
        let r := addMulB fuel m xs ys
        let nv := ((x % 5) + m * (y % 5)) % 5
        (r.1, if nv == 0 then r.2 else (c1 * 5 + nv) :: r.2)

/-- Accumulates `(lrow) * U` in sparse mod-$5$ arithmetic. -/
private def mulLRowAcc (ok : Bool) (acc : SRow) : SRow → Bool × SRow
  | [] => (ok, acc)
  | kv :: rest =>
      let urow := unpackRow (bget uRowTree 0 464 (kv / 5))
      let r := addMulB 250 (kv % 5) acc urow
      mulLRowAcc (ok && r.1) r.2 rest

/-- `Nat` dot product of two lists. -/
private def listDot : List Nat → List Nat → Nat
  | x :: xs, y :: ys => x * y + listDot xs ys
  | _, _ => 0

/-- `Nat` sum of a list. -/
private def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Checks if shifted vectors satisfy $v_a \cdot v_b = -4$ ($Z_{ab} = -1/2$). -/
private def isActiveEdgeNat (va vb : List Nat) : Bool :=
  listDot va vb + 36 == 2 * (listSum va + listSum vb)

/-- Inserts `(col, val)` mod $5$ into a sorted `SRow`. -/
private def insSRow (col val : Nat) : SRow → SRow
  | [] => if val % 5 == 0 then [] else [col * 5 + (val % 5)]
  | x :: xs =>
      let c := x / 5
      if col < c then
        if val % 5 == 0 then x :: xs else (col * 5 + (val % 5)) :: x :: xs
      else if c < col then x :: insSRow col val xs
      else
        let nv := ((x % 5) + val) % 5
        if nv == 0 then xs else (c * 5 + nv) :: xs

/-- Adds a vertex block of $8$ shifted coordinates mod $5$ to an `SRow`. -/
private def addBlock (neg : Bool) : List Nat → List Nat → SRow → SRow
  | u :: us, c :: cs, acc =>
      let m5 := if neg then (7 - u) % 5 else (u + 3) % 5
      addBlock neg us cs (insSRow c m5 acc)
  | _, _, acc => acc

/-- Converts a packed equation code into its sparse mod-$5$ `SRow`. -/
private def eqToSRow (code : Nat) : Bool × SRow :=
  let kind := code / 4096
  let a := (code / 64) % 64
  let b := code % 64
  match kind with
  | 0 =>
      if a < 58 then
        (true, addBlock false (bget vTree 0 58 a) (bget invColVTree 0 58 a) [])
      else (false, [])
  | 1 =>
      if a < 8 && b < 8 && a != b then
        let ia := basisNat a
        let ib := basisNat b
        let s1 := addBlock false (bget vTree 0 58 ia) (bget invColVTree 0 58 ib) []
        (true, addBlock true (bget vTree 0 58 ib) (bget invColVTree 0 58 ia) s1)
      else (false, [])
  | 2 =>
      if a < 58 && b < 58 && a != b then
        let va := bget vTree 0 58 a
        let vb := bget vTree 0 58 b
        if isActiveEdgeNat va vb then
          let s1 := addBlock false vb (bget invColVTree 0 58 a) []
          (true, addBlock false va (bget invColVTree 0 58 b) s1)
        else (false, [])
      else (false, [])
  | _ => (false, [])

/-- Verifies unit-lower-triangular structure for row `i` of `L`. -/
private def isUnitLower (i : Nat) : SRow → Bool
  | [] => false
  | [x] => x == i * 5 + 1
  | x :: xs => (x / 5 < i) && isUnitLower i xs

/-- Verifies strictly increasing column indices `> k` in row `k` of `U`. -/
private def isUpperTail (k : Nat) : SRow → Bool
  | [] => true
  | x :: xs => k < x / 5 && x / 5 < 464 && isUpperTail k xs

/-- Verifies nonzero pivot at column `k` and upper-triangular structure in row `k` of `U`. -/
private def isUpper (k : Nat) : SRow → Bool
  | [] => false
  | x :: xs => x / 5 == k && 0 < x % 5 && x % 5 < 5 && isUpperTail k xs

/-- Verifies row `i` of `L * U = M` mod $5$ and structural triangularity. -/
private def checkRow (i : Nat) : Bool :=
  let spec := getEqSpec i
  let lrow := unpackRow (bget lRowTree 0 464 i)
  let urow := unpackRow (bget uRowTree 0 464 i)
  let res := eqToSRow spec
  let mul := mulLRowAcc true [] lrow
  res.1 && isUnitLower i lrow && isUpper i urow && mul.1 && (mul.2 == res.2)

/-- Linear boolean conjunction over `0 ≤ i < n`. -/
private def checkAllRange : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && checkAllRange n f

/-- Binary-tree boolean conjunction over `lo ≤ i < hi` of depth `d`. -/
private def checkBin (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, _ => f lo
  | d + 1, lo, hi =>
      if hi <= lo + 1 then f lo
      else
        let mid := (lo + hi) / 2
        checkBin f d lo mid && checkBin f d mid hi
/-- Sparse mod-$5$ $LU$ chunk verification (0..16). -/
private lemma lu_ok_0 : checkBin checkRow 4 0 16 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (16..32). -/
private lemma lu_ok_1 : checkBin checkRow 4 16 32 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (32..48). -/
private lemma lu_ok_2 : checkBin checkRow 4 32 48 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (48..64). -/
private lemma lu_ok_3 : checkBin checkRow 4 48 64 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (64..80). -/
private lemma lu_ok_4 : checkBin checkRow 4 64 80 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (80..96). -/
private lemma lu_ok_5 : checkBin checkRow 4 80 96 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (96..112). -/
private lemma lu_ok_6 : checkBin checkRow 4 96 112 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (112..128). -/
private lemma lu_ok_7 : checkBin checkRow 4 112 128 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (128..144). -/
private lemma lu_ok_8 : checkBin checkRow 4 128 144 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (144..160). -/
private lemma lu_ok_9 : checkBin checkRow 4 144 160 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (160..176). -/
private lemma lu_ok_10 : checkBin checkRow 4 160 176 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (176..192). -/
private lemma lu_ok_11 : checkBin checkRow 4 176 192 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (192..208). -/
private lemma lu_ok_12 : checkBin checkRow 4 192 208 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (208..224). -/
private lemma lu_ok_13 : checkBin checkRow 4 208 224 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (224..240). -/
private lemma lu_ok_14 : checkBin checkRow 4 224 240 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (240..256). -/
private lemma lu_ok_15 : checkBin checkRow 4 240 256 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (256..272). -/
private lemma lu_ok_16 : checkBin checkRow 4 256 272 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (272..288). -/
private lemma lu_ok_17 : checkBin checkRow 4 272 288 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (288..304). -/
private lemma lu_ok_18 : checkBin checkRow 4 288 304 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (304..320). -/
private lemma lu_ok_19 : checkBin checkRow 4 304 320 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (320..336). -/
private lemma lu_ok_20 : checkBin checkRow 4 320 336 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (336..352). -/
private lemma lu_ok_21 : checkBin checkRow 4 336 352 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (352..368). -/
private lemma lu_ok_22 : checkBin checkRow 4 352 368 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (368..384). -/
private lemma lu_ok_23 : checkBin checkRow 4 368 384 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (384..400). -/
private lemma lu_ok_24 : checkBin checkRow 4 384 400 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (400..416). -/
private lemma lu_ok_25 : checkBin checkRow 4 400 416 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (416..432). -/
private lemma lu_ok_26 : checkBin checkRow 4 416 432 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (432..448). -/
private lemma lu_ok_27 : checkBin checkRow 4 432 448 = true := by rfl
/-- Sparse mod-$5$ $LU$ chunk verification (448..464). -/
private lemma lu_ok_28 : checkBin checkRow 4 448 464 = true := by rfl

/-- Checks squared norm $8$ and inner-product bounds $\ge -4$ for vertex `i`. -/
private def checkVRow (i : Nat) : Bool :=
  let va := bget vTree 0 58 i
  va.length == 8 && va.all (· ≤ 4) &&
    listDot va va + 24 == 4 * listSum va &&
    checkAllRange 58 fun j ↦
      let vb := bget vTree 0 58 j
      2 * (listSum va + listSum vb) ≤ listDot va vb + 36

/-- Checks orthogonality of vertices $0$ and $1$. -/
private def checkV01 : Bool :=
  let v0 := bget vTree 0 58 0
  let v1 := bget vTree 0 58 1
  listDot v0 v1 + 32 == 2 * (listSum v0 + listSum v1)

/-- Kernel certificate for all $58$ vector norms, pairwise inner products, and $v_0 \perp v_1$. -/
private lemma vCheck_ok : checkBin checkVRow 6 0 58 && checkV01 = true := by rfl

/-- Forward column-permutation check at index `j < 464`. -/
private def checkPermFwd (j : Nat) : Bool :=
  let vc := getColPerm j
  let v := vc / 8
  let c := vc % 8
  v < 58 && getNat c (bget invColVTree 0 58 v) == j

/-- Backward column-permutation check at vertex `v < 58`. -/
private def checkPermBwd (v : Nat) : Bool :=
  let cs := bget invColVTree 0 58 v
  cs.length == 8 && checkAllRange 8 fun c ↦
    let j := getNat c cs
    j < 464 && getColPerm j == v * 8 + c

/-- Kernel certificate for the column-permutation bijection `Fin 464 ≃ Fin 58 × Fin 8`. -/
private lemma permCheck_ok :
    checkBin checkPermFwd 9 0 464 && checkBin checkPermBwd 6 0 58 = true := by rfl

/-- Integer coordinate matrix $V \in \mathbb{Z}^{58 \times 8}$ of the $58$-vector $E_8$
configuration. -/
def vInt (v : Fin 58) (c : Fin 8) : ℤ :=
  (getNat c.1 (bget vTree 0 58 v.1) : ℤ) - 2

/-- Right inverse identity $V_0 \cdot \mathrm{v0AdjInt} = 4 I_8$ over $\mathbb{Z}$. -/
theorem cert_v0Adj_mul :
    (Matrix.of fun c a : Fin 8 ↦ vInt (basisFin a) c) * v0AdjInt = (4 : ℤ) • 1 := by
  ext c a
  fin_cases c <;> fin_cases a <;>
    (simp only [vInt, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_eight]
     decide)

/-- Left inverse identity $\mathrm{v0AdjInt} \cdot V_0 = 4 I_8$ over $\mathbb{Z}$. -/
theorem cert_v0Adj_mul_left :
    v0AdjInt * (Matrix.of fun c a : Fin 8 ↦ vInt (basisFin a) c) = (4 : ℤ) • 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp only [vInt, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_eight]
     decide)

end SparseMod5Checkers


section CertificateSoundness

private lemma checkAllRange_eq_true (n : Nat) (f : Nat → Bool)
    (h : checkAllRange n f = true) : ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
      simp only [checkAllRange, Bool.and_eq_true] at h
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact ih h.2 i hlt
      · exact h.1

private lemma checkBin_eq_true (f : Nat → Bool) (d lo hi : Nat)
    (hbound : hi ≤ lo + 2 ^ d) (hlo : lo < hi) (h : checkBin f d lo hi = true) :
    ∀ i, lo ≤ i → i < hi → f i = true := by
  induction d generalizing lo hi with
  | zero =>
      have hhi : hi = lo + 1 := by simp only [pow_zero] at hbound; omega
      intro i h1 h2
      have hieq : i = lo := by omega
      subst hieq; exact h
  | succ d ih =>
      simp only [checkBin] at h
      split at h
      · next hle =>
          intro i h1 h2
          have hieq : i = lo := by omega
          subst hieq; exact h
      · next hgt =>
          simp only [Bool.and_eq_true] at h
          set mid := (lo + hi) / 2
          have hlo_mid : lo < mid := by omega
          have hmid_hi : mid < hi := by omega
          have hb1 : mid ≤ lo + 2 ^ d := by
            have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
            omega
          have hb2 : hi ≤ mid + 2 ^ d := by
            have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
            omega
          intro i h1 h2
          by_cases him : i < mid
          · exact ih lo mid hb1 hlo_mid h.1 i h1 him
          · exact ih mid hi hb2 hmid_hi h.2 i (Nat.le_of_not_lt him) h2

private lemma lu_step {a b : Nat} (hprev : ∀ i, i < a → checkRow i = true)
    (hchunk : checkBin checkRow 4 a b = true) (hb : b ≤ a + 16) (hab : a < b) :
    ∀ i, i < b → checkRow i = true := by
  intro i hi
  by_cases hia : i < a
  · exact hprev i hia
  · exact checkBin_eq_true checkRow 4 a b (by simpa using hb) hab hchunk i (Nat.le_of_not_lt hia) hi

private lemma lu_ok_all : ∀ i, i < 464 → checkRow i = true := by
  have h0 : ∀ i, i < 0 → checkRow i = true := fun i hi ↦ False.elim (Nat.not_lt_zero i hi)
  have h1 := lu_step h0 lu_ok_0 (by decide) (by decide)
  have h2 := lu_step h1 lu_ok_1 (by decide) (by decide)
  have h3 := lu_step h2 lu_ok_2 (by decide) (by decide)
  have h4 := lu_step h3 lu_ok_3 (by decide) (by decide)
  have h5 := lu_step h4 lu_ok_4 (by decide) (by decide)
  have h6 := lu_step h5 lu_ok_5 (by decide) (by decide)
  have h7 := lu_step h6 lu_ok_6 (by decide) (by decide)
  have h8 := lu_step h7 lu_ok_7 (by decide) (by decide)
  have h9 := lu_step h8 lu_ok_8 (by decide) (by decide)
  have h10 := lu_step h9 lu_ok_9 (by decide) (by decide)
  have h11 := lu_step h10 lu_ok_10 (by decide) (by decide)
  have h12 := lu_step h11 lu_ok_11 (by decide) (by decide)
  have h13 := lu_step h12 lu_ok_12 (by decide) (by decide)
  have h14 := lu_step h13 lu_ok_13 (by decide) (by decide)
  have h15 := lu_step h14 lu_ok_14 (by decide) (by decide)
  have h16 := lu_step h15 lu_ok_15 (by decide) (by decide)
  have h17 := lu_step h16 lu_ok_16 (by decide) (by decide)
  have h18 := lu_step h17 lu_ok_17 (by decide) (by decide)
  have h19 := lu_step h18 lu_ok_18 (by decide) (by decide)
  have h20 := lu_step h19 lu_ok_19 (by decide) (by decide)
  have h21 := lu_step h20 lu_ok_20 (by decide) (by decide)
  have h22 := lu_step h21 lu_ok_21 (by decide) (by decide)
  have h23 := lu_step h22 lu_ok_22 (by decide) (by decide)
  have h24 := lu_step h23 lu_ok_23 (by decide) (by decide)
  have h25 := lu_step h24 lu_ok_24 (by decide) (by decide)
  have h26 := lu_step h25 lu_ok_25 (by decide) (by decide)
  have h27 := lu_step h26 lu_ok_26 (by decide) (by decide)
  have h28 := lu_step h27 lu_ok_27 (by decide) (by decide)
  exact lu_step h28 lu_ok_28 (by decide) (by decide)

private lemma vCheck_all : ∀ i, i < 58 → checkVRow i = true := by
  have h := vCheck_ok
  simp only [Bool.and_eq_true] at h
  intro i hi
  exact checkBin_eq_true checkVRow 6 0 58 (by decide) (by decide) h.1 i (Nat.zero_le i) hi

private lemma vCheck01_ok : checkV01 = true := by
  have h := vCheck_ok
  simp only [Bool.and_eq_true] at h
  exact h.2

private lemma permFwd_all : ∀ j, j < 464 → checkPermFwd j = true := by
  have h := permCheck_ok
  simp only [Bool.and_eq_true] at h
  intro j hj
  exact checkBin_eq_true checkPermFwd 9 0 464 (by decide) (by decide) h.1 j (Nat.zero_le j) hj

private lemma permBwd_all : ∀ v, v < 58 → checkPermBwd v = true := by
  have h := permCheck_ok
  simp only [Bool.and_eq_true] at h
  intro v hv
  exact checkBin_eq_true checkPermBwd 6 0 58 (by decide) (by decide) h.2 v (Nat.zero_le v) hv

private lemma sum_fin8_sub_two (us vs : List Nat) (hu : us.length = 8) (hv : vs.length = 8) :
    ∑ c : Fin 8, ((getNat c.1 us : ℤ) - 2) * ((getNat c.1 vs : ℤ) - 2) =
      (listDot us vs : ℤ) - 2 * ((listSum us : ℤ) + (listSum vs : ℤ)) + 32 := by
  rcases us with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ |
      ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hu <;> try omega
  rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ |
      ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hv <;> try omega
  simp only [Fin.sum_univ_eight, getNat, listDot, listSum]
  norm_num
  ring

private lemma vRow_len (v : Fin 58) : (bget vTree 0 58 v.1).length = 8 := by
  have hv := vCheck_all v.1 v.2
  simp only [checkVRow, Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.1.1.1

private lemma vRow_le_four (v : Fin 58) : ∀ u ∈ bget vTree 0 58 v.1, u ≤ 4 := by
  have hv := vCheck_all v.1 v.2
  simp only [checkVRow, Bool.and_eq_true] at hv
  intro u hu
  simpa using List.all_eq_true.mp hv.1.1.2 u hu

/-- Every vector in the $58$-element $E_8$ configuration has squared integer norm $8$. -/
theorem cert_v_norm (v : Fin 58) : ∑ c : Fin 8, vInt v c * vInt v c = 8 := by
  have hv := vCheck_all v.1 v.2
  simp only [checkVRow, Bool.and_eq_true, beq_iff_eq] at hv
  have hlen := vRow_len v
  have hdot := sum_fin8_sub_two (bget vTree 0 58 v.1) (bget vTree 0 58 v.1) hlen hlen
  change ∑ c : Fin 8, ((getNat c.1 (bget vTree 0 58 v.1) : ℤ) - 2) *
      ((getNat c.1 (bget vTree 0 58 v.1) : ℤ) - 2) = 8
  rw [hdot]
  have heq : (listDot (bget vTree 0 58 v.1) (bget vTree 0 58 v.1) : ℤ) + 24 =
      4 * (listSum (bget vTree 0 58 v.1) : ℤ) := by
    exact_mod_cast hv.1.2
  linarith

/-- Every pairwise integer inner product in the $58$-element $E_8$ configuration is at least
$-4$. -/
theorem cert_v_dot_ge (u v : Fin 58) : (-4 : ℤ) ≤ ∑ c : Fin 8, vInt u c * vInt v c := by
  have hu := vCheck_all u.1 u.2
  simp only [checkVRow, Bool.and_eq_true] at hu
  have hall := checkAllRange_eq_true 58 _ hu.2 v.1 v.2
  have hle : (2 * (listSum (bget vTree 0 58 u.1) + listSum (bget vTree 0 58 v.1)) : ℤ) ≤
      (listDot (bget vTree 0 58 u.1) (bget vTree 0 58 v.1) : ℤ) + 36 := by
    exact_mod_cast (decide_eq_true_iff.mp hall)
  have hdot := sum_fin8_sub_two (bget vTree 0 58 u.1) (bget vTree 0 58 v.1)
    (vRow_len u) (vRow_len v)
  change (-4 : ℤ) ≤ ∑ c : Fin 8, ((getNat c.1 (bget vTree 0 58 u.1) : ℤ) - 2) *
      ((getNat c.1 (bget vTree 0 58 v.1) : ℤ) - 2)
  rw [hdot]
  linarith

/-- Vectors $0$ and $1$ are orthogonal, giving off-diagonal Gram entry $0$. -/
theorem cert_v01_dot : ∑ c : Fin 8, vInt 0 c * vInt 1 c = 0 := by
  have hv := vCheck01_ok
  simp only [checkV01, beq_iff_eq] at hv
  have hdot := sum_fin8_sub_two (bget vTree 0 58 0) (bget vTree 0 58 1)
    (vRow_len 0) (vRow_len 1)
  change ∑ c : Fin 8, ((getNat c.1 (bget vTree 0 58 0) : ℤ) - 2) *
      ((getNat c.1 (bget vTree 0 58 1) : ℤ) - 2) = 0
  rw [hdot]
  have heq : (listDot (bget vTree 0 58 0) (bget vTree 0 58 1) : ℤ) + 32 =
      2 * ((listSum (bget vTree 0 58 0) : ℤ) + (listSum (bget vTree 0 58 1) : ℤ)) := by
    exact_mod_cast hv
  linarith

private def srowEval (r : SRow) (x : ℕ → ZMod 5) : ZMod 5 :=
  (r.map fun kv ↦ ((kv % 5 : ℕ) : ZMod 5) * x (kv / 5)).sum

private lemma srowEval_nil (x : ℕ → ZMod 5) : srowEval [] x = 0 := rfl

private lemma srowEval_cons (kv : Nat) (rest : SRow) (x : ℕ → ZMod 5) :
    srowEval (kv :: rest) x = ((kv % 5 : ℕ) : ZMod 5) * x (kv / 5) + srowEval rest x := rfl

private lemma zmod5_entry (q nv : Nat) (hnv : nv < 5) :
    (((q * 5 + nv) % 5 : ℕ) : ZMod 5) = (nv : ZMod 5) ∧ (q * 5 + nv) / 5 = q := by
  have hmod : (q * 5 + nv) % 5 = nv := by
    rw [mul_comm q 5, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hnv
  have hdiv : (q * 5 + nv) / 5 = q := by
    rw [mul_comm, Nat.mul_add_div (by omega)]
    rw [Nat.div_eq_of_lt hnv, add_zero]
  exact ⟨by rw [hmod], hdiv⟩

private lemma srowEval_addMulB (fuel m : Nat) (xs ys : SRow) (x : ℕ → ZMod 5)
    (h : (addMulB fuel m xs ys).1 = true) :
    srowEval (addMulB fuel m xs ys).2 x = srowEval xs x + (m : ZMod 5) * srowEval ys x := by
  induction fuel generalizing xs ys with
  | zero => simp [addMulB] at h
  | succ fuel ih =>
      cases ys with
      | nil =>
          simp [addMulB, srowEval_nil]
      | cons y ys =>
          cases xs with
          | nil =>
              simp only [addMulB] at h ⊢
              have ih' := ih [] ys h
              simp only [srowEval_nil, zero_add] at ih'
              set nv := (m * (y % 5)) % 5
              have hnv : nv < 5 := Nat.mod_lt _ (by omega)
              have hmod_nv : (nv : ZMod 5) = (m : ZMod 5) * ((y % 5 : ℕ) : ZMod 5) := by
                change (((m * (y % 5)) % 5 : ℕ) : ZMod 5) = _
                rw [ZMod.natCast_mod, Nat.cast_mul]
              by_cases h0 : nv = 0
              · have hm0 : (m : ZMod 5) * ((y % 5 : ℕ) : ZMod 5) = 0 := by
                  rw [← hmod_nv, h0, Nat.cast_zero]
                simp only [h0, beq_self_eq_true, ↓reduceIte, srowEval_cons, srowEval_nil,
                  zero_add]
                rw [ih']
                calc (m : ZMod 5) * srowEval ys x
                    = 0 * x (y / 5) + (m : ZMod 5) * srowEval ys x := by ring
                  _ = (m : ZMod 5) * (((y % 5 : ℕ) : ZMod 5) * x (y / 5) + srowEval ys x) := by
                        rw [← hm0]; ring
              · have hne : (nv == 0) = false := beq_false_of_ne h0
                simp only [hne, Bool.false_eq_true, ↓reduceIte, srowEval_cons, srowEval_nil,
                  zero_add]
                obtain ⟨h1, h2⟩ := zmod5_entry (y / 5) nv hnv
                rw [h1, h2, hmod_nv, ih']
                ring
          | cons kv xs =>
              simp only [addMulB] at h ⊢
              by_cases hlt1 : kv / 5 < y / 5
              · simp only [hlt1, ↓reduceIte, srowEval_cons] at h ⊢
                rw [ih xs (y :: ys) h]
                simp only [srowEval_cons]
                ring
              · by_cases hlt2 : y / 5 < kv / 5
                · simp only [hlt1, hlt2, ↓reduceIte] at h ⊢
                  have ih' := ih (kv :: xs) ys h
                  set nv := (m * (y % 5)) % 5
                  have hnv : nv < 5 := Nat.mod_lt _ (by omega)
                  have hmod_nv : (nv : ZMod 5) = (m : ZMod 5) * ((y % 5 : ℕ) : ZMod 5) := by
                    change (((m * (y % 5)) % 5 : ℕ) : ZMod 5) = _
                    rw [ZMod.natCast_mod, Nat.cast_mul]
                  by_cases h0 : nv = 0
                  · have hm0 : (m : ZMod 5) * ((y % 5 : ℕ) : ZMod 5) = 0 := by
                      rw [← hmod_nv, h0, Nat.cast_zero]
                    simp only [h0, beq_self_eq_true, ↓reduceIte, srowEval_cons] at ih' ⊢
                    rw [ih']
                    calc srowEval (kv :: xs) x + (m : ZMod 5) * srowEval ys x
                        = srowEval (kv :: xs) x + 0 * x (y / 5) + (m : ZMod 5) * srowEval ys x := by
                            ring
                      _ = srowEval (kv :: xs) x +
                            (m : ZMod 5) *
                              (((y % 5 : ℕ) : ZMod 5) * x (y / 5) + srowEval ys x) := by
                            rw [← hm0]; ring
                  · have hne : (nv == 0) = false := beq_false_of_ne h0
                    simp only [hne, Bool.false_eq_true, ↓reduceIte, srowEval_cons] at ih' ⊢
                    obtain ⟨h1, h2⟩ := zmod5_entry (y / 5) nv hnv
                    rw [h1, h2, hmod_nv, ih']
                    ring
                · have heq : kv / 5 = y / 5 := by omega
                  simp only [hlt1, hlt2, ↓reduceIte] at h ⊢
                  have ih' := ih xs ys h
                  set nv := (kv % 5 + m * (y % 5)) % 5
                  have hnv : nv < 5 := Nat.mod_lt _ (by omega)
                  have hmod_nv : (nv : ZMod 5) =
                      ((kv % 5 : ℕ) : ZMod 5) + (m : ZMod 5) * ((y % 5 : ℕ) : ZMod 5) := by
                    change (((kv % 5 + m * (y % 5)) % 5 : ℕ) : ZMod 5) = _
                    rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
                  by_cases h0 : nv = 0
                  · have hm0 :
                        ((kv % 5 : ℕ) : ZMod 5) + (m : ZMod 5) * ((y % 5 : ℕ) : ZMod 5) = 0 := by
                      rw [← hmod_nv, h0, Nat.cast_zero]
                    simp only [h0, beq_self_eq_true, ↓reduceIte, srowEval_cons] at ih' ⊢
                    rw [ih', heq]
                    calc srowEval xs x + (m : ZMod 5) * srowEval ys x
                        = 0 * x (y / 5) + (srowEval xs x + (m : ZMod 5) * srowEval ys x) := by
                            ring
                      _ = (((kv % 5 : ℕ) : ZMod 5) * x (y / 5) + srowEval xs x) +
                            (m : ZMod 5) *
                              (((y % 5 : ℕ) : ZMod 5) * x (y / 5) + srowEval ys x) := by
                            rw [← hm0]; ring
                  · have hne : (nv == 0) = false := beq_false_of_ne h0
                    simp only [hne, Bool.false_eq_true, ↓reduceIte, srowEval_cons] at ih' ⊢
                    obtain ⟨h1, h2⟩ := zmod5_entry (kv / 5) nv hnv
                    rw [h1, h2, hmod_nv, ih', heq]
                    ring

private lemma srowEval_mulLRowAcc (ok : Bool) (acc lrow : SRow) (x : ℕ → ZMod 5)
    (h : (mulLRowAcc ok acc lrow).1 = true) :
    ok = true ∧
      srowEval (mulLRowAcc ok acc lrow).2 x =
        srowEval acc x +
          (lrow.map fun kv ↦
            ((kv % 5 : ℕ) : ZMod 5) *
              srowEval (unpackRow (bget uRowTree 0 464 (kv / 5))) x).sum := by
  induction lrow generalizing ok acc with
  | nil =>
      simp only [mulLRowAcc, List.map_nil, List.sum_nil, add_zero] at h ⊢
      exact ⟨h, trivial⟩
  | cons kv rest ih =>
      simp only [mulLRowAcc, List.map_cons, List.sum_cons] at h ⊢
      have ih' := ih (ok && (addMulB 250 (kv % 5) acc
        (unpackRow (bget uRowTree 0 464 (kv / 5)))).1)
        (addMulB 250 (kv % 5) acc (unpackRow (bget uRowTree 0 464 (kv / 5)))).2 h
      simp only [Bool.and_eq_true] at ih'
      rcases ih' with ⟨⟨hok, hr1⟩, heq⟩
      refine ⟨hok, ?_⟩
      rw [heq, srowEval_addMulB _ _ _ _ x hr1]
      ring

private lemma srowEval_insSRow (col val : Nat) (xs : SRow) (x : ℕ → ZMod 5) :
    srowEval (insSRow col val xs) x = (val : ZMod 5) * x col + srowEval xs x := by
  induction xs with
  | nil =>
      simp only [insSRow, srowEval_nil, add_zero]
      have hnv : val % 5 < 5 := Nat.mod_lt _ (by omega)
      have hmod : ((val % 5 : ℕ) : ZMod 5) = (val : ZMod 5) := ZMod.natCast_mod val 5
      by_cases h0 : val % 5 = 0
      · have hv0 : (val : ZMod 5) = 0 := by rw [← hmod, h0, Nat.cast_zero]
        simp [h0, hv0, srowEval_nil]
      · have hne : (val % 5 == 0) = false := beq_false_of_ne h0
        simp only [hne, Bool.false_eq_true, ↓reduceIte, srowEval_cons, srowEval_nil, add_zero]
        obtain ⟨h1, h2⟩ := zmod5_entry col (val % 5) hnv
        rw [h1, h2, hmod]
  | cons y ys ih =>
      simp only [insSRow]
      by_cases hlt1 : col < y / 5
      · simp only [hlt1, ↓reduceIte]
        have hnv : val % 5 < 5 := Nat.mod_lt _ (by omega)
        have hmod : ((val % 5 : ℕ) : ZMod 5) = (val : ZMod 5) := ZMod.natCast_mod val 5
        by_cases h0 : val % 5 = 0
        · have hv0 : (val : ZMod 5) = 0 := by rw [← hmod, h0, Nat.cast_zero]
          simp [h0, hv0]
        · have hne : (val % 5 == 0) = false := beq_false_of_ne h0
          simp only [hne, Bool.false_eq_true, ↓reduceIte, srowEval_cons]
          obtain ⟨h1, h2⟩ := zmod5_entry col (val % 5) hnv
          rw [h1, h2, hmod]
      · by_cases hlt2 : y / 5 < col
        · simp only [hlt1, hlt2, ↓reduceIte, srowEval_cons]
          rw [ih]
          ring
        · have heq : y / 5 = col := by omega
          simp only [hlt1, hlt2, ↓reduceIte]
          set nv := (y % 5 + val) % 5
          have hnv : nv < 5 := Nat.mod_lt _ (by omega)
          have hmod_nv : (nv : ZMod 5) = ((y % 5 : ℕ) : ZMod 5) + (val : ZMod 5) := by
            change (((y % 5 + val) % 5 : ℕ) : ZMod 5) = _
            rw [ZMod.natCast_mod, Nat.cast_add]
          by_cases h0 : nv = 0
          · have hv0 : ((y % 5 : ℕ) : ZMod 5) + (val : ZMod 5) = 0 := by
              rw [← hmod_nv, h0, Nat.cast_zero]
            simp only [h0, beq_self_eq_true, ↓reduceIte, srowEval_cons]
            rw [heq]
            calc srowEval ys x
                = 0 * x col + srowEval ys x := by ring
              _ = (val : ZMod 5) * x col +
                    (((y % 5 : ℕ) : ZMod 5) * x col + srowEval ys x) := by
                    rw [← hv0]; ring
          · have hne : (nv == 0) = false := beq_false_of_ne h0
            simp only [hne, Bool.false_eq_true, ↓reduceIte, srowEval_cons]
            obtain ⟨h1, h2⟩ := zmod5_entry (y / 5) nv hnv
            rw [h1, h2, hmod_nv, heq]
            ring

private lemma cast_m5_eq (neg : Bool) (u : Nat) (hu : u ≤ 4) :
    (((if neg then (7 - u) % 5 else (u + 3) % 5) : ℕ) : ZMod 5) =
      if neg then -(((u : ℤ) - 2 : ℤ) : ZMod 5) else (((u : ℤ) - 2 : ℤ) : ZMod 5) := by
  rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4) with rfl | rfl | rfl | rfl | rfl <;>
    cases neg <;> decide

private lemma srowEval_addBlock (neg : Bool) (us cs : List Nat) (acc : SRow)
    (x : ℕ → ZMod 5) (hu : us.length = 8) (hc : cs.length = 8) (hle : ∀ u ∈ us, u ≤ 4) :
    srowEval (addBlock neg us cs acc) x =
      srowEval acc x +
        ∑ p : Fin 8,
          (if neg then -(((getNat p.1 us : ℤ) - 2 : ℤ) : ZMod 5)
           else (((getNat p.1 us : ℤ) - 2 : ℤ) : ZMod 5)) * x (getNat p.1 cs) := by
  rcases us with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | ⟨u6, _ |
      ⟨u7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hu <;> try omega
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ |
      ⟨c7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hc <;> try omega
  have h0 : u0 ≤ 4 := hle u0 (by simp)
  have h1 : u1 ≤ 4 := hle u1 (by simp)
  have h2 : u2 ≤ 4 := hle u2 (by simp)
  have h3 : u3 ≤ 4 := hle u3 (by simp)
  have h4 : u4 ≤ 4 := hle u4 (by simp)
  have h5 : u5 ≤ 4 := hle u5 (by simp)
  have h6 : u6 ≤ 4 := hle u6 (by simp)
  have h7 : u7 ≤ 4 := hle u7 (by simp)
  simp only [addBlock, srowEval_insSRow, cast_m5_eq neg _ h0, cast_m5_eq neg _ h1,
    cast_m5_eq neg _ h2, cast_m5_eq neg _ h3, cast_m5_eq neg _ h4, cast_m5_eq neg _ h5,
    cast_m5_eq neg _ h6, cast_m5_eq neg _ h7, Fin.sum_univ_eight, getNat]
  ring

private lemma unitLower_eval (i : Nat) (lrow : SRow) (y : ℕ → ZMod 5)
    (hl : isUnitLower i lrow = true) (hprev : ∀ k, k < i → y k = 0) :
    (lrow.map fun kv ↦ ((kv % 5 : ℕ) : ZMod 5) * y (kv / 5)).sum = y i := by
  induction lrow with
  | nil => simp [isUnitLower] at hl
  | cons kv rest ih =>
      cases rest with
      | nil =>
          simp only [isUnitLower, beq_iff_eq] at hl
          subst hl
          have h1 : (i * 5 + 1) % 5 = 1 := by omega
          have h2 : (i * 5 + 1) / 5 = i := by omega
          simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
          rw [h1, h2]
          simp
      | cons kv2 rest2 =>
          simp only [isUnitLower, Bool.and_eq_true, decide_eq_true_eq] at hl
          simp only [List.map_cons, List.sum_cons]
          rw [hprev (kv / 5) hl.1, mul_zero, zero_add]
          exact ih hl.2

private lemma upperTail_eval (k : Nat) (rest : SRow) (x : ℕ → ZMod 5)
    (ht : isUpperTail k rest = true) (hnext : ∀ j, k < j → j < 464 → x j = 0) :
    srowEval rest x = 0 := by
  induction rest with
  | nil => rfl
  | cons kv xs ih =>
      simp only [isUpperTail, Bool.and_eq_true, decide_eq_true_eq] at ht
      rw [srowEval_cons, hnext (kv / 5) ht.1.1 ht.1.2, mul_zero, zero_add]
      exact ih ht.2

private lemma zmod5_nat_ne_zero {m : Nat} (hm1 : 0 < m) (hm2 : m < 5) : (m : ZMod 5) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hm2] at hv
  omega

private lemma mod5_ker_zero_nat (x : ℕ → ZMod 5)
    (hx : ∀ i, i < 464 → srowEval (eqToSRow (getEqSpec i)).2 x = 0) :
    ∀ i, i < 464 → x i = 0 := by
  let y : ℕ → ZMod 5 := fun k ↦ srowEval (unpackRow (bget uRowTree 0 464 k)) x
  have hy : ∀ i, i < 464 → y i = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi464
      have hcr := lu_ok_all i hi464
      simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at hcr
      obtain ⟨⟨⟨⟨_, hunit⟩, _⟩, hmul1⟩, hmul2⟩ := hcr
      obtain ⟨_, heval⟩ :=
        srowEval_mulLRowAcc true [] (unpackRow (bget lRowTree 0 464 i)) x hmul1
      rw [hmul2, hx i hi464, srowEval_nil, zero_add] at heval
      rw [unitLower_eval i _ y hunit (fun k hk ↦ ih k hk (Nat.lt_trans hk hi464))] at heval
      exact heval.symm
  have hx_down : ∀ t, t < 464 → x (463 - t) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      set k := 463 - t
      have hk464 : k < 464 := by omega
      have hyk := hy k hk464
      have hcr := lu_ok_all k hk464
      simp only [checkRow, Bool.and_eq_true] at hcr
      have hup := hcr.1.1.2
      cases hu : unpackRow (bget uRowTree 0 464 k) with
      | nil => simp [hu, isUpper] at hup
      | cons kv rest =>
          simp only [hu, isUpper, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hup
          obtain ⟨⟨⟨hdiv, hm1⟩, hm2⟩, htail⟩ := hup
          have hrest : srowEval rest x = 0 := by
            refine upperTail_eval k rest x htail fun j hj1 hj2 ↦ ?_
            have htj : 463 - j < t := by omega
            have hj_eq : j = 463 - (463 - j) := by omega
            rw [hj_eq]
            exact ih (463 - j) htj (by omega)
          have hy_eq : y k = ((kv % 5 : ℕ) : ZMod 5) * x k := by
            change srowEval (unpackRow (bget uRowTree 0 464 k)) x = _
            rw [hu, srowEval_cons, hdiv, hrest, add_zero]
          rw [hyk] at hy_eq
          have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
          exact (mul_eq_zero.mp hy_eq.symm).resolve_left (zmod5_nat_ne_zero hm1 hm2)
  intro i hi
  have heq : i = 463 - (463 - i) := by omega
  rw [heq]
  exact hx_down (463 - i) (by omega)

/-- Classification of the $464$ rigidity equations. -/
inductive CertEq where
  | diag (a : Fin 58)
  | basis (a b : Fin 8)
  | edge (a b : Fin 58)
  deriving DecidableEq

/-- Evaluates a `CertEq` linear form on `B : Fin 58 → Fin 8 → R`. -/
@[expose] def evalCertEq (R : Type*) [CommRing R]
    (e : CertEq) (B : Fin 58 → Fin 8 → R) : R :=
  match e with
  | .diag a => ∑ c : Fin 8, (vInt a c : R) * B a c
  | .basis a b =>
      ∑ c : Fin 8,
        ((vInt (basisFin a) c : R) * B (basisFin b) c -
          (vInt (basisFin b) c : R) * B (basisFin a) c)
  | .edge a b =>
      ∑ c : Fin 8, ((vInt a c : R) * B b c + (vInt b c : R) * B a c)

/-- Evaluation formula for `.diag` equations. -/
@[simp] theorem evalCertEq_diag {R : Type*} [CommRing R] (a : Fin 58) (B : Fin 58 → Fin 8 → R) :
    evalCertEq R (.diag a) B = ∑ c : Fin 8, (vInt a c : R) * B a c := rfl

/-- Evaluation formula for `.basis` equations. -/
@[simp] theorem evalCertEq_basis {R : Type*} [CommRing R] (a b : Fin 8)
    (B : Fin 58 → Fin 8 → R) :
    evalCertEq R (.basis a b) B =
      ∑ c : Fin 8,
        ((vInt (basisFin a) c : R) * B (basisFin b) c -
          (vInt (basisFin b) c : R) * B (basisFin a) c) := rfl

/-- Evaluation formula for `.edge` equations. -/
@[simp] theorem evalCertEq_edge {R : Type*} [CommRing R] (a b : Fin 58)
    (B : Fin 58 → Fin 8 → R) :
    evalCertEq R (.edge a b) B =
      ∑ c : Fin 8, ((vInt a c : R) * B b c + (vInt b c : R) * B a c) := rfl

private def decodeSpec (code : Nat) : Option CertEq :=
  let kind := code / 4096
  let a := (code / 64) % 64
  let b := code % 64
  match kind with
  | 0 => if h : a < 58 then some (.diag ⟨a, h⟩) else none
  | 1 => if ha : a < 8 then if hb : b < 8 then some (.basis ⟨a, ha⟩ ⟨b, hb⟩) else none else none
  | 2 => if ha : a < 58 then if hb : b < 58 then some (.edge ⟨a, ha⟩ ⟨b, hb⟩) else none else none
  | _ => none

private lemma basisNat_eq_val (a : Fin 8) : basisNat a.1 = (basisFin a).1 := by
  fin_cases a <;> rfl

private lemma decodeSpec_isSome (i : Fin 464) : (decodeSpec (getEqSpec i.1)).isSome = true := by
  have hcr := lu_ok_all i.1 i.2
  simp only [checkRow, Bool.and_eq_true] at hcr
  have hres := hcr.1.1.1.1
  set code := getEqSpec i.1
  change (eqToSRow code).1 = true at hres
  match hk : code / 4096 with
  | 0 =>
      simp only [eqToSRow, hk] at hres
      simp only [decodeSpec, hk]
      split at hres
      · next ha => simp [ha]
      · simp at hres
  | 1 =>
      simp only [eqToSRow, hk] at hres
      split at hres
      · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp [decodeSpec, hk, hc.1.1, hc.1.2]
      · simp at hres
  | 2 =>
      simp only [eqToSRow, hk] at hres
      split at hres
      · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp [decodeSpec, hk, hc.1.1, hc.1.2]
      · simp at hres
  | _ + 3 =>
      simp [eqToSRow, hk] at hres

/-- The $i$-th verified rigidity equation ($i < 464$). -/
def certEq (i : Fin 464) : CertEq :=
  (decodeSpec (getEqSpec i.1)).get (decodeSpec_isSome i)

/-- Every `.edge a b` equation in `certEq` corresponds to an active edge with integer inner
product $-4$. -/
theorem cert_edge_dot (i : Fin 464) (a b : Fin 58) (h : certEq i = .edge a b) :
    ∑ c : Fin 8, vInt a c * vInt b c = -4 := by
  have hcr := lu_ok_all i.1 i.2
  simp only [checkRow, Bool.and_eq_true] at hcr
  have hres := hcr.1.1.1.1
  have hdec : decodeSpec (getEqSpec i.1) = some (.edge a b) := by
    rw [← h]
    exact (Option.some_get (decodeSpec_isSome i)).symm
  set code := getEqSpec i.1
  have hkind : code / 4096 = 2 := by
    match hk : code / 4096 with
    | 0 => simp [decodeSpec, hk] at hdec
    | 1 => simp [decodeSpec, hk] at hdec
    | 2 => rfl
    | _ + 3 => simp [decodeSpec, hk] at hdec
  simp only [decodeSpec, hkind] at hdec
  simp only [eqToSRow, hkind] at hres
  split at hdec
  · next ha58 =>
      split at hdec
      · next hb58 =>
          simp only [Option.some.injEq, CertEq.edge.injEq] at hdec
          rcases hdec with ⟨ha_eq, hb_eq⟩
          have ha_val : a.1 = (code / 64) % 64 := congrArg Fin.val ha_eq.symm
          have hb_val : b.1 = code % 64 := congrArg Fin.val hb_eq.symm
          split at hres
          · split at hres
            · next hact =>
                simp only [isActiveEdgeNat, beq_iff_eq, ← ha_val, ← hb_val] at hact
                have hdot := sum_fin8_sub_two (bget vTree 0 58 a.1) (bget vTree 0 58 b.1)
                  (vRow_len a) (vRow_len b)
                change ∑ c : Fin 8, ((getNat c.1 (bget vTree 0 58 a.1) : ℤ) - 2) *
                    ((getNat c.1 (bget vTree 0 58 b.1) : ℤ) - 2) = -4
                rw [hdot]
                have heq : (listDot (bget vTree 0 58 a.1) (bget vTree 0 58 b.1) : ℤ) + 36 =
                    2 * ((listSum (bget vTree 0 58 a.1) : ℤ) +
                      (listSum (bget vTree 0 58 b.1) : ℤ)) := by
                  exact_mod_cast hact
                linarith
            · simp at hres
          · simp at hres
      · simp at hdec
  · simp at hdec

private lemma invCol_len (v : Fin 58) : (bget invColVTree 0 58 v.1).length = 8 := by
  have hv := permBwd_all v.1 v.2
  simp only [checkPermBwd, Bool.and_eq_true, beq_iff_eq] at hv
  exact hv.1

private lemma invCol_lt (v : Fin 58) (c : Fin 8) :
    getNat c.1 (bget invColVTree 0 58 v.1) < 464 := by
  have hv := permBwd_all v.1 v.2
  simp only [checkPermBwd, Bool.and_eq_true] at hv
  have hc := checkAllRange_eq_true 8 _ hv.2 c.1 c.2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1

private def colPermEquiv : Fin 464 ≃ Fin 58 × Fin 8 where
  toFun j :=
    let vc := getColPerm j.1
    have h := permFwd_all j.1 j.2
    have hv : vc / 8 < 58 := by
      simp only [checkPermFwd, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1
    have hc : vc % 8 < 8 := Nat.mod_lt _ (by omega)
    (⟨vc / 8, hv⟩, ⟨vc % 8, hc⟩)
  invFun p := ⟨getNat p.2.1 (bget invColVTree 0 58 p.1.1), invCol_lt p.1 p.2⟩
  left_inv j := by
    have h := permFwd_all j.1 j.2
    simp only [checkPermFwd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    ext
    exact h.2
  right_inv p := by
    have hv := permBwd_all p.1.1 p.1.2
    simp only [checkPermBwd, Bool.and_eq_true] at hv
    have hc := checkAllRange_eq_true 8 _ hv.2 p.2.1 p.2.2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    ext <;> dsimp <;> rw [hc.2] <;> omega

private lemma srowEval_eqToSRow (i : Fin 464) (x : ℕ → ZMod 5) :
    srowEval (eqToSRow (getEqSpec i.1)).2 x =
      evalCertEq (ZMod 5) (certEq i)
        (fun v c ↦ x (getNat c.1 (bget invColVTree 0 58 v.1))) := by
  have hcr := lu_ok_all i.1 i.2
  simp only [checkRow, Bool.and_eq_true] at hcr
  have hres := hcr.1.1.1.1
  have hdec : decodeSpec (getEqSpec i.1) = some (certEq i) :=
    (Option.some_get (decodeSpec_isSome i)).symm
  set code := getEqSpec i.1
  cases hce : certEq i with
  | diag a =>
      rw [hce] at hdec
      have hkind : code / 4096 = 0 := by
        match hk : code / 4096 with
        | 0 => rfl
        | 1 => simp [decodeSpec, hk] at hdec
        | 2 => simp [decodeSpec, hk] at hdec
        | _ + 3 => simp [decodeSpec, hk] at hdec
      simp only [decodeSpec, hkind] at hdec
      split at hdec
      · next ha58 =>
          simp only [Option.some.injEq, CertEq.diag.injEq] at hdec
          have ha_val : a.1 = (code / 64) % 64 := congrArg Fin.val hdec.symm
          simp only [eqToSRow, hkind, ha58, ↓reduceIte]
          simp only [← ha_val]
          rw [srowEval_addBlock false _ _ [] x
            (vRow_len a) (invCol_len a) (vRow_le_four a)]
          simp only [srowEval_nil, zero_add, Bool.false_eq_true, ↓reduceIte, evalCertEq]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp [vInt]
      · simp at hdec
  | basis a b =>
      rw [hce] at hdec
      have hkind : code / 4096 = 1 := by
        match hk : code / 4096 with
        | 0 => simp [decodeSpec, hk] at hdec
        | 1 => rfl
        | 2 => simp [decodeSpec, hk] at hdec
        | _ + 3 => simp [decodeSpec, hk] at hdec
      simp only [decodeSpec, hkind] at hdec
      split at hdec
      · next ha8 =>
          split at hdec
          · next hb8 =>
              simp only [Option.some.injEq, CertEq.basis.injEq] at hdec
              rcases hdec with ⟨ha_eq, hb_eq⟩
              have ha_val : a.1 = (code / 64) % 64 := congrArg Fin.val ha_eq.symm
              have hb_val : b.1 = code % 64 := congrArg Fin.val hb_eq.symm
              simp only [eqToSRow, hkind, ← ha_val, ← hb_val] at hres ⊢
              split at hres
              · next hcond =>
                  simp only [hcond, ↓reduceIte, basisNat_eq_val]
                  rw [srowEval_addBlock true _ _ _ x
                    (vRow_len (basisFin b))
                    (invCol_len (basisFin a))
                    (vRow_le_four (basisFin b))]
                  rw [srowEval_addBlock false _ _ [] x
                    (vRow_len (basisFin a))
                    (invCol_len (basisFin b))
                    (vRow_le_four (basisFin a))]
                  simp only [srowEval_nil, zero_add, Bool.false_eq_true, ↓reduceIte, evalCertEq,
                    ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun c _ ↦ ?_
                  simp only [vInt]
                  ring
              · simp at hres
          · simp at hdec
      · simp at hdec
  | edge a b =>
      rw [hce] at hdec
      have hkind : code / 4096 = 2 := by
        match hk : code / 4096 with
        | 0 => simp [decodeSpec, hk] at hdec
        | 1 => simp [decodeSpec, hk] at hdec
        | 2 => rfl
        | _ + 3 => simp [decodeSpec, hk] at hdec
      simp only [decodeSpec, hkind] at hdec
      split at hdec
      · next ha58 =>
          split at hdec
          · next hb58 =>
              simp only [Option.some.injEq, CertEq.edge.injEq] at hdec
              rcases hdec with ⟨ha_eq, hb_eq⟩
              have ha_val : a.1 = (code / 64) % 64 := congrArg Fin.val ha_eq.symm
              have hb_val : b.1 = code % 64 := congrArg Fin.val hb_eq.symm
              simp only [eqToSRow, hkind, ← ha_val, ← hb_val] at hres ⊢
              split at hres
              · next hcond =>
                  simp only [hcond, ↓reduceIte]
                  split at hres
                  · next hact =>
                      simp only [hact, ↓reduceIte]
                      rw [srowEval_addBlock false _ _ _ x
                        (vRow_len a) (invCol_len b) (vRow_le_four a)]
                      rw [srowEval_addBlock false _ _ [] x
                        (vRow_len b) (invCol_len a) (vRow_le_four b)]
                      simp only [srowEval_nil, zero_add, Bool.false_eq_true, ↓reduceIte,
                        evalCertEq, ← Finset.sum_add_distrib]
                      refine Finset.sum_congr rfl fun c _ ↦ ?_
                      simp only [vInt]
                      ring
                  · simp at hres
              · simp at hres
          · simp at hdec
      · simp at hdec

private def MInt : Matrix (Fin 464) (Fin 464) ℤ :=
  Matrix.of fun i j ↦
    evalCertEq ℤ (certEq i) (fun v c ↦ if colPermEquiv j = (v, c) then 1 else 0)

private lemma MInt_mulVec_eq_evalCertEq {R : Type*} [CommRing R]
    (z : Fin 464 → R) (i : Fin 464) :
    (MInt.map (Int.cast : ℤ → R)).mulVec z i =
      evalCertEq R (certEq i) (fun v c ↦ z (colPermEquiv.symm (v, c))) := by
  have hsum : ∀ (u : Fin 58) (c : Fin 8),
      (∑ j : Fin 464,
        ((if colPermEquiv j = (u, c) then (1 : ℤ) else 0 : ℤ) : R) * z j) =
      z (colPermEquiv.symm (u, c)) := by
    intro u c
    rw [Finset.sum_eq_single (colPermEquiv.symm (u, c))]
    · simp
    · intro j _ hj
      have hne : colPermEquiv j ≠ (u, c) :=
        fun h ↦ hj (by rw [← h, colPermEquiv.symm_apply_apply])
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, MInt, Matrix.of_apply]
  cases certEq i with
  | diag a =>
      simp only [evalCertEq, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      exact hsum a c
  | basis a b =>
      simp only [evalCertEq, Int.cast_sum, Int.cast_sub, Int.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      congr 1
      · congr 1; exact hsum (basisFin b) c
      · congr 1; exact hsum (basisFin a) c
  | edge a b =>
      simp only [evalCertEq, Int.cast_sum, Int.cast_add, Int.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      congr 1
      · congr 1; exact hsum b c
      · congr 1; exact hsum a c

private lemma MInt_det_ne_zero : MInt.det ≠ 0 := by
  have hmod5 : (MInt.map (Int.cast : ℤ → ZMod 5)).det ≠ 0 := by
    intro hdet
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let x : ℕ → ZMod 5 := fun k ↦ if hk : k < 464 then y ⟨k, hk⟩ else 0
    have hx_spec : ∀ i, i < 464 → srowEval (eqToSRow (getEqSpec i)).2 x = 0 := by
      intro i hi
      rw [srowEval_eqToSRow ⟨i, hi⟩ x]
      have hcol : (fun v c ↦ x (getNat c.1 (bget invColVTree 0 58 v.1))) =
          (fun v c ↦ y (colPermEquiv.symm (v, c))) := by
        ext v c
        simp only [x, colPermEquiv, Equiv.coe_fn_symm_mk, invCol_lt, ↓reduceDIte]
      rw [hcol, ← MInt_mulVec_eq_evalCertEq y ⟨i, hi⟩, hy]
      rfl
    have hx0 := mod5_ker_zero_nat x hx_spec
    apply hy0
    ext j
    have := hx0 j.1 j.2
    simpa [x, j.2] using this
  have hhom : ((Int.castRingHom (ZMod 5)).mapMatrix MInt).det =
      ((MInt.det : ℤ) : ZMod 5) :=
    (RingHom.map_det (Int.castRingHom (ZMod 5)) MInt).symm
  intro hdet0
  apply hmod5
  have hmap : MInt.map (Int.cast : ℤ → ZMod 5) = (Int.castRingHom (ZMod 5)).mapMatrix MInt := rfl
  rw [hmap, hhom, hdet0, Int.cast_zero]

/-- Full-rank injectivity over `ℝ`: if all $464$ rigidity equations vanish on `B`, then
`B = 0`. -/
theorem cert_evalCertEq_eq_zero_imp (B : Fin 58 → Fin 8 → ℝ)
    (hB : ∀ i : Fin 464, evalCertEq ℝ (certEq i) B = 0) :
    ∀ v c, B v c = 0 := by
  let z : Fin 464 → ℝ := fun j ↦ B (colPermEquiv j).1 (colPermEquiv j).2
  have hz_eq : (fun v c ↦ z (colPermEquiv.symm (v, c))) = B := by
    ext v c
    simp [z]
  have hmul : (MInt.map (Int.cast : ℤ → ℝ)).mulVec z = 0 := by
    ext i
    rw [MInt_mulVec_eq_evalCertEq z i, hz_eq, hB i]
    rfl
  have hdetR : (MInt.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have hhom : ((Int.castRingHom ℝ).mapMatrix MInt).det = ((MInt.det : ℤ) : ℝ) :=
      (RingHom.map_det (Int.castRingHom ℝ) MInt).symm
    have hmap : MInt.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix MInt := rfl
    rw [hmap, hhom]
    exact Int.cast_ne_zero.mpr MInt_det_ne_zero
  have hz0 : z = 0 := by
    by_contra hz_ne
    exact hdetR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z, hz_ne, hmul⟩)
  intro v c
  have := congrFun hz0 (colPermEquiv.symm (v, c))
  simpa [z] using this

end CertificateSoundness

end Papers.arxiv_2608_08499
