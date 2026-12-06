module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Pass, "Matrix Multiplication from
   Polynomial Packings: A Constructive and Elementary Proof of $ω\le9/4$", arXiv:2610.28627 (v1),
   https://arxiv.org/abs/2610.28627. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28627.PrimalSeparate
import Batteries.Tactic.Lint
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Polynomials over `ℚ` and Constructive Rank / Degeneration Witnesses

Provides a computable ring `PolyQ` of univariate polynomials over `ℚ` (represented as trimmed
little-endian coefficient lists with an injective ring homomorphism
`PolyQ.toPolyHom : PolyQ →+* ℚ[X]`)
together with computable `Type`-valued tensor rank (`RankData`), degeneration (`DegenData`), and
shared-left degeneration (`SLDegenData`) witnesses and combinators (including computable primal
packing, Lagrange separation, and Bini conversion) for Rafael Pass (`arXiv:2610.28627v1`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_28627

open Finset Matrix Polynomial

/-! ### Computable Univariate Polynomials `PolyQ` over `ℚ` -/

private def trimList : List ℚ → List ℚ
  | [] => []
  | a :: l =>
    let l' := trimList l
    if l'.isEmpty && a == 0 then [] else a :: l'

private theorem trimList_no_trailing_zero : ∀ l : List ℚ, (trimList l).getLast? ≠ some 0
  | [] => by simp [trimList]
  | a :: l => by
    have ih := trimList_no_trailing_zero l
    dsimp only [trimList]
    split_ifs with h
    · simp
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, not_and] at h
      cases hl : trimList l with
      | nil =>
        have ha : a ≠ 0 := h hl
        simp [ha]
      | cons b t =>
        rw [List.getLast?_cons_cons]
        simpa [hl] using ih

private theorem no_trailing_zero_cons {a : ℚ} {l : List ℚ} (h : (a :: l).getLast? ≠ some 0) :
    l.getLast? ≠ some 0 := by
  cases l with | nil => simp | cons b t => simpa [List.getLast?_cons_cons] using h

private noncomputable def listToPoly : List ℚ → ℚ[X]
  | [] => 0
  | x :: xs => Polynomial.C x + Polynomial.X * listToPoly xs

private theorem listToPoly_trimList : ∀ l : List ℚ, listToPoly (trimList l) = listToPoly l
  | [] => rfl
  | a :: l => by
    have ih := listToPoly_trimList l
    dsimp only [trimList]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
      rcases h with ⟨h1, rfl⟩; rw [h1] at ih; simp [listToPoly, ← ih]
    · simp [listToPoly, ih]

private theorem coeff_listToPoly : ∀ (xs : List ℚ) (d : ℕ),
    (listToPoly xs).coeff d = xs.getD d 0
  | [], d => by simp [listToPoly]
  | x :: xs, 0 => by simp [listToPoly]
  | x :: xs, d + 1 => by simp [listToPoly, coeff_listToPoly xs d]

private theorem natDegree_listToPoly_le : ∀ xs : List ℚ,
    (listToPoly xs).natDegree ≤ xs.length - 1
  | [] => by simp [listToPoly]
  | x :: xs => by
    dsimp only [listToPoly]
    by_cases hp : listToPoly xs = 0
    · simp [hp]
    · have ih := natDegree_listToPoly_le xs
      have h1 : (Polynomial.C x + Polynomial.X * listToPoly xs).natDegree ≤
          max (Polynomial.C x).natDegree (Polynomial.X * listToPoly xs).natDegree :=
        Polynomial.natDegree_add_le _ _
      have h2 : (Polynomial.X * listToPoly xs).natDegree ≤ 1 + (listToPoly xs).natDegree := by
        simpa using (Polynomial.natDegree_mul_le (p := Polynomial.X) (q := listToPoly xs)).trans
          (Nat.add_le_add_right Polynomial.natDegree_X_le _)
      have hlen : 0 < xs.length := by
        cases xs with | nil => simp [listToPoly] at hp | cons _ _ => simp
      simp only [Polynomial.natDegree_C, Nat.zero_max] at h1
      have : (Polynomial.C x + Polynomial.X * listToPoly xs).natDegree ≤ 1 + (xs.length - 1) :=
        h1.trans (h2.trans (Nat.add_le_add_left ih 1))
      simpa [List.length_cons] using this.trans_eq (by omega)

private theorem eq_nil_of_listToPoly_eq_zero : ∀ (xs : List ℚ),
    xs.getLast? ≠ some 0 → listToPoly xs = 0 → xs = []
  | [], _, _ => rfl
  | x :: xs, hnz, hp => by
    exfalso
    have hcoeff : ∀ d, (x :: xs).getD d 0 = 0 := fun d ↦ by
      rw [← coeff_listToPoly, hp, Polynomial.coeff_zero]
    have hlast : (x :: xs).getLast? = some ((x :: xs).getD ((x :: xs).length - 1) 0) := by
      have hne : x :: xs ≠ [] := List.cons_ne_nil x xs
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      congr 1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
      rfl
    rw [hcoeff] at hlast
    exact hnz hlast

private theorem listToPoly_injective : ∀ {xs ys : List ℚ},
    xs.getLast? ≠ some 0 → ys.getLast? ≠ some 0 → listToPoly xs = listToPoly ys → xs = ys
  | [], ys, _, hy, h => (eq_nil_of_listToPoly_eq_zero ys hy h.symm).symm
  | x :: xs, [], hx, _, h => eq_nil_of_listToPoly_eq_zero (x :: xs) hx h
  | x :: xs, y :: ys, hx, hy, h => by
    have h0 : x = y := by
      have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h
      simpa [coeff_listToPoly] using hc
    have htail : listToPoly xs = listToPoly ys := by
      ext d
      have hc := congrArg (fun p : ℚ[X] ↦ p.coeff (d + 1)) h
      simpa [coeff_listToPoly] using hc
    have hxy := listToPoly_injective (no_trailing_zero_cons hx) (no_trailing_zero_cons hy) htail
    rw [h0, hxy]

private def addList : List ℚ → List ℚ → List ℚ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

private def negList : List ℚ → List ℚ := List.map (- ·)

private def mulList : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | x :: xs, ys => addList (ys.map (x * ·)) (0 :: mulList xs ys)

private theorem listToPoly_addList : ∀ xs ys : List ℚ,
    listToPoly (addList xs ys) = listToPoly xs + listToPoly ys
  | [], ys => by simp [addList, listToPoly]
  | x :: xs, [] => by simp [addList, listToPoly]
  | x :: xs, y :: ys => by
    simp only [addList, listToPoly, listToPoly_addList xs ys, map_add]
    ring

private theorem listToPoly_negList : ∀ xs : List ℚ,
    listToPoly (negList xs) = -listToPoly xs
  | [] => by simp [negList, listToPoly]
  | x :: xs => by
    simp only [negList, List.map_cons, listToPoly, show listToPoly (xs.map (- ·)) =
      -listToPoly xs from listToPoly_negList xs, map_neg]
    ring

private theorem listToPoly_map_mul (c : ℚ) : ∀ xs : List ℚ,
    listToPoly (xs.map (c * ·)) = Polynomial.C c * listToPoly xs
  | [] => by simp [listToPoly]
  | x :: xs => by
    simp only [List.map_cons, listToPoly, listToPoly_map_mul c xs, map_mul]
    ring

private theorem listToPoly_mulList : ∀ xs ys : List ℚ,
    listToPoly (mulList xs ys) = listToPoly xs * listToPoly ys
  | [], _ => by simp [mulList, listToPoly]
  | x :: xs, ys => by
    simp only [mulList, listToPoly_addList, listToPoly_map_mul, listToPoly,
      listToPoly_mulList xs ys, map_zero, zero_add]
    ring

private def expandPosList (m : ℕ) : List ℚ → List ℚ
  | [] => []
  | x :: xs => x :: (List.replicate (m - 1) 0 ++ expandPosList m xs)

private theorem listToPoly_replicate_zero_append (k : ℕ) (ys : List ℚ) :
    listToPoly (List.replicate k 0 ++ ys) = Polynomial.X ^ k * listToPoly ys := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, listToPoly, map_zero, zero_add, ih,
      pow_succ']
    ring

private theorem listToPoly_expandPosList {m : ℕ} (hm : 0 < m) : ∀ xs : List ℚ,
    listToPoly (expandPosList m xs) = Polynomial.expand ℚ m (listToPoly xs)
  | [] => by simp [expandPosList, listToPoly]
  | x :: xs => by
    simp only [expandPosList, listToPoly, listToPoly_replicate_zero_append,
      listToPoly_expandPosList hm xs, map_add, map_mul, Polynomial.expand_C, Polynomial.expand_X]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]

/-- Computable univariate polynomials over `ℚ` stored as canonical little-endian coefficient
lists with no trailing zero. -/
@[ext]
structure PolyQ where
  /-- Canonical little-endian rational coefficient list. -/
  coeffs : List ℚ
  no_trailing_zero : coeffs.getLast? ≠ some 0
  deriving DecidableEq

/-- Canonicalize a little-endian coefficient list into `PolyQ`. -/
def PolyQ.ofList (l : List ℚ) : PolyQ :=
  ⟨trimList l, trimList_no_trailing_zero l⟩

/-- Coefficient of `ε^d` in `p : PolyQ`. -/
def PolyQ.coeff (p : PolyQ) (d : ℕ) : ℚ :=
  p.coeffs.getD d 0

/-- Exact degree upper bound (`p.toPoly.natDegree ≤ p.degBound`). -/
def PolyQ.degBound (p : PolyQ) : ℕ :=
  p.coeffs.length - 1

/-- Embedding `PolyQ → ℚ[X]` (noncomputable; used only in specifications). -/
noncomputable def PolyQ.toPoly (p : PolyQ) : ℚ[X] :=
  listToPoly p.coeffs

theorem PolyQ.coeff_toPoly (p : PolyQ) (d : ℕ) : p.toPoly.coeff d = p.coeff d :=
  coeff_listToPoly p.coeffs d

theorem PolyQ.natDegree_toPoly_le (p : PolyQ) : p.toPoly.natDegree ≤ p.degBound :=
  natDegree_listToPoly_le p.coeffs

theorem PolyQ.toPoly_injective : Function.Injective PolyQ.toPoly := fun p q h ↦
  PolyQ.ext (listToPoly_injective p.no_trailing_zero q.no_trailing_zero h)

/-- Constant polynomial `C c : PolyQ`. -/
def PolyQ.const (c : ℚ) : PolyQ := PolyQ.ofList [c]

/-- Indeterminate `X : PolyQ`. -/
def PolyQ.X : PolyQ := PolyQ.ofList [0, 1]

/-- Zero polynomial `0 : PolyQ`. -/
def PolyQ.zero : PolyQ := ⟨[], by simp⟩
/-- Unit polynomial `1 : PolyQ`. -/
def PolyQ.one : PolyQ := ⟨[1], by simp⟩
/-- Addition `p + q` in `PolyQ`. -/
def PolyQ.add (p q : PolyQ) : PolyQ := PolyQ.ofList (addList p.coeffs q.coeffs)
/-- Negation `-p` in `PolyQ`. -/
def PolyQ.neg (p : PolyQ) : PolyQ := PolyQ.ofList (negList p.coeffs)
/-- Subtraction `p - q` in `PolyQ`. -/
def PolyQ.sub (p q : PolyQ) : PolyQ := p.add q.neg
/-- Multiplication `p * q` in `PolyQ`. -/
def PolyQ.mul (p q : PolyQ) : PolyQ := PolyQ.ofList (mulList p.coeffs q.coeffs)

/-- Natural-number power `p^n` in `PolyQ`. -/
def PolyQ.pow (p : PolyQ) : ℕ → PolyQ
  | 0 => PolyQ.one
  | n + 1 => (p.pow n).mul p

private theorem toPoly_zero : PolyQ.zero.toPoly = 0 := by
  simp [PolyQ.toPoly, PolyQ.zero, listToPoly]
private theorem toPoly_one : PolyQ.one.toPoly = 1 := by simp [PolyQ.toPoly, PolyQ.one, listToPoly]
private theorem toPoly_const (c : ℚ) : (PolyQ.const c).toPoly = Polynomial.C c := by
  simp [PolyQ.toPoly, PolyQ.const, PolyQ.ofList, listToPoly_trimList, listToPoly]
private theorem toPoly_add (p q : PolyQ) : (p.add q).toPoly = p.toPoly + q.toPoly := by
  simp [PolyQ.toPoly, PolyQ.add, PolyQ.ofList, listToPoly_trimList, listToPoly_addList]
private theorem toPoly_neg (p : PolyQ) : p.neg.toPoly = -p.toPoly := by
  simp [PolyQ.toPoly, PolyQ.neg, PolyQ.ofList, listToPoly_trimList, listToPoly_negList]
private theorem toPoly_sub (p q : PolyQ) : (p.sub q).toPoly = p.toPoly - q.toPoly := by
  rw [PolyQ.sub, toPoly_add, toPoly_neg, sub_eq_add_neg]
private theorem toPoly_mul (p q : PolyQ) : (p.mul q).toPoly = p.toPoly * q.toPoly := by
  simp [PolyQ.toPoly, PolyQ.mul, PolyQ.ofList, listToPoly_trimList, listToPoly_mulList]

private theorem toPoly_pow (p : PolyQ) : ∀ n, (p.pow n).toPoly = p.toPoly ^ n
  | 0 => by simp [PolyQ.pow, toPoly_one]
  | n + 1 => by simp [PolyQ.pow, toPoly_mul, toPoly_pow p n, pow_succ]

instance : CommRing PolyQ where
  add := PolyQ.add
  add_assoc _ _ _ := PolyQ.toPoly_injective (by
    change (PolyQ.add (PolyQ.add _ _) _).toPoly = (PolyQ.add _ (PolyQ.add _ _)).toPoly
    simp only [toPoly_add]; ring)
  zero := PolyQ.zero
  zero_add _ := PolyQ.toPoly_injective (by
    change (PolyQ.zero.add _).toPoly = _; simp [toPoly_add, toPoly_zero])
  add_zero _ := PolyQ.toPoly_injective (by
    change (PolyQ.add _ PolyQ.zero).toPoly = _; simp [toPoly_add, toPoly_zero])
  nsmul n a := (PolyQ.const n).mul a
  nsmul_zero _ := PolyQ.toPoly_injective (by
    change ((PolyQ.const (0 : ℕ)).mul _).toPoly = PolyQ.zero.toPoly
    simp [toPoly_mul, toPoly_const, toPoly_zero])
  nsmul_succ n a := PolyQ.toPoly_injective (by
    change ((PolyQ.const (n + 1 : ℕ)).mul a).toPoly = (((PolyQ.const n).mul a).add a).toPoly
    simp only [toPoly_add, toPoly_mul, toPoly_const, Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring)
  neg := PolyQ.neg
  sub := PolyQ.sub
  sub_eq_add_neg _ _ := PolyQ.toPoly_injective (by
    change (PolyQ.sub _ _).toPoly = (PolyQ.add _ (PolyQ.neg _)).toPoly
    rw [toPoly_sub, toPoly_add, toPoly_neg, sub_eq_add_neg])
  zsmul n a := (PolyQ.const n).mul a
  zsmul_zero' _ := PolyQ.toPoly_injective (by
    change ((PolyQ.const (0 : ℤ)).mul _).toPoly = PolyQ.zero.toPoly
    simp [toPoly_mul, toPoly_const, toPoly_zero])
  zsmul_succ' n a := PolyQ.toPoly_injective (by
    change ((PolyQ.const (Int.ofNat n.succ)).mul a).toPoly =
      (((PolyQ.const (Int.ofNat n)).mul a).add a).toPoly
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    simp only [toPoly_add, toPoly_mul, toPoly_const]
    push_cast; simp only [map_add, map_one]; ring)
  zsmul_neg' n a := PolyQ.toPoly_injective (by
    change ((PolyQ.const (Int.negSucc n)).mul a).toPoly =
      ((PolyQ.const (n + 1 : ℤ)).mul a).neg.toPoly
    simp only [toPoly_mul, toPoly_neg, toPoly_const, Int.cast_negSucc, Nat.cast_add, Nat.cast_one,
      Int.cast_add, Int.cast_natCast, Int.cast_one, map_neg, map_add, map_natCast, map_one,
      neg_mul])
  neg_add_cancel _ := PolyQ.toPoly_injective (by
    change (PolyQ.add (PolyQ.neg _) _).toPoly = PolyQ.zero.toPoly
    simp [toPoly_add, toPoly_neg, toPoly_zero])
  add_comm _ _ := PolyQ.toPoly_injective (by
    change (PolyQ.add _ _).toPoly = (PolyQ.add _ _).toPoly; simp only [toPoly_add]; ring)
  mul := PolyQ.mul
  left_distrib _ _ _ := PolyQ.toPoly_injective (by
    change (PolyQ.mul _ (PolyQ.add _ _)).toPoly = (PolyQ.add (PolyQ.mul _ _) (PolyQ.mul _ _)).toPoly
    simp only [toPoly_mul, toPoly_add]; ring)
  right_distrib _ _ _ := PolyQ.toPoly_injective (by
    change (PolyQ.mul (PolyQ.add _ _) _).toPoly = (PolyQ.add (PolyQ.mul _ _) (PolyQ.mul _ _)).toPoly
    simp only [toPoly_mul, toPoly_add]; ring)
  zero_mul _ := PolyQ.toPoly_injective (by
    change (PolyQ.zero.mul _).toPoly = PolyQ.zero.toPoly; simp [toPoly_mul, toPoly_zero])
  mul_zero _ := PolyQ.toPoly_injective (by
    change (PolyQ.mul _ PolyQ.zero).toPoly = PolyQ.zero.toPoly; simp [toPoly_mul, toPoly_zero])
  mul_assoc _ _ _ := PolyQ.toPoly_injective (by
    change (PolyQ.mul (PolyQ.mul _ _) _).toPoly = (PolyQ.mul _ (PolyQ.mul _ _)).toPoly
    simp only [toPoly_mul]; ring)
  one := PolyQ.one
  one_mul _ := PolyQ.toPoly_injective (by
    change (PolyQ.one.mul _).toPoly = _; simp [toPoly_mul, toPoly_one])
  mul_one _ := PolyQ.toPoly_injective (by
    change (PolyQ.mul _ PolyQ.one).toPoly = _; simp [toPoly_mul, toPoly_one])
  npow n a := a.pow n
  npow_zero _ := PolyQ.toPoly_injective (by
    change (PolyQ.pow _ 0).toPoly = PolyQ.one.toPoly; simp [toPoly_pow, toPoly_one])
  npow_succ _ _ := PolyQ.toPoly_injective (by
    change (PolyQ.pow _ (_ + 1)).toPoly = ((PolyQ.pow _ _).mul _).toPoly
    simp [toPoly_pow, toPoly_mul, pow_succ])
  natCast n := PolyQ.const n
  natCast_zero := PolyQ.toPoly_injective (by
    change (PolyQ.const 0).toPoly = PolyQ.zero.toPoly; simp [toPoly_const, toPoly_zero])
  natCast_succ n := PolyQ.toPoly_injective (by
    change (PolyQ.const (n + 1 : ℕ)).toPoly = ((PolyQ.const n).add PolyQ.one).toPoly
    simp [toPoly_add, toPoly_const, toPoly_one])
  intCast n := PolyQ.const n
  intCast_ofNat _ := rfl
  intCast_negSucc n := PolyQ.toPoly_injective (by
    change (PolyQ.const (Int.negSucc n)).toPoly = (PolyQ.const (n + 1 : ℕ)).neg.toPoly
    simp [toPoly_neg, toPoly_const])
  mul_comm _ _ := PolyQ.toPoly_injective (by
    change (PolyQ.mul _ _).toPoly = (PolyQ.mul _ _).toPoly; simp only [toPoly_mul]; ring)

/-- Ring homomorphism `PolyQ →+* ℚ[X]`. -/
noncomputable def PolyQ.toPolyHom : PolyQ →+* ℚ[X] where
  toFun := PolyQ.toPoly
  map_one' := by exact toPoly_one
  map_mul' := by exact toPoly_mul
  map_zero' := by exact toPoly_zero
  map_add' := by exact toPoly_add

theorem PolyQ.toPolyHom_apply (p : PolyQ) : PolyQ.toPolyHom p = p.toPoly := by rfl

@[simp] theorem PolyQ.toPoly_zero' : (0 : PolyQ).toPoly = 0 := by
  change listToPoly (0 : PolyQ).coeffs = 0; exact toPoly_zero
@[simp] theorem PolyQ.toPoly_one' : (1 : PolyQ).toPoly = 1 := by
  change listToPoly (1 : PolyQ).coeffs = 1; exact toPoly_one
@[simp] theorem PolyQ.toPoly_const' (c : ℚ) : (PolyQ.const c).toPoly = Polynomial.C c :=
  toPoly_const c
@[simp] theorem PolyQ.toPoly_add' (p q : PolyQ) : (p + q).toPoly = p.toPoly + q.toPoly := by
  exact toPoly_add p q
@[simp] theorem PolyQ.toPoly_neg' (p : PolyQ) : (-p).toPoly = -p.toPoly := by exact toPoly_neg p
@[simp] theorem PolyQ.toPoly_sub' (p q : PolyQ) : (p - q).toPoly = p.toPoly - q.toPoly := by
  exact toPoly_sub p q
@[simp] theorem PolyQ.toPoly_mul' (p q : PolyQ) : (p * q).toPoly = p.toPoly * q.toPoly := by
  exact toPoly_mul p q
@[simp] theorem PolyQ.toPoly_pow' (p : PolyQ) (n : ℕ) : (p ^ n).toPoly = p.toPoly ^ n := by
  exact toPoly_pow p n

@[simp] theorem PolyQ.toPoly_X : PolyQ.X.toPoly = Polynomial.X := by
  simp [PolyQ.toPoly, PolyQ.X, PolyQ.ofList, listToPoly_trimList, listToPoly]

/-- Horner evaluation of `p : PolyQ` at `x : ℚ`. -/
def PolyQ.eval (p : PolyQ) (x : ℚ) : ℚ := p.coeffs.foldr (fun c acc ↦ c + x * acc) 0

theorem PolyQ.toPoly_eval (p : PolyQ) (x : ℚ) : p.toPoly.eval x = p.eval x := by
  dsimp only [PolyQ.toPoly, PolyQ.eval]
  induction p.coeffs with | nil => simp [listToPoly] | cons c cs ih => simp [listToPoly, ih]

/-- Horner composition `p(q)` of `p, q : PolyQ`. -/
def PolyQ.comp (p q : PolyQ) : PolyQ := p.coeffs.foldr (fun c acc ↦ PolyQ.const c + q * acc) 0

private theorem toPoly_foldr_comp (l : List ℚ) (q : PolyQ) :
    (l.foldr (fun c acc ↦ PolyQ.const c + q * acc) 0).toPoly = (listToPoly l).comp q.toPoly := by
  induction l with
  | nil => simp [PolyQ.toPoly_zero', listToPoly]
  | cons c cs ih =>
    simp [listToPoly, PolyQ.toPoly_add', PolyQ.toPoly_mul', PolyQ.toPoly_const', ih]

theorem PolyQ.toPoly_comp (p q : PolyQ) : (p.comp q).toPoly = p.toPoly.comp q.toPoly :=
  toPoly_foldr_comp p.coeffs q

/-- Substitute `ε ↦ ε^m` in `p : PolyQ`. -/
def PolyQ.expand (m : ℕ) (p : PolyQ) : PolyQ :=
  if m = 0 then PolyQ.const (p.eval 1) else PolyQ.ofList (expandPosList m p.coeffs)

private theorem PolyQ.toPoly_expand (m : ℕ) (p : PolyQ) :
    (p.expand m).toPoly = Polynomial.expand ℚ m p.toPoly := by
  dsimp only [PolyQ.expand]
  split_ifs with hm
  · subst hm
    simp [← PolyQ.toPoly_eval, Polynomial.expand_zero]
  · simp [PolyQ.toPoly, PolyQ.ofList, listToPoly_trimList,
      listToPoly_expandPosList (Nat.pos_of_ne_zero hm)]

/-- Computable Lagrange basis polynomial at node `k` among `0, …, m - 1` over `ℚ`. -/
def sepLagQ (m : ℕ) (k : Fin m) : PolyQ :=
  ∏ j ∈ Finset.univ.erase k, (PolyQ.X - PolyQ.const j.val) * PolyQ.const ((k.val : ℚ) - j.val)⁻¹

theorem sepLagQ_toPoly (m : ℕ) (k : Fin m) :
    (sepLagQ m k).toPoly = sepLag (K := ℚ) m k := by
  have h1 : (sepLagQ m k).toPoly =
      ∏ j ∈ Finset.univ.erase k,
        (Polynomial.X - Polynomial.C (j.val : ℚ)) * Polynomial.C (((k.val : ℚ) - j.val)⁻¹) := by
    change PolyQ.toPolyHom (sepLagQ m k) = _
    simp [sepLagQ, map_prod, map_mul, map_sub, PolyQ.toPolyHom_apply]
  have hdeg : (sepLagQ m k).toPoly.natDegree < m := by
    rw [h1]
    have hsum : (∑ j ∈ Finset.univ.erase k,
        ((Polynomial.X - Polynomial.C (j.val : ℚ)) *
          Polynomial.C (((k.val : ℚ) - j.val)⁻¹)).natDegree) ≤ m - 1 := by
      refine (Finset.sum_le_sum (g := fun _ ↦ 1) fun j _ ↦ ?_).trans ?_
      · exact (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
      · simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
    exact lt_of_le_of_lt ((Polynomial.natDegree_prod_le _ _).trans hsum) (by have := k.isLt; omega)
  refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _
    (f := fun k' : Fin m ↦ (k'.val : ℚ)) (Nat.cast_injective.comp Fin.val_injective)
    (fun k' ↦ ?_) ?_
  · rw [sepLag_eval, h1, Polynomial.eval_prod]
    split_ifs with hk
    · subst hk
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hne : (k.val : ℚ) - (j.val : ℚ) ≠ 0 := by
        have hk' : k ≠ j := (Finset.mem_erase.mp hj).1.symm
        intro heq
        apply hk'
        apply Fin.ext
        exact Nat.cast_injective (sub_eq_zero.mp heq)
      simp [hne]
    · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ k'⟩) ?_
      simp
  · rw [Fintype.card_fin, max_lt_iff]
    refine ⟨hdeg, ?_⟩
    rw [sepLag_natDegree]; have := k.isLt; omega

/-! ### Computable Rank, Degeneration, and Shared-Left Degeneration Witnesses -/

/-- Computable exact bilinear algorithm (tensor rank `r` witness) over `ℚ`. -/
structure RankData {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (r : ℕ) (T : Cslib.Tensor ℚ X Y Z) where
  /-- Left linear encoding matrix. -/
  α : Matrix (Fin r) X ℚ
  /-- Right linear encoding matrix. -/
  β : Matrix (Fin r) Y ℚ
  /-- Output linear decoding matrix. -/
  γ : Matrix Z (Fin r) ℚ
  spec : Cslib.Tensor.restrict α β γ (Cslib.Tensor.unit r) = T

/-- Computable degeneration of order `h` over `ℚ[ε]`. -/
structure DegenData {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    (h : ℕ) (T : Cslib.Tensor ℚ X Y Z) (S : Cslib.Tensor ℚ X' Y' Z') where
  /-- Left polynomial encoding matrix over `PolyQ`. -/
  α : Matrix X' X PolyQ
  /-- Right polynomial encoding matrix over `PolyQ`. -/
  β : Matrix Y' Y PolyQ
  /-- Output polynomial decoding matrix over `PolyQ`. -/
  γ : Matrix Z Z' PolyQ
  spec : ∃ E : Cslib.Tensor ℚ[X] X Y Z,
    Cslib.Tensor.restrict (α.map PolyQ.toPoly) (β.map PolyQ.toPoly) (γ.map PolyQ.toPoly)
      (S.map Polynomial.C) =
      (Polynomial.X ^ h : ℚ[X]) • T.map Polynomial.C + (Polynomial.X ^ (h + 1) : ℚ[X]) • E

/-- Computable shared-left degeneration of order `h` over `ℚ[ε]`. -/
structure SLDegenData {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    [DecidableEq X'] (f : X → X') (h : ℕ)
    (T : Cslib.Tensor ℚ X Y Z) (S : Cslib.Tensor ℚ X' Y' Z') where
  /-- Right polynomial encoding matrix over `PolyQ`. -/
  β : Matrix Y' Y PolyQ
  /-- Output polynomial decoding matrix over `PolyQ`. -/
  γ : Matrix Z Z' PolyQ
  spec : ∃ E : Cslib.Tensor ℚ[X] X Y Z,
    Cslib.Tensor.restrict (Cslib.Tensor.incl f) (β.map PolyQ.toPoly) (γ.map PolyQ.toPoly)
      (S.map Polynomial.C) =
      (Polynomial.X ^ h : ℚ[X]) • T.map Polynomial.C + (Polynomial.X ^ (h + 1) : ℚ[X]) • E

private theorem map_toPoly_mul {α β γ : Type*} [Fintype β]
    (A : Matrix α β PolyQ) (B : Matrix β γ PolyQ) :
    (A * B).map PolyQ.toPoly = A.map PolyQ.toPoly * B.map PolyQ.toPoly := by
  funext i k
  change PolyQ.toPolyHom ((A * B) i k) = _
  simp [Matrix.mul_apply, map_sum, map_mul, PolyQ.toPolyHom_apply]

private theorem map_toPoly_kronecker {α₁ β₁ α₂ β₂ : Type*}
    (A : Matrix α₁ β₁ PolyQ) (B : Matrix α₂ β₂ PolyQ) :
    (Matrix.kroneckerMap (· * ·) A B).map PolyQ.toPoly =
      Matrix.kroneckerMap (· * ·) (A.map PolyQ.toPoly) (B.map PolyQ.toPoly) := by
  funext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  change PolyQ.toPolyHom (A i₁ j₁ * B i₂ j₂) = _
  simp [PolyQ.toPolyHom_apply]

private theorem map_toPoly_piKronecker {ι α β : Type*} [Fintype ι]
    (A : ι → Matrix α β PolyQ) :
    (Cslib.Tensor.piKronecker A).map PolyQ.toPoly =
      Cslib.Tensor.piKronecker fun i ↦ (A i).map PolyQ.toPoly := by
  funext x' x
  change PolyQ.toPolyHom (∏ i, A i (x' i) (x i)) = _
  simp [map_prod, PolyQ.toPolyHom_apply]

private theorem map_toPoly_blockDiag {ι α β : Type*} [DecidableEq ι]
    (A : ι → Matrix α β PolyQ) :
    (Cslib.Tensor.blockDiag A).map PolyQ.toPoly =
      Cslib.Tensor.blockDiag fun i ↦ (A i).map PolyQ.toPoly := by
  funext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  simp only [Matrix.map_apply, Cslib.Tensor.blockDiag_apply]
  split_ifs <;> simp

private theorem map_toPoly_incl {α β : Type*} [DecidableEq β] (f : α → β) :
    ((Cslib.Tensor.incl f : Matrix β α PolyQ)).map PolyQ.toPoly = Cslib.Tensor.incl f := by
  funext x' x
  simp only [Matrix.map_apply, Cslib.Tensor.incl_apply]
  split_ifs <;> simp

private theorem map_toPoly_submatrix {α β α' β' : Type*} (A : Matrix α β PolyQ)
    (f : α' → α) (g : β' → β) :
    (A.submatrix f g).map PolyQ.toPoly = (A.map PolyQ.toPoly).submatrix f g := rfl

private theorem map_toPoly_transpose {α β : Type*} (A : Matrix α β PolyQ) :
    Aᵀ.map PolyQ.toPoly = (A.map PolyQ.toPoly)ᵀ := rfl

private theorem map_toPoly_of_map_C {α β : Type*} (A : Matrix α β ℚ) :
    (A.map PolyQ.const).map PolyQ.toPoly = A.map Polynomial.C := by
  funext i j; simp

private theorem map_toPoly_expand {α β : Type*} (m : ℕ) (A : Matrix α β PolyQ) :
    (A.map (PolyQ.expand m)).map PolyQ.toPoly =
      (A.map PolyQ.toPoly).map (Polynomial.expand ℚ m).toRingHom := by
  funext i j; simp [PolyQ.toPoly_expand]

private theorem map_C_dsum {ι A B C : Type*} [DecidableEq ι] (G : ι → Cslib.Tensor ℚ A B C) :
    ((Cslib.Tensor.dsum G).map Polynomial.C : Cslib.Tensor ℚ[X] _ _ _) =
      Cslib.Tensor.dsum fun i ↦ (G i).map Polynomial.C := by
  funext x y z
  simp [Cslib.Tensor.map_apply, Cslib.Tensor.dsum_apply, apply_ite Polynomial.C]

private theorem dsum_add_smul {ι A B C : Type*} [DecidableEq ι] (a b : ℚ[X])
    (G G' : ι → Cslib.Tensor ℚ[X] A B C) :
    Cslib.Tensor.dsum (fun i ↦ a • G i + b • G' i) =
      a • Cslib.Tensor.dsum G + b • Cslib.Tensor.dsum G' := by
  funext x y z
  simp only [Cslib.Tensor.dsum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Tensor product of `RankData`. -/
def RankData.tprod {X Y Z X₂ Y₂ Z₂ : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X₂] [Fintype Y₂] [Fintype Z₂] {r r' : ℕ}
    {T : Cslib.Tensor ℚ X Y Z} {T' : Cslib.Tensor ℚ X₂ Y₂ Z₂}
    (D : RankData r T) (D' : RankData r' T') : RankData (r * r') (Cslib.Tensor.tprod T T') where
  α := (Matrix.kroneckerMap (· * ·) D.α D'.α).submatrix finProdFinEquiv.symm id
  β := (Matrix.kroneckerMap (· * ·) D.β D'.β).submatrix finProdFinEquiv.symm id
  γ := (Matrix.kroneckerMap (· * ·) D.γ D'.γ).submatrix id finProdFinEquiv.symm
  spec := by
    have h1 : Cslib.Tensor.restrict (Matrix.kroneckerMap (· * ·) D.α D'.α)
        (Matrix.kroneckerMap (· * ·) D.β D'.β) (Matrix.kroneckerMap (· * ·) D.γ D'.γ)
        (Cslib.Tensor.tprod (Cslib.Tensor.unit r) (Cslib.Tensor.unit r')) =
        Cslib.Tensor.tprod T T' := by
      rw [← Cslib.Tensor.restrict_tprod, D.spec, D'.spec]
    have hre : (Cslib.Tensor.tprod (Cslib.Tensor.unit r) (Cslib.Tensor.unit r') :
        Cslib.Tensor ℚ _ _ _) =
        Cslib.Tensor.reindex finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm
          (Cslib.Tensor.unit (r * r')) := Cslib.Tensor.tprod_unit_unit r r'
    have hsub : Cslib.Tensor.restrict
        ((Matrix.kroneckerMap (· * ·) D.α D'.α).submatrix finProdFinEquiv.symm id)
        ((Matrix.kroneckerMap (· * ·) D.β D'.β).submatrix finProdFinEquiv.symm id)
        ((Matrix.kroneckerMap (· * ·) D.γ D'.γ).submatrix id finProdFinEquiv.symm)
        (Cslib.Tensor.unit (r * r')) =
        Cslib.Tensor.restrict (Matrix.kroneckerMap (· * ·) D.α D'.α)
          (Matrix.kroneckerMap (· * ·) D.β D'.β) (Matrix.kroneckerMap (· * ·) D.γ D'.γ)
          (Cslib.Tensor.reindex finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm
            (Cslib.Tensor.unit (r * r'))) := by
      funext x y z
      simp only [Cslib.Tensor.restrict, Matrix.submatrix_apply, id_eq, Cslib.Tensor.reindex_apply]
      rw [← Equiv.sum_comp finProdFinEquiv.symm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Equiv.sum_comp finProdFinEquiv.symm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Equiv.sum_comp finProdFinEquiv.symm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hdiv : ∀ p q : Fin (r * r'), (p.divNat = q.divNat ∧ p.modNat = q.modNat) ↔ p = q :=
        fun p q ↦ by
          rw [← Prod.mk.injEq]
          exact finProdFinEquiv.symm.injective.eq_iff
      simp [hdiv]
    rw [hsub, ← hre]
    exact h1

/-- Tensor power of `RankData`. -/
def RankData.tpow {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {r : ℕ}
    {T : Cslib.Tensor ℚ X Y Z} (d : ℕ) (D : RankData r T) :
    RankData (r ^ d) (Cslib.Tensor.tpow d T) where
  α := (Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.α).submatrix finFunctionFinEquiv.symm id
  β := (Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.β).submatrix finFunctionFinEquiv.symm id
  γ := (Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.γ).submatrix id finFunctionFinEquiv.symm
  spec := by
    have h1 : Cslib.Tensor.restrict (Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.α)
        (Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.β)
        (Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.γ)
        (Cslib.Tensor.tpow d (Cslib.Tensor.unit r)) = Cslib.Tensor.tpow d T := by
      rw [Cslib.Tensor.tpow, Cslib.Tensor.tpow, ← Cslib.Tensor.restrict_tprodPi]
      simp only [D.spec]
    have hunit : (Cslib.Tensor.tpow d (Cslib.Tensor.unit r) : Cslib.Tensor ℚ _ _ _) =
        Cslib.Tensor.reindex finFunctionFinEquiv.symm finFunctionFinEquiv.symm
          finFunctionFinEquiv.symm (Cslib.Tensor.unit (r ^ d)) := by
      funext a b c
      simp only [Cslib.Tensor.tpow_apply, Cslib.Tensor.reindex_apply, Cslib.Tensor.unit_apply,
        Equiv.symm_symm, finFunctionFinEquiv.injective.eq_iff]
      have hiff : (∀ i : Fin d, a i = b i ∧ b i = c i) ↔ a = b ∧ b = c := by
        simp only [funext_iff]; exact forall_and
      by_cases h : ∀ i : Fin d, a i = b i ∧ b i = c i
      · have hprod : ∏ i : Fin d, (if a i = b i ∧ b i = c i then (1 : ℚ) else 0) = 1 :=
          Finset.prod_eq_one fun i _ ↦ ite_eq_left (h i)
        rw [hprod, ite_eq_left (hiff.mp h)]
      · have hnot : ¬(a = b ∧ b = c) := fun h' ↦ h (hiff.mpr h')
        rw [ite_eq_right hnot]
        rw [not_forall] at h; rcases h with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    have hsub : Cslib.Tensor.restrict
        ((Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.α).submatrix finFunctionFinEquiv.symm id)
        ((Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.β).submatrix finFunctionFinEquiv.symm id)
        ((Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.γ).submatrix id finFunctionFinEquiv.symm)
        (Cslib.Tensor.unit (r ^ d)) =
        Cslib.Tensor.restrict (Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.α)
          (Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.β)
          (Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.γ)
          (Cslib.Tensor.reindex finFunctionFinEquiv.symm finFunctionFinEquiv.symm
            finFunctionFinEquiv.symm (Cslib.Tensor.unit (r ^ d))) := by
      funext x y z
      simp only [Cslib.Tensor.restrict, Matrix.submatrix_apply, id_eq, Cslib.Tensor.reindex_apply]
      rw [← Equiv.sum_comp finFunctionFinEquiv.symm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Equiv.sum_comp finFunctionFinEquiv.symm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Equiv.sum_comp finFunctionFinEquiv.symm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp
    rw [hsub, ← hunit]
    exact h1

/-- Role exchange `(23)` on `RankData`. -/
def RankData.swap23 {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {r : ℕ}
    {T : Cslib.Tensor ℚ X Y Z} (D : RankData r T) : RankData r (Cslib.Tensor.swap23 T) where
  α := D.α; β := D.γᵀ; γ := D.βᵀ
  spec := by
    have h := congrArg Cslib.Tensor.swap23 D.spec
    rw [Cslib.Tensor.swap23_restrict] at h
    have hu : Cslib.Tensor.swap23 (Cslib.Tensor.unit r : Cslib.Tensor ℚ _ _ _) =
        Cslib.Tensor.unit r := by
      funext a b c; simp [Cslib.Tensor.unit_apply]; split_ifs <;> simp_all
    rwa [hu] at h

/-- Role exchange `(12)` on `RankData`. -/
def RankData.swap12 {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {r : ℕ}
    {T : Cslib.Tensor ℚ X Y Z} (D : RankData r T) : RankData r (Cslib.Tensor.swap12 T) where
  α := D.β; β := D.α; γ := D.γ
  spec := by
    have h := congrArg Cslib.Tensor.swap12 D.spec
    rw [Cslib.Tensor.swap12_restrict] at h
    have hu : Cslib.Tensor.swap12 (Cslib.Tensor.unit r : Cslib.Tensor ℚ _ _ _) =
        Cslib.Tensor.unit r := by
      funext a b c; simp [Cslib.Tensor.unit_apply]; split_ifs <;> simp_all
    rwa [hu] at h

/-- Role exchange `(13)` on `RankData`. -/
def RankData.swap13 {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {r : ℕ}
    {T : Cslib.Tensor ℚ X Y Z} (D : RankData r T) : RankData r (Cslib.Tensor.swap13 T) where
  α := D.γᵀ; β := D.β; γ := D.αᵀ
  spec := by
    have h := congrArg Cslib.Tensor.swap13 D.spec
    rw [Cslib.Tensor.swap13_restrict] at h
    have hu : Cslib.Tensor.swap13 (Cslib.Tensor.unit r : Cslib.Tensor ℚ _ _ _) =
        Cslib.Tensor.unit r := by
      funext a b c; simp [Cslib.Tensor.unit_apply]; split_ifs <;> simp_all
    rwa [hu] at h

/-- Computable rank `a + b - 1` algorithm for `Cslib.Tensor.full a b` (`lem:evaluation`). -/
def RankData.full (a b : ℕ) : RankData (a + b - 1) (Cslib.Tensor.full a b) where
  α := Matrix.of fun k i ↦ if i.val < a then (k.val : ℚ) ^ i.val else 0
  β := Matrix.of fun k j ↦ if j.val < b then (k.val : ℚ) ^ j.val else 0
  γ := Matrix.of fun z k ↦ (sepLagQ (a + b - 1) k).coeff z.val
  spec := by
    apply Cslib.Tensor.ext_of_bil
    intro A B
    rw [Cslib.Tensor.bil_restrict]
    funext z
    rw [Cslib.Tensor.bil_full]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hbil : ∀ u w : Fin (a + b - 1) → ℚ, ∀ k,
        (Cslib.Tensor.unit (a + b - 1) : Cslib.Tensor ℚ _ _ _).bil u w k = u k * w k := by
      intro u w k; simp [Cslib.Tensor.bil, Cslib.Tensor.unit_apply, ite_and, ite_mul]
    simp only [hbil]
    let p : ℚ[X] := Cslib.Tensor.toPoly a A * Cslib.Tensor.toPoly b B
    have hp_deg : p.natDegree < a + b - 1 := by
      rcases Nat.eq_zero_or_pos (a + b - 1) with h0 | hpos
      · exact absurd z.isLt (by omega)
      · by_cases ha : a = 0
        · subst ha; simpa [p, Cslib.Tensor.toPoly] using hpos
        · by_cases hb : b = 0
          · subst hb; simpa [p, Cslib.Tensor.toPoly] using hpos
          · have hda : (Cslib.Tensor.toPoly a A).natDegree ≤ a - 1 := by
              refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
              simp only [Cslib.Tensor.toPoly, Polynomial.finsetSum_coeff,
                Polynomial.coeff_C_mul_X_pow]
              exact Finset.sum_eq_zero fun i hi ↦ by
                have := (Finset.mem_filter.mp hi).2; simp [show d ≠ i.val by omega]
            have hdb : (Cslib.Tensor.toPoly b B).natDegree ≤ b - 1 := by
              refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
              simp only [Cslib.Tensor.toPoly, Polynomial.finsetSum_coeff,
                Polynomial.coeff_C_mul_X_pow]
              exact Finset.sum_eq_zero fun i hi ↦ by
                have := (Finset.mem_filter.mp hi).2; simp [show d ≠ i.val by omega]
            exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
    have heval : ∀ k : Fin (a + b - 1), p.eval (k.val : ℚ) =
        (∑ i : Fin (a + b - 1), (if i.val < a then (k.val : ℚ) ^ i.val else 0) * A i) *
          (∑ j : Fin (a + b - 1), (if j.val < b then (k.val : ℚ) ^ j.val else 0) * B j) := by
      intro k
      simp only [p, Polynomial.eval_mul, Cslib.Tensor.toPoly, Polynomial.eval_finsetSum,
        Finset.sum_filter]
      refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
        (Finset.sum_congr rfl fun j _ ↦ ?_) <;>
        · split_ifs
          · simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
            ring
          · simp
    have hcoeff : p.coeff z.val =
        ∑ k : Fin (a + b - 1), (sepLagQ (a + b - 1) k).coeff z.val * p.eval (k.val : ℚ) := by
      conv_lhs => rw [eq_sum_eval_sepLag_base p hp_deg]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_comm, ← sepLagQ_toPoly, PolyQ.coeff_toPoly]
    rw [hcoeff]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, heval k]

/-- Computable rank `a + b - 1` algorithm for `Cslib.Tensor.mid a b`. -/
def RankData.mid (a b : ℕ) : RankData (a + b - 1) (Cslib.Tensor.mid a b) :=
  (RankData.full a b).swap23

/-- Lift a `RankData` to a `DegenData` of order `0` with `unit r` as source. -/
def RankData.toDegenData {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {r : ℕ}
    {T : Cslib.Tensor ℚ X Y Z} (D : RankData r T) :
    DegenData 0 T (Cslib.Tensor.unit r) where
  α := D.α.map PolyQ.const
  β := D.β.map PolyQ.const
  γ := D.γ.map PolyQ.const
  spec := ⟨0, by
    rw [pow_zero, one_smul, pow_one, smul_zero, add_zero, map_toPoly_of_map_C,
      map_toPoly_of_map_C, map_toPoly_of_map_C, ← Cslib.Tensor.map_restrict, D.spec]⟩

/-- Lift any `SLDegenData` to `DegenData`. -/
def SLDegenData.toDegenData {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    [DecidableEq X'] {f : X → X'} {h : ℕ} {T : Cslib.Tensor ℚ X Y Z}
    {S : Cslib.Tensor ℚ X' Y' Z'} (D : SLDegenData f h T S) : DegenData h T S where
  α := Cslib.Tensor.incl f
  β := D.β
  γ := D.γ
  spec := by simpa only [map_toPoly_incl] using D.spec

/-- Lift a restriction along maps `f, g, k` to `DegenData 0`. -/
def DegenData.ofIncl {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    [DecidableEq X'] [DecidableEq Y'] [DecidableEq Z'] (f : X → X') (g : Y → Y') (k : Z → Z')
    (S : Cslib.Tensor ℚ X' Y' Z') :
    DegenData 0 (fun x y z ↦ S (f x) (g y) (k z)) S where
  α := Cslib.Tensor.incl f
  β := Cslib.Tensor.incl g
  γ := (Cslib.Tensor.incl k)ᵀ
  spec := ⟨0, by
    rw [pow_zero, one_smul, pow_one, smul_zero, add_zero, map_toPoly_incl, map_toPoly_incl,
      map_toPoly_transpose, map_toPoly_incl, Cslib.Tensor.restrict_incl]
    rfl⟩

/-- Reindex the target of `DegenData`. -/
def DegenData.reindexTarget {X Y Z X' Y' Z' X'' Y'' Z'' : Type*} [Fintype X'] [Fintype Y']
    [Fintype Z'] {h : ℕ} {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    (e₁ : X ≃ X'') (e₂ : Y ≃ Y'') (e₃ : Z ≃ Z'') (D : DegenData h T S) :
    DegenData h (Cslib.Tensor.reindex e₁ e₂ e₃ T) S where
  α := D.α.submatrix id e₁.symm
  β := D.β.submatrix id e₂.symm
  γ := D.γ.submatrix e₃.symm id
  spec := by
    rcases D.spec with ⟨E, hE⟩
    refine ⟨Cslib.Tensor.reindex e₁ e₂ e₃ E, ?_⟩
    rw [map_toPoly_submatrix, map_toPoly_submatrix, map_toPoly_submatrix,
      ← Cslib.Tensor.reindex_restrict, hE]
    rfl

/-- Reindex the source of `DegenData`. -/
def DegenData.reindexSource {X Y Z X' Y' Z' X'' Y'' Z'' : Type*} [Fintype X'] [Fintype Y']
    [Fintype Z'] [Fintype X''] [Fintype Y''] [Fintype Z''] {h : ℕ}
    {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    (e₁ : X' ≃ X'') (e₂ : Y' ≃ Y'') (e₃ : Z' ≃ Z'') (D : DegenData h T S) :
    DegenData h T (Cslib.Tensor.reindex e₁ e₂ e₃ S) where
  α := D.α.submatrix e₁.symm id
  β := D.β.submatrix e₂.symm id
  γ := D.γ.submatrix id e₃.symm
  spec := by
    rcases D.spec with ⟨E, hE⟩
    refine ⟨E, ?_⟩
    rw [← hE, map_toPoly_submatrix, map_toPoly_submatrix, map_toPoly_submatrix]
    funext x y z
    simp only [Cslib.Tensor.restrict, Matrix.submatrix_apply, id_eq, Cslib.Tensor.map_apply,
      Cslib.Tensor.reindex_apply]
    refine Fintype.sum_equiv e₁.symm _ _ fun a ↦ ?_
    refine Fintype.sum_equiv e₂.symm _ _ fun b ↦ ?_
    refine Fintype.sum_equiv e₃.symm _ _ fun c ↦ ?_
    simp

/-- Transport the source tensor of a `DegenData` along an equality. -/
def DegenData.congrSource {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    {h : ℕ} {T : Cslib.Tensor ℚ X Y Z} {S S' : Cslib.Tensor ℚ X' Y' Z'}
    (hS : S = S') (D : DegenData h T S) : DegenData h T S' where
  α := D.α
  β := D.β
  γ := D.γ
  spec := hS ▸ D.spec

/-- Compose two `DegenData` (`h₁` then `h₂` gives `h₁ * h₂ + h₁ + h₂`). -/
def DegenData.trans {X Y Z X' Y' Z' X'' Y'' Z'' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    [Fintype X''] [Fintype Y''] [Fintype Z''] {h₁ h₂ : ℕ}
    {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'} {U : Cslib.Tensor ℚ X'' Y'' Z''}
    (D₁ : DegenData h₁ T S) (D₂ : DegenData h₂ S U) :
    DegenData (h₁ * h₂ + h₁ + h₂) T U where
  α := D₂.α.map (PolyQ.expand (h₁ + 1)) * D₁.α
  β := D₂.β.map (PolyQ.expand (h₁ + 1)) * D₁.β
  γ := D₁.γ * D₂.γ.map (PolyQ.expand (h₁ + 1))
  spec := by
    rcases D₁.spec with ⟨E₁, hE₁⟩
    rcases D₂.spec with ⟨E₂, hE₂⟩
    let φ := (Polynomial.expand ℚ (h₁ + 1)).toRingHom
    have hX : φ Polynomial.X = Polynomial.X ^ (h₁ + 1) := Polynomial.expand_X (h₁ + 1)
    have hC : ∀ a : ℚ, φ (Polynomial.C a) = Polynomial.C a := fun a ↦ Polynomial.expand_C (h₁ + 1) a
    have h2 : Cslib.Tensor.restrict
        ((D₂.α.map PolyQ.toPoly).map φ) ((D₂.β.map PolyQ.toPoly).map φ)
        ((D₂.γ.map PolyQ.toPoly).map φ) (U.map Polynomial.C) =
        (Polynomial.X ^ ((h₁ + 1) * h₂) : ℚ[X]) • S.map Polynomial.C +
          (Polynomial.X ^ ((h₁ + 1) * h₂ + (h₁ + 1)) : ℚ[X]) • E₂.map φ := by
      have hm := congrArg (Cslib.Tensor.map φ) hE₂
      rw [Cslib.Tensor.map_restrict] at hm
      have hU : (U.map Polynomial.C).map φ = U.map Polynomial.C := by
        funext x y z; simp [Cslib.Tensor.map_apply, hC]
      rw [hU] at hm
      rw [hm]
      funext x y z
      simp only [Cslib.Tensor.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
        map_mul, map_pow, hX, hC, ← pow_mul, mul_add, mul_one]
    refine ⟨E₁ + Cslib.Tensor.restrict (D₁.α.map PolyQ.toPoly) (D₁.β.map PolyQ.toPoly)
        (D₁.γ.map PolyQ.toPoly) (E₂.map φ), ?_⟩
    rw [map_toPoly_mul, map_toPoly_mul, map_toPoly_mul, map_toPoly_expand, map_toPoly_expand,
      map_toPoly_expand, ← Cslib.Tensor.restrict_restrict, h2, Cslib.Tensor.restrict_add,
      Cslib.Tensor.restrict_smul, Cslib.Tensor.restrict_smul, hE₁, smul_add, smul_smul, smul_smul,
      ← pow_add, ← pow_add, show (h₁ + 1) * h₂ + h₁ = h₁ * h₂ + h₁ + h₂ by ring,
      show (h₁ + 1) * h₂ + (h₁ + 1) = h₁ * h₂ + h₁ + h₂ + 1 by ring, smul_add, add_assoc]

/-- Tensor product of two `DegenData`. -/
def DegenData.tprod {X Y Z X' Y' Z' X₂ Y₂ Z₂ X'' Y'' Z'' : Type*}
    [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y''] [Fintype Z'']
    {h h' : ℕ} {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    {T' : Cslib.Tensor ℚ X₂ Y₂ Z₂} {S' : Cslib.Tensor ℚ X'' Y'' Z''}
    (D : DegenData h T S) (D' : DegenData h' T' S') :
    DegenData (h + h') (Cslib.Tensor.tprod T T') (Cslib.Tensor.tprod S S') where
  α := Matrix.kroneckerMap (· * ·) D.α D'.α
  β := Matrix.kroneckerMap (· * ·) D.β D'.β
  γ := Matrix.kroneckerMap (· * ·) D.γ D'.γ
  spec := by
    rcases D.spec with ⟨E, hE⟩
    rcases D'.spec with ⟨E', hE'⟩
    refine ⟨Cslib.Tensor.tprod (T.map Polynomial.C) E' +
        Cslib.Tensor.tprod E (T'.map Polynomial.C) +
        (Polynomial.X : ℚ[X]) • Cslib.Tensor.tprod E E', ?_⟩
    rw [map_toPoly_kronecker, map_toPoly_kronecker, map_toPoly_kronecker]
    have hmap : ((Cslib.Tensor.tprod S S').map Polynomial.C : Cslib.Tensor ℚ[X] _ _ _) =
        Cslib.Tensor.tprod (S.map Polynomial.C) (S'.map Polynomial.C) := by
      funext x y z; simp [Cslib.Tensor.map_apply]
    rw [hmap, ← Cslib.Tensor.restrict_tprod, hE, hE']
    funext x y z
    simp only [Cslib.Tensor.tprod_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Cslib.Tensor.map_apply, map_mul]
    ring

/-- Tensor power of `DegenData`. -/
def DegenData.tpow {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    {h : ℕ} {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    (d : ℕ) (D : DegenData h T S) :
    DegenData (d * h) (Cslib.Tensor.tpow d T) (Cslib.Tensor.tpow d S) where
  α := Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.α
  β := Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.β
  γ := Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.γ
  spec := by
    rcases D.spec with ⟨E, hE⟩
    have htpow_S : ((Cslib.Tensor.tpow d S).map Polynomial.C : Cslib.Tensor ℚ[X] _ _ _) =
        Cslib.Tensor.tprodPi fun _ : Fin d ↦ S.map Polynomial.C := by
      funext x y z
      simp [Cslib.Tensor.map_apply, Cslib.Tensor.tpow_apply, Cslib.Tensor.tprodPi_apply]
    rw [map_toPoly_piKronecker, map_toPoly_piKronecker, map_toPoly_piKronecker, htpow_S,
      ← Cslib.Tensor.restrict_tprodPi, hE]
    have hpow_err : ∀ (m : ℕ), ∃ R : Cslib.Tensor ℚ[X] (Fin m → X) (Fin m → Y) (Fin m → Z),
        Cslib.Tensor.tprodPi (fun _ : Fin m ↦
            (Polynomial.X ^ h : ℚ[X]) • T.map Polynomial.C + (Polynomial.X ^ (h + 1) : ℚ[X]) • E) =
          (Polynomial.X ^ (m * h) : ℚ[X]) • (Cslib.Tensor.tpow m T).map Polynomial.C +
            (Polynomial.X ^ (m * h + 1) : ℚ[X]) • R := by
      intro m
      suffices ∀ (x : Fin m → X) (y : Fin m → Y) (z : Fin m → Z), ∃ r : ℚ[X],
          (∏ i : Fin m, ((Polynomial.X ^ h : ℚ[X]) * Polynomial.C (T (x i) (y i) (z i)) +
            Polynomial.X ^ (h + 1) * E (x i) (y i) (z i))) =
            Polynomial.X ^ (m * h) * Polynomial.C (∏ i : Fin m, T (x i) (y i) (z i)) +
              Polynomial.X ^ (m * h + 1) * r by
        choose R hR using this
        exact ⟨R, funext fun x ↦ funext fun y ↦ funext fun z ↦ by
          simpa [Cslib.Tensor.tprodPi_apply, Cslib.Tensor.tpow_apply, Cslib.Tensor.map_apply,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hR x y z⟩
      intro x y z
      have hprod : ∀ (s : Finset (Fin m)), ∃ r : ℚ[X],
          (∏ i ∈ s, ((Polynomial.X ^ h : ℚ[X]) * Polynomial.C (T (x i) (y i) (z i)) +
            Polynomial.X ^ (h + 1) * E (x i) (y i) (z i))) =
            Polynomial.X ^ (s.card * h) * Polynomial.C (∏ i ∈ s, T (x i) (y i) (z i)) +
              Polynomial.X ^ (s.card * h + 1) * r := by
        intro s
        induction s using Finset.induction with
        | empty => exact ⟨0, by simp⟩
        | @insert a s has ih =>
          rcases ih with ⟨r, hr⟩
          rw [Finset.prod_insert has, Finset.prod_insert has, Finset.card_insert_of_notMem has,
            hr, map_mul]
          refine ⟨Polynomial.C (T (x a) (y a) (z a)) * r +
              E (x a) (y a) (z a) * Polynomial.C (∏ i ∈ s, T (x i) (y i) (z i)) +
              Polynomial.X * E (x a) (y a) (z a) * r, ?_⟩
          have ha1 : (s.card + 1) * h = s.card * h + h := by ring
          rw [ha1]
          ring
      simpa using hprod Finset.univ
    exact hpow_err d

/-- Direct sum of a family of `DegenData`. -/
def DegenData.dsum {ι X Y Z X' Y' Z' : Type*} [DecidableEq ι] [Fintype ι] [Fintype X'] [Fintype Y']
    [Fintype Z'] {h : ℕ} {T : ι → Cslib.Tensor ℚ X Y Z} {S : ι → Cslib.Tensor ℚ X' Y' Z'}
    (D : ∀ i, DegenData h (T i) (S i)) :
    DegenData h (Cslib.Tensor.dsum T) (Cslib.Tensor.dsum S) where
  α := Cslib.Tensor.blockDiag fun i ↦ (D i).α
  β := Cslib.Tensor.blockDiag fun i ↦ (D i).β
  γ := Cslib.Tensor.blockDiag fun i ↦ (D i).γ
  spec := by
    choose E hE using fun i ↦ (D i).spec
    refine ⟨Cslib.Tensor.dsum E, ?_⟩
    rw [map_toPoly_blockDiag, map_toPoly_blockDiag, map_toPoly_blockDiag, map_C_dsum,
      ← Cslib.Tensor.restrict_dsum]
    funext ⟨i₁, x⟩ ⟨i₂, y⟩ ⟨i₃, z⟩
    simp only [Cslib.Tensor.dsum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Cslib.Tensor.map_apply]
    split_ifs with h12
    · have h0 := congrFun (congrFun (congrFun (hE i₁) x) y) z
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map_apply] using h0
    · simp

/-- Role exchange `(12)` on `DegenData`. -/
def DegenData.swap12 {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    {h : ℕ} {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    (D : DegenData h T S) : DegenData h (Cslib.Tensor.swap12 T) (Cslib.Tensor.swap12 S) where
  α := D.β; β := D.α; γ := D.γ
  spec := by
    rcases D.spec with ⟨E, hE⟩
    refine ⟨Cslib.Tensor.swap12 E, ?_⟩
    have hs : ((Cslib.Tensor.swap12 S).map Polynomial.C : Cslib.Tensor ℚ[X] _ _ _) =
        Cslib.Tensor.swap12 (S.map Polynomial.C) := rfl
    rw [hs, ← Cslib.Tensor.swap12_restrict, hE]; rfl

/-- Role exchange `(23)` on `DegenData`. -/
def DegenData.swap23 {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    {h : ℕ} {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    (D : DegenData h T S) : DegenData h (Cslib.Tensor.swap23 T) (Cslib.Tensor.swap23 S) where
  α := D.α; β := D.γᵀ; γ := D.βᵀ
  spec := by
    rcases D.spec with ⟨E, hE⟩
    refine ⟨Cslib.Tensor.swap23 E, ?_⟩
    have hs : ((Cslib.Tensor.swap23 S).map Polynomial.C : Cslib.Tensor ℚ[X] _ _ _) =
        Cslib.Tensor.swap23 (S.map Polynomial.C) := rfl
    rw [hs, map_toPoly_transpose, map_toPoly_transpose, ← Cslib.Tensor.swap23_restrict, hE]; rfl

/-- Role exchange `(13)` on `DegenData`. -/
def DegenData.swap13 {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    {h : ℕ} {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    (D : DegenData h T S) : DegenData h (Cslib.Tensor.swap13 T) (Cslib.Tensor.swap13 S) where
  α := D.γᵀ; β := D.β; γ := D.αᵀ
  spec := by
    rcases D.spec with ⟨E, hE⟩
    refine ⟨Cslib.Tensor.swap13 E, ?_⟩
    have hs : ((Cslib.Tensor.swap13 S).map Polynomial.C : Cslib.Tensor ℚ[X] _ _ _) =
        Cslib.Tensor.swap13 (S.map Polynomial.C) := rfl
    rw [hs, map_toPoly_transpose, map_toPoly_transpose, ← Cslib.Tensor.swap13_restrict, hE]; rfl

/-- Role exchange `(23)` on `SLDegenData`. -/
def SLDegenData.swap23 {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    [DecidableEq X'] {f : X → X'} {h : ℕ} {T : Cslib.Tensor ℚ X Y Z}
    {S : Cslib.Tensor ℚ X' Y' Z'} (D : SLDegenData f h T S) :
    SLDegenData f h (Cslib.Tensor.swap23 T) (Cslib.Tensor.swap23 S) where
  β := D.γᵀ
  γ := D.βᵀ
  spec := by
    rcases D.spec with ⟨E, hE⟩
    refine ⟨Cslib.Tensor.swap23 E, ?_⟩
    have hs : ((Cslib.Tensor.swap23 S).map Polynomial.C : Cslib.Tensor ℚ[X] _ _ _) =
        Cslib.Tensor.swap23 (S.map Polynomial.C) := rfl
    rw [hs, map_toPoly_transpose, map_toPoly_transpose, ← Cslib.Tensor.swap23_restrict, hE]
    rfl

/-- Tensor product of `SLDegenData`. -/
def SLDegenData.tprod {X Y Z X' Y' Z' X₂ Y₂ Z₂ X'' Y'' Z'' : Type*}
    [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y''] [Fintype Z'']
    [DecidableEq X'] [DecidableEq X''] {f : X → X'} {f' : X₂ → X''} {h h' : ℕ}
    {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    {T' : Cslib.Tensor ℚ X₂ Y₂ Z₂} {S' : Cslib.Tensor ℚ X'' Y'' Z''}
    (D : SLDegenData f h T S) (D' : SLDegenData f' h' T' S') :
    SLDegenData (Prod.map f f') (h + h') (Cslib.Tensor.tprod T T') (Cslib.Tensor.tprod S S') where
  β := Matrix.kroneckerMap (· * ·) D.β D'.β
  γ := Matrix.kroneckerMap (· * ·) D.γ D'.γ
  spec := by
    have ht := (D.toDegenData.tprod D'.toDegenData).spec
    have hkron : Matrix.kroneckerMap (· * ·) (Cslib.Tensor.incl f : Matrix X' X ℚ[X])
        (Cslib.Tensor.incl f' : Matrix X'' X₂ ℚ[X]) = Cslib.Tensor.incl (Prod.map f f') := by
      funext ⟨x₁', x₂'⟩ ⟨x₁, x₂⟩
      simp only [Matrix.kroneckerMap_apply, Cslib.Tensor.incl_apply, Prod.map]
      split_ifs <;> simp_all
    dsimp only [SLDegenData.toDegenData, DegenData.tprod] at ht
    simpa only [map_toPoly_kronecker, map_toPoly_incl, hkron] using ht

/-- Tensor power of `SLDegenData`. -/
def SLDegenData.tpow {X Y Z X' Y' Z' : Type*} [Fintype X'] [Fintype Y'] [Fintype Z']
    [DecidableEq X'] {f : X → X'} {h : ℕ} {T : Cslib.Tensor ℚ X Y Z}
    {S : Cslib.Tensor ℚ X' Y' Z'} (d : ℕ) (D : SLDegenData f h T S) :
    SLDegenData (fun x i ↦ f (x i)) (d * h) (Cslib.Tensor.tpow d T) (Cslib.Tensor.tpow d S) where
  β := Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.β
  γ := Cslib.Tensor.piKronecker fun _ : Fin d ↦ D.γ
  spec := by
    have ht := (D.toDegenData.tpow d).spec
    have hpk : Cslib.Tensor.piKronecker (fun _ : Fin d ↦ (Cslib.Tensor.incl f : Matrix X' X ℚ[X])) =
        Cslib.Tensor.incl fun x i ↦ f (x i) := by
      funext x' x
      simp only [Cslib.Tensor.piKronecker_apply, Cslib.Tensor.incl_apply, funext_iff]
      by_cases hfx : ∀ i : Fin d, f (x i) = x' i
      · rw [ite_eq_left hfx]
        exact Finset.prod_eq_one fun i _ ↦ ite_eq_left (hfx i)
      · rw [ite_eq_right hfx]
        rw [not_forall] at hfx
        rcases hfx with ⟨i, hi⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    dsimp only [SLDegenData.toDegenData, DegenData.tpow] at ht
    simpa only [map_toPoly_piKronecker, map_toPoly_incl, hpk] using ht

/-- Reindex the target of `SLDegenData` (with `e₁` composing the left injection). -/
def SLDegenData.reindexTarget {X Y Z X' Y' Z' X'' Y'' Z'' : Type*} [Fintype X'] [Fintype Y']
    [Fintype Z'] [DecidableEq X'] {f : X → X'} {h : ℕ} {T : Cslib.Tensor ℚ X Y Z}
    {S : Cslib.Tensor ℚ X' Y' Z'} (e₁ : X ≃ X'') (e₂ : Y ≃ Y'') (e₃ : Z ≃ Z'')
    (D : SLDegenData f h T S) :
    SLDegenData (f ∘ e₁.symm) h (Cslib.Tensor.reindex e₁ e₂ e₃ T) S where
  β := D.β.submatrix id e₂.symm
  γ := D.γ.submatrix e₃.symm id
  spec := by
    have ht := (D.toDegenData.reindexTarget e₁ e₂ e₃).spec
    have hincl : (Cslib.Tensor.incl f : Matrix X' X ℚ[X]).submatrix id e₁.symm =
        Cslib.Tensor.incl (f ∘ e₁.symm) := rfl
    simpa only [SLDegenData.toDegenData, DegenData.reindexTarget, map_toPoly_submatrix,
      map_toPoly_incl, hincl] using ht

/-- Reindex the source of `SLDegenData` (with `e₁` composing the left injection). -/
def SLDegenData.reindexSource {X Y Z X' Y' Z' X'' Y'' Z'' : Type*} [Fintype X'] [Fintype Y']
    [Fintype Z'] [Fintype X''] [Fintype Y''] [Fintype Z''] [DecidableEq X'] [DecidableEq X'']
    {f : X → X'} {h : ℕ} {T : Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    (e₁ : X' ≃ X'') (e₂ : Y' ≃ Y'') (e₃ : Z' ≃ Z'') (D : SLDegenData f h T S) :
    SLDegenData (e₁ ∘ f) h T (Cslib.Tensor.reindex e₁ e₂ e₃ S) where
  β := D.β.submatrix e₂.symm id
  γ := D.γ.submatrix id e₃.symm
  spec := by
    have ht := (D.toDegenData.reindexSource e₁ e₂ e₃).spec
    have hincl : (Cslib.Tensor.incl f : Matrix X' X ℚ[X]).submatrix e₁.symm id =
        Cslib.Tensor.incl (e₁ ∘ f) := by
      funext x'' x; simp [Cslib.Tensor.incl_apply, Equiv.eq_symm_apply]
    simpa only [SLDegenData.toDegenData, DegenData.reindexSource, map_toPoly_submatrix,
      map_toPoly_incl, hincl] using ht

/-- Delete/reorder summands in `SLDegenData` target. -/
def SLDegenData.slSumComp {ι κ X Y Z X' Y' Z' : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X']
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {f : X → X'} {h : ℕ}
    {G : ι → Cslib.Tensor ℚ X Y Z} {S : Cslib.Tensor ℚ X' Y' Z'}
    (D : SLDegenData f h (Cslib.Tensor.slSum G) S) (e : κ → ι) (he : Function.Injective e) :
    SLDegenData f h (Cslib.Tensor.slSum (G ∘ e)) S where
  β := D.β * Cslib.Tensor.incl (Prod.map e id)
  γ := (Cslib.Tensor.incl (Prod.map e id))ᵀ * D.γ
  spec := by
    rcases D.spec with ⟨E, hE⟩
    refine ⟨Cslib.Tensor.restrict (1 : Matrix X X ℚ[X])
        (Cslib.Tensor.incl (Prod.map e id)) (Cslib.Tensor.incl (Prod.map e id))ᵀ E, ?_⟩
    rw [map_toPoly_mul, map_toPoly_mul, map_toPoly_transpose, map_toPoly_incl, map_toPoly_incl]
    have hmul : (Cslib.Tensor.incl f : Matrix X' X ℚ[X]) =
        Cslib.Tensor.incl f * (1 : Matrix X X ℚ[X]) := (Matrix.mul_one _).symm
    conv_lhs => rw [hmul]
    rw [← Cslib.Tensor.restrict_restrict, hE, Cslib.Tensor.restrict_add,
      Cslib.Tensor.restrict_smul, Cslib.Tensor.restrict_smul]
    have hm : ∀ {A : ι → Cslib.Tensor ℚ X Y Z},
        ((Cslib.Tensor.slSum A).map Polynomial.C : Cslib.Tensor ℚ[X] _ _ _) =
          Cslib.Tensor.slSum fun i ↦ (A i).map Polynomial.C := by
      intro A; funext x y z
      simp [Cslib.Tensor.map_apply, Cslib.Tensor.slSum_apply, apply_ite Polynomial.C]
    have hm' : ∀ {A : κ → Cslib.Tensor ℚ X Y Z},
        ((Cslib.Tensor.slSum A).map Polynomial.C : Cslib.Tensor ℚ[X] _ _ _) =
          Cslib.Tensor.slSum fun i ↦ (A i).map Polynomial.C := by
      intro A; funext x y z
      simp [Cslib.Tensor.map_apply, Cslib.Tensor.slSum_apply, apply_ite Polynomial.C]
    have hsl : Cslib.Tensor.restrict (1 : Matrix X X ℚ[X]) (Cslib.Tensor.incl (Prod.map e id))
        (Cslib.Tensor.incl (Prod.map e id))ᵀ ((Cslib.Tensor.slSum G).map Polynomial.C) =
        (Cslib.Tensor.slSum (G ∘ e)).map Polynomial.C := by
      rw [hm, hm', ← Cslib.Tensor.incl_id (R := ℚ[X]), Cslib.Tensor.restrict_incl]
      funext x ⟨i₂, y⟩ ⟨i₃, z⟩
      simp [Cslib.Tensor.slSum_apply, he.eq_iff]
    rw [hsl]

/-- Computable Theorem 3.1 primal packing (`lem:primal`). -/
def primalSLDegenData {a b c t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hc : a + 2 * b - 1 ≤ c * t) :
    SLDegenData (Fin.castLE (by omega : a + b - 1 ≤ a + (b + t) - 1)) 1
      (Cslib.Tensor.slSum (primalTargetsTensor a b c : Fin (c + 2) → Cslib.Tensor ℚ _ _ _))
      (Cslib.Tensor.slSum fun _ : Fin c ↦ Cslib.Tensor.full a (b + t)) where
  β := Matrix.of fun p q ↦ PolyQ.const (primalBeta₀ b t p.1.val p.2.val q.1.val q.2.val) +
    PolyQ.X * PolyQ.const (primalBeta₁ b c t (a + b - 1) p.1.val p.2.val q.1.val q.2.val)
  γ := Matrix.of fun q p ↦
    if q.1.val ≤ c then
      PolyQ.X * PolyQ.const (primalGamma₁ t (a + b - 1) q.1.val q.2.val p.1.val p.2.val)
    else PolyQ.const (primalGamma₀ b t (a + b - 1) q.2.val p.1.val p.2.val)
  spec := by
    refine ⟨fun x y z ↦ primalRem a b c t x.val (y.1.val, y.2.val) (z.1.val, z.2.val), ?_⟩
    have hβ : (Matrix.of fun (p : Fin c × Fin (a + (b + t) - 1))
        (q : Fin (c + 2) × Fin (a + b - 1)) ↦
        PolyQ.const (primalBeta₀ (K := ℚ) b t p.1.val p.2.val q.1.val q.2.val) +
          PolyQ.X * PolyQ.const (primalBeta₁ b c t (a + b - 1) p.1.val p.2.val q.1.val q.2.val)).map
        PolyQ.toPoly =
        Matrix.of fun p q ↦
          primalBeta (K := ℚ) b c t (a + b - 1) p.1.val p.2.val q.1.val q.2.val := by
      funext p q
      simp only [Matrix.map_apply, Matrix.of_apply, primalBeta_def, PolyQ.toPoly_add',
        PolyQ.toPoly_const', PolyQ.toPoly_mul', PolyQ.toPoly_X]
    have hγ : (Matrix.of fun (q : Fin (c + 2) × Fin (a + b - 1))
        (p : Fin c × Fin (a + (b + t) - 1)) ↦
        if q.1.val ≤ c then
          PolyQ.X * PolyQ.const
            (primalGamma₁ (K := ℚ) t (a + b - 1) q.1.val q.2.val p.1.val p.2.val)
        else PolyQ.const (primalGamma₀ b t (a + b - 1) q.2.val p.1.val p.2.val)).map
        PolyQ.toPoly =
        Matrix.of fun q p ↦
          primalGamma (K := ℚ) b c t (a + b - 1) q.1.val q.2.val p.1.val p.2.val := by
      funext q p
      simp only [Matrix.map_apply, Matrix.of_apply, primalGamma_def]
      split_ifs <;> simp only [PolyQ.toPoly_const', PolyQ.toPoly_mul', PolyQ.toPoly_X]
    rw [hβ, hγ]
    funext x ⟨j, y⟩ ⟨j', k⟩
    rw [primal_entry_eq ha hb ht (by rw [mul_comm]; omega)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map_apply, pow_one]

/-- Computable Lemma 3.4 left-input separation encoders/decoder (`lem:sl-to-pp`). -/
private def sepLeftEncQ {X : Type*} [DecidableEq X] (w : ℕ) :
    Matrix (Fin (2 * w - 1) × X) (Fin w × (X × (Fin 1 × Fin 1))) PolyQ :=
  Matrix.of fun kx ix ↦
    if kx.2 = ix.2.1 then PolyQ.const ((sepLagQ w ix.1).eval kx.1.val) else 0

private def sepRightEncQ {Y : Type*} [DecidableEq Y] (w : ℕ) :
    Matrix (Fin (2 * w - 1) × (Fin w × Y)) (Fin w × (Y × (Fin 1 × Fin w))) PolyQ :=
  Matrix.of fun kiy iyj ↦
    if kiy.2.1 = iyj.1 ∧ kiy.2.2 = iyj.2.1 then
      ∏ j' ∈ Finset.univ.erase iyj.2.2.2,
        (PolyQ.const (kiy.1.val : ℚ) - (PolyQ.const iyj.1.val + PolyQ.X * PolyQ.const j'.val)) *
          PolyQ.const ((iyj.2.2.2.val : ℚ) - j'.val)⁻¹
    else 0

private def sepDecQ {Z : Type*} [DecidableEq Z] (w : ℕ) :
    Matrix (Fin w × (Z × (Fin 1 × Fin w))) (Fin (2 * w - 1) × (Fin w × Z)) PolyQ :=
  Matrix.of fun izj kiz ↦
    if izj.1 = kiz.2.1 ∧ izj.2.1 = kiz.2.2 then
      (sepLagQ (2 * w - 1) kiz.1).comp
        (PolyQ.const izj.1.val + PolyQ.X * PolyQ.const izj.2.2.2.val)
    else 0

private theorem sepLeftEncQ_toPoly {X : Type*} [DecidableEq X] (w : ℕ) :
    (sepLeftEncQ (X := X) w).map PolyQ.toPoly = sepLeftEnc (K := ℚ) w := by
  funext kx ix
  simp only [Matrix.map_apply, sepLeftEncQ, sepLeftEnc_apply, Matrix.of_apply]
  split_ifs
  · simp [← sepLagQ_toPoly, PolyQ.toPoly_eval]
  · simp

private theorem sepRightEncQ_toPoly {Y : Type*} [DecidableEq Y] (w : ℕ) :
    (sepRightEncQ (Y := Y) w).map PolyQ.toPoly = sepRightEnc (K := ℚ) w := by
  funext kiy iyj
  simp only [Matrix.map_apply, sepRightEncQ, sepRightEnc_apply, Matrix.of_apply]
  split_ifs
  · change PolyQ.toPolyHom _ = _
    simp [sepRightPoly_def, Polynomial.eval_prod, PolyQ.toPolyHom_apply, map_prod,
      map_natCast]
  · simp

private theorem sepDecQ_toPoly {Z : Type*} [DecidableEq Z] (w : ℕ) :
    (sepDecQ (Z := Z) w).map PolyQ.toPoly = sepDec (K := ℚ) w := by
  funext izj kiz
  simp only [Matrix.map_apply, sepDecQ, sepDec_apply, Matrix.of_apply]
  split_ifs
  · rw [PolyQ.toPoly_comp, sepLagQ_toPoly, Polynomial.eval_map]
    simp [Polynomial.comp]
  · simp

/-- Computable Lemma 3.4: separate shared left inputs of `SLDegenData` into `DegenData`. -/
def SLDegenData.separate {X Y Z X' Y' Z' : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X'] [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] {w u h : ℕ} {f : X → X'} {F : Fin w → Cslib.Tensor ℚ X Y Z}
    {S : Cslib.Tensor ℚ X' Y' Z'}
    (D : SLDegenData f h (Cslib.Tensor.slSum F) (Cslib.Tensor.slSum fun _ : Fin u ↦ S)) :
    DegenData (w * h + w - 1)
      (Cslib.Tensor.dsum fun i ↦ Cslib.Tensor.tprod (F i) (Cslib.Tensor.mm 1 1 w))
      (Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦
        Cslib.Tensor.tprod S (Cslib.Tensor.mm 1 1 u)) :=
  let e₁ := (Equiv.prodCongr (Equiv.refl X') (Equiv.prodUnique (Fin 1) (Fin 1))).trans
    (Equiv.prodUnique X' (Fin 1))
  let e₂ := (Equiv.prodCongr (Equiv.refl Y') (Equiv.uniqueProd (Fin u) (Fin 1))).trans
    (Equiv.prodComm Y' (Fin u))
  let e₃ := (Equiv.prodCongr (Equiv.refl Z') (Equiv.uniqueProd (Fin u) (Fin 1))).trans
    (Equiv.prodComm Z' (Fin u))
  let D₃ : DegenData (w * h + w - 1)
      (Cslib.Tensor.dsum fun i ↦ Cslib.Tensor.tprod (F i) (Cslib.Tensor.mm 1 1 w))
      (Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦ Cslib.Tensor.slSum fun _ : Fin u ↦ S) :=
    if hw : w = 0 then
      { α := 0, β := 0, γ := 0
        spec := ⟨0, funext fun x ↦ (hw ▸ x.1).elim0⟩ }
    else
      { α := Cslib.Tensor.blockDiag (fun _ : Fin (2 * w - 1) ↦ Cslib.Tensor.incl f) * sepLeftEncQ w
        β := Cslib.Tensor.blockDiag (fun _ : Fin (2 * w - 1) ↦ D.β.map (PolyQ.expand w)) *
          sepRightEncQ w
        γ := sepDecQ w * Cslib.Tensor.blockDiag fun _ : Fin (2 * w - 1) ↦ D.γ.map (PolyQ.expand w)
        spec := by
          rcases D.spec with ⟨E, hE⟩
          let φ := (Polynomial.expand ℚ w).toRingHom
          have hX : φ Polynomial.X = Polynomial.X ^ w := Polynomial.expand_X w
          have hC : ∀ a : ℚ, φ (Polynomial.C a) = Polynomial.C a := fun a ↦ Polynomial.expand_C w a
          have h₀ : Cslib.Tensor.restrict (Cslib.Tensor.incl f)
              ((D.β.map (PolyQ.expand w)).map PolyQ.toPoly)
              ((D.γ.map (PolyQ.expand w)).map PolyQ.toPoly)
              ((Cslib.Tensor.slSum fun _ : Fin u ↦ S).map Polynomial.C) =
              (Polynomial.X ^ (w * h) : ℚ[X]) • (Cslib.Tensor.slSum F).map Polynomial.C +
                (Polynomial.X ^ (w * h + w) : ℚ[X]) • E.map φ := by
            have hm := congrArg (Cslib.Tensor.map φ) hE
            rw [Cslib.Tensor.map_restrict, Cslib.Tensor.map_incl] at hm
            have hS : ((Cslib.Tensor.slSum fun _ : Fin u ↦ S).map Polynomial.C).map φ =
                (Cslib.Tensor.slSum fun _ : Fin u ↦ S).map Polynomial.C := by
              funext x y z; simp [Cslib.Tensor.map_apply, hC]
            rw [hS, ← map_toPoly_expand, ← map_toPoly_expand] at hm
            rw [hm]
            funext x y z
            simp only [Cslib.Tensor.map_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add,
              map_mul, map_pow, hX, hC, ← pow_mul, show w * (h + 1) = w * h + w by ring]
          have h₀' : Cslib.Tensor.restrict
              (Cslib.Tensor.blockDiag fun _ : Fin (2 * w - 1) ↦
                (Cslib.Tensor.incl f : Matrix X' X ℚ[X]))
              (Cslib.Tensor.blockDiag fun _ ↦ (D.β.map (PolyQ.expand w)).map PolyQ.toPoly)
              (Cslib.Tensor.blockDiag fun _ ↦ (D.γ.map (PolyQ.expand w)).map PolyQ.toPoly)
              ((Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦
                Cslib.Tensor.slSum fun _ : Fin u ↦ S).map Polynomial.C) =
              (Polynomial.X ^ (w * h) : ℚ[X]) •
                (Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦ Cslib.Tensor.slSum F).map
                  Polynomial.C +
                (Polynomial.X ^ (w * h + w) : ℚ[X]) •
                  Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦ E.map φ := by
            rw [map_C_dsum, ← Cslib.Tensor.restrict_dsum, map_C_dsum, ← dsum_add_smul]
            simp only [h₀]
          obtain ⟨E₁, h₁⟩ := sep_restrict_eq (K := ℚ) F
          refine ⟨E₁ + Cslib.Tensor.restrict (sepLeftEnc (K := ℚ) w) (sepRightEnc w) (sepDec w)
              (Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦ E.map φ), ?_⟩
          rw [map_toPoly_mul, map_toPoly_mul, map_toPoly_mul, map_toPoly_blockDiag,
            map_toPoly_blockDiag, map_toPoly_blockDiag, sepLeftEncQ_toPoly, sepRightEncQ_toPoly,
            sepDecQ_toPoly]
          have hincl : (fun _ : Fin (2 * w - 1) ↦
              ((Cslib.Tensor.incl f : Matrix X' X PolyQ)).map PolyQ.toPoly) =
              fun _ ↦ Cslib.Tensor.incl f := by funext _; exact map_toPoly_incl f
          rw [hincl, ← Cslib.Tensor.restrict_restrict, h₀', Cslib.Tensor.restrict_add,
            Cslib.Tensor.restrict_smul, Cslib.Tensor.restrict_smul, h₁, smul_add, smul_smul,
            smul_smul, ← pow_add, ← pow_add]
          have hw1 : 1 ≤ w := Nat.pos_of_ne_zero hw
          rw [show w * h + (w - 1) = w * h + w - 1 by omega,
            show w * h + w - 1 + 1 = w * h + w by omega, smul_add, add_assoc] }
  have hsl : (Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦
      Cslib.Tensor.slSum fun _ : Fin u ↦ S) =
      Cslib.Tensor.reindex
        (Equiv.prodCongr (Equiv.refl (Fin (2 * w - 1))) e₁)
        (Equiv.prodCongr (Equiv.refl (Fin (2 * w - 1))) e₂)
        (Equiv.prodCongr (Equiv.refl (Fin (2 * w - 1))) e₃)
        (Cslib.Tensor.dsum fun _ : Fin (2 * w - 1) ↦
          Cslib.Tensor.tprod S (Cslib.Tensor.mm 1 1 u)) := by
    funext ⟨j₁, x⟩ ⟨j₂, k₂, y⟩ ⟨j₃, k₃, z⟩
    simp only [Cslib.Tensor.dsum_apply, Cslib.Tensor.slSum_apply, Cslib.Tensor.reindex_apply,
      Equiv.prodCongr_apply, Cslib.Tensor.tprod_apply, Cslib.Tensor.mm_apply, e₁, e₂, e₃,
      Equiv.prodCongr_symm, Equiv.refl_symm]
    by_cases hj : j₁ = j₂ ∧ j₂ = j₃
    · rcases hj with ⟨rfl, rfl⟩
      simp only [ite_true, true_and]
      by_cases hi : k₂ = k₃
      · subst hi; simp
      · simp [hi]
    · simp [hj]
  let D₄ := (D₃.reindexSource
    (Equiv.prodCongr (Equiv.refl (Fin (2 * w - 1))) e₁).symm
    (Equiv.prodCongr (Equiv.refl (Fin (2 * w - 1))) e₂).symm
    (Equiv.prodCongr (Equiv.refl (Fin (2 * w - 1))) e₃).symm).congrSource (by
      rw [hsl, Cslib.Tensor.reindex_symm_reindex])
  D₄

private def DegenData.entryDegBound {X Y Z : Type*} {h r : ℕ} {T : Cslib.Tensor ℚ X Y Z}
    (D : DegenData h T (Cslib.Tensor.unit r)) (p : X × Y × Z) : ℕ :=
  Finset.univ.sup fun ν : Fin r ↦
    (D.α ν p.1).degBound + (D.β ν p.2.1).degBound + (D.γ p.2.2 ν).degBound

/-- Computable degree bound of a `DegenData h T (unit r)` witness. -/
def DegenData.unitDegBound {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {h r : ℕ}
    {T : Cslib.Tensor ℚ X Y Z} (D : DegenData h T (Cslib.Tensor.unit r)) : ℕ :=
  Finset.univ.sup D.entryDegBound

private theorem DegenData.natDegree_restrict_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {h r : ℕ} {T : Cslib.Tensor ℚ X Y Z} (D : DegenData h T (Cslib.Tensor.unit r))
    (x : X) (y : Y) (z : Z) :
    (Cslib.Tensor.restrict (D.α.map PolyQ.toPoly) (D.β.map PolyQ.toPoly) (D.γ.map PolyQ.toPoly)
      ((Cslib.Tensor.unit r).map Polynomial.C) x y z).natDegree ≤ D.unitDegBound := by
  have h1 : ((Cslib.Tensor.unit r).map Polynomial.C : Cslib.Tensor ℚ[X] _ _ _) =
      Cslib.Tensor.unit r := by
    funext i j k; simp [Cslib.Tensor.map_apply, Cslib.Tensor.unit_apply, apply_ite Polynomial.C]
  rw [h1, Cslib.Tensor.restrict_unit]
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun ν _ ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have hν : ((D.α ν x).toPoly * (D.β ν y).toPoly * (D.γ z ν).toPoly).natDegree ≤
      D.unitDegBound :=
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_mul_le le_rfl)).trans
      (le_trans (Nat.add_le_add (Nat.add_le_add (PolyQ.natDegree_toPoly_le _)
        (PolyQ.natDegree_toPoly_le _)) (PolyQ.natDegree_toPoly_le _))
        (le_trans (Finset.le_sup (f := fun ν : Fin r ↦
          (D.α ν x).degBound + (D.β ν y).degBound + (D.γ z ν).degBound) (Finset.mem_univ ν))
          (Finset.le_sup (f := D.entryDegBound) (Finset.mem_univ (x, y, z)))))
  exact lt_of_le_of_lt hν hk

/-- Computable Bini conversion (`lem:bini`): turns `DegenData h T (unit r)` into
`RankData ((D.unitDegBound * m + 1) * r ^ m) (tpow m T)`. -/
def DegenData.biniRank {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {h r : ℕ}
    {T : Cslib.Tensor ℚ X Y Z} (D : DegenData h T (Cslib.Tensor.unit r)) (m : ℕ) :
    RankData ((D.unitDegBound * m + 1) * r ^ m) (Cslib.Tensor.tpow m T) :=
  let Dm := D.unitDegBound * m
  let αm : Matrix (Fin (r ^ m)) (Fin m → X) PolyQ :=
    (Cslib.Tensor.piKronecker fun _ : Fin m ↦ D.α).submatrix finFunctionFinEquiv.symm id
  let βm : Matrix (Fin (r ^ m)) (Fin m → Y) PolyQ :=
    (Cslib.Tensor.piKronecker fun _ : Fin m ↦ D.β).submatrix finFunctionFinEquiv.symm id
  let γm : Matrix (Fin m → Z) (Fin (r ^ m)) PolyQ :=
    (Cslib.Tensor.piKronecker fun _ : Fin m ↦ D.γ).submatrix id finFunctionFinEquiv.symm
  let c : Fin (Dm + 1) → ℚ := fun k ↦ (sepLagQ (Dm + 1) k).coeff (m * h)
  { α := Matrix.of fun idx x ↦ let p := finProdFinEquiv.symm idx; (αm p.2 x).eval (p.1.val : ℚ)
    β := Matrix.of fun idx y ↦ let p := finProdFinEquiv.symm idx; (βm p.2 y).eval (p.1.val : ℚ)
    γ := Matrix.of fun z idx ↦
      let p := finProdFinEquiv.symm idx; c p.1 * (γm z p.2).eval (p.1.val : ℚ)
    spec := by
      let Dpow := D.tpow m
      let uEquiv : (Fin m → Fin r) ≃ Fin (r ^ m) := finFunctionFinEquiv
      have htunit : (Cslib.Tensor.tpow m (Cslib.Tensor.unit r) : Cslib.Tensor ℚ _ _ _) =
          Cslib.Tensor.reindex uEquiv.symm uEquiv.symm uEquiv.symm (Cslib.Tensor.unit (r ^ m)) := by
        funext a b c'
        simp only [Cslib.Tensor.tpow_apply, Cslib.Tensor.reindex_apply, Cslib.Tensor.unit_apply,
          uEquiv, Equiv.symm_symm, finFunctionFinEquiv.injective.eq_iff]
        have hiff : (∀ i : Fin m, a i = b i ∧ b i = c' i) ↔ a = b ∧ b = c' := by
          simp only [funext_iff]; exact forall_and
        by_cases h' : ∀ i : Fin m, a i = b i ∧ b i = c' i
        · rw [Finset.prod_eq_one fun i _ ↦ ite_eq_left (h' i), ite_eq_left (hiff.mp h')]
        · have hnot : ¬(a = b ∧ b = c') := fun hp ↦ h' (hiff.mpr hp)
          rw [ite_eq_right hnot]
          rw [not_forall] at h'; rcases h' with ⟨i, hi⟩
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      have hm1 : ((Cslib.Tensor.tpow m (Cslib.Tensor.unit r)).map Polynomial.C :
          Cslib.Tensor ℚ[X] _ _ _) = Cslib.Tensor.tprodPi fun _ ↦
            (Cslib.Tensor.unit r).map Polynomial.C := by
        funext a b c'; simp [Cslib.Tensor.map_apply, Cslib.Tensor.tpow_apply]
      have hre : Cslib.Tensor.restrict (αm.map PolyQ.toPoly) (βm.map PolyQ.toPoly)
          (γm.map PolyQ.toPoly) ((Cslib.Tensor.unit (r ^ m)).map Polynomial.C) =
          Cslib.Tensor.tprodPi fun i : Fin m ↦
            Cslib.Tensor.restrict (D.α.map PolyQ.toPoly) (D.β.map PolyQ.toPoly)
              (D.γ.map PolyQ.toPoly) ((Cslib.Tensor.unit r).map Polynomial.C) := by
        have hsub : Cslib.Tensor.restrict (αm.map PolyQ.toPoly) (βm.map PolyQ.toPoly)
            (γm.map PolyQ.toPoly) ((Cslib.Tensor.unit (r ^ m)).map Polynomial.C) =
            Cslib.Tensor.restrict (Dpow.α.map PolyQ.toPoly) (Dpow.β.map PolyQ.toPoly)
              (Dpow.γ.map PolyQ.toPoly) ((Cslib.Tensor.tpow m (Cslib.Tensor.unit r)).map
                Polynomial.C) := by
          funext x y z
          simp only [Cslib.Tensor.restrict, αm, βm, γm, Dpow, DegenData.tpow,
            map_toPoly_submatrix, Matrix.submatrix_apply, id_eq, htunit, Cslib.Tensor.map_apply,
            Cslib.Tensor.reindex_apply]
          rw [← Equiv.sum_comp finFunctionFinEquiv.symm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Equiv.sum_comp finFunctionFinEquiv.symm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Equiv.sum_comp finFunctionFinEquiv.symm]
          refine Finset.sum_congr rfl fun c' _ ↦ ?_
          simp [uEquiv, Cslib.Tensor.piKronecker_apply]
        rw [hsub, hm1]
        dsimp only [Dpow, DegenData.tpow]
        rw [map_toPoly_piKronecker, map_toPoly_piKronecker, map_toPoly_piKronecker,
          ← Cslib.Tensor.restrict_tprodPi]
      have hspec : ∃ E : Cslib.Tensor ℚ[X] (Fin m → X) (Fin m → Y) (Fin m → Z),
          Cslib.Tensor.restrict (αm.map PolyQ.toPoly) (βm.map PolyQ.toPoly) (γm.map PolyQ.toPoly)
            ((Cslib.Tensor.unit (r ^ m)).map Polynomial.C) =
            (Polynomial.X ^ (m * h) : ℚ[X]) • (Cslib.Tensor.tpow m T).map Polynomial.C +
              (Polynomial.X ^ (m * h + 1) : ℚ[X]) • E := by
        rw [hre]
        have hs' := (D.tpow m).spec
        dsimp only [DegenData.tpow] at hs'
        rwa [hm1, map_toPoly_piKronecker, map_toPoly_piKronecker, map_toPoly_piKronecker,
          ← Cslib.Tensor.restrict_tprodPi] at hs'
      have hdeg : ∀ x y z,
          (Cslib.Tensor.restrict (αm.map PolyQ.toPoly) (βm.map PolyQ.toPoly) (γm.map PolyQ.toPoly)
            ((Cslib.Tensor.unit (r ^ m)).map Polynomial.C) x y z).natDegree ≤ Dm := by
        intro x y z
        rw [hre, Cslib.Tensor.tprodPi_apply]
        exact (Polynomial.natDegree_prod_le _ _).trans
          ((Finset.sum_le_card_nsmul _ _ D.unitDegBound fun i _ ↦
            D.natDegree_restrict_le (x i) (y i) (z i)).trans_eq (by simp [Dm, mul_comm]))
      rcases hspec with ⟨E, hE⟩
      funext x y z
      rw [Cslib.Tensor.restrict_unit, ← Equiv.sum_comp finProdFinEquiv]
      simp only [Matrix.of_apply, Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      have hcoeff : ∀ p : ℚ[X], p.natDegree ≤ Dm →
          p.coeff (m * h) = ∑ k : Fin (Dm + 1), c k * p.eval (k.val : ℚ) := by
        intro p hp
        conv_lhs => rw [eq_sum_eval_sepLag_base p (Nat.lt_add_one_iff.mpr hp)]
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_comm, ← sepLagQ_toPoly, PolyQ.coeff_toPoly]
      have htarget : (Cslib.Tensor.tpow m T) x y z =
          (Cslib.Tensor.restrict (αm.map PolyQ.toPoly) (βm.map PolyQ.toPoly) (γm.map PolyQ.toPoly)
            ((Cslib.Tensor.unit (r ^ m)).map Polynomial.C) x y z).coeff (m * h) := by
        simp only [hE, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Cslib.Tensor.map_apply,
          Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ite_eq_left (le_refl (m * h)),
          ite_eq_right (by omega : ¬(m * h + 1 ≤ m * h)), Nat.sub_self,
          Polynomial.coeff_C_zero, add_zero]
      rw [htarget, hcoeff _ (hdeg x y z)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hevk : (Cslib.Tensor.restrict (αm.map PolyQ.toPoly) (βm.map PolyQ.toPoly)
          (γm.map PolyQ.toPoly) ((Cslib.Tensor.unit (r ^ m)).map Polynomial.C) x y z).eval
          (k.val : ℚ) =
          ∑ μ : Fin (r ^ m), (αm μ x).eval (k.val : ℚ) * (βm μ y).eval (k.val : ℚ) *
            (γm z μ).eval (k.val : ℚ) := by
        have h1 : ((Cslib.Tensor.unit (r ^ m)).map Polynomial.C : Cslib.Tensor ℚ[X] _ _ _) =
            Cslib.Tensor.unit (r ^ m) := by
          funext a b c'; simp [Cslib.Tensor.map_apply, Cslib.Tensor.unit_apply,
            apply_ite Polynomial.C]
        rw [h1, Cslib.Tensor.restrict_unit, Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        simp [PolyQ.toPoly_eval]
      rw [hevk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by ring }

attribute [nolint defsWithUnderscore]
  DegenData.biniRank DegenData.congrSource DegenData.dsum DegenData.ofIncl DegenData.reindexSource
  DegenData.reindexTarget DegenData.swap12 DegenData.swap13 DegenData.swap23 DegenData.tpow
  DegenData.tprod DegenData.trans DegenData.unitDegBound DegenData.α DegenData.β DegenData.γ
  PolyQ.X PolyQ.add PolyQ.coeff PolyQ.coeffs PolyQ.comp PolyQ.const PolyQ.degBound PolyQ.eval
  PolyQ.expand PolyQ.mul PolyQ.neg PolyQ.ofList PolyQ.one PolyQ.pow PolyQ.sub PolyQ.toPoly
  PolyQ.toPolyHom PolyQ.zero RankData.full RankData.mid RankData.swap12 RankData.swap13
  RankData.swap23 RankData.toDegenData RankData.tpow RankData.tprod RankData.α RankData.β
  RankData.γ SLDegenData.reindexSource SLDegenData.reindexTarget SLDegenData.separate
  SLDegenData.slSumComp SLDegenData.swap23 SLDegenData.toDegenData SLDegenData.tpow
  SLDegenData.tprod SLDegenData.β SLDegenData.γ instCommRingPolyQ instDecidableEqPolyQ
  instDecidableEqPolyQ.decEq primalSLDegenData sepLagQ

end Papers.arxiv_2610_28627
