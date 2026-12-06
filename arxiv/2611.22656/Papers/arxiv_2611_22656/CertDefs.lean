module

/- Source paper attribution (adapted work):
Esther Notik, "Golomb rulers with real marks: the real and integer optima agree up to ten marks",
arXiv:2611.22656 (v1), https://arxiv.org/abs/2611.22656v1. Copyright © 2026 Esther Notik.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranty
(CC BY 4.0 Section 5 disclaimer of warranties). This Lean 4 formalization is an AI-generated
adaptation modified from the source preprint (non-endorsement: no endorsement is implied). -/

/-!
# Exact Arithmetic Certificate Checkers for Golomb Ruler Branch-and-Bound

Defines the pure-arithmetic certificate tree structures (`RowKind`, `BnBTree`, `UniqTree`) and
decidable checkers (`checkTree`, `checkUniqTree`) used to verify lower bounds for $5 \le n \le 10$
and optimal ruler uniqueness for $5 \le n \le 7$.

## Main declarations

- `Golomb.RowKind`, `Golomb.BnBTree`, `Golomb.Branch`, `Golomb.UniqTree`
- `Golomb.checkLeaf`, `Golomb.checkTree`, `Golomb.checkTree_node`
- `Golomb.checkUniqLeaf`, `Golomb.checkUniqTree`, `Golomb.checkUniqTree_node`

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Golomb

/-- Kind of linear inequality row valid at a branch-and-bound node. -/
inductive RowKind where
  | u (t : Nat)
  | s (i j : Nat)
  | sym
  | pack (ivs : List (Nat × Nat))
  | br (idx : Nat)

/-- Branch-and-bound lower-bound certificate tree. -/
inductive BnBTree where
  | leaf (D : Nat) (cert : List (RowKind × Nat))
  | node (i1 j1 i2 j2 : Nat) (left right : BnBTree)

/-- Branching constraint `d(i1, j1) - d(i2, j2) ≥ 1` (if `pos`) or `≤ -1` (if `!pos`). -/
structure Branch where
  /-- Start index `i1` of the first difference interval. -/
  i1 : Nat
  /-- End index `j1` of the first difference interval. -/
  j1 : Nat
  /-- Start index `i2` of the second difference interval (or `0` for single-interval rows). -/
  i2 : Nat
  /-- End index `j2` of the second difference interval (or `0` for single-interval rows). -/
  j2 : Nat
  /-- Sign of the branch: `true` for `≥ 1`, `false` for `≤ -1`. -/
  pos : Bool

/-- Uniqueness branch-and-bound certificate tree. -/
inductive UniqTree where
  | leafGt (D : Nat) (cert : List (RowKind × Nat))
  | leafFarkas (cert : List (RowKind × Nat))
  | leafUniq (gStar : List Nat) (D : Nat) (subCert extraCert : List (RowKind × Nat))
      (invMat : List (List Int)) (invDen : Nat)
  | node (i1 j1 i2 j2 : Nat) (left right : UniqTree)

/-- Checks that `(i1, j1, i2, j2)` encodes a valid relation in $R_n$. -/
def validRel (k i1 j1 i2 j2 : Nat) : Bool :=
  i1 < j1 && j1 ≤ k && ((i2 == 0 && j2 == 0) || (i2 < j2 && j2 ≤ k && (i1 != i2 || j1 != j2)))

/-- Adds `c` to coordinate `t` of the positive accumulator. -/
def addU : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, c, (p, q) :: xs => (p + c, q) :: xs
  | t + 1, c, x :: xs => x :: addU t c xs
  | _, _, [] => []

/-- Adds `c` to the positive accumulator on `[i, j)`. -/
def addRange (i j c : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | t, (p, q) :: xs =>
    let p' := if i ≤ t && t < j then p + c else p
    (p', q) :: addRange i j c (t + 1) xs

/-- Adds `c * (e_{k-1} - e_0)` to the `(pos, neg)` accumulator. -/
def addSym (k c : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | t, (p, q) :: xs =>
    let p' := if t == k - 1 then p + c else p
    let q' := if t == 0 then q + c else q
    (p', q') :: addSym k c (t + 1) xs

/-- Auxiliary loop for `addBranch`, tracking the current coordinate index `t`. -/
def addBranchGo (b : Branch) (c : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, [] => []
  | t, (p, q) :: xs =>
    let in1 := b.i1 ≤ t && t < b.j1
    let in2 := b.i2 ≤ t && t < b.j2
    let (p', q') :=
      if in1 == in2 then (p, q)
      else if (in1 && b.pos) || (in2 && !b.pos) then (p + c, q)
      else (p, q + c)
    (p', q') :: addBranchGo b c (t + 1) xs

/-- Adds `c` times a branching constraint `b` to the `(pos, neg)` accumulator. -/
def addBranch (b : Branch) (c : Nat) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  addBranchGo b c 0 acc

/-- Checks that `ivs` is a strictly sorted list of valid intervals `[i, j)` with `j < n`. -/
def checkSortedIvs (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | [(i, j)] => i < j && j < n
  | (i1, j1) :: (i2, j2) :: rest =>
    i1 < j1 && j1 < n && (i1 < i2 || (i1 == i2 && j1 < j2)) && checkSortedIvs n ((i2, j2) :: rest)

/-- Adds `c` times the sum of interval indicators in `ivs` to the accumulator. -/
def addPack (c : Nat) (acc : List (Nat × Nat)) : List (Nat × Nat) → List (Nat × Nat)
  | [] => acc
  | (i, j) :: rest => addPack c (addRange i j c 0 acc) rest

/-- Sub-ruler lower bound `L(m)` for `3 ≤ m ≤ 9`. -/
def subBound : Nat → Nat
  | 3 => 3
  | 4 => 6
  | 5 => 11
  | 6 => 17
  | 7 => 25
  | 8 => 34
  | 9 => 44
  | _ => 0

/-- Safe list lookup at index `idx`. -/
def getRel? {α : Type} : Nat → List α → Option α
  | 0, x :: _ => some x
  | n + 1, _ :: xs => getRel? n xs
  | _, [] => none

/-- Checks that every `(p, q)` pair satisfies `p = q + D`. -/
def checkAcc (D : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (p, q) :: xs => (p == q + D) && checkAcc D xs

/-- Checks that every `(p, q)` pair satisfies `p = q`. -/
def checkZeroAcc : List (Nat × Nat) → Bool
  | [] => true
  | (p, q) :: xs => (p == q) && checkZeroAcc xs

/-- Steps one `(rk, c)` certificate entry against `(acc, rhs)`. -/
def stepRow (n k : Nat) (brs : List Branch) (acc : List (Nat × Nat)) (rhs : Nat)
    (rk : RowKind) (c : Nat) : Option (List (Nat × Nat) × Nat) :=
  match rk with
  | .u t => if t < k then some (addU t c acc, rhs + c) else none
  | .s i j =>
    let m := j - i + 1
    if i < j && j < n && 3 ≤ m && m < n then
      some (addRange i j c 0 acc, rhs + c * subBound m)
    else none
  | .sym => if 2 ≤ k then some (addSym k c 0 acc, rhs + c) else none
  | .pack ivs =>
    if checkSortedIvs n ivs then
      let r := ivs.length
      let b := r * (r + 1) / 2
      some (addPack c acc ivs, rhs + c * b)
    else none
  | .br idx =>
    match getRel? idx brs with
    | some b => some (addBranch b c acc, rhs + c)
    | none => none

/-- Auxiliary loop for `checkLeafAux`, accumulating dual rows `acc` and objective `rhs`. -/
def checkLeafAuxLoop (strict : Bool) (n k T : Nat) (brs : List Branch) (D : Nat)
    (acc : List (Nat × Nat)) (rhs : Nat) : List (RowKind × Nat) → Bool
  | [] => checkAcc D acc && (if strict then T * D < rhs else T * D ≤ rhs)
  | (rk, c) :: rest =>
    match stepRow n k brs acc rhs rk c with
    | some (acc', rhs') => checkLeafAuxLoop strict n k T brs D acc' rhs' rest
    | none => false

/-- Verifies a dual certificate at a branch-and-bound leaf for lower bound `T` (or strict `>` if
`strict = true`). -/
def checkLeafAux (strict : Bool) (n k T : Nat) (brs : List Branch) (D : Nat)
    (cert : List (RowKind × Nat)) : Bool :=
  if D == 0 then false else
  checkLeafAuxLoop strict n k T brs D (List.replicate k (0, 0)) 0 cert

/-- Verifies a dual lower-bound certificate `∑ y_i a_i = 1`, `∑ y_i b_i ≥ T` at a leaf. -/
def checkLeaf (n k T : Nat) (brs : List Branch) (D : Nat) (cert : List (RowKind × Nat)) : Bool :=
  checkLeafAux false n k T brs D cert

/-- Verifies a whole branch-and-bound lower-bound certificate tree. -/
def checkTree (n k T : Nat) (brs : List Branch) : BnBTree → Bool
  | .leaf D cert => checkLeaf n k T brs D cert
  | .node i1 j1 i2 j2 l r =>
    validRel k i1 j1 i2 j2 &&
    checkTree n k T (⟨i1, j1, i2, j2, true⟩ :: brs) l &&
    checkTree n k T (⟨i1, j1, i2, j2, false⟩ :: brs) r

/-- Node combination lemma for `checkTree`. -/
theorem checkTree_node (n k T i1 j1 i2 j2 : Nat) (brs : List Branch) (l r : BnBTree)
    (hv : validRel k i1 j1 i2 j2 = true)
    (hl : checkTree n k T (⟨i1, j1, i2, j2, true⟩ :: brs) l = true)
    (hr : checkTree n k T (⟨i1, j1, i2, j2, false⟩ :: brs) r = true) :
    checkTree n k T brs (.node i1 j1 i2 j2 l r) = true := by
  simp [checkTree, hv, hl, hr]

/-- Auxiliary loop for `checkFarkas`, accumulating Farkas combinations `acc` and `rhs`. -/
def checkFarkasLoop (n k : Nat) (brs : List Branch) (acc : List (Nat × Nat))
    (rhs : Nat) : List (RowKind × Nat) → Bool
  | [] => checkZeroAcc acc && 0 < rhs
  | (rk, c) :: rest =>
    match stepRow n k brs acc rhs rk c with
    | some (acc', rhs') => checkFarkasLoop n k brs acc' rhs' rest
    | none => false

/-- Verifies a Farkas infeasibility certificate `∑ c_i a_i = 0`, `∑ c_i b_i > 0`. -/
def checkFarkas (n k : Nat) (brs : List Branch) (cert : List (RowKind × Nat)) : Bool :=
  checkFarkasLoop n k brs (List.replicate k (0, 0)) 0 cert

/-- Integer vector representation of a single row `rk`. -/
def rowToIntVec (n k : Nat) (brs : List Branch) (rk : RowKind) : Option (List Int) :=
  match stepRow n k brs (List.replicate k (0, 0)) 0 rk 1 with
  | some (acc, _) => some (acc.map fun (p, q) ↦ (p : Int) - (q : Int))
  | none => none

/-- Right-hand side `b` of a single row `rk`. -/
def rowRhs (n k : Nat) (brs : List Branch) (rk : RowKind) : Option Nat :=
  match stepRow n k brs (List.replicate k (0, 0)) 0 rk 1 with
  | some (_, rhs) => some rhs
  | none => none

/-- Dot product of an integer vector with a natural-number gap vector. -/
def dotIntNat : List Int → List Nat → Int
  | a :: as, g :: gs => a * (g : Int) + dotIntNat as gs
  | _, _ => 0

/-- Checks that every `(rk, c)` in `cert` has `0 < c` and is tight at `gStar`. -/
def checkTightPos (n k : Nat) (brs : List Branch) (gStar : List Nat) :
    List (RowKind × Nat) → Bool
  | [] => true
  | (rk, c) :: rest =>
    if 0 < c then
      match rowToIntVec n k brs rk, rowRhs n k brs rk with
      | some v, some b => (dotIntNat v gStar == (b : Int)) && checkTightPos n k brs gStar rest
      | _, _ => false
    else false

/-- Checks that `invMat * matM = invDen • I_k`. -/
def checkInvProduct (k : Nat) (invDen : Int) (invMat matM : List (List Int)) : Bool :=
  let cols := List.range k
  let rows := List.range k
  rows.all fun r ↦
    match getRel? r invMat with
    | none => false
    | some invRow =>
      invRow.length == k &&
      cols.all fun c ↦
        let s := (List.range k).foldl (fun acc j ↦
          match getRel? j invRow, getRel? j matM with
          | some a, some mRow =>
            match getRel? c mRow with
            | some b => acc + a * b
            | none => acc
          | _, _ => acc) 0
        s == (if r == c then invDen else 0)

/-- Verifies a uniqueness certificate at an optimal integer vertex `gStar`. -/
def checkUniqLeaf (n k G : Nat) (goals : List (List Nat)) (brs : List Branch)
    (gStar : List Nat) (D : Nat) (subCert extraCert : List (RowKind × Nat))
    (invMat : List (List Int)) (invDen : Nat) : Bool :=
  (gStar.length == k) && goals.elem gStar && (0 < D) && (0 < invDen) &&
  (subCert.length == k) && (invMat.length == k) &&
  checkTightPos n k brs gStar subCert &&
  checkTightPos n k brs gStar extraCert &&
  checkLeafAux false n k G brs D (subCert ++ extraCert) &&
  match subCert.mapM (fun (rk, _) ↦ rowToIntVec n k brs rk) with
  | some matM => checkInvProduct k (invDen : Int) invMat matM
  | none => false

/-- Verifies a whole branch-and-bound uniqueness certificate tree. -/
def checkUniqTree (n k G : Nat) (goals : List (List Nat)) (brs : List Branch) : UniqTree → Bool
  | .leafGt D cert => checkLeafAux true n k G brs D cert
  | .leafFarkas cert => checkFarkas n k brs cert
  | .leafUniq gStar D subCert extraCert invMat invDen =>
    checkUniqLeaf n k G goals brs gStar D subCert extraCert invMat invDen
  | .node i1 j1 i2 j2 l r =>
    validRel k i1 j1 i2 j2 &&
    checkUniqTree n k G goals (⟨i1, j1, i2, j2, true⟩ :: brs) l &&
    checkUniqTree n k G goals (⟨i1, j1, i2, j2, false⟩ :: brs) r

/-- Node combination lemma for `checkUniqTree`. -/
theorem checkUniqTree_node (n k G : Nat) (goals : List (List Nat)) (i1 j1 i2 j2 : Nat)
    (brs : List Branch) (l r : UniqTree)
    (hv : validRel k i1 j1 i2 j2 = true)
    (hl : checkUniqTree n k G goals (⟨i1, j1, i2, j2, true⟩ :: brs) l = true)
    (hr : checkUniqTree n k G goals (⟨i1, j1, i2, j2, false⟩ :: brs) r = true) :
    checkUniqTree n k G goals brs (.node i1 j1 i2 j2 l r) = true := by
  simp [checkUniqTree, hv, hl, hr]

end Golomb
