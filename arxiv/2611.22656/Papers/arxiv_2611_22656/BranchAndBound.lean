module

/- Source paper attribution (adapted work):
Esther Notik, "Golomb rulers with real marks: the real and integer optima agree up to ten marks",
arXiv:2611.22656 (v1), https://arxiv.org/abs/2611.22656v1. Copyright © 2026 Esther Notik.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranty
(CC BY 4.0 Section 5 disclaimer of warranties). This Lean 4 formalization is an AI-generated
adaptation modified from the source preprint (non-endorsement: no endorsement is implied). -/

public import Papers.arxiv_2611_22656.Basic
public import Papers.arxiv_2611_22656.CertDefs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Branch-and-Bound Soundness (`sec:bnb`)

Connects the pure-arithmetic branch-and-bound certificate checkers in `CertDefs.lean` (`checkTree`,
`checkUniqTree`, `checkLeafAux`, `checkFarkas`, `checkTightPos`, `checkInvProduct`,
`checkUniqLeaf`) to `RealSeparatedRuler` and `realGolombNum` from `Basic.lean`.

## Main declarations

- **Gap representations & sub-ruler bounds**: `gapsList`, `gapVecOfList`, `branchHolds`,
  `ValidSubBounds`, `validSubBounds_of_lower`, `validSubBounds_succ`, `validSubBounds_five`,
  `validSubBounds_six`, `validSubBounds_seven`, `validSubBounds_eight`, `validSubBounds_nine`,
  `validSubBounds_ten`, `marks_eq_of_gaps_eq_natList`.
- **Linear row & leaf soundness**: `accDot`, `rowDot`, `stepRow_accDot`, `row_sound`,
  `length_ge_of_checkLeafAux`, `tight_of_checkLeafAux_eq`, `false_of_checkFarkas`.
- **Branch-and-bound lower bounds**: `branchHolds_left_or_right`,
  `realSeparatedRuler_length_ge_of_checkTree`, `realGolombNum_ge_of_checkTree`.
- **Uniqueness soundness**: `uniqLeaf_sound`, `realSeparatedRuler_eq_or_mirror_of_checkUniqTree`.

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Golomb

/-! ### Gap vectors, branch constraints, and valid sub-ruler bounds -/

/-- Gap list `[g_0, ..., g_{n-2}]` of a real $1$-separated ruler. -/
def gapsList {n : ℕ} (r : RealSeparatedRuler n) : List ℝ :=
  List.ofFn r.gaps

/-- Real gap vector in `Fin k → ℝ` determined by a natural-number list `g`. -/
def gapVecOfList (k : ℕ) (g : List ℕ) : Fin k → ℝ :=
  fun t ↦ (g.getD t.1 0 : ℝ)

/-- Branching inequality `d(i1, j1) - d(i2, j2) ≥ 1` (if `b.pos`) or `≤ -1` (if `!b.pos`). -/
def branchHolds (n : ℕ) (g : Fin (n - 1) → ℝ) (b : Branch) : Prop :=
  (1 : ℝ) ≤ (if b.pos then (1 : ℝ) else -1) *
    ∑ t : Fin (n - 1),
      ((intervalIndicator (n - 1) b.i1 b.j1 t : ℝ) -
        (intervalIndicator (n - 1) b.i2 b.j2 t : ℝ)) * g t

/-- Validity of the tabulated sub-ruler lower bounds `subBound m ≤ realGolombNum m` for
`3 ≤ m < n`. -/
def ValidSubBounds (n : ℕ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → m < n → (subBound m : ℝ) ≤ realGolombNum m

/-! ### Local defining equations for imported definitions -/

private theorem intervalIndicator_apply (k i j : ℕ) (t : Fin k) :
    intervalIndicator k i j t = if i ≤ t.1 ∧ t.1 < j then 1 else 0 := rfl

private theorem validRel_def (k i1 j1 i2 j2 : ℕ) :
    validRel k i1 j1 i2 j2 =
      (i1 < j1 && j1 ≤ k &&
        ((i2 == 0 && j2 == 0) || (i2 < j2 && j2 ≤ k && (i1 != i2 || j1 != j2)))) := rfl

private theorem addU_zero (c p q : ℕ) (xs : List (ℕ × ℕ)) :
    addU 0 c ((p, q) :: xs) = (p + c, q) :: xs := rfl

private theorem addU_succ (t c : ℕ) (x : ℕ × ℕ) (xs : List (ℕ × ℕ)) :
    addU (t + 1) c (x :: xs) = x :: addU t c xs := rfl

private theorem addU_nil (t c : ℕ) : addU t c [] = [] := by cases t <;> rfl
private theorem addRange_nil (i j c t : ℕ) : addRange i j c t [] = [] := rfl

private theorem addRange_cons (i j c t p q : ℕ) (xs : List (ℕ × ℕ)) :
    addRange i j c t ((p, q) :: xs) =
      (if i ≤ t && t < j then p + c else p, q) :: addRange i j c (t + 1) xs := rfl

private theorem addSym_nil (k c t : ℕ) : addSym k c t [] = [] := rfl

private theorem addSym_cons (k c t p q : ℕ) (xs : List (ℕ × ℕ)) :
    addSym k c t ((p, q) :: xs) =
      (if t == k - 1 then p + c else p, if t == 0 then q + c else q) ::
        addSym k c (t + 1) xs := rfl

private theorem addBranch_def (b : Branch) (c : ℕ) (acc : List (ℕ × ℕ)) :
    addBranch b c acc = addBranchGo b c 0 acc := rfl

private theorem addBranch_go_nil (b : Branch) (c t : ℕ) : addBranchGo b c t [] = [] := rfl

private theorem addBranch_go_cons (b : Branch) (c t p q : ℕ) (xs : List (ℕ × ℕ)) :
    addBranchGo b c t ((p, q) :: xs) =
      let in1 := b.i1 ≤ t && t < b.j1
      let in2 := b.i2 ≤ t && t < b.j2
      let pq := if in1 == in2 then (p, q)
        else if (in1 && b.pos) || (in2 && !b.pos) then (p + c, q) else (p, q + c)
      pq :: addBranchGo b c (t + 1) xs := rfl

private theorem checkSortedIvs_singleton (n i j : ℕ) :
    checkSortedIvs n [(i, j)] = (i < j && j < n) := rfl

private theorem checkSortedIvs_cons₂ (n i1 j1 i2 j2 : ℕ) (rest : List (ℕ × ℕ)) :
    checkSortedIvs n ((i1, j1) :: (i2, j2) :: rest) =
      (i1 < j1 && j1 < n && (i1 < i2 || (i1 == i2 && j1 < j2)) &&
        checkSortedIvs n ((i2, j2) :: rest)) := rfl

private theorem addPack_nil (c : ℕ) (acc : List (ℕ × ℕ)) : addPack c acc [] = acc := rfl

private theorem addPack_cons (c : ℕ) (acc : List (ℕ × ℕ)) (i j : ℕ)
    (rest : List (ℕ × ℕ)) :
    addPack c acc ((i, j) :: rest) = addPack c (addRange i j c 0 acc) rest := rfl

private theorem subBound_three : subBound 3 = 3 := rfl
private theorem subBound_four : subBound 4 = 6 := rfl
private theorem subBound_five : subBound 5 = 11 := rfl
private theorem subBound_six : subBound 6 = 17 := rfl
private theorem subBound_seven : subBound 7 = 25 := rfl
private theorem subBound_eight : subBound 8 = 34 := rfl
private theorem subBound_nine : subBound 9 = 44 := rfl

private theorem getRel?_zero {α : Type} (x : α) (xs : List α) :
    getRel? 0 (x :: xs) = some x := rfl
private theorem getRel?_succ {α : Type} (n : ℕ) (x : α) (xs : List α) :
    getRel? (n + 1) (x :: xs) = getRel? n xs := rfl
private theorem getRel?_nil {α : Type} (n : ℕ) : getRel? n ([] : List α) = none := by
  cases n <;> rfl

private theorem checkAcc_cons (D p q : ℕ) (xs : List (ℕ × ℕ)) :
    checkAcc D ((p, q) :: xs) = ((p == q + D) && checkAcc D xs) := rfl

private theorem checkZeroAcc_cons (p q : ℕ) (xs : List (ℕ × ℕ)) :
    checkZeroAcc ((p, q) :: xs) = ((p == q) && checkZeroAcc xs) := rfl

private theorem stepRow_u (n k : ℕ) (brs : List Branch) (acc : List (ℕ × ℕ))
    (rhs t c : ℕ) :
    stepRow n k brs acc rhs (.u t) c =
      if t < k then some (addU t c acc, rhs + c) else none := rfl

private theorem stepRow_s (n k : ℕ) (brs : List Branch) (acc : List (ℕ × ℕ))
    (rhs i j c : ℕ) :
    stepRow n k brs acc rhs (.s i j) c = let m := j - i + 1
      if i < j && j < n && 3 ≤ m && m < n then
        some (addRange i j c 0 acc, rhs + c * subBound m) else none := rfl

private theorem stepRow_sym (n k : ℕ) (brs : List Branch) (acc : List (ℕ × ℕ))
    (rhs c : ℕ) :
    stepRow n k brs acc rhs .sym c =
      if 2 ≤ k then some (addSym k c 0 acc, rhs + c) else none := rfl

private theorem stepRow_pack (n k : ℕ) (brs : List Branch) (acc : List (ℕ × ℕ)) (rhs : ℕ)
    (ivs : List (ℕ × ℕ)) (c : ℕ) :
    stepRow n k brs acc rhs (.pack ivs) c = if checkSortedIvs n ivs then
      let r := ivs.length; some (addPack c acc ivs, rhs + c * (r * (r + 1) / 2)) else none := rfl

private theorem stepRow_br (n k : ℕ) (brs : List Branch) (acc : List (ℕ × ℕ))
    (rhs idx c : ℕ) :
    stepRow n k brs acc rhs (.br idx) c = match getRel? idx brs with
      | some b => some (addBranch b c acc, rhs + c) | none => none := rfl

private theorem checkLeafAux_def (strict : Bool) (n k T : ℕ) (brs : List Branch) (D : ℕ)
    (cert : List (RowKind × ℕ)) :
    checkLeafAux strict n k T brs D cert = if D == 0 then false else
      checkLeafAuxLoop strict n k T brs D (List.replicate k (0, 0)) 0 cert := rfl

private theorem checkLeafAux_loop_nil (strict : Bool) (n k T : ℕ) (brs : List Branch) (D : ℕ)
    (acc : List (ℕ × ℕ)) (rhs : ℕ) : checkLeafAuxLoop strict n k T brs D acc rhs [] =
      (checkAcc D acc && if strict then T * D < rhs else T * D ≤ rhs) := rfl

private theorem checkLeafAux_loop_cons (strict : Bool) (n k T : ℕ) (brs : List Branch) (D : ℕ)
    (acc : List (ℕ × ℕ)) (rhs : ℕ) (rk : RowKind) (c : ℕ) (rest : List (RowKind × ℕ)) :
    checkLeafAuxLoop strict n k T brs D acc rhs ((rk, c) :: rest) =
      match stepRow n k brs acc rhs rk c with
      | some (acc', rhs') => checkLeafAuxLoop strict n k T brs D acc' rhs' rest
      | none => false := rfl

private theorem checkLeaf_def (n k T : ℕ) (brs : List Branch) (D : ℕ)
    (cert : List (RowKind × ℕ)) :
    checkLeaf n k T brs D cert = checkLeafAux false n k T brs D cert := rfl

private theorem checkTree_leaf (n k T : ℕ) (brs : List Branch) (D : ℕ)
    (cert : List (RowKind × ℕ)) :
    checkTree n k T brs (.leaf D cert) = checkLeaf n k T brs D cert := rfl

private theorem checkTree_node_def (n k T : ℕ) (brs : List Branch) (i1 j1 i2 j2 : ℕ)
    (l r : BnBTree) : checkTree n k T brs (.node i1 j1 i2 j2 l r) =
      (validRel k i1 j1 i2 j2 && checkTree n k T (⟨i1, j1, i2, j2, true⟩ :: brs) l &&
        checkTree n k T (⟨i1, j1, i2, j2, false⟩ :: brs) r) := rfl

private theorem checkFarkas_def (n k : ℕ) (brs : List Branch) (cert : List (RowKind × ℕ)) :
    checkFarkas n k brs cert =
      checkFarkasLoop n k brs (List.replicate k (0, 0)) 0 cert := rfl

private theorem checkFarkas_loop_nil (n k : ℕ) (brs : List Branch) (acc : List (ℕ × ℕ))
    (rhs : ℕ) :
    checkFarkasLoop n k brs acc rhs [] = (checkZeroAcc acc && 0 < rhs) := rfl

private theorem checkFarkas_loop_cons (n k : ℕ) (brs : List Branch) (acc : List (ℕ × ℕ))
    (rhs : ℕ) (rk : RowKind) (c : ℕ) (rest : List (RowKind × ℕ)) :
    checkFarkasLoop n k brs acc rhs ((rk, c) :: rest) =
      match stepRow n k brs acc rhs rk c with
      | some (acc', rhs') => checkFarkasLoop n k brs acc' rhs' rest | none => false := rfl

private theorem rowToIntVec_def (n k : ℕ) (brs : List Branch) (rk : RowKind) :
    rowToIntVec n k brs rk = match stepRow n k brs (List.replicate k (0, 0)) 0 rk 1 with
      | some (acc, _) => some (acc.map fun (p, q) ↦ (p : ℤ) - (q : ℤ)) | none => none := rfl

private theorem rowRhs_def (n k : ℕ) (brs : List Branch) (rk : RowKind) :
    rowRhs n k brs rk = match stepRow n k brs (List.replicate k (0, 0)) 0 rk 1 with
      | some (_, rhs) => some rhs | none => none := rfl

private theorem dotIntNat_cons (a : ℤ) (as : List ℤ) (g : ℕ) (gs : List ℕ) :
    dotIntNat (a :: as) (g :: gs) = a * (g : ℤ) + dotIntNat as gs := rfl

private theorem dotIntNat_nil_left (gs : List ℕ) : dotIntNat [] gs = 0 := by
  cases gs <;> rfl

private theorem checkTightPos_cons (n k : ℕ) (brs : List Branch) (gStar : List ℕ)
    (rk : RowKind) (c : ℕ) (rest : List (RowKind × ℕ)) :
    checkTightPos n k brs gStar ((rk, c) :: rest) = if 0 < c then
      match rowToIntVec n k brs rk, rowRhs n k brs rk with
      | some v, some b => (dotIntNat v gStar == (b : ℤ)) && checkTightPos n k brs gStar rest
      | _, _ => false else false := rfl

private theorem checkInvProduct_def (k : ℕ) (invDen : ℤ) (invMat matM : List (List ℤ)) :
    checkInvProduct k invDen invMat matM = (List.range k).all fun r ↦
      match getRel? r invMat with
      | none => false
      | some invRow => invRow.length == k && (List.range k).all fun c ↦
        let s := (List.range k).foldl (fun acc j ↦
          match getRel? j invRow, getRel? j matM with
          | some a, some mRow => match getRel? c mRow with
            | some b => acc + a * b | none => acc
          | _, _ => acc) 0
        s == (if r == c then invDen else 0) := rfl

private theorem checkUniqLeaf_def (n k G : ℕ) (goals : List (List ℕ)) (brs : List Branch)
    (gStar : List ℕ) (D : ℕ) (subCert extraCert : List (RowKind × ℕ))
    (invMat : List (List ℤ)) (invDen : ℕ) :
    checkUniqLeaf n k G goals brs gStar D subCert extraCert invMat invDen =
      ((gStar.length == k) && goals.elem gStar && (0 < D) && (0 < invDen) &&
        (subCert.length == k) && (invMat.length == k) && checkTightPos n k brs gStar subCert &&
        checkTightPos n k brs gStar extraCert &&
        checkLeafAux false n k G brs D (subCert ++ extraCert) &&
        match subCert.mapM (fun (rk, _) ↦ rowToIntVec n k brs rk) with
        | some matM => checkInvProduct k (invDen : ℤ) invMat matM | none => false) := rfl

private theorem checkUniqTree_leafGt (n k G : ℕ) (goals : List (List ℕ)) (brs : List Branch)
    (D : ℕ) (cert : List (RowKind × ℕ)) :
    checkUniqTree n k G goals brs (.leafGt D cert) = checkLeafAux true n k G brs D cert := rfl

private theorem checkUniqTree_leafFarkas (n k G : ℕ) (goals : List (List ℕ)) (brs : List Branch)
    (cert : List (RowKind × ℕ)) :
    checkUniqTree n k G goals brs (.leafFarkas cert) = checkFarkas n k brs cert := rfl

private theorem checkUniqTree_leafUniq (n k G : ℕ) (goals : List (List ℕ)) (brs : List Branch)
    (gStar : List ℕ) (D : ℕ) (subCert extraCert : List (RowKind × ℕ))
    (invMat : List (List ℤ)) (invDen : ℕ) :
    checkUniqTree n k G goals brs (.leafUniq gStar D subCert extraCert invMat invDen) =
      checkUniqLeaf n k G goals brs gStar D subCert extraCert invMat invDen := rfl

private theorem checkUniqTree_node_def (n k G : ℕ) (goals : List (List ℕ)) (brs : List Branch)
    (i1 j1 i2 j2 : ℕ) (l r : UniqTree) :
    checkUniqTree n k G goals brs (.node i1 j1 i2 j2 l r) = (validRel k i1 j1 i2 j2 &&
      checkUniqTree n k G goals (⟨i1, j1, i2, j2, true⟩ :: brs) l &&
      checkUniqTree n k G goals (⟨i1, j1, i2, j2, false⟩ :: brs) r) := rfl

private theorem ofGaps_marks {n : ℕ} (g : Fin (n - 1) → ℝ) (hg : IsFeasibleGap n g)
    (i : Fin n) : (RealSeparatedRuler.ofGaps g hg).marks i =
      ∑ t : Fin (n - 1), if t.1 < i.1 then g t else 0 := rfl

/-! ### Sub-ruler bound helpers (`ValidSubBounds`) -/

/-- Builds `ValidSubBounds n` for `n ≤ 10` from certified lower bounds on `5 ≤ m < n` and
Lemma `lem:packing` for `m = 3, 4`. -/
theorem validSubBounds_of_lower (n : ℕ) (_hn : n ≤ 10)
    (h : ∀ m : ℕ, 5 ≤ m → m < n → (subBound m : ℝ) ≤ realGolombNum m) :
    ValidSubBounds n := by
  intro m hm3 hmn
  by_cases hm5 : 5 ≤ m
  · exact h m hm5 hmn
  · have hm34 : m = 3 ∨ m = 4 := by omega
    rcases hm34 with rfl | rfl
    · have h3 := (realGolombNum_eq_intGolombNum_of_le_four (n := 3) (by decide) (by decide)).1
      rw [h3, subBound_three]; norm_num
    · have h4 := (realGolombNum_eq_intGolombNum_of_le_four (n := 4) (by decide) (by decide)).1
      rw [h4, subBound_four]; norm_num

/-- Inductive step for `ValidSubBounds`: extends validity from `n` to `n + 1` given
`subBound n ≤ realGolombNum n`. -/
theorem validSubBounds_succ {n : ℕ} (hValid : ValidSubBounds n)
    (hCurr : (subBound n : ℝ) ≤ realGolombNum n) : ValidSubBounds (n + 1) := by
  intro m hm3 hmn
  rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
  · exact hValid m hm3 hlt
  · exact hCurr

/-- `ValidSubBounds 5` holds unconditionally by Lemma `lem:packing` for `m = 3, 4`. -/
theorem validSubBounds_five : ValidSubBounds 5 :=
  validSubBounds_of_lower 5 (by omega) (fun m hm5 hmn ↦ by omega)

/-- `ValidSubBounds 6` given `11 ≤ realGolombNum 5`. -/
theorem validSubBounds_six (h5 : (11 : ℝ) ≤ realGolombNum 5) : ValidSubBounds 6 :=
  validSubBounds_succ validSubBounds_five (by rwa [subBound_five])

/-- `ValidSubBounds 7` given the lower bounds for `n = 5, 6`. -/
theorem validSubBounds_seven (h5 : (11 : ℝ) ≤ realGolombNum 5)
    (h6 : (17 : ℝ) ≤ realGolombNum 6) : ValidSubBounds 7 :=
  validSubBounds_succ (validSubBounds_six h5) (by rwa [subBound_six])

/-- `ValidSubBounds 8` given the lower bounds for `n = 5, 6, 7`. -/
theorem validSubBounds_eight (h5 : (11 : ℝ) ≤ realGolombNum 5)
    (h6 : (17 : ℝ) ≤ realGolombNum 6) (h7 : (25 : ℝ) ≤ realGolombNum 7) :
    ValidSubBounds 8 :=
  validSubBounds_succ (validSubBounds_seven h5 h6) (by rwa [subBound_seven])

/-- `ValidSubBounds 9` given the lower bounds for `n = 5, 6, 7, 8`. -/
theorem validSubBounds_nine (h5 : (11 : ℝ) ≤ realGolombNum 5)
    (h6 : (17 : ℝ) ≤ realGolombNum 6) (h7 : (25 : ℝ) ≤ realGolombNum 7)
    (h8 : (34 : ℝ) ≤ realGolombNum 8) : ValidSubBounds 9 :=
  validSubBounds_succ (validSubBounds_eight h5 h6 h7) (by rwa [subBound_eight])

/-- `ValidSubBounds 10` given the lower bounds for `n = 5, 6, 7, 8, 9`. -/
theorem validSubBounds_ten (h5 : (11 : ℝ) ≤ realGolombNum 5)
    (h6 : (17 : ℝ) ≤ realGolombNum 6) (h7 : (25 : ℝ) ≤ realGolombNum 7)
    (h8 : (34 : ℝ) ≤ realGolombNum 8) (h9 : (44 : ℝ) ≤ realGolombNum 9) :
    ValidSubBounds 10 :=
  validSubBounds_succ (validSubBounds_nine h5 h6 h7 h8) (by rwa [subBound_nine])

private theorem sum_prefix_natList_eq_take_sum (k m : ℕ) (hm : m ≤ k) (gL : List ℕ) :
    ∑ t : Fin k, (if t.1 < m then (gL.getD t.1 0 : ℝ) else 0) = ((gL.take m).sum : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∀ t : Fin k, (if t.1 < m + 1 then (gL.getD t.1 0 : ℝ) else 0) =
        (if t.1 < m then (gL.getD t.1 0 : ℝ) else 0) +
          (if t.1 = m then (gL.getD t.1 0 : ℝ) else 0) := fun t ↦ by
      rcases lt_trichotomy t.1 m with hlt | rfl | hgt
      · simp [hlt, hlt.ne, show t.1 < m + 1 by omega]
      · simp
      · simp [show ¬(t.1 < m + 1) by omega, show ¬(t.1 < m) by omega, hgt.ne']
    simp_rw [hsplit, Finset.sum_add_distrib, ih (by omega)]
    have hsingle : (∑ t : Fin k, if t.1 = m then (gL.getD t.1 0 : ℝ) else 0) =
        (gL.getD m 0 : ℝ) := by
      rw [Finset.sum_eq_single ⟨m, by omega⟩]
      · simp
      · intro b _ hb; simp [show b.1 ≠ m from fun h ↦ hb (Fin.ext h)]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hsingle]
    by_cases hml : m < gL.length
    · have htake : gL.take (m + 1) = gL.take m ++ [gL[m]] := List.take_succ_eq_append_getElem hml
      have hget : gL.getD m 0 = gL[m] := by simp [List.getD_eq_getElem?_getD, hml]
      rw [htake, List.sum_append, List.sum_singleton, hget, Nat.cast_add]
    · have hle : gL.length ≤ m := Nat.le_of_not_lt hml
      have ht1 : gL.take (m + 1) = gL := List.take_of_length_le (by omega)
      have ht2 : gL.take m = gL := List.take_of_length_le hle
      rw [ht1, ht2,
        show gL.getD m 0 = 0 by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle],
        Nat.cast_zero, add_zero]

/-- Converts equality between `r.gaps` and a natural-number list `gL` into exact mark values. -/
theorem marks_eq_of_gaps_eq_natList {n : ℕ} (r : RealSeparatedRuler n) (gL : List ℕ)
    (hg : ∀ t : Fin (n - 1), r.gaps t = (gL.getD t.1 0 : ℝ)) (i : Fin n) :
    r.marks i = ((gL.take i.1).sum : ℝ) := by
  have h1 : (RealSeparatedRuler.ofGaps r.gaps r.isFeasibleGap_gaps).marks i = r.marks i :=
    congrArg (fun r' ↦ r'.marks i) (RealSeparatedRuler.ofGaps_gaps r)
  rw [← h1, ofGaps_marks]
  have hcongr : (∑ t : Fin (n - 1), if t.1 < i.1 then r.gaps t else 0) =
      ∑ t : Fin (n - 1), if t.1 < i.1 then (gL.getD t.1 0 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp [hg t]
  rw [hcongr]
  exact sum_prefix_natList_eq_take_sum (n - 1) i.1 (Nat.le_sub_one_of_lt i.isLt) gL

/-! ### Accumulator algebra and row soundness -/

/-- Weighted linear combination $\sum_t (p_t - q_t) g_t$ represented by a `(pos, neg)`
accumulator `acc`. -/
def accDot (k : ℕ) (acc : List (ℕ × ℕ)) (g : Fin k → ℝ) : ℝ :=
  ∑ t : Fin k, (((acc.getD t.1 (0, 0)).1 : ℝ) - ((acc.getD t.1 (0, 0)).2 : ℝ)) * g t

/-- Dot product $\sum_t v_t g_t$ of an integer list `v` with a real gap vector `g`. -/
def rowDot (k : ℕ) (v : List ℤ) (g : Fin k → ℝ) : ℝ :=
  ∑ t : Fin k, (v.getD t.1 0 : ℝ) * g t

private theorem list_getD_eq_getElem_of_lt {α : Type} (xs : List α) (d : α) {i : ℕ}
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem idxMap_spec (F : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ))
    (step : ℕ → ℕ × ℕ → ℕ × ℕ) (hnil : ∀ s, F s [] = [])
    (hcons : ∀ s x xs, F s (x :: xs) = step s x :: F (s + 1) xs) :
    (∀ s acc, (F s acc).length = acc.length) ∧
      (∀ s u acc, u < acc.length →
        (F s acc).getD u (0, 0) = step (s + u) (acc.getD u (0, 0))) := by
  refine ⟨fun s acc ↦ ?_, fun s u acc hu ↦ ?_⟩
  · induction acc generalizing s with
    | nil => simp [hnil]
    | cons x xs ih => simp [hcons, ih]
  · induction acc generalizing s u with
    | nil => simp at hu
    | cons x xs ih =>
      rw [hcons]
      cases u with
      | zero => simp
      | succ u =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hu
        simpa [Nat.add_assoc, Nat.add_comm 1 u] using ih (s + 1) u hu

private theorem addU_length (t c : ℕ) (acc : List (ℕ × ℕ)) :
    (addU t c acc).length = acc.length := by
  induction t generalizing acc with
  | zero =>
    cases acc with
    | nil => simp [addU_nil]
    | cons x xs => cases x; simp [addU_zero]
  | succ t ih =>
    cases acc with
    | nil => simp [addU_nil]
    | cons x xs => simp [addU_succ, ih xs]

private theorem addU_getD (t c s : ℕ) (acc : List (ℕ × ℕ)) (hs : s < acc.length) :
    (addU t c acc).getD s (0, 0) =
      if s = t then ((acc.getD s (0, 0)).1 + c, (acc.getD s (0, 0)).2)
      else acc.getD s (0, 0) := by
  induction t generalizing s acc with
  | zero =>
    cases acc with
    | nil => simp at hs
    | cons x xs => cases x; rw [addU_zero]; cases s <;> simp
  | succ t ih =>
    cases acc with
    | nil => simp at hs
    | cons x xs =>
      rw [addU_succ]
      cases s with
      | zero => simp
      | succ s =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hs
        simpa [Nat.succ.injEq] using ih s xs hs

private theorem addU_accDot {k t c : ℕ} (ht : t < k) (acc : List (ℕ × ℕ))
    (hlen : acc.length = k) (g : Fin k → ℝ) :
    accDot k (addU t c acc) g = accDot k acc g + (c : ℝ) * g ⟨t, ht⟩ := by
  have hsingle : (∑ s : Fin k, if s.1 = t then (c : ℝ) * g s else 0) =
      (c : ℝ) * g ⟨t, ht⟩ := by
    rw [Finset.sum_eq_single ⟨t, ht⟩]
    · simp
    · intro s _ hs; simp [show s.1 ≠ t from fun h ↦ hs (Fin.ext h)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hdiff : accDot k (addU t c acc) g - accDot k acc g = (c : ℝ) * g ⟨t, ht⟩ := by
    rw [← hsingle]; unfold accDot; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [addU_getD t c s.1 acc (hlen ▸ s.isLt)]; split_ifs <;> push_cast <;> ring
  linarith

private theorem addRange_spec (i j c : ℕ) :
    (∀ s acc, (addRange i j c s acc).length = acc.length) ∧
      (∀ s u acc, u < acc.length →
        (addRange i j c s acc).getD u (0, 0) =
          ((acc.getD u (0, 0)).1 + (if i ≤ s + u ∧ s + u < j then c else 0),
            (acc.getD u (0, 0)).2)) := by
  have h := idxMap_spec (addRange i j c)
    (fun t x ↦ (if i ≤ t && t < j then x.1 + c else x.1, x.2))
    (addRange_nil i j c) (fun s x xs ↦ by cases x; exact addRange_cons i j c s _ _ xs)
  refine ⟨h.1, fun s u acc hu ↦ ?_⟩
  rw [h.2 s u acc hu]; split_ifs <;> simp_all

private theorem addRange_accDot {k i j c : ℕ} (acc : List (ℕ × ℕ)) (hlen : acc.length = k)
    (g : Fin k → ℝ) : accDot k (addRange i j c 0 acc) g =
      accDot k acc g + (c : ℝ) * ∑ t : Fin k, (intervalIndicator k i j t : ℝ) * g t := by
  have hdiff : accDot k (addRange i j c 0 acc) g - accDot k acc g =
      (c : ℝ) * ∑ t : Fin k, (intervalIndicator k i j t : ℝ) * g t := by
    unfold accDot; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [(addRange_spec i j c).2 0 t.1 acc (hlen ▸ t.isLt), intervalIndicator_apply, zero_add]
    split_ifs <;> push_cast <;> ring
  linarith

private theorem addSym_spec (k c : ℕ) :
    (∀ s acc, (addSym k c s acc).length = acc.length) ∧
      (∀ s u acc, u < acc.length →
        (addSym k c s acc).getD u (0, 0) =
          ((acc.getD u (0, 0)).1 + (if s + u = k - 1 then c else 0),
            (acc.getD u (0, 0)).2 + (if s + u = 0 then c else 0))) := by
  have h := idxMap_spec (addSym k c)
    (fun t x ↦ (if t == k - 1 then x.1 + c else x.1, if t == 0 then x.2 + c else x.2))
    (addSym_nil k c) (fun s x xs ↦ by cases x; exact addSym_cons k c s _ _ xs)
  refine ⟨h.1, fun s u acc hu ↦ ?_⟩
  rw [h.2 s u acc hu]; split_ifs <;> simp_all

private theorem addSym_accDot {k c : ℕ} (hk : 2 ≤ k) (acc : List (ℕ × ℕ))
    (hlen : acc.length = k) (g : Fin k → ℝ) : accDot k (addSym k c 0 acc) g =
      accDot k acc g + (c : ℝ) * (g ⟨k - 1, by omega⟩ - g ⟨0, by omega⟩) := by
  have h1 : (∑ t : Fin k, if t.1 = k - 1 then (c : ℝ) * g t else 0) =
      (c : ℝ) * g ⟨k - 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · simp
    · intro b _ hb; simp [show b.1 ≠ k - 1 from fun h ↦ hb (Fin.ext h)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have h2 : (∑ t : Fin k, if t.1 = 0 then (c : ℝ) * g t else 0) =
      (c : ℝ) * g ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb; simp [show b.1 ≠ 0 from fun h ↦ hb (Fin.ext h)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hdiff : accDot k (addSym k c 0 acc) g - accDot k acc g =
      (c : ℝ) * (g ⟨k - 1, by omega⟩ - g ⟨0, by omega⟩) := by
    rw [mul_sub, ← h1, ← h2]
    unfold accDot; rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [(addSym_spec k c).2 0 t.1 acc (hlen ▸ t.isLt), zero_add]; split_ifs <;> push_cast <;> ring
  linarith

private theorem addBranch_go_spec (b : Branch) (c : ℕ) :
    (∀ s acc, (addBranchGo b c s acc).length = acc.length) ∧
      (∀ s u acc, u < acc.length →
        (addBranchGo b c s acc).getD u (0, 0) =
          let in1 := b.i1 ≤ s + u && s + u < b.j1
          let in2 := b.i2 ≤ s + u && s + u < b.j2
          if in1 == in2 then acc.getD u (0, 0)
          else if (in1 && b.pos) || (in2 && !b.pos) then
            ((acc.getD u (0, 0)).1 + c, (acc.getD u (0, 0)).2)
          else ((acc.getD u (0, 0)).1, (acc.getD u (0, 0)).2 + c)) :=
  idxMap_spec (addBranchGo b c)
    (fun t x ↦ let in1 := b.i1 ≤ t && t < b.j1; let in2 := b.i2 ≤ t && t < b.j2
      if in1 == in2 then x
      else if (in1 && b.pos) || (in2 && !b.pos) then (x.1 + c, x.2) else (x.1, x.2 + c))
    (addBranch_go_nil b c) (fun s x xs ↦ by cases x; exact addBranch_go_cons b c s _ _ xs)

private theorem addBranch_length (b : Branch) (c : ℕ) (acc : List (ℕ × ℕ)) :
    (addBranch b c acc).length = acc.length := by
  rw [addBranch_def]; exact (addBranch_go_spec b c).1 0 acc

private theorem addBranch_accDot {k c : ℕ} (b : Branch) (acc : List (ℕ × ℕ))
    (hlen : acc.length = k) (g : Fin k → ℝ) : accDot k (addBranch b c acc) g =
      accDot k acc g + (c : ℝ) * ((if b.pos then (1 : ℝ) else -1) *
        ∑ t : Fin k, ((intervalIndicator k b.i1 b.j1 t : ℝ) -
          (intervalIndicator k b.i2 b.j2 t : ℝ)) * g t) := by
  have hdiff : accDot k (addBranch b c acc) g - accDot k acc g =
      (c : ℝ) * ((if b.pos then (1 : ℝ) else -1) *
        ∑ t : Fin k, ((intervalIndicator k b.i1 b.j1 t : ℝ) -
          (intervalIndicator k b.i2 b.j2 t : ℝ)) * g t) := by
    unfold accDot; rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [addBranch_def, (addBranch_go_spec b c).2 0 t.1 acc (hlen ▸ t.isLt), zero_add,
      intervalIndicator_apply, intervalIndicator_apply]
    by_cases h1a : b.i1 ≤ t.1 <;> by_cases h1b : t.1 < b.j1 <;>
      by_cases h2a : b.i2 ≤ t.1 <;> by_cases h2b : t.1 < b.j2 <;>
      cases hpos : b.pos <;> simp [h1a, h1b, h2a, h2b] <;> ring
  linarith

private theorem addPack_length (c : ℕ) (acc : List (ℕ × ℕ)) (ivs : List (ℕ × ℕ)) :
    (addPack c acc ivs).length = acc.length := by
  induction ivs generalizing acc with
  | nil => simp [addPack_nil]
  | cons p rest ih => cases p with | mk i j => rw [addPack_cons, ih, (addRange_spec i j c).1]

private theorem addPack_accDot {k c : ℕ} (acc : List (ℕ × ℕ)) (hlen : acc.length = k)
    (ivs : List (ℕ × ℕ)) (g : Fin k → ℝ) : accDot k (addPack c acc ivs) g =
      accDot k acc g + (c : ℝ) *
        (ivs.map fun p ↦ ∑ t : Fin k, (intervalIndicator k p.1 p.2 t : ℝ) * g t).sum := by
  induction ivs generalizing acc with
  | nil => simp [addPack_nil]
  | cons p rest ih =>
    cases p with
    | mk i j =>
      rw [addPack_cons, ih (addRange i j c 0 acc) (by rw [(addRange_spec i j c).1, hlen]),
        addRange_accDot acc hlen g]
      simp only [List.map_cons, List.sum_cons]; ring

private theorem accDot_replicate_zero (k : ℕ) (g : Fin k → ℝ) :
    accDot k (List.replicate k (0, 0)) g = 0 := by
  unfold accDot
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hget : (List.replicate k (0, 0)).getD t.1 (0, 0) = (0, 0) := by
    rw [list_getD_eq_getElem_of_lt _ _ (by simp [t.isLt])]; simp
  rw [hget]; simp

private theorem rowDot_map_sub {k : ℕ} (acc : List (ℕ × ℕ)) (hlen : acc.length = k)
    (g : Fin k → ℝ) :
    rowDot k (acc.map fun (p, q) ↦ (p : ℤ) - (q : ℤ)) g = accDot k acc g := by
  unfold rowDot accDot
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hs : s.1 < acc.length := hlen ▸ s.isLt
  rw [list_getD_eq_getElem_of_lt _ (0 : ℤ) (by simpa using hs),
    list_getD_eq_getElem_of_lt _ (0, 0) hs, List.getElem_map]
  simp

private theorem getRel?_eq_some_iff {α : Type} (i : ℕ) (xs : List α) (x : α) :
    getRel? i xs = some x ↔ ∃ h : i < xs.length, xs[i] = x := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [getRel?_nil]
    | cons y ys => simp [getRel?_zero]
  | succ i ih =>
    cases xs with
    | nil => simp [getRel?_nil]
    | cons y ys =>
      rw [getRel?_succ, ih]
      exact ⟨fun ⟨h, h'⟩ ↦ ⟨Nat.succ_lt_succ h, h'⟩,
        fun ⟨h, h'⟩ ↦ ⟨Nat.lt_of_succ_lt_succ h, h'⟩⟩

private theorem mem_of_getRel? {α : Type} {i : ℕ} {xs : List α} {x : α}
    (h : getRel? i xs = some x) : x ∈ xs := by
  obtain ⟨hi, rfl⟩ := (getRel?_eq_some_iff i xs x).mp h
  exact List.getElem_mem hi

private theorem exists_getRel?_of_lt {α : Type} {i : ℕ} {xs : List α} (hi : i < xs.length) :
    getRel? i xs = some xs[i] :=
  (getRel?_eq_some_iff i xs xs[i]).mpr ⟨hi, rfl⟩

/-- Linearity of `stepRow` with respect to `accDot`, `rowToIntVec`, and `rowRhs`. -/
theorem stepRow_accDot {n k : ℕ} {brs : List Branch} {acc acc' : List (ℕ × ℕ)}
    {rhs rhs' : ℕ} {rk : RowKind} {c : ℕ} (hlen : acc.length = k)
    (hstep : stepRow n k brs acc rhs rk c = some (acc', rhs')) :
    acc'.length = k ∧
      ∃ v b, rowToIntVec n k brs rk = some v ∧ rowRhs n k brs rk = some b ∧
        v.length = k ∧ rhs' = rhs + c * b ∧
        ∀ g : Fin k → ℝ, accDot k acc' g = accDot k acc g + (c : ℝ) * rowDot k v g := by
  cases rk with
  | u t =>
    rw [stepRow_u] at hstep
    split_ifs at hstep with ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    let acc1 := addU t 1 (List.replicate k (0, 0))
    let v := acc1.map fun (p, q) ↦ (p : ℤ) - (q : ℤ)
    refine ⟨by rw [addU_length, hlen], v, 1, by simp [v, acc1, rowToIntVec_def, stepRow_u, ht],
      by simp [rowRhs_def, stepRow_u, ht], by simp [v, acc1, addU_length], by ring, fun g ↦ ?_⟩
    rw [addU_accDot ht acc hlen g,
      rowDot_map_sub acc1 (by simp [acc1, addU_length]) g,
      addU_accDot ht _ (List.length_replicate) g, accDot_replicate_zero, zero_add,
      Nat.cast_one, one_mul]
  | s i j =>
    rw [stepRow_s] at hstep
    dsimp only at hstep
    split_ifs at hstep with hcond
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    let acc1 := addRange i j 1 0 (List.replicate k (0, 0))
    let v := acc1.map fun (p, q) ↦ (p : ℤ) - (q : ℤ)
    have hcond' : ((i < j ∧ j < n) ∧ 2 ≤ j - i) ∧ j - i + 1 < n := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; omega
    refine ⟨by rw [(addRange_spec i j c).1, hlen], v, subBound (j - i + 1), ?_, ?_,
      by simp [v, acc1, (addRange_spec i j 1).1], rfl, fun g ↦ ?_⟩
    · rw [rowToIntVec_def, stepRow_s]; dsimp only; simp [v, acc1, hcond']
    · rw [rowRhs_def, stepRow_s]; dsimp only; simp [hcond']
    · rw [addRange_accDot acc hlen g,
        rowDot_map_sub acc1 (by simp [acc1, (addRange_spec i j 1).1]) g,
        addRange_accDot _ (List.length_replicate) g, accDot_replicate_zero, zero_add,
        Nat.cast_one, one_mul]
  | sym =>
    rw [stepRow_sym] at hstep
    split_ifs at hstep with hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    let acc1 := addSym k 1 0 (List.replicate k (0, 0))
    let v := acc1.map fun (p, q) ↦ (p : ℤ) - (q : ℤ)
    refine ⟨by rw [(addSym_spec k c).1, hlen], v, 1,
      by simp [v, acc1, rowToIntVec_def, stepRow_sym, hk],
      by simp [rowRhs_def, stepRow_sym, hk], by simp [v, acc1, (addSym_spec k 1).1],
      by ring, fun g ↦ ?_⟩
    rw [addSym_accDot hk acc hlen g,
      rowDot_map_sub acc1 (by simp [acc1, (addSym_spec k 1).1]) g,
      addSym_accDot hk _ (List.length_replicate) g, accDot_replicate_zero, zero_add,
      Nat.cast_one, one_mul]
  | pack ivs =>
    rw [stepRow_pack] at hstep
    dsimp only at hstep
    split_ifs at hstep with hsrt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
    let acc1 := addPack 1 (List.replicate k (0, 0)) ivs
    let v := acc1.map fun (p, q) ↦ (p : ℤ) - (q : ℤ)
    refine ⟨by rw [addPack_length, hlen], v, ivs.length * (ivs.length + 1) / 2,
      by simp [v, acc1, rowToIntVec_def, stepRow_pack, hsrt],
      by simp [rowRhs_def, stepRow_pack, hsrt], by simp [v, acc1, addPack_length],
      rfl, fun g ↦ ?_⟩
    rw [addPack_accDot acc hlen ivs g,
      rowDot_map_sub acc1 (by simp [acc1, addPack_length]) g,
      addPack_accDot _ (List.length_replicate) ivs g, accDot_replicate_zero, zero_add,
      Nat.cast_one, one_mul]
  | br idx =>
    rw [stepRow_br] at hstep
    cases hget : getRel? idx brs with
    | none => simp [hget] at hstep
    | some b =>
      rw [hget] at hstep
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hstep)
      let acc1 := addBranch b 1 (List.replicate k (0, 0))
      let v := acc1.map fun (p, q) ↦ (p : ℤ) - (q : ℤ)
      refine ⟨by rw [addBranch_length, hlen], v, 1,
        by simp [v, acc1, rowToIntVec_def, stepRow_br, hget],
        by simp [rowRhs_def, stepRow_br, hget], by simp [v, acc1, addBranch_length],
        by ring, fun g ↦ ?_⟩
      rw [addBranch_accDot b acc hlen g,
        rowDot_map_sub acc1 (by simp [acc1, addBranch_length]) g,
        addBranch_accDot b _ (List.length_replicate) g, accDot_replicate_zero, zero_add,
        Nat.cast_one, one_mul]

private theorem mem_checkSortedIvs {n : ℕ} {ivs : List (ℕ × ℕ)}
    (hsrt : checkSortedIvs n ivs = true) : ∀ p ∈ ivs, p.1 < p.2 ∧ p.2 < n := by
  induction ivs with
  | nil => intro p hp; simp at hp
  | cons p rest ih =>
    cases p; cases rest with
    | nil =>
      rw [checkSortedIvs_singleton] at hsrt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsrt
      intro q hq; obtain rfl := List.mem_singleton.mp hq; exact hsrt
    | cons q rest' =>
      cases q; rw [checkSortedIvs_cons₂] at hsrt
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hsrt
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨hsrt.1.1.1, hsrt.1.1.2⟩
      · exact ih hsrt.2 x hx'

private theorem pairwise_checkSortedIvs {n : ℕ} {ivs : List (ℕ × ℕ)}
    (hsrt : checkSortedIvs n ivs = true) :
    ivs.Pairwise (fun a b : ℕ × ℕ ↦ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) := by
  let R : ℕ × ℕ → ℕ × ℕ → Prop := fun a b ↦ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)
  have htrans : ∀ a b c, R a b → R b c → R a c := by
    intro a b c hab hbc
    rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨h1.trans h3, h2.trans h4⟩
  induction ivs with
  | nil => exact List.Pairwise.nil
  | cons p rest ih =>
    cases p; cases rest with
    | nil => exact List.pairwise_singleton R _
    | cons q rest' =>
      cases q; rw [checkSortedIvs_cons₂] at hsrt
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hsrt
      have hpw := ih hsrt.2
      refine List.Pairwise.cons (fun x hx ↦ ?_) hpw
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hsrt.1.2
      · exact htrans _ _ _ hsrt.1.2 ((List.pairwise_cons.mp hpw).1 x hx')

private theorem list_sum_diffs_eq_fin_sum {n : ℕ} (r : RealSeparatedRuler n)
    (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, p.1 < p.2 ∧ p.2 < n) :
    (l.map fun p ↦ ∑ t : Fin (n - 1),
      (intervalIndicator (n - 1) p.1 p.2 t : ℝ) * r.gaps t).sum =
      ∑ idx : Fin l.length,
        (r.marks ⟨(l[idx]).2, (hl l[idx] (List.getElem_mem idx.isLt)).2⟩ -
          r.marks ⟨(l[idx]).1, by
            have h := hl l[idx] (List.getElem_mem idx.isLt); omega⟩) := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    cases p with
    | mk i j =>
      have hp : i < j ∧ j < n := hl (i, j) (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.1 < q.2 ∧ q.2 < n :=
        fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
      rw [ih hrest]
      congr 1
      exact r.sum_indicator_gaps_eq_diff
        (show (⟨i, by omega⟩ : Fin n) ≤ ⟨j, hp.2⟩ from hi_le_of_lt hp.1)
where
  hi_le_of_lt {i j : ℕ} (h : i < j) : i ≤ j := h.le

/-- Soundness of a single valid row `(rowToIntVec, rowRhs)` on a `RealSeparatedRuler n`. -/
theorem row_sound {n : ℕ} (r : RealSeparatedRuler n) (hValid : ValidSubBounds n)
    (brs : List Branch) (hbrs : ∀ b ∈ brs, branchHolds n r.gaps b)
    (hsym : ∀ hn : 3 ≤ n, 1 ≤ r.gaps ⟨n - 2, by omega⟩ - r.gaps ⟨0, by omega⟩)
    {rk : RowKind} {v : List ℤ} {b : ℕ}
    (hv : rowToIntVec n (n - 1) brs rk = some v)
    (hb : rowRhs n (n - 1) brs rk = some b) :
    (b : ℝ) ≤ rowDot (n - 1) v r.gaps := by
  rw [rowToIntVec_def] at hv
  rw [rowRhs_def] at hb
  cases rk with
  | u t =>
    rw [stepRow_u] at hv hb; split_ifs at hv hb with ht
    simp only [zero_add] at hb
    obtain rfl := Option.some.inj hv; obtain rfl := Option.some.inj hb
    rw [rowDot_map_sub _ (by simp [addU_length]) r.gaps,
      addU_accDot ht _ List.length_replicate r.gaps, accDot_replicate_zero,
      Nat.cast_one, one_mul, zero_add]
    exact r.one_le_gaps ⟨t, ht⟩
  | s i j =>
    rw [stepRow_s] at hv hb; dsimp only at hv hb; split_ifs at hv hb with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨hij, hjn⟩, hm3⟩, hmn⟩ := hcond
    simp only [zero_add, one_mul] at hb
    obtain rfl := Option.some.inj hv; obtain rfl := Option.some.inj hb
    rw [rowDot_map_sub _ (by simp [(addRange_spec i j 1).1]) r.gaps,
      addRange_accDot _ List.length_replicate r.gaps, accDot_replicate_zero,
      Nat.cast_one, one_mul, zero_add]
    have hsub := hValid (j - i + 1) hm3 hmn
    have hdiff := r.realGolombNum_subruler_le
      (show (⟨i, by omega⟩ : Fin n) ≤ ⟨j, hjn⟩ from hij.le)
    rw [← r.sum_indicator_gaps_eq_diff
      (show (⟨i, by omega⟩ : Fin n) ≤ ⟨j, hjn⟩ from hij.le)] at hdiff
    exact le_trans hsub hdiff
  | sym =>
    rw [stepRow_sym] at hv hb; split_ifs at hv hb with hk
    simp only [zero_add] at hb
    obtain rfl := Option.some.inj hv; obtain rfl := Option.some.inj hb
    rw [rowDot_map_sub _ (by simp [(addSym_spec (n - 1) 1).1]) r.gaps,
      addSym_accDot hk _ List.length_replicate r.gaps, accDot_replicate_zero,
      Nat.cast_one, one_mul, zero_add]
    have h1 : (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [h1]; exact hsym (by omega)
  | pack ivs =>
    rw [stepRow_pack] at hv hb; dsimp only at hv hb; split_ifs at hv hb with hsrt
    simp only [zero_add, one_mul] at hb
    obtain rfl := Option.some.inj hv; obtain rfl := Option.some.inj hb
    rw [rowDot_map_sub _ (by simp [addPack_length]) r.gaps,
      addPack_accDot _ List.length_replicate ivs r.gaps, accDot_replicate_zero,
      Nat.cast_one, one_mul, zero_add]
    have hmem := mem_checkSortedIvs hsrt
    have hpw := pairwise_checkSortedIvs hsrt
    let f : Fin ivs.length → Fin n × Fin n := fun idx ↦
      let p := ivs[idx]
      (⟨p.1, by have := hmem p (List.getElem_mem idx.isLt); omega⟩,
        ⟨p.2, (hmem p (List.getElem_mem idx.isLt)).2⟩)
    have hlex : ∀ idx₁ idx₂ : Fin ivs.length, idx₁ < idx₂ → f idx₁ ≠ f idx₂ := by
      intro idx₁ idx₂ hlt heq
      have hrel := (List.pairwise_iff_getElem.mp hpw) idx₁.1 idx₂.1 idx₁.isLt idx₂.isLt hlt
      have h1 := congrArg (fun x : Fin n × Fin n ↦ x.1.1) heq
      have h2 := congrArg (fun x : Fin n × Fin n ↦ x.2.1) heq
      simp only [f, Fin.getElem_fin] at h1 h2; omega
    have hf_inj : Function.Injective f := fun idx₁ idx₂ heq ↦ by
      rcases lt_trichotomy idx₁ idx₂ with hlt | rfl | hgt
      · exact absurd heq (hlex idx₁ idx₂ hlt)
      · rfl
      · exact absurd heq.symm (hlex idx₂ idx₁ hgt)
    let S : Finset (Fin n × Fin n) := Finset.univ.image f
    have hS : ∀ p ∈ S, p.1 < p.2 := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨idx, _, rfl⟩
      exact (hmem _ (List.getElem_mem idx.isLt)).1
    have hpack := sum_distinct_diffs_ge r S hS
    have hsum_eq : ∑ p ∈ S, (r.marks p.2 - r.marks p.1) =
        (ivs.map fun p ↦ ∑ t : Fin (n - 1),
          (intervalIndicator (n - 1) p.1 p.2 t : ℝ) * r.gaps t).sum := by
      rw [Finset.sum_image (fun x _ y _ h ↦ hf_inj h)]
      exact (list_sum_diffs_eq_fin_sum r ivs hmem).symm
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, hsum_eq] at hpack
    obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self ivs.length).two_dvd
    have hm' : ((ivs.length * (ivs.length + 1) : ℕ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
    have hcast : ((ivs.length * (ivs.length + 1) / 2 : ℕ) : ℝ) =
        ((ivs.length * (ivs.length + 1) : ℕ) : ℝ) / 2 := by
      nth_rw 1 [hm]; rw [Nat.mul_div_cancel_left _ (by decide), hm']; ring
    rw [hcast]; exact hpack
  | br idx =>
    rw [stepRow_br] at hv hb
    cases hget : getRel? idx brs with
    | none => simp [hget] at hv
    | some br =>
      rw [hget] at hv hb; simp only [zero_add] at hb
      obtain rfl := Option.some.inj hv; obtain rfl := Option.some.inj hb
      rw [rowDot_map_sub _ (by simp [addBranch_length]) r.gaps,
        addBranch_accDot br _ List.length_replicate r.gaps, accDot_replicate_zero,
        Nat.cast_one, one_mul, zero_add]
      exact hbrs br (mem_of_getRel? hget)

/-! ### Leaf, Farkas, and branch-and-bound tree soundness -/

private theorem accDot_of_pair_eq {k D : ℕ} {acc : List (ℕ × ℕ)} (hlen : acc.length = k)
    (hpair : ∀ i < acc.length, (acc.getD i (0, 0)).1 = (acc.getD i (0, 0)).2 + D)
    (g : Fin k → ℝ) : accDot k acc g = (D : ℝ) * ∑ t : Fin k, g t := by
  unfold accDot; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hpair t.1 (hlen ▸ t.isLt), Nat.cast_add]; ring

private theorem accDot_of_checkAcc {k D : ℕ} {acc : List (ℕ × ℕ)} (hlen : acc.length = k)
    (hacc : checkAcc D acc = true) (g : Fin k → ℝ) :
    accDot k acc g = (D : ℝ) * ∑ t : Fin k, g t := by
  refine accDot_of_pair_eq hlen (fun i hi ↦ ?_) g
  clear hlen g
  induction acc generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases x; rw [checkAcc_cons] at hacc; simp only [Bool.and_eq_true, beq_iff_eq] at hacc
    cases i with
    | zero => simpa using hacc.1
    | succ i => simpa using ih hacc.2 i (by simp at hi; omega)

private theorem accDot_of_checkZeroAcc {k : ℕ} {acc : List (ℕ × ℕ)} (hlen : acc.length = k)
    (hacc : checkZeroAcc acc = true) (g : Fin k → ℝ) : accDot k acc g = 0 := by
  have h := accDot_of_pair_eq (D := 0) hlen (fun i hi ↦ ?_) g
  · simpa using h
  · clear hlen g
    induction acc generalizing i with
    | nil => simp at hi
    | cons x xs ih =>
      cases x; rw [checkZeroAcc_cons] at hacc; simp only [Bool.and_eq_true, beq_iff_eq] at hacc
      cases i with
      | zero => simpa using hacc.1
      | succ i => simpa using ih hacc.2 i (by simp at hi; omega)

private theorem checkLeafAux_loop_spec {n : ℕ} {strict : Bool} {T D : ℕ} {brs : List Branch}
    (r : RealSeparatedRuler n) (hValid : ValidSubBounds n)
    (hbrs : ∀ b ∈ brs, branchHolds n r.gaps b)
    (hsym : ∀ hn : 3 ≤ n, 1 ≤ r.gaps ⟨n - 2, by omega⟩ - r.gaps ⟨0, by omega⟩)
    (cert : List (RowKind × ℕ)) (acc : List (ℕ × ℕ)) (rhs : ℕ)
    (hlen : acc.length = n - 1)
    (hloop : checkLeafAuxLoop strict n (n - 1) T brs D acc rhs cert = true) :
    ∃ accEnd rhsEnd,
      accEnd.length = n - 1 ∧
      checkAcc D accEnd = true ∧
      (if strict then T * D < rhsEnd else T * D ≤ rhsEnd) ∧
      (rhsEnd : ℝ) - (rhs : ℝ) ≤ accDot (n - 1) accEnd r.gaps - accDot (n - 1) acc r.gaps ∧
      ((rhsEnd : ℝ) - (rhs : ℝ) = accDot (n - 1) accEnd r.gaps - accDot (n - 1) acc r.gaps →
        ∀ p ∈ cert, 0 < p.2 →
          ∃ v b, rowToIntVec n (n - 1) brs p.1 = some v ∧
            rowRhs n (n - 1) brs p.1 = some b ∧
            rowDot (n - 1) v r.gaps = (b : ℝ)) := by
  induction cert generalizing acc rhs with
  | nil =>
    rw [checkLeafAux_loop_nil] at hloop
    simp only [Bool.and_eq_true] at hloop
    refine ⟨acc, rhs, hlen, hloop.1, ?_, by simp, fun _ _ hp ↦ by simp at hp⟩
    cases strict <;> simpa using hloop.2
  | cons entry rest ih =>
    cases entry with
    | mk rk c =>
      rw [checkLeafAux_loop_cons] at hloop
      cases hstep : stepRow n (n - 1) brs acc rhs rk c with
      | none => simp [hstep] at hloop
      | some p =>
        cases p with
        | mk acc' rhs' =>
          rw [hstep] at hloop
          obtain ⟨hlen', v, b, hv, hb, _, hrhs', hacc⟩ := stepRow_accDot hlen hstep
          have hrow := row_sound r hValid brs hbrs hsym hv hb
          have hstep_le : (rhs' : ℝ) - (rhs : ℝ) ≤
              accDot (n - 1) acc' r.gaps - accDot (n - 1) acc r.gaps := by
            rw [hrhs', hacc r.gaps]; push_cast
            nlinarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
          obtain ⟨accEnd, rhsEnd, hlenEnd, haccEnd, hcmp, hleEnd, htightEnd⟩ :=
            ih acc' rhs' hlen' hloop
          refine ⟨accEnd, rhsEnd, hlenEnd, haccEnd, hcmp, by linarith, fun heq q hq hc ↦ ?_⟩
          have hstep_eq : (rhs' : ℝ) - (rhs : ℝ) =
              accDot (n - 1) acc' r.gaps - accDot (n - 1) acc r.gaps := by linarith
          rcases List.mem_cons.mp hq with rfl | hq_rest
          · refine ⟨v, b, hv, hb, ?_⟩
            rw [hrhs', hacc r.gaps] at hstep_eq
            have hmul0 : (c : ℝ) * (rowDot (n - 1) v r.gaps - (b : ℝ)) = 0 := by
              push_cast at hstep_eq; linarith
            rcases mul_eq_zero.mp hmul0 with hc0 | hdiff0
            · exfalso; have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
              linarith
            · linarith
          · exact htightEnd (by linarith) q hq_rest hc

/-- Soundness of `checkLeafAux`: proves `T ≤ r.length` (or `T < r.length` if `strict = true`). -/
theorem length_ge_of_checkLeafAux {n : ℕ} {strict : Bool} {T D : ℕ} {brs : List Branch}
    {cert : List (RowKind × ℕ)} (r : RealSeparatedRuler n)
    (hValid : ValidSubBounds n) (hbrs : ∀ b ∈ brs, branchHolds n r.gaps b)
    (hsym : ∀ hn : 3 ≤ n, 1 ≤ r.gaps ⟨n - 2, by omega⟩ - r.gaps ⟨0, by omega⟩)
    (hleaf : checkLeafAux strict n (n - 1) T brs D cert = true) :
    if strict then (T : ℝ) < r.length else (T : ℝ) ≤ r.length := by
  rw [checkLeafAux_def] at hleaf; split_ifs at hleaf with hD0
  have hD : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by simpa using hD0)
  obtain ⟨accEnd, rhsEnd, hlenEnd, haccEnd, hcmp, hleEnd, _⟩ :=
    checkLeafAux_loop_spec r hValid hbrs hsym cert (List.replicate (n - 1) (0, 0)) 0
      List.length_replicate hleaf
  rw [accDot_of_checkAcc hlenEnd haccEnd r.gaps, accDot_replicate_zero, r.sum_gaps_eq_length,
    Nat.cast_zero, sub_zero, sub_zero] at hleEnd
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte] at hcmp ⊢
    have hTD : (T : ℝ) * (D : ℝ) ≤ (rhsEnd : ℝ) := by exact_mod_cast hcmp
    nlinarith
  · simp only [↓reduceIte] at hcmp ⊢
    have hTD : (T : ℝ) * (D : ℝ) < (rhsEnd : ℝ) := by exact_mod_cast hcmp
    nlinarith

/-- When `strict = false` and `r.length = T`, every positive-multiplier row in a valid
`checkLeafAux` certificate is tight at `r.gaps`. -/
theorem tight_of_checkLeafAux_eq {n T D : ℕ} {brs : List Branch}
    {cert : List (RowKind × ℕ)} (r : RealSeparatedRuler n)
    (hValid : ValidSubBounds n) (hbrs : ∀ b ∈ brs, branchHolds n r.gaps b)
    (hsym : ∀ hn : 3 ≤ n, 1 ≤ r.gaps ⟨n - 2, by omega⟩ - r.gaps ⟨0, by omega⟩)
    (hleaf : checkLeafAux false n (n - 1) T brs D cert = true)
    (hreq : r.length = (T : ℝ)) :
    ∀ p ∈ cert, 0 < p.2 →
      ∃ v b, rowToIntVec n (n - 1) brs p.1 = some v ∧
        rowRhs n (n - 1) brs p.1 = some b ∧
        rowDot (n - 1) v r.gaps = (b : ℝ) := by
  rw [checkLeafAux_def] at hleaf; split_ifs at hleaf with hD0
  obtain ⟨accEnd, rhsEnd, hlenEnd, haccEnd, hcmp, hleEnd, htight⟩ :=
    checkLeafAux_loop_spec r hValid hbrs hsym cert (List.replicate (n - 1) (0, 0)) 0
      List.length_replicate hleaf
  simp only [Bool.false_eq_true, ↓reduceIte] at hcmp
  rw [accDot_of_checkAcc hlenEnd haccEnd r.gaps, accDot_replicate_zero, r.sum_gaps_eq_length,
    Nat.cast_zero, sub_zero, sub_zero, hreq] at hleEnd
  have hTD : (T : ℝ) * (D : ℝ) ≤ (rhsEnd : ℝ) := by exact_mod_cast hcmp
  have heq : (rhsEnd : ℝ) - (0 : ℕ) =
      accDot (n - 1) accEnd r.gaps - accDot (n - 1) (List.replicate (n - 1) (0, 0)) r.gaps := by
    rw [accDot_of_checkAcc hlenEnd haccEnd r.gaps, accDot_replicate_zero, r.sum_gaps_eq_length,
      Nat.cast_zero, sub_zero, sub_zero, hreq]
    linarith
  exact htight heq

private theorem checkFarkas_loop_spec {n : ℕ} {brs : List Branch}
    (r : RealSeparatedRuler n) (hValid : ValidSubBounds n)
    (hbrs : ∀ b ∈ brs, branchHolds n r.gaps b)
    (hsym : ∀ hn : 3 ≤ n, 1 ≤ r.gaps ⟨n - 2, by omega⟩ - r.gaps ⟨0, by omega⟩)
    (cert : List (RowKind × ℕ)) (acc : List (ℕ × ℕ)) (rhs : ℕ)
    (hlen : acc.length = n - 1)
    (hinv : (rhs : ℝ) ≤ accDot (n - 1) acc r.gaps)
    (hloop : checkFarkasLoop n (n - 1) brs acc rhs cert = true) : False := by
  induction cert generalizing acc rhs with
  | nil =>
    rw [checkFarkas_loop_nil] at hloop
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hloop
    rw [accDot_of_checkZeroAcc hlen hloop.1 r.gaps] at hinv
    have hrhs_pos : (0 : ℝ) < (rhs : ℝ) := by exact_mod_cast hloop.2
    linarith
  | cons entry rest ih =>
    cases entry with
    | mk rk c =>
      rw [checkFarkas_loop_cons] at hloop
      cases hstep : stepRow n (n - 1) brs acc rhs rk c with
      | none => simp [hstep] at hloop
      | some p =>
        cases p with
        | mk acc' rhs' =>
          rw [hstep] at hloop
          obtain ⟨hlen', v, b, hv, hb, _, hrhs', hacc⟩ := stepRow_accDot hlen hstep
          have hrow := row_sound r hValid brs hbrs hsym hv hb
          have hinv' : (rhs' : ℝ) ≤ accDot (n - 1) acc' r.gaps := by
            rw [hrhs', hacc r.gaps]; push_cast
            nlinarith [show (0 : ℝ) ≤ (c : ℝ) by positivity]
          exact ih acc' rhs' hlen' hinv' hloop

/-- Soundness of `checkFarkas`: no `RealSeparatedRuler` can satisfy all rows in `brs`. -/
theorem false_of_checkFarkas {n : ℕ} {brs : List Branch} {cert : List (RowKind × ℕ)}
    (r : RealSeparatedRuler n) (hValid : ValidSubBounds n)
    (hbrs : ∀ b ∈ brs, branchHolds n r.gaps b)
    (hsym : ∀ hn : 3 ≤ n, 1 ≤ r.gaps ⟨n - 2, by omega⟩ - r.gaps ⟨0, by omega⟩)
    (hfarkas : checkFarkas n (n - 1) brs cert = true) : False := by
  rw [checkFarkas_def] at hfarkas
  exact checkFarkas_loop_spec r hValid hbrs hsym cert (List.replicate (n - 1) (0, 0)) 0
    List.length_replicate (by rw [accDot_replicate_zero]; simp) hfarkas

/-- Valid branching dichotomy: every `RealSeparatedRuler n` satisfies either the `+` or `-`
branch at a `validRel` node. -/
theorem branchHolds_left_or_right {n : ℕ} (r : RealSeparatedRuler n)
    {i1 j1 i2 j2 : ℕ} (hval : validRel (n - 1) i1 j1 i2 j2 = true) :
    branchHolds n r.gaps ⟨i1, j1, i2, j2, true⟩ ∨
      branchHolds n r.gaps ⟨i1, j1, i2, j2, false⟩ := by
  rw [validRel_def] at hval
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne] at hval
  obtain ⟨⟨hi1j1, hj1⟩, h2⟩ := hval
  have hj1_lt : j1 < n := by omega
  have hi1_lt : i1 < n := by omega
  have hsum1 : ∑ t : Fin (n - 1), (intervalIndicator (n - 1) i1 j1 t : ℝ) * r.gaps t =
      r.marks ⟨j1, hj1_lt⟩ - r.marks ⟨i1, hi1_lt⟩ :=
    r.sum_indicator_gaps_eq_diff
      (show (⟨i1, hi1_lt⟩ : Fin n) ≤ ⟨j1, hj1_lt⟩ from hi1j1.le)
  rcases h2 with ⟨rfl, rfl⟩ | ⟨⟨hi2j2, hj2⟩, hne⟩
  · left; unfold branchHolds; simp only [↓reduceIte, one_mul]
    have heq : (∑ t : Fin (n - 1), ((intervalIndicator (n - 1) i1 j1 t : ℝ) -
          (intervalIndicator (n - 1) 0 0 t : ℝ)) * r.gaps t) =
        r.marks ⟨j1, hj1_lt⟩ - r.marks ⟨i1, hi1_lt⟩ := by
      rw [← hsum1]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [show intervalIndicator (n - 1) 0 0 t = 0 by rw [intervalIndicator_apply]; simp]
      simp
    rw [heq]; exact r.diff_ge_one ⟨i1, hi1_lt⟩ ⟨j1, hj1_lt⟩ hi1j1
  · have hj2_lt : j2 < n := by omega
    have hi2_lt : i2 < n := by omega
    have hsum2 : ∑ t : Fin (n - 1), (intervalIndicator (n - 1) i2 j2 t : ℝ) * r.gaps t =
        r.marks ⟨j2, hj2_lt⟩ - r.marks ⟨i2, hi2_lt⟩ :=
      r.sum_indicator_gaps_eq_diff
        (show (⟨i2, hi2_lt⟩ : Fin n) ≤ ⟨j2, hj2_lt⟩ from hi2j2.le)
    have hne_pair : ((⟨i1, hi1_lt⟩ : Fin n), (⟨j1, hj1_lt⟩ : Fin n)) ≠
        (⟨i2, hi2_lt⟩, ⟨j2, hj2_lt⟩) := by
      intro heq; have hmk := Prod.mk.inj heq
      have h1 : i1 = i2 := by simpa using congrArg Fin.val hmk.1
      have h2 : j1 = j2 := by simpa using congrArg Fin.val hmk.2
      rcases hne with h | h <;> exact h (by assumption)
    have hsep := r.diff_sep ⟨i1, hi1_lt⟩ ⟨j1, hj1_lt⟩ ⟨i2, hi2_lt⟩ ⟨j2, hj2_lt⟩
      hi1j1 hi2j2 hne_pair
    have heq : (∑ t : Fin (n - 1), ((intervalIndicator (n - 1) i1 j1 t : ℝ) -
          (intervalIndicator (n - 1) i2 j2 t : ℝ)) * r.gaps t) =
        (r.marks ⟨j1, hj1_lt⟩ - r.marks ⟨i1, hi1_lt⟩) -
          (r.marks ⟨j2, hj2_lt⟩ - r.marks ⟨i2, hi2_lt⟩) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, hsum1, hsum2]
    rcases le_or_gt 0 ((r.marks ⟨j1, hj1_lt⟩ - r.marks ⟨i1, hi1_lt⟩) -
        (r.marks ⟨j2, hj2_lt⟩ - r.marks ⟨i2, hi2_lt⟩)) with hpos | hneg
    · left; unfold branchHolds; simp only [↓reduceIte, one_mul, heq]
      rwa [abs_of_nonneg hpos] at hsep
    · right; unfold branchHolds; simp only [Bool.false_eq_true, ↓reduceIte, heq]
      rw [abs_of_neg hneg] at hsep; linarith

private theorem length_ge_of_checkTree_aux {n T : ℕ} (tree : BnBTree)
    (brs : List Branch) (hValid : ValidSubBounds n)
    (htree : checkTree n (n - 1) T brs tree = true)
    (r : RealSeparatedRuler n) (hbrs : ∀ b ∈ brs, branchHolds n r.gaps b)
    (hsym : ∀ hn : 3 ≤ n, 1 ≤ r.gaps ⟨n - 2, by omega⟩ - r.gaps ⟨0, by omega⟩) :
    (T : ℝ) ≤ r.length := by
  induction tree generalizing brs with
  | leaf D cert =>
    rw [checkTree_leaf, checkLeaf_def] at htree
    simpa using length_ge_of_checkLeafAux r hValid hbrs hsym htree
  | node i1 j1 i2 j2 l rt ihl ihr =>
    rw [checkTree_node_def] at htree
    simp only [Bool.and_eq_true] at htree
    rcases branchHolds_left_or_right r htree.1.1 with hL | hR
    · refine ihl (⟨i1, j1, i2, j2, true⟩ :: brs) htree.1.2 fun b hb ↦ ?_
      rcases List.mem_cons.mp hb with rfl | hb' <;> [exact hL; exact hbrs b hb']
    · refine ihr (⟨i1, j1, i2, j2, false⟩ :: brs) htree.2 fun b hb ↦ ?_
      rcases List.mem_cons.mp hb with rfl | hb' <;> [exact hR; exact hbrs b hb']

/-- Lower bound for every symmetry-reduced `RealSeparatedRuler n` from a verified `BnBTree`. -/
theorem realSeparatedRuler_length_ge_of_checkTree {n T : ℕ} {tree : BnBTree}
    (hn : 3 ≤ n) (hValid : ValidSubBounds n)
    (htree : checkTree n (n - 1) T [] tree = true)
    (r : RealSeparatedRuler n)
    (hsym : 1 ≤ r.gaps ⟨n - 2, by omega⟩ - r.gaps ⟨0, by omega⟩) :
    (T : ℝ) ≤ r.length :=
  length_ge_of_checkTree_aux tree [] hValid htree r (fun _ hb ↦ by simp at hb) (fun _ ↦ hsym)

/-- Certified lower bound `(T : ℝ) ≤ realGolombNum n` from `checkTree`. -/
theorem realGolombNum_ge_of_checkTree {n T : ℕ} {tree : BnBTree}
    (hn : 3 ≤ n) (hValid : ValidSubBounds n)
    (htree : checkTree n (n - 1) T [] tree = true) :
    (T : ℝ) ≤ realGolombNum n :=
  realGolombNum_ge_of_forall_gap_ge hn fun r hsym ↦
    realSeparatedRuler_length_ge_of_checkTree hn hValid htree r hsym

/-! ### Uniqueness leaf and uniqueness tree soundness -/

private theorem rowDot_gapVecOfList_eq_dotIntNat (k : ℕ) (v : List ℤ) (gStar : List ℕ)
    (hv : v.length = k) (hg : gStar.length = k) :
    rowDot k v (gapVecOfList k gStar) = (dotIntNat v gStar : ℝ) := by
  induction k generalizing v gStar with
  | zero =>
    obtain rfl : v = [] := List.length_eq_zero_iff.mp hv
    obtain rfl : gStar = [] := List.length_eq_zero_iff.mp hg
    simp [rowDot, dotIntNat_nil_left]
  | succ k ih =>
    cases v with
    | nil => simp at hv
    | cons a as =>
      cases gStar with
      | nil => simp at hg
      | cons g gs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hv hg
        unfold rowDot gapVecOfList
        rw [Fin.sum_univ_succ, dotIntNat_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        congr 1
        exact ih as gs hv hg

private theorem checkTightPos_spec {n k : ℕ} {brs : List Branch} {gStar : List ℕ}
    (hg : gStar.length = k) (cert : List (RowKind × ℕ))
    (htight : checkTightPos n k brs gStar cert = true) :
    ∀ p ∈ cert, 0 < p.2 ∧
      ∃ v b, rowToIntVec n k brs p.1 = some v ∧ rowRhs n k brs p.1 = some b ∧
        v.length = k ∧ rowDot k v (gapVecOfList k gStar) = (b : ℝ) := by
  induction cert with
  | nil => intro p hp; simp at hp
  | cons entry rest ih =>
    cases entry with
    | mk rk c =>
      rw [checkTightPos_cons] at htight
      split_ifs at htight with hc
      cases hv : rowToIntVec n k brs rk with
      | none => simp [hv] at htight
      | some v =>
        cases hb : rowRhs n k brs rk with
        | none => simp [hv, hb] at htight
        | some b =>
          simp only [hv, hb, Bool.and_eq_true, beq_iff_eq] at htight
          have hvlen : v.length = k := by
            rw [rowToIntVec_def] at hv
            cases hstep : stepRow n k brs (List.replicate k (0, 0)) 0 rk 1 with
            | none => simp [hstep] at hv
            | some p =>
              cases p with
              | mk acc' rhs' =>
                rw [hstep] at hv
                have hlen := (stepRow_accDot (k := k) List.length_replicate hstep).1
                rw [← Option.some.inj hv, List.length_map, hlen]
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq_rest
          · refine ⟨hc, v, b, hv, hb, hvlen, ?_⟩
            rw [rowDot_gapVecOfList_eq_dotIntNat k v gStar hvlen hg]
            exact_mod_cast htight.1
          · exact ih htight.2 q hq_rest

private theorem foldl_congr_mem {α β : Type} (l : List α) (f g : β → α → β) (init : β)
    (h : ∀ acc x, x ∈ l → f acc x = g acc x) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h init x (List.mem_cons_self ..)]
    exact ih _ fun acc y hy ↦ h acc y (List.mem_cons_of_mem _ hy)

private theorem list_foldl_add_eq_sum {α : Type} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f x)]; ring

private theorem sum_range_eq_fin_sum (k : ℕ) (f : ℕ → ℤ) :
    ((List.range k).map f).sum = ∑ j : Fin k, f j.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Fin.sum_univ_castSucc]
    simp

private theorem eq_zero_of_checkInvProduct {k invDen : ℕ} (hden : 0 < invDen)
    {invMat matM : List (List ℤ)} (hmatM_len : matM.length = k)
    (hmatM_rows : ∀ j : Fin k, (matM.getD j.1 []).length = k)
    (hinv : checkInvProduct k (invDen : ℤ) invMat matM = true)
    (d : Fin k → ℝ) (hd : ∀ j : Fin k, rowDot k (matM.getD j.1 []) d = 0) :
    ∀ i : Fin k, d i = 0 := by
  rw [checkInvProduct_def] at hinv
  simp only [List.all_eq_true, List.mem_range] at hinv
  intro i
  have hi := hinv i.1 i.isLt
  cases hrow : getRel? i.1 invMat with
  | none => simp [hrow] at hi
  | some invRow =>
    rw [hrow] at hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hi
    obtain ⟨hinvRow_len, hcols⟩ := hi
    simp only [List.all_eq_true, List.mem_range] at hcols
    have hprod : ∀ t : Fin k,
        ∑ j : Fin k, ((invRow.getD j.1 0 : ℤ) : ℝ) *
          (((matM.getD j.1 []).getD t.1 0 : ℤ) : ℝ) =
        if i = t then (invDen : ℝ) else 0 := by
      intro t
      have hct := hcols t.1 t.isLt
      have hfold : (List.range k).foldl (fun acc j ↦
            match getRel? j invRow, getRel? j matM with
            | some a, some mRow => match getRel? t.1 mRow with
              | some b => acc + a * b | none => acc
            | _, _ => acc) 0 =
          (List.range k).foldl (fun acc j ↦
            acc + invRow.getD j 0 * (matM.getD j []).getD t.1 0) 0 := by
        refine foldl_congr_mem _ _ _ 0 fun acc j hj ↦ ?_
        have hj_lt : j < k := List.mem_range.mp hj
        have h1 : getRel? j invRow = some (invRow.getD j 0) := by
          rw [list_getD_eq_getElem_of_lt _ _ (hinvRow_len ▸ hj_lt)]
          exact exists_getRel?_of_lt (hinvRow_len ▸ hj_lt)
        have h2 : getRel? j matM = some (matM.getD j []) := by
          rw [list_getD_eq_getElem_of_lt _ _ (hmatM_len ▸ hj_lt)]
          exact exists_getRel?_of_lt (hmatM_len ▸ hj_lt)
        have hlen_j : t.1 < (matM.getD j []).length := by
          rw [hmatM_rows ⟨j, hj_lt⟩]; exact t.isLt
        have h3 : getRel? t.1 (matM.getD j []) = some ((matM.getD j []).getD t.1 0) := by
          rw [list_getD_eq_getElem_of_lt _ _ hlen_j]; exact exists_getRel?_of_lt hlen_j
        rw [h1, h2]; dsimp only; rw [h3]
      rw [hfold, list_foldl_add_eq_sum, zero_add, sum_range_eq_fin_sum, beq_iff_eq] at hct
      have hcast : (∑ j : Fin k, ((invRow.getD j.1 0 : ℤ) : ℝ) *
            (((matM.getD j.1 []).getD t.1 0 : ℤ) : ℝ)) =
          ((∑ j : Fin k, invRow.getD j.1 0 * (matM.getD j.1 []).getD t.1 0 : ℤ) : ℝ) := by
        push_cast; rfl
      rw [hcast, hct]
      by_cases hit : i = t
      · subst hit; simp
      · simp [hit, Fin.val_ne_of_ne hit]
    have hsum_zero : ∑ j : Fin k, (invRow.getD j.1 0 : ℝ) * rowDot k (matM.getD j.1 []) d = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hd j, mul_zero]
    have hswap : (∑ j : Fin k, (invRow.getD j.1 0 : ℝ) * rowDot k (matM.getD j.1 []) d) =
        ∑ t : Fin k, (∑ j : Fin k, ((invRow.getD j.1 0 : ℤ) : ℝ) *
          (((matM.getD j.1 []).getD t.1 0 : ℤ) : ℝ)) * d t := by
      unfold rowDot; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap] at hsum_zero
    have hdiag : (∑ t : Fin k, (if i = t then (invDen : ℝ) else 0) * d t) =
        (invDen : ℝ) * d i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro t _ hti; simp [hti.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hsum_eq : (invDen : ℝ) * d i = 0 := by
      calc (invDen : ℝ) * d i
          = ∑ t : Fin k, (if i = t then (invDen : ℝ) else 0) * d t := hdiag.symm
        _ = ∑ t : Fin k, (∑ j : Fin k, ((invRow.getD j.1 0 : ℤ) : ℝ) *
              (((matM.getD j.1 []).getD t.1 0 : ℤ) : ℝ)) * d t :=
            Finset.sum_congr rfl fun t _ ↦ by rw [hprod t]
        _ = 0 := hsum_zero
    rcases mul_eq_zero.mp hsum_eq with hden0 | hdi0
    · exfalso; have hden_pos : (0 : ℝ) < (invDen : ℝ) := by exact_mod_cast hden
      linarith
    · exact hdi0

private theorem mapM_getElem_eq {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (d : β) (hm : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ (i : ℕ) (hi : i < xs.length),
      f xs[i] = some (ys.getD i d) := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure, Option.some.injEq] at hm
    subst hm; exact ⟨rfl, fun i hi ↦ by simp at hi⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at hm
    cases hx : f x with
    | none => simp [hx] at hm
    | some y =>
      simp only [hx, bind, Option.bind_some] at hm
      cases hxs : xs.mapM f with
      | none => simp [hxs] at hm
      | some ys' =>
        rw [hxs] at hm; change some (y :: ys') = some ys at hm
        obtain rfl := Option.some.inj hm
        obtain ⟨hlen, hget⟩ := ih hxs
        refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
        cases i with
        | zero => simp [hx]
        | succ i =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
          simpa using hget i hi

/-- Soundness of a uniqueness leaf `checkUniqLeaf`: forces `r.length = G`, `gStar ∈ goals`, and
exact gap equality `r.gaps = gapVecOfList (n - 1) gStar`. -/
theorem uniqLeaf_sound {n G : ℕ} {goals : List (List ℕ)} {brs : List Branch}
    {gStar : List ℕ} {D : ℕ} {subCert extraCert : List (RowKind × ℕ)}
    {invMat : List (List ℤ)} {invDen : ℕ}
    (r : RealSeparatedRuler n) (hr_le : r.length ≤ (G : ℝ))
    (hValid : ValidSubBounds n) (hbrs : ∀ b ∈ brs, branchHolds n r.gaps b)
    (hsym : ∀ hn : 3 ≤ n, 1 ≤ r.gaps ⟨n - 2, by omega⟩ - r.gaps ⟨0, by omega⟩)
    (hleaf : checkUniqLeaf n (n - 1) G goals brs gStar D subCert extraCert invMat invDen = true) :
    r.length = (G : ℝ) ∧ gStar ∈ goals ∧
      ∀ t : Fin (n - 1), r.gaps t = (gStar.getD t.1 0 : ℝ) := by
  rw [checkUniqLeaf_def] at hleaf
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.elem_eq_mem] at hleaf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hgStar_len, hgStar_mem⟩, _⟩, hinvDen⟩, hsub_len⟩, _⟩,
      htightSub⟩, _⟩, hleafAux⟩, hinv⟩ := hleaf
  have hr_ge : (G : ℝ) ≤ r.length := by
    simpa using length_ge_of_checkLeafAux r hValid hbrs hsym hleafAux
  have hr_eq : r.length = (G : ℝ) := le_antisymm hr_le hr_ge
  have htight_r := tight_of_checkLeafAux_eq r hValid hbrs hsym hleafAux hr_eq
  have htight_g := checkTightPos_spec hgStar_len subCert htightSub
  cases hmap : subCert.mapM (fun (rk, _) ↦ rowToIntVec n (n - 1) brs rk) with
  | none => simp [hmap] at hinv
  | some matM =>
    rw [hmap] at hinv
    obtain ⟨hmatM_len, hmatM_get⟩ := mapM_getElem_eq ([] : List ℤ) hmap
    have hrow_spec : ∀ j : Fin (n - 1), ∃ v b, matM.getD j.1 [] = v ∧ v.length = n - 1 ∧
        rowDot (n - 1) v r.gaps = (b : ℝ) ∧
        rowDot (n - 1) v (gapVecOfList (n - 1) gStar) = (b : ℝ) := by
      intro j
      have hj_sub : j.1 < subCert.length := by omega
      have hj_mem : subCert[j.1] ∈ subCert := List.getElem_mem hj_sub
      obtain ⟨hc_pos, v, b, hv, hb, hvlen, hdot_g⟩ := htight_g subCert[j.1] hj_mem
      obtain ⟨v', b', hv', hb', hdot_r⟩ :=
        htight_r subCert[j.1] (List.mem_append_left extraCert hj_mem) hc_pos
      have hv_eq : v' = v := Option.some.inj (hv'.symm.trans hv)
      have hb_eq : b' = b := Option.some.inj (hb'.symm.trans hb)
      have hmat_j := hmatM_get j.1 hj_sub
      dsimp only at hmat_j; rw [hv] at hmat_j
      exact ⟨v, b, (Option.some.inj hmat_j).symm, hvlen, hv_eq ▸ hb_eq ▸ hdot_r, hdot_g⟩
    have hrow_diff : ∀ j : Fin (n - 1),
        rowDot (n - 1) (matM.getD j.1 []) (fun t ↦ r.gaps t - (gStar.getD t.1 0 : ℝ)) = 0 := by
      intro j; obtain ⟨v, b, hmj, _, hdot_r, hdot_g⟩ := hrow_spec j
      rw [hmj]; unfold rowDot; simp_rw [mul_sub, Finset.sum_sub_distrib]
      change rowDot (n - 1) v r.gaps - rowDot (n - 1) v (gapVecOfList (n - 1) gStar) = 0
      rw [hdot_r, hdot_g, sub_self]
    have hmatM_rows : ∀ j : Fin (n - 1), (matM.getD j.1 []).length = n - 1 := fun j ↦ by
      obtain ⟨v, _, hmj, hvlen, _, _⟩ := hrow_spec j; rw [hmj, hvlen]
    have hd0 := eq_zero_of_checkInvProduct hinvDen (hmatM_len.trans hsub_len) hmatM_rows hinv
      (fun t ↦ r.gaps t - (gStar.getD t.1 0 : ℝ)) hrow_diff
    refine ⟨hr_eq, hgStar_mem, fun t ↦ ?_⟩; linarith [hd0 t]

private theorem eq_or_mirror_of_checkUniqTree_aux {n G : ℕ} {goals : List (List ℕ)}
    (tree : UniqTree) (brs : List Branch) (hValid : ValidSubBounds n)
    (htree : checkUniqTree n (n - 1) G goals brs tree = true)
    (r : RealSeparatedRuler n) (hr_le : r.length ≤ (G : ℝ))
    (hbrs : ∀ b ∈ brs, branchHolds n r.gaps b)
    (hsym : ∀ hn : 3 ≤ n, 1 ≤ r.gaps ⟨n - 2, by omega⟩ - r.gaps ⟨0, by omega⟩) :
    ∃ gL ∈ goals, ∀ t : Fin (n - 1), r.gaps t = (gL.getD t.1 0 : ℝ) := by
  induction tree generalizing brs with
  | leafGt D cert =>
    rw [checkUniqTree_leafGt] at htree
    have hlt := length_ge_of_checkLeafAux r hValid hbrs hsym htree
    simp only [↓reduceIte] at hlt
    exact absurd (lt_of_le_of_lt hr_le hlt) (lt_irrefl _)
  | leafFarkas cert =>
    rw [checkUniqTree_leafFarkas] at htree
    exact (false_of_checkFarkas r hValid hbrs hsym htree).elim
  | leafUniq gStar D subCert extraCert invMat invDen =>
    rw [checkUniqTree_leafUniq] at htree
    obtain ⟨_, hmem, hg⟩ := uniqLeaf_sound r hr_le hValid hbrs hsym htree
    exact ⟨gStar, hmem, hg⟩
  | node i1 j1 i2 j2 l rt ihl ihr =>
    rw [checkUniqTree_node_def] at htree; simp only [Bool.and_eq_true] at htree
    rcases branchHolds_left_or_right r htree.1.1 with hL | hR
    · refine ihl (⟨i1, j1, i2, j2, true⟩ :: brs) htree.1.2 fun b hb ↦ ?_
      rcases List.mem_cons.mp hb with rfl | hb' <;> [exact hL; exact hbrs b hb']
    · refine ihr (⟨i1, j1, i2, j2, false⟩ :: brs) htree.2 fun b hb ↦ ?_
      rcases List.mem_cons.mp hb with rfl | hb' <;> [exact hR; exact hbrs b hb']

/-- Uniqueness soundness for `checkUniqTree`: every `RealSeparatedRuler n` of length `≤ G` has
either its gap vector or its mirror's gap vector in `goals`. -/
theorem realSeparatedRuler_eq_or_mirror_of_checkUniqTree {n G : ℕ}
    {goals : List (List ℕ)} {tree : UniqTree}
    (hn : 3 ≤ n) (hValid : ValidSubBounds n)
    (htree : checkUniqTree n (n - 1) G goals [] tree = true)
    (r : RealSeparatedRuler n) (hr_le : r.length ≤ (G : ℝ)) :
    ∃ gL ∈ goals,
      (∀ t : Fin (n - 1), r.gaps t = (gL.getD t.1 0 : ℝ)) ∨
      (∀ t : Fin (n - 1), r.mirror.gaps t = (gL.getD t.1 0 : ℝ)) := by
  have habs := r.abs_gap_zero_sub_last_ge_one hn
  rcases le_or_gt 0 (r.gaps ⟨0, by omega⟩ - r.gaps ⟨n - 2, by omega⟩) with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg] at habs
    have hmir_sym : ∀ _hn : 3 ≤ n,
        1 ≤ r.mirror.gaps ⟨n - 2, by omega⟩ - r.mirror.gaps ⟨0, by omega⟩ := fun _ ↦ by
      rw [r.gaps_mirror ⟨n - 2, by omega⟩, r.gaps_mirror ⟨0, by omega⟩]
      have h0 : (⟨n - 2 - (n - 2), by omega⟩ : Fin (n - 1)) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hl : (⟨n - 2 - 0, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h0, hl]; exact habs
    have hmir_le : r.mirror.length ≤ (G : ℝ) := by simpa [r.length_mirror] using hr_le
    obtain ⟨gL, hgL, hgaps⟩ := eq_or_mirror_of_checkUniqTree_aux tree [] hValid htree
      r.mirror hmir_le (fun _ hb ↦ by simp at hb) hmir_sym
    exact ⟨gL, hgL, Or.inr hgaps⟩
  · rw [abs_of_neg hneg] at habs
    obtain ⟨gL, hgL, hgaps⟩ := eq_or_mirror_of_checkUniqTree_aux tree [] hValid htree
      r hr_le (fun _ hb ↦ by simp at hb) (fun _ ↦ by linarith)
    exact ⟨gL, hgL, Or.inl hgaps⟩

end Golomb
