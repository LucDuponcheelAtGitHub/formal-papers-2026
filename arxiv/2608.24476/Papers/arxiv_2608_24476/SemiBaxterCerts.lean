module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, Shanzhen Gao, Benjamin
   Testart, "Iterating the Lehmer code on inversion sequences: Catalan fixed points and finite
   stabilization", arXiv:2608.24476, https://arxiv.org/abs/2608.24476. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24476.SemiBaxterPolyT

import Mathlib.Tactic.Ring

/-!
# Canonical Polynomial Expressions and `Q`-Divisibility Certificates for Semi-Baxter Elimination

Canonical `PolyT` expressions for the kernel $Q(t, v, w)$, elimination polynomial $P(v, w)$,
their partial derivatives, the eight invariant differential coefficients in $(t, v)$ and $(t, w)$,
and verified `isDivByQ_T` reflection certificates for the `Num₁` and `Num₂` elimination identities
in Section 5 of `arXiv:2608.24476v2`.

## Main declarations

- `Papers.arxiv_2608_24476.SemiBaxter.ptQ`,
  `Papers.arxiv_2608_24476.SemiBaxter.ptP`,
  `Papers.arxiv_2608_24476.SemiBaxter.ptD2`: canonical kernel, elimination, and discriminant
  polynomials together with evaluation and differentiation identities.
- `Papers.arxiv_2608_24476.SemiBaxter.ptCt_v`..`Papers.arxiv_2608_24476.SemiBaxter.ptPG2_w`:
  canonical invariant differential coefficients in $(t, v)$ and their $v \mapsto w$ images.
- `Papers.arxiv_2608_24476.SemiBaxter.pt_c1_Gt`..
  `Papers.arxiv_2608_24476.SemiBaxter.pt_c2_inhom`,
  `Papers.arxiv_2608_24476.SemiBaxter.divQ_c1_Gt`..
  `Papers.arxiv_2608_24476.SemiBaxter.divQ_c2_inhom`: `Num₁`/`Num₂` difference polynomials and
  verified $Q$-divisibility certificates.

## Source correspondence

- Supporting reflection certificates for `v1.tex`, Section 5: D-finite recurrence corollary for
  $|I_{n,1}|$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24476.SemiBaxter

-- Canonical polynomial expressions in `(t, v, w)`
/-- Variable $v$ as a `PolyT`. -/
@[expose] def ptV : PolyT := [(0, [(1, [(0, 1)])])]
/-- Variable $w$ as a `PolyT`. -/
@[expose] def ptW : PolyT := [(0, [(0, [(1, 1)])])]
/-- Variable $t$ as a `PolyT`. -/
@[expose] def ptT : PolyT := [(1, [(0, [(0, 1)])])]
/-- Constant $1$ as a `PolyT`. -/
@[expose] def ptOne : PolyT := [(0, [(0, [(0, 1)])])]
/-- Constant $2$ as a `PolyT`. -/
@[expose] def ptTwo : PolyT := [(0, [(0, [(0, 2)])])]
/-- Constant $3$ as a `PolyT`. -/
@[expose] def ptThree : PolyT := [(0, [(0, [(0, 3)])])]
/-- Polynomial $v - 1$ as a `PolyT`. -/
@[expose] def ptVm1 : PolyT := ptSub ptV ptOne
/-- Polynomial $w - 1$ as a `PolyT`. -/
@[expose] def ptWm1 : PolyT := ptSub ptW ptOne
/-- Denominator $v^2 (v - 1)$ as a `PolyT`. -/
@[expose] def ptDenV : PolyT := ptMul (ptMul ptV ptV) ptVm1
/-- Denominator $w^2 (w - 1)$ as a `PolyT`. -/
@[expose] def ptDenW : PolyT := ptMul (ptMul ptW ptW) ptWm1

/-- Kernel polynomial $Q(t, v, w) = t v(v-1) w(w-1) - (vw - v - w)$. -/
@[expose] def ptQ : PolyT :=
  ptSub (ptMul (ptMul ptT (ptMul ptV ptVm1)) (ptMul ptW ptWm1))
    (ptSub (ptMul ptV ptW) (ptAdd ptV ptW))
/-- Partial derivative $\partial_t Q$. -/
@[expose] def ptQt : PolyT :=
  ptMul (ptMul ptV ptVm1) (ptMul ptW ptWm1)
/-- Partial derivative $\partial_v Q$. -/
@[expose] def ptQv : PolyT :=
  ptSub (ptMul (ptMul ptT (ptSub (ptMul ptTwo ptV) ptOne)) (ptMul ptW ptWm1)) ptWm1
/-- Partial derivative $\partial_w Q$. -/
@[expose] def ptQw : PolyT :=
  ptSub (ptMul (ptMul ptT (ptMul ptV ptVm1)) (ptSub (ptMul ptTwo ptW) ptOne)) ptVm1
/-- Second partial derivative $\partial_v^2 Q$. -/
@[expose] def ptQvv : PolyT :=
  ptMul (ptMul ptTwo ptT) (ptMul ptW ptWm1)
/-- Mixed partial derivative $\partial_v \partial_w Q$. -/
@[expose] def ptQvw : PolyT :=
  ptSub (ptMul (ptMul ptT (ptSub (ptMul ptTwo ptV) ptOne)) (ptSub (ptMul ptTwo ptW) ptOne)) ptOne
/-- Second partial derivative $\partial_w^2 Q$. -/
@[expose] def ptQww : PolyT :=
  ptMul (ptMul ptTwo ptT) (ptMul ptV ptVm1)

/-- Inhomogeneous elimination polynomial $P(v, w) = (v-1)(w-1)(w-v)((v-2)(w-2)-3)$. -/
@[expose] def ptP : PolyT :=
  ptMul (ptMul ptVm1 ptWm1)
    (ptMul (ptSub ptW ptV)
      (ptSub (ptMul (ptSub ptV ptTwo) (ptSub ptW ptTwo)) ptThree))

/-- Partial derivative $\partial_v P$. -/
@[expose] def ptPv : PolyT := ptDerivV ptP
/-- Partial derivative $\partial_w P$. -/
@[expose] def ptPw : PolyT := ptDerivW ptP
/-- Second partial derivative $\partial_v^2 P$. -/
@[expose] def ptPvv : PolyT := ptDerivV ptPv
/-- Mixed partial derivative $\partial_v \partial_w P$. -/
@[expose] def ptPvw : PolyT := ptDerivW ptPv
/-- Second partial derivative $\partial_w^2 P$. -/
@[expose] def ptPww : PolyT := ptDerivW ptPw

/-- Quadratic helper $Q_v^2$. -/
@[expose] def ptQv2 : PolyT := ptMul ptQv ptQv
/-- Cubic helper $Q_v^3$. -/
@[expose] def ptQv3 : PolyT := ptMul ptQv2 ptQv
/-- Quadratic helper $Q_w^2$. -/
@[expose] def ptQw2 : PolyT := ptMul ptQw ptQw
/-- Discriminant helper $D_2 = Q_{vv} Q_w^2 - 2 Q_{vw} Q_v Q_w + Q_{ww} Q_v^2$. -/
@[expose] def ptD2 : PolyT :=
  ptAdd
    (ptSub (ptMul ptQvv ptQw2) (ptMul ptTwo (ptMul ptQvw (ptMul ptQv ptQw))))
    (ptMul ptQww ptQv2)

theorem ptV_eval {R : Type*} [CommRing R] (t v w : R) : ptEval t v w ptV = v := by
  simp [ptV]

theorem ptW_eval {R : Type*} [CommRing R] (t v w : R) : ptEval t v w ptW = w := by
  simp [ptW]

theorem ptT_eval {R : Type*} [CommRing R] (t v w : R) : ptEval t v w ptT = t := by
  simp [ptT]

theorem ptOne_eval {R : Type*} [CommRing R] (t v w : R) : ptEval t v w ptOne = 1 := by
  simp [ptOne]

theorem ptTwo_eval {R : Type*} [CommRing R] (t v w : R) : ptEval t v w ptTwo = 2 := by
  simp [ptTwo]

theorem ptThree_eval {R : Type*} [CommRing R] (t v w : R) : ptEval t v w ptThree = 3 := by
  simp [ptThree]

theorem ptVm1_eval {R : Type*} [CommRing R] (t v w : R) : ptEval t v w ptVm1 = v - 1 := by
  rw [ptVm1, ptEval_sub, ptV_eval, ptOne_eval]

theorem ptWm1_eval {R : Type*} [CommRing R] (t v w : R) : ptEval t v w ptWm1 = w - 1 := by
  rw [ptWm1, ptEval_sub, ptW_eval, ptOne_eval]

theorem ptDenV_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptDenV = v ^ 2 * (v - 1) := by
  simp only [ptDenV, ptEval_mul, ptV_eval, ptVm1_eval]
  ring

theorem ptDenW_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptDenW = w ^ 2 * (w - 1) := by
  simp only [ptDenW, ptEval_mul, ptW_eval, ptWm1_eval]
  ring

theorem ptQ_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptQ = t * v * (v - 1) * w * (w - 1) - (v * w - v - w) := by
  simp only [ptQ, ptEval_sub, ptEval_add, ptEval_mul, ptT_eval, ptV_eval, ptVm1_eval, ptW_eval,
    ptWm1_eval]
  ring

theorem ptQt_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptQt = v * (v - 1) * w * (w - 1) := by
  simp only [ptQt, ptEval_mul, ptV_eval, ptVm1_eval, ptW_eval, ptWm1_eval]
  ring

theorem ptQv_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptQv = t * (2 * v - 1) * w * (w - 1) - (w - 1) := by
  simp only [ptQv, ptEval_sub, ptEval_mul, ptT_eval, ptTwo_eval, ptV_eval, ptOne_eval, ptW_eval,
    ptWm1_eval]
  ring

theorem ptQw_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptQw = t * v * (v - 1) * (2 * w - 1) - (v - 1) := by
  simp only [ptQw, ptEval_sub, ptEval_mul, ptT_eval, ptV_eval, ptVm1_eval, ptTwo_eval, ptW_eval,
    ptOne_eval]
  ring

theorem ptQvv_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptQvv = 2 * t * w * (w - 1) := by
  rw [ptQvv, ptEval_mul, ptEval_mul, ptEval_mul, ptTwo_eval, ptT_eval, ptW_eval, ptWm1_eval]
  ring

theorem ptQvw_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptQvw = t * (2 * v - 1) * (2 * w - 1) - 1 := by
  simp only [ptQvw, ptEval_sub, ptEval_mul, ptT_eval, ptTwo_eval, ptV_eval, ptW_eval, ptOne_eval]

theorem ptQww_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptQww = 2 * t * v * (v - 1) := by
  rw [ptQww, ptEval_mul, ptEval_mul, ptEval_mul, ptTwo_eval, ptT_eval, ptV_eval, ptVm1_eval]
  ring

theorem ptP_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptP = (v - 1) * (w - 1) * (w - v) * ((v - 2) * (w - 2) - 3) := by
  simp only [ptP, ptEval_sub, ptEval_mul, ptVm1_eval, ptWm1_eval, ptW_eval, ptV_eval, ptTwo_eval,
    ptThree_eval]
  ring

theorem ptQv2_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptQv2 = ptEval t v w ptQv ^ 2 := by
  rw [ptQv2, ptEval_mul]
  ring

theorem ptQv3_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptQv3 = ptEval t v w ptQv ^ 3 := by
  rw [ptQv3, ptEval_mul, ptQv2_eval]
  ring

theorem ptQw2_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptQw2 = ptEval t v w ptQw ^ 2 := by
  rw [ptQw2, ptEval_mul]
  ring

theorem ptD2_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w ptD2 =
      ptEval t v w ptQvv * ptEval t v w ptQw ^ 2 -
        2 * ptEval t v w ptQvw * ptEval t v w ptQv * ptEval t v w ptQw +
        ptEval t v w ptQww * ptEval t v w ptQv ^ 2 := by
  simp only [ptD2, ptEval_add, ptEval_sub, ptEval_mul, ptTwo_eval, ptQv2_eval, ptQw2_eval]
  ring

/-- Check that all outer exponents of a `PolyT` equal `0`. -/
@[expose] def ptIsTZero : PolyT → Bool
  | [] => true
  | (a, _) :: rest => (a == 0) && ptIsTZero rest

theorem ptIsTZero_iff (p : PolyT) :
    ptIsTZero p = true ↔ ∀ a pvw, (a, pvw) ∈ p → a = 0 := by
  induction p with
  | nil => simp [ptIsTZero]
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    simp only [ptIsTZero, Bool.and_eq_true, beq_iff_eq, ih, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, htl⟩ a' pvw' (⟨rfl, _⟩ | hm)
      · rfl
      · exact htl a' pvw' hm
    · intro h
      exact ⟨h a pvw (Or.inl ⟨rfl, rfl⟩), fun a' pvw' hm ↦ h a' pvw' (Or.inr hm)⟩

/-- Check that every inner `PolyW` list in a `PolyVW` has length at most `1`. -/
@[expose] def pvwLenLeOne : PolyVW → Bool
  | [] => true
  | (_, pw) :: rest => decide (pw.length ≤ 1) && pvwLenLeOne rest

/-- Check that every inner `PolyW` list in a `PolyT` has length at most `1`. -/
@[expose] def ptLenLeOne : PolyT → Bool
  | [] => true
  | (_, pvw) :: rest => pvwLenLeOne pvw && ptLenLeOne rest

private lemma pvwLenLeOne_iff (pvw : PolyVW) :
    pvwLenLeOne pvw = true ↔ ∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1 := by
  induction pvw with
  | nil => simp [pvwLenLeOne]
  | cons hd tl ih =>
    rcases hd with ⟨b, pw⟩
    simp only [pvwLenLeOne, Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨hlen, htl⟩ b' pw' (⟨_, rfl⟩ | hm)
      · exact hlen
      · exact htl b' pw' hm
    · intro h
      exact ⟨h b pw (Or.inl ⟨rfl, rfl⟩), fun b' pw' hm ↦ h b' pw' (Or.inr hm)⟩

theorem ptLenLeOne_iff (p : PolyT) :
    ptLenLeOne p = true ↔
      ∀ a pvw, (a, pvw) ∈ p → ∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1 := by
  induction p with
  | nil => simp [ptLenLeOne]
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    simp only [ptLenLeOne, Bool.and_eq_true, pvwLenLeOne_iff, ih, List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ⟨hlen, htl⟩ a' pvw' (⟨_, rfl⟩ | hm)
      · exact hlen
      · exact htl a' pvw' hm
    · intro h
      exact ⟨h a pvw (Or.inl ⟨rfl, rfl⟩), fun a' pvw' hm ↦ h a' pvw' (Or.inr hm)⟩

theorem ptQ_derivV_eq : ptDerivV ptQ = ptQv := by decide
theorem ptQ_derivW_eq : ptDerivW ptQ = ptQw := by decide
theorem ptQv_derivV_eq : ptDerivV ptQv = ptQvv := by decide
theorem ptQv_derivW_eq : ptDerivW ptQv = ptQvw := by decide
theorem ptQw_derivV_eq : ptDerivV ptQw = ptQvw := by decide
theorem ptQw_derivW_eq : ptDerivW ptQw = ptQww := by decide
theorem ptP_derivV_eq : ptDerivV ptP = ptPv := rfl
theorem ptP_derivW_eq : ptDerivW ptP = ptPw := rfl
theorem ptPv_derivV_eq : ptDerivV ptPv = ptPvv := rfl
theorem ptPv_derivW_eq : ptDerivW ptPv = ptPvw := rfl
theorem ptPw_derivV_eq : ptDerivV ptPw = ptPvw := by decide
theorem ptPw_derivW_eq : ptDerivW ptPw = ptPww := rfl

theorem ptP_tZero : ∀ a pvw, (a, pvw) ∈ ptP → a = 0 :=
  (ptIsTZero_iff ptP).mp (by decide)
theorem ptPv_tZero : ∀ a pvw, (a, pvw) ∈ ptPv → a = 0 :=
  (ptIsTZero_iff ptPv).mp (by decide)
theorem ptPw_tZero : ∀ a pvw, (a, pvw) ∈ ptPw → a = 0 :=
  (ptIsTZero_iff ptPw).mp (by decide)
theorem ptPvv_tZero : ∀ a pvw, (a, pvw) ∈ ptPvv → a = 0 :=
  (ptIsTZero_iff ptPvv).mp (by decide)
theorem ptPvw_tZero : ∀ a pvw, (a, pvw) ∈ ptPvw → a = 0 :=
  (ptIsTZero_iff ptPvw).mp (by decide)
theorem ptPww_tZero : ∀ a pvw, (a, pvw) ∈ ptPww → a = 0 :=
  (ptIsTZero_iff ptPww).mp (by decide)

/-- Coefficient `Ct` in `PolyT` evaluated at `(t, v)`. -/
@[expose] def ptCt_v : PolyT := ptOfList
  [(0, 0, 0, 2), (0, 1, 0, -4), (0, 2, 0, 4), (0, 3, 0, -2),
   (1, 1, 0, 2), (1, 2, 0, -12), (1, 3, 0, 10), (1, 4, 0, 2),
   (2, 3, 0, -2), (2, 4, 0, 4), (2, 5, 0, -2)]
/-- Coefficient `Cv` in `PolyT` evaluated at `(t, v)`. -/
@[expose] def ptCv_v : PolyT := ptOfList
  [(0, 1, 0, -2), (0, 2, 0, 5), (0, 3, 0, -4), (0, 4, 0, 1),
   (1, 2, 0, -2), (1, 3, 0, 7), (1, 4, 0, -6), (1, 5, 0, 1)]
/-- Coefficient `C0` in `PolyT` evaluated at `(t, v)`. -/
@[expose] def ptC0_v : PolyT := ptOfList
  [(0, 2, 0, 5), (0, 3, 0, -5), (1, 2, 0, -15), (1, 3, 0, 15)]
/-- Inhomogeneous polynomial `PG1` in `PolyT` evaluated at `(t, v)`. -/
@[expose] def ptPG1_v : PolyT :=
  ptMul (ptMul ptV ptVm1) (ptOfList
    [(0, 0, 0, -2), (0, 1, 0, 7), (0, 2, 0, -2), (0, 3, 0, -3),
     (1, 1, 0, -2), (1, 2, 0, 2), (1, 3, 0, 2), (1, 4, 0, -2)])
/-- Coefficient `CG2` in `PolyT` evaluated at `(t, v)`. -/
@[expose] def ptCG2_v : PolyT :=
  ptAdd
    (ptAdd
      (ptMul [(0, [(2, [(0, -1)])])] (ptMul ptVm1 (ptMul ptVm1 ptVm1)))
      (ptMul [(1, [(3, [(0, 2)])])] (ptMul (ptMul ptVm1 ptVm1) (ptAdd ptV ptOne))))
    (ptMul [(2, [(4, [(0, -1)])])] (ptMul ptVm1 (ptMul ptVm1 ptVm1)))
/-- Coefficient `CG1` in `PolyT` evaluated at `(t, v)`. -/
@[expose] def ptCG1_v : PolyT := ptOfList
  [(0, 2, 0, -1), (0, 3, 0, 2), (0, 4, 0, -1),
   (1, 2, 0, 1), (1, 3, 0, -1), (1, 4, 0, -3), (1, 5, 0, 3),
   (2, 3, 0, 1), (2, 4, 0, -4), (2, 5, 0, 5), (2, 6, 0, -2)]
/-- Coefficient `CG0` in `PolyT` evaluated at `(t, v)`. -/
@[expose] def ptCG0_v : PolyT := ptOfList
  [(0, 0, 0, -12), (0, 1, 0, 24), (0, 2, 0, -13), (0, 3, 0, 1),
   (1, 1, 0, -12), (1, 2, 0, 6), (1, 3, 0, 6), (1, 4, 0, -12),
   (2, 2, 0, -1), (2, 3, 0, 13), (2, 4, 0, -24), (2, 5, 0, 12)]
/-- Inhomogeneous polynomial `PG2` in `PolyT` evaluated at `(t, v)`. -/
@[expose] def ptPG2_v : PolyT :=
  ptMul (ptMul ptV ptVm1) (ptOfList
    [(0, 0, 0, -12), (0, 1, 0, 21), (0, 2, 0, -6), (0, 3, 0, -3),
     (1, 1, 0, -11), (1, 2, 0, 12), (1, 3, 0, 9), (1, 4, 0, -10)])

/-- Substituted polynomial `Ct(t, w)`. -/
@[expose] def ptCt_w : PolyT := ptVtoW ptCt_v
/-- Substituted polynomial `Cv(t, w)`. -/
@[expose] def ptCv_w : PolyT := ptVtoW ptCv_v
/-- Substituted polynomial `C0(t, w)`. -/
@[expose] def ptC0_w : PolyT := ptVtoW ptC0_v
/-- Substituted polynomial `PG1(t, w)`. -/
@[expose] def ptPG1_w : PolyT := ptVtoW ptPG1_v
/-- Substituted polynomial `CG2(t, w)`. -/
@[expose] def ptCG2_w : PolyT := ptVtoW ptCG2_v
/-- Substituted polynomial `CG1(t, w)`. -/
@[expose] def ptCG1_w : PolyT := ptVtoW ptCG1_v
/-- Substituted polynomial `CG0(t, w)`. -/
@[expose] def ptCG0_w : PolyT := ptVtoW ptCG0_v
/-- Substituted polynomial `PG2(t, w)`. -/
@[expose] def ptPG2_w : PolyT := ptVtoW ptPG2_v

theorem isVOnly_v_coeffs :
    ptIsVOnly ptCt_v = true ∧ ptIsVOnly ptCv_v = true ∧
      ptIsVOnly ptC0_v = true ∧ ptIsVOnly ptPG1_v = true ∧
      ptIsVOnly ptCG2_v = true ∧ ptIsVOnly ptCG1_v = true ∧
      ptIsVOnly ptCG0_v = true ∧ ptIsVOnly ptPG2_v = true := by
  decide

theorem lenLeOne_v_coeffs :
    (∀ a pvw, (a, pvw) ∈ ptCt_v → ∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1) ∧
    (∀ a pvw, (a, pvw) ∈ ptCv_v → ∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1) ∧
    (∀ a pvw, (a, pvw) ∈ ptC0_v → ∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1) ∧
    (∀ a pvw, (a, pvw) ∈ ptPG1_v → ∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1) ∧
    (∀ a pvw, (a, pvw) ∈ ptCG2_v → ∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1) ∧
    (∀ a pvw, (a, pvw) ∈ ptCG1_v → ∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1) ∧
    (∀ a pvw, (a, pvw) ∈ ptCG0_v → ∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1) ∧
    (∀ a pvw, (a, pvw) ∈ ptPG2_v → ∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1) :=
  ⟨(ptLenLeOne_iff _).mp (by decide), (ptLenLeOne_iff _).mp (by decide),
   (ptLenLeOne_iff _).mp (by decide), (ptLenLeOne_iff _).mp (by decide),
   (ptLenLeOne_iff _).mp (by decide), (ptLenLeOne_iff _).mp (by decide),
   (ptLenLeOne_iff _).mp (by decide), (ptLenLeOne_iff _).mp (by decide)⟩

/-- Difference polynomial in `θ_t G` for the `Num₁` invariance identity. -/
@[expose] def pt_c1_Gt : PolyT :=
  ptSub (ptMul (ptMul ptCt_w ptQv) ptDenV) (ptMul (ptMul ptCt_v ptQv) ptDenW)
/-- Difference polynomial in `G_v` for the `Num₁` invariance identity. -/
@[expose] def pt_c1_Gv : PolyT :=
  ptSub
    (ptMul (ptSub (ptNeg (ptMul ptCt_w (ptMul ptT ptQt))) (ptMul ptCv_w ptQw)) ptDenV)
    (ptMul (ptMul ptCv_v ptQv) ptDenW)
/-- Difference polynomial in `G` for the `Num₁` invariance identity. -/
@[expose] def pt_c1_G : PolyT :=
  ptSub (ptMul (ptMul ptC0_w ptQv) ptDenV) (ptMul (ptMul ptC0_v ptQv) ptDenW)
/-- Inhomogeneous difference polynomial for the `Num₁` invariance identity. -/
@[expose] def pt_c1_inhom : PolyT :=
  ptAdd
    (ptMul
      (ptSub
        (ptAdd
          (ptMul (ptMul ptCt_w (ptMul ptT ptQt)) ptPv)
          (ptMul ptCv_w (ptSub (ptMul ptQw ptPv) (ptMul ptQv ptPw))))
        (ptAdd (ptMul (ptMul ptC0_w ptQv) ptP) (ptMul ptPG1_w ptQv)))
      ptDenV)
    (ptMul (ptMul ptPG1_v ptQv) ptDenW)

/-- Difference polynomial in `G_{vv}` for the `Num₂` invariance identity. -/
@[expose] def pt_c2_Gvv : PolyT :=
  ptSub (ptMul (ptMul ptCG2_w (ptMul ptQv ptQw2)) ptDenV)
    (ptMul (ptMul ptCG2_v ptQv3) ptDenW)
/-- Difference polynomial in `G_v` for the `Num₂` invariance identity. -/
@[expose] def pt_c2_Gv : PolyT :=
  ptSub
    (ptMul (ptSub (ptNeg (ptMul ptCG2_w ptD2)) (ptMul ptCG1_w (ptMul ptQv2 ptQw))) ptDenV)
    (ptMul (ptMul ptCG1_v ptQv3) ptDenW)
/-- Difference polynomial in `G` for the `Num₂` invariance identity. -/
@[expose] def pt_c2_G : PolyT :=
  ptSub (ptMul (ptMul ptCG0_w ptQv3) ptDenV) (ptMul (ptMul ptCG0_v ptQv3) ptDenW)
/-- Inhomogeneous difference polynomial for the `Num₂` invariance identity. -/
@[expose] def pt_c2_inhom : PolyT :=
  ptAdd
    (ptMul
      (ptSub
        (ptAdd
          (ptMul ptCG2_w
            (ptAdd
              (ptAdd (ptNeg (ptMul (ptMul ptQv ptQw2) ptPvv))
                (ptMul ptTwo (ptMul (ptMul ptQv2 ptQw) ptPvw)))
              (ptSub (ptMul ptD2 ptPv) (ptMul ptQv3 ptPww))))
          (ptMul ptCG1_w (ptSub (ptMul (ptMul ptQv2 ptQw) ptPv) (ptMul ptQv3 ptPw))))
        (ptAdd (ptMul (ptMul ptCG0_w ptQv3) ptP) (ptMul ptPG2_w ptQv3)))
      ptDenV)
    (ptMul (ptMul ptPG2_v ptQv3) ptDenW)

theorem divQ_c1_Gt : isDivByQ_T 8 pt_c1_Gt = true := by decide
theorem divQ_c1_Gv : isDivByQ_T 8 pt_c1_Gv = true := by decide
theorem divQ_c1_G : isDivByQ_T 8 pt_c1_G = true := by decide
theorem divQ_c1_inhom : isDivByQ_T 8 pt_c1_inhom = true := by decide
theorem divQ_c2_Gvv : isDivByQ_T 8 pt_c2_Gvv = true := by decide
theorem divQ_c2_Gv : isDivByQ_T 8 pt_c2_Gv = true := by decide
theorem divQ_c2_G : isDivByQ_T 8 pt_c2_G = true := by decide
theorem divQ_c2_inhom : isDivByQ_T 8 pt_c2_inhom = true := by decide

theorem pt_c1_Gt_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w pt_c1_Gt =
      ptEval t v w ptCt_w * ptEval t v w ptQv * ptEval t v w ptDenV -
        ptEval t v w ptCt_v * ptEval t v w ptQv * ptEval t v w ptDenW := by
  simp only [pt_c1_Gt, ptEval_sub, ptEval_mul]

theorem pt_c1_Gv_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w pt_c1_Gv =
      (-(ptEval t v w ptCt_w * (t * ptEval t v w ptQt)) -
          ptEval t v w ptCv_w * ptEval t v w ptQw) * ptEval t v w ptDenV -
        ptEval t v w ptCv_v * ptEval t v w ptQv * ptEval t v w ptDenW := by
  simp only [pt_c1_Gv, ptEval_sub, ptEval_neg, ptEval_mul, ptT_eval]

theorem pt_c1_G_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w pt_c1_G =
      ptEval t v w ptC0_w * ptEval t v w ptQv * ptEval t v w ptDenV -
        ptEval t v w ptC0_v * ptEval t v w ptQv * ptEval t v w ptDenW := by
  simp only [pt_c1_G, ptEval_sub, ptEval_mul]

theorem pt_c1_inhom_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w pt_c1_inhom =
      (ptEval t v w ptCt_w * (t * ptEval t v w ptQt) * ptEval t v w ptPv +
          ptEval t v w ptCv_w *
            (ptEval t v w ptQw * ptEval t v w ptPv - ptEval t v w ptQv * ptEval t v w ptPw) -
          (ptEval t v w ptC0_w * ptEval t v w ptQv * ptEval t v w ptP +
            ptEval t v w ptPG1_w * ptEval t v w ptQv)) * ptEval t v w ptDenV +
        ptEval t v w ptPG1_v * ptEval t v w ptQv * ptEval t v w ptDenW := by
  simp only [pt_c1_inhom, ptEval_add, ptEval_sub, ptEval_mul, ptT_eval]

theorem pt_c2_Gvv_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w pt_c2_Gvv =
      ptEval t v w ptCG2_w * (ptEval t v w ptQv * ptEval t v w ptQw ^ 2) * ptEval t v w ptDenV -
        ptEval t v w ptCG2_v * ptEval t v w ptQv ^ 3 * ptEval t v w ptDenW := by
  simp only [pt_c2_Gvv, ptEval_sub, ptEval_mul, ptQw2_eval, ptQv3_eval]

theorem pt_c2_Gv_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w pt_c2_Gv =
      (-(ptEval t v w ptCG2_w * ptEval t v w ptD2) -
          ptEval t v w ptCG1_w * (ptEval t v w ptQv ^ 2 * ptEval t v w ptQw)) *
          ptEval t v w ptDenV -
        ptEval t v w ptCG1_v * ptEval t v w ptQv ^ 3 * ptEval t v w ptDenW := by
  simp only [pt_c2_Gv, ptEval_sub, ptEval_neg, ptEval_mul, ptQv2_eval, ptQv3_eval]

theorem pt_c2_G_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w pt_c2_G =
      ptEval t v w ptCG0_w * ptEval t v w ptQv ^ 3 * ptEval t v w ptDenV -
        ptEval t v w ptCG0_v * ptEval t v w ptQv ^ 3 * ptEval t v w ptDenW := by
  simp only [pt_c2_G, ptEval_sub, ptEval_mul, ptQv3_eval]

theorem pt_c2_inhom_eval {R : Type*} [CommRing R] (t v w : R) :
    ptEval t v w pt_c2_inhom =
      (ptEval t v w ptCG2_w *
            (-(ptEval t v w ptQv * ptEval t v w ptQw ^ 2 * ptEval t v w ptPvv) +
              2 * (ptEval t v w ptQv ^ 2 * ptEval t v w ptQw * ptEval t v w ptPvw) +
              (ptEval t v w ptD2 * ptEval t v w ptPv -
                ptEval t v w ptQv ^ 3 * ptEval t v w ptPww)) +
          ptEval t v w ptCG1_w *
            (ptEval t v w ptQv ^ 2 * ptEval t v w ptQw * ptEval t v w ptPv -
              ptEval t v w ptQv ^ 3 * ptEval t v w ptPw) -
          (ptEval t v w ptCG0_w * ptEval t v w ptQv ^ 3 * ptEval t v w ptP +
            ptEval t v w ptPG2_w * ptEval t v w ptQv ^ 3)) * ptEval t v w ptDenV +
        ptEval t v w ptPG2_v * ptEval t v w ptQv ^ 3 * ptEval t v w ptDenW := by
  simp only [pt_c2_inhom, ptEval_add, ptEval_sub, ptEval_neg, ptEval_mul, ptTwo_eval,
    ptQv2_eval, ptQv3_eval, ptQw2_eval]

end Papers.arxiv_2608_24476.SemiBaxter
