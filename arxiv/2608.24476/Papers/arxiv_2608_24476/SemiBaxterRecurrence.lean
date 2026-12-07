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

public import Papers.arxiv_2608_24476.SemiBaxterInvariance

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# D-Finite Recurrence for `|I_{n,1}|` (Semi-Baxter Numbers)

Formalization of the Section 5 Corollary of `arXiv:2608.24476v2` (lines 420–428):

1. **Boundary jet equations at $v = 1$** (`jet_eq_E1`, `jet_eq_E3`, `jet_eq_E4`): evaluating the
   boundary-divisibility identities for $L_1(G)$ and $L_2(G)$ along the annihilating differential
   jets $(\partial_v^2 - 4\partial_v)|_{v=1}$ and $(\partial_v^3 - 6\partial_v)|_{v=1}$ yields
   three polynomial equations relating $A_0(t) = A(t, 1)$ and its $v$-jets $A_1(t), A_2(t)$.
2. **Elimination to a division-free second-order $\theta_t$-ODE** (`thetaT_ode_A0`): eliminating
   $A_1, A_2$ and cancelling the unit factor $3t - 1 \in \mathbb{Q}\llbracket t \rrbracket^\times$
   yields
   $$(t^2 + 11t - 1)\,\theta_t^2 A_0 + (-t^2 + 33t - 7)\,\theta_t A_0 +
     (16t - 12)\,A_0 + (4t + 12) = 0.$$
3. **Section 5 Corollary (`|I_{n,1}|` semi-Baxter recurrence)**: extracting $[t^n]$ for $n \ge 2$
   gives $|I_{0,1}| = |I_{1,1}| = 1$ and, for all $n \ge 2$,
   $$|I_{n,1}| = \frac{11n^2 + 11n - 6}{(n + 4)(n + 3)} |I_{n-1,1}| +
     \frac{(n - 3)(n - 2)}{(n + 4)(n + 3)} |I_{n-2,1}|,$$
   together with cleared-denominator integer (`n ≥ 2`) and natural-number (`n ≥ 3`) forms and
   small-$n$ evaluations $|I_{2,1}| = 2$, $|I_{3,1}| = 6$, $|I_{4,1}| = 23$, $|I_{5,1}| = 104$.

## Source correspondence

- `v1.tex`, Section 5:
  - Boundary jets and $\theta_t$-ODE for $A(t, 1) = \sum_{n \ge 0} |I_{n,1}| t^n$:
    `Papers.arxiv_2608_24476.SemiBaxter.evalOne`,
    `Papers.arxiv_2608_24476.SemiBaxter.semiAOneSeries`,
    `Papers.arxiv_2608_24476.SemiBaxter.thetaT_ode_A0`.
  - Unlabelled Section 5 Corollary (lines 420–428):
    `Papers.arxiv_2608_24476.card_invSeqStabilizeSet_zero_one`,
    `Papers.arxiv_2608_24476.card_invSeqStabilizeSet_one_one`,
    `Papers.arxiv_2608_24476.card_invSeqStabilizeSet_one_recurrence_rat`,
    `Papers.arxiv_2608_24476.card_invSeqStabilizeSet_one_recurrence_int`,
    `Papers.arxiv_2608_24476.card_invSeqStabilizeSet_one_recurrence_nat`,
    `Papers.arxiv_2608_24476.card_invSeqStabilizeSet_two_one`,
    `Papers.arxiv_2608_24476.card_invSeqStabilizeSet_three_one`,
    `Papers.arxiv_2608_24476.card_invSeqStabilizeSet_four_one`,
    `Papers.arxiv_2608_24476.card_invSeqStabilizeSet_five_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24476.SemiBaxter

open Finset
open scoped Polynomial
open Papers.arxiv_2608_24476

section BoundaryJetElimination

/-- Specialization homomorphism `PowerSeries ℚ[X] →+* PowerSeries ℚ` evaluating `X ↦ 1`. -/
noncomputable def evalOne : PowerSeries ℚ[X] →+* PowerSeries ℚ :=
  PowerSeries.map (Polynomial.evalRingHom 1)

theorem evalOne_def :
    evalOne = PowerSeries.map (Polynomial.evalRingHom 1) := by rfl

@[simp]
theorem coeff_evalOne (f : PowerSeries ℚ[X]) (n : ℕ) :
    PowerSeries.coeff n (evalOne f) = (PowerSeries.coeff n f).eval 1 :=
  PowerSeries.coeff_map _ _ _

@[simp]
theorem evalOne_C (p : ℚ[X]) :
    evalOne (PowerSeries.C p) = PowerSeries.C (p.eval 1) := by
  ext n
  cases n <;> simp [PowerSeries.coeff_C]

@[simp]
theorem evalOne_X :
    evalOne (PowerSeries.X : PowerSeries ℚ[X]) = PowerSeries.X := by
  ext n
  rcases n with _ | _ | n <;> simp [PowerSeries.coeff_X]

@[simp]
theorem evalOne_thetaT (f : PowerSeries ℚ[X]) :
    evalOne (thetaT f) = thetaT (evalOne f) := by
  ext n
  simp [coeff_evalOne, coeff_thetaT, Polynomial.eval_natCast]

/-- Univariate generating series $A(t, 1) = \sum_{n \ge 0} |I_{n,1}| t^n$ in
$\mathbb{Q}\llbracket t \rrbracket$. -/
noncomputable def semiAOneSeries : PowerSeries ℚ :=
  evalOne semiAPolySeries

theorem semiAOneSeries_def :
    semiAOneSeries = evalOne semiAPolySeries := by rfl

private lemma psDvPoly_add (f g : PowerSeries ℚ[X]) :
    psDvPoly (f + g) = psDvPoly f + psDvPoly g := by
  ext n
  simp

private lemma psDvPoly_sub (f g : PowerSeries ℚ[X]) :
    psDvPoly (f - g) = psDvPoly f - psDvPoly g := by
  ext n
  simp

private lemma psDvPoly_mul (f g : PowerSeries ℚ[X]) :
    psDvPoly (f * g) = psDvPoly f * g + f * psDvPoly g := by
  ext n
  simp only [coeff_psDvPoly, PowerSeries.coeff_mul, map_sum, Polynomial.derivative_mul,
    map_add, Finset.sum_add_distrib]

private lemma psDvPoly_thetaT (f : PowerSeries ℚ[X]) :
    psDvPoly (thetaT f) = thetaT (psDvPoly f) := by
  ext n
  rw [coeff_psDvPoly, coeff_thetaT, coeff_thetaT, coeff_psDvPoly, Polynomial.derivative_natCast_mul]

private lemma eval_mul_X_sub_one_zero (q : ℚ[X]) :
    (Polynomial.X * (Polynomial.X - 1) * q).eval 1 = 0 := by
  simp

private lemma eval_deriv_mul_X_sub_one (q : ℚ[X]) :
    (Polynomial.derivative (Polynomial.X * (Polynomial.X - 1) * q)).eval 1 = q.eval 1 := by
  simp

private lemma eval_deriv2_mul_X_sub_one (q : ℚ[X]) :
    (Polynomial.derivative (Polynomial.derivative (Polynomial.X * (Polynomial.X - 1) * q))).eval 1 =
      2 * q.eval 1 + 2 * (Polynomial.derivative q).eval 1 := by
  simp
  ring

private lemma eval_deriv3_mul_X_sub_one (q : ℚ[X]) :
    (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative
        (Polynomial.X * (Polynomial.X - 1) * q)))).eval 1 =
      6 * (Polynomial.derivative q).eval 1 +
        3 * (Polynomial.derivative (Polynomial.derivative q)).eval 1 := by
  simp
  ring

private lemma evalOne_semiGPolySeries :
    evalOne semiGPolySeries = 0 := by
  ext n
  rw [coeff_evalOne, coeff_semiGPolySeries, semiGPolyCoeff_def, eval_mul_X_sub_one_zero,
    map_zero]

private lemma evalOne_psDvPoly_semiGPolySeries :
    evalOne (psDvPoly semiGPolySeries) = semiAOneSeries := by
  ext n
  rw [coeff_evalOne, coeff_psDvPoly, coeff_semiGPolySeries, semiGPolyCoeff_def,
    eval_deriv_mul_X_sub_one, semiAOneSeries_def, coeff_evalOne, coeff_semiAPolySeries]

private lemma evalOne_psDvPoly2_semiGPolySeries :
    evalOne (psDvPoly (psDvPoly semiGPolySeries)) =
      2 * semiAOneSeries + 2 * evalOne (psDvPoly semiAPolySeries) := by
  ext n
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
  simp only [h2, map_add, PowerSeries.coeff_C_mul, coeff_evalOne, coeff_psDvPoly,
    coeff_semiGPolySeries, semiGPolyCoeff_def, eval_deriv2_mul_X_sub_one, semiAOneSeries_def,
    coeff_semiAPolySeries]

private lemma evalOne_psDvPoly3_semiGPolySeries :
    evalOne (psDvPoly (psDvPoly (psDvPoly semiGPolySeries))) =
      6 * evalOne (psDvPoly semiAPolySeries) +
        3 * evalOne (psDvPoly (psDvPoly semiAPolySeries)) := by
  ext n
  have h6 : (6 : PowerSeries ℚ) = PowerSeries.C 6 := rfl
  have h3 : (3 : PowerSeries ℚ) = PowerSeries.C 3 := rfl
  simp only [h6, h3, map_add, PowerSeries.coeff_C_mul, coeff_evalOne, coeff_psDvPoly,
    coeff_semiGPolySeries, semiGPolyCoeff_def, eval_deriv3_mul_X_sub_one, coeff_semiAPolySeries]

private lemma eval_jet2_C_mul_boundary (c : ℚ) :
    let p := Polynomial.C c * (Polynomial.X ^ 2 * (Polynomial.X - 1))
    (Polynomial.derivative (Polynomial.derivative p)).eval 1 -
      4 * (Polynomial.derivative p).eval 1 = 0 := by
  dsimp only
  simp
  ring

private lemma eval_jet3_C_mul_boundary (c : ℚ) :
    let p := Polynomial.C c * (Polynomial.X ^ 2 * (Polynomial.X - 1))
    (Polynomial.derivative (Polynomial.derivative (Polynomial.derivative p))).eval 1 -
      6 * (Polynomial.derivative p).eval 1 = 0 := by
  dsimp only
  simp
  ring

private lemma evalOne_jet2_L1Poly :
    evalOne (psDvPoly (psDvPoly L1Poly)) - 4 * evalOne (psDvPoly L1Poly) = 0 := by
  ext n
  have h4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
  simp only [h4, map_sub, map_zero, PowerSeries.coeff_C_mul, coeff_evalOne, coeff_psDvPoly]
  obtain ⟨c, hc⟩ := coeff_L1Poly_eq_mul_boundary n
  rw [hc]
  exact eval_jet2_C_mul_boundary c

private lemma evalOne_jet3_L1Poly :
    evalOne (psDvPoly (psDvPoly (psDvPoly L1Poly))) - 6 * evalOne (psDvPoly L1Poly) = 0 := by
  ext n
  have h6 : (6 : PowerSeries ℚ) = PowerSeries.C 6 := rfl
  simp only [h6, map_sub, map_zero, PowerSeries.coeff_C_mul, coeff_evalOne, coeff_psDvPoly]
  obtain ⟨c, hc⟩ := coeff_L1Poly_eq_mul_boundary n
  rw [hc]
  exact eval_jet3_C_mul_boundary c

private lemma evalOne_jet3_L2Poly :
    evalOne (psDvPoly (psDvPoly (psDvPoly L2Poly))) - 6 * evalOne (psDvPoly L2Poly) = 0 := by
  ext n
  have h6 : (6 : PowerSeries ℚ) = PowerSeries.C 6 := rfl
  simp only [h6, map_sub, map_zero, PowerSeries.coeff_C_mul, coeff_evalOne, coeff_psDvPoly]
  obtain ⟨c, hc⟩ := coeff_L2Poly_eq_mul_boundary n
  rw [hc]
  exact eval_jet3_C_mul_boundary c

private lemma evalOne_psOfPolyT (p : PolyT) :
    evalOne (psOfPolyT p) = ptEval (PowerSeries.X : PowerSeries ℚ) 1 0 p := by
  rw [psOfPolyT_def]
  induction p with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    simp only [ptEval_cons, map_add, map_mul, map_pow, evalOne_X, ih]
    congr 1
    congr 1
    induction pvw with
    | nil => simp
    | cons hd' tl' ih' =>
      rcases hd' with ⟨b, pw⟩
      simp only [pvwEval_cons, map_add, map_mul, map_pow, evalOne_C, Polynomial.eval_X, ih']
      congr 1
      congr 1
      induction pw with
      | nil => simp
      | cons hd'' tl'' ih'' =>
        rcases hd'' with ⟨c, k⟩
        simp only [pwEval_cons, map_add, map_mul, map_pow, map_intCast, map_zero, ih'']

private lemma psDvPoly_C (q : ℚ[X]) :
    psDvPoly (PowerSeries.C q) = PowerSeries.C (Polynomial.derivative q) := by
  ext m
  cases m <;> simp [PowerSeries.coeff_C]

private lemma pvwEval_C_X_zero_ps (qvw : PolyVW) :
    pvwEval (PowerSeries.C Polynomial.X) (0 : PowerSeries ℚ[X]) qvw =
      PowerSeries.C (pvwEval Polynomial.X (0 : ℚ[X]) qvw) := by
  induction qvw with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨b, pw⟩
    simp only [pvwEval_cons, map_add, map_mul, map_pow, ih]
    congr 2
    induction pw with
    | nil => simp
    | cons hd' tl' ih' =>
      rcases hd' with ⟨c, k⟩
      simp only [pwEval_cons, map_add, map_mul, map_pow, map_intCast, map_zero, ih']

private lemma pvwDerivV_nil : pvwDerivV [] = [] := rfl
private lemma pvwDerivV_cons_zero (pw : PolyW) (p : PolyVW) :
    pvwDerivV ((0, pw) :: p) = pvwDerivV p := rfl
private lemma pvwDerivV_cons_succ (b : ℕ) (pw : PolyW) (p : PolyVW) :
    pvwDerivV ((b + 1, pw) :: p) =
      pvwInsert b (pwMul [(0, (b : ℤ) + 1)] pw) (pvwDerivV p) := rfl
private lemma ptDerivV_nil : ptDerivV [] = [] := rfl
private lemma ptDerivV_cons (a : ℕ) (pvw : PolyVW) (p : PolyT) :
    ptDerivV ((a, pvw) :: p) = ptInsert a (pvwDerivV pvw) (ptDerivV p) := rfl

private lemma deriv_pvwEval_X_zero (qvw : PolyVW) :
    Polynomial.derivative (pvwEval Polynomial.X (0 : ℚ[X]) qvw) =
      pvwEval Polynomial.X (0 : ℚ[X]) (pvwDerivV qvw) := by
  induction qvw with
  | nil => simp [pvwDerivV_nil]
  | cons hd tl ih =>
    rcases hd with ⟨b, pw⟩
    cases b with
    | zero =>
      have hconst : Polynomial.derivative (pwEval (0 : ℚ[X]) pw) = 0 := by
        induction pw with
        | nil => simp
        | cons hd' tl' ih' =>
          rcases hd' with ⟨c, k⟩
          cases c <;> simp [pwEval_cons, ih']
      simp only [pvwDerivV_cons_zero, pvwEval_cons, pow_zero, mul_one, Polynomial.derivative_add,
        hconst, zero_add, ih]
    | succ b' =>
      have hconst : Polynomial.derivative (pwEval (0 : ℚ[X]) pw) = 0 := by
        induction pw with
        | nil => simp
        | cons hd' tl' ih' =>
          rcases hd' with ⟨c, k⟩
          cases c <;> simp [pwEval_cons, ih']
      simp only [pvwDerivV_cons_succ, pvwEval_cons, pvwEval_insert, Polynomial.derivative_mul,
        hconst, zero_mul, zero_add, Polynomial.derivative_X_pow, ih, pwEval_mul, pwEval_cons,
        pwEval_nil, pow_zero, mul_one, add_zero, map_add, map_natCast]
      push_cast
      ring

private lemma psDvPoly_psOfPolyT (p : PolyT) :
    psDvPoly (psOfPolyT p) = psOfPolyT (ptDerivV p) := by
  rw [psOfPolyT_def, psOfPolyT_def]
  induction p with
  | nil => ext m; simp [ptDerivV_nil]
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    rw [ptDerivV_cons]
    simp only [ptEval_cons, ptEval_insert, psDvPoly_add, psDvPoly_mul, ih]
    have ha0 : psDvPoly ((PowerSeries.X : PowerSeries ℚ[X]) ^ a) = 0 := by
      ext m
      rw [coeff_psDvPoly, PowerSeries.coeff_X_pow]
      split_ifs <;> simp
    rw [ha0, mul_zero, add_zero, pvwEval_C_X_zero_ps, psDvPoly_C, deriv_pvwEval_X_zero,
      pvwEval_C_X_zero_ps]

private lemma evalOne_psDvPoly_psOfPolyT (p : PolyT) :
    evalOne (psDvPoly (psOfPolyT p)) = ptEval (PowerSeries.X : PowerSeries ℚ) 1 0 (ptDerivV p) := by
  rw [psDvPoly_psOfPolyT, evalOne_psOfPolyT]

private lemma evalOne_psDvPoly2_psOfPolyT (p : PolyT) :
    evalOne (psDvPoly (psDvPoly (psOfPolyT p))) =
      ptEval (PowerSeries.X : PowerSeries ℚ) 1 0 (ptDerivV (ptDerivV p)) := by
  rw [psDvPoly_psOfPolyT, psDvPoly_psOfPolyT, evalOne_psOfPolyT]

private lemma evalOne_psDvPoly3_psOfPolyT (p : PolyT) :
    evalOne (psDvPoly (psDvPoly (psDvPoly (psOfPolyT p)))) =
      ptEval (PowerSeries.X : PowerSeries ℚ) 1 0 (ptDerivV (ptDerivV (ptDerivV p))) := by
  rw [psDvPoly_psOfPolyT, psDvPoly_psOfPolyT, psDvPoly_psOfPolyT, evalOne_psOfPolyT]

private def pwEvalAtZero : PolyW → ℤ
  | [] => 0
  | (c, k) :: tl => (if c = 0 then k else 0) + pwEvalAtZero tl

private def pvwEvalAtOneZero : PolyVW → ℤ
  | [] => 0
  | (_, pw) :: tl => pwEvalAtZero pw + pvwEvalAtOneZero tl

private def ptEvalAtOneZero : PolyT → List (ℕ × ℤ)
  | [] => []
  | (a, pvw) :: tl => (a, pvwEvalAtOneZero pvw) :: ptEvalAtOneZero tl

private def ptCoeffAtOneZero (p : PolyT) (d : ℕ) : ℤ :=
  (p.filter fun x ↦ x.1 == d).foldl (fun acc x ↦ acc + pvwEvalAtOneZero x.2) 0

private def ptDegTLeTwo : PolyT → Bool
  | [] => true
  | (a, _) :: tl => decide (a ≤ 2) && ptDegTLeTwo tl

private lemma foldl_add_pvwEvalAtOneZero (l : PolyT) (init : ℤ) :
    l.foldl (fun acc x ↦ acc + pvwEvalAtOneZero x.2) init =
      init + l.foldl (fun acc x ↦ acc + pvwEvalAtOneZero x.2) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + pvwEvalAtOneZero hd.2), ih (pvwEvalAtOneZero hd.2)]
    ring

private lemma ptCoeffAtOneZero_cons (a : ℕ) (pvw : PolyVW) (tl : PolyT) (d : ℕ) :
    ptCoeffAtOneZero ((a, pvw) :: tl) d =
      (if a = d then pvwEvalAtOneZero pvw else 0) + ptCoeffAtOneZero tl d := by
  simp only [ptCoeffAtOneZero, List.filter_cons, beq_iff_eq]
  split_ifs with had
  · simp only [List.foldl_cons, zero_add]
    rw [foldl_add_pvwEvalAtOneZero]
  · simp

private lemma pwEval_zero_eq (pw : PolyW) :
    pwEval (0 : PowerSeries ℚ) pw = (pwEvalAtZero pw : PowerSeries ℚ) := by
  induction pw with
  | nil => simp [pwEvalAtZero]
  | cons hd tl ih =>
    rcases hd with ⟨c, k⟩
    cases c with
    | zero => simp [pwEval_cons, pwEvalAtZero, ih]
    | succ c' => simp [pwEval_cons, pwEvalAtZero, ih]

private lemma pvwEval_one_zero_eq (pvw : PolyVW) :
    pvwEval (1 : PowerSeries ℚ) 0 pvw = (pvwEvalAtOneZero pvw : PowerSeries ℚ) := by
  induction pvw with
  | nil => simp [pvwEvalAtOneZero]
  | cons hd tl ih =>
    rcases hd with ⟨b, pw⟩
    simp [pvwEval_cons, pvwEvalAtOneZero, pwEval_zero_eq, ih]

private lemma ptEval_one_zero_of_degLeTwo (t : PowerSeries ℚ) {p : PolyT}
    (hp : ptDegTLeTwo p = true) :
    ptEval t 1 0 p =
      (ptCoeffAtOneZero p 0 : PowerSeries ℚ) +
        (ptCoeffAtOneZero p 1 : PowerSeries ℚ) * t +
        (ptCoeffAtOneZero p 2 : PowerSeries ℚ) * t ^ 2 := by
  induction p with
  | nil => simp [ptCoeffAtOneZero]
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    simp only [ptDegTLeTwo, Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with ⟨ha2, htl⟩
    simp only [ptEval_cons, pvwEval_one_zero_eq, ptCoeffAtOneZero_cons, ih htl]
    rcases a with _ | _ | _ | a
    · simp; ring
    · simp; ring
    · simp; ring
    · omega

private def checkCoeffsAtOneZero (p : PolyT) (c0 c1 c2 : ℤ) : Bool :=
  ptDegTLeTwo p && (ptCoeffAtOneZero p 0 == c0) && (ptCoeffAtOneZero p 1 == c1) &&
    (ptCoeffAtOneZero p 2 == c2)

private lemma ptEval_one_zero_of_check (t : PowerSeries ℚ) (p : PolyT) (c0 c1 c2 : ℤ)
    (h : checkCoeffsAtOneZero p c0 c1 c2 = true) :
    ptEval t 1 0 p =
      (c0 : PowerSeries ℚ) + (c1 : PowerSeries ℚ) * t + (c2 : PowerSeries ℚ) * t ^ 2 := by
  simp only [checkCoeffsAtOneZero, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hdeg, h0⟩, h1⟩, h2⟩
  rw [ptEval_one_zero_of_degLeTwo t hdeg, h0, h1, h2]

private lemma ptEval_L1_coeffs_at_one (t : PowerSeries ℚ) :
    ptEval t 1 0 ptCt_v = 2 * t ∧
    ptEval t 1 0 ptCv_v = 0 ∧
    ptEval t 1 0 ptC0_v = 0 ∧
    ptEval t 1 0 ptPG1_v = 0 ∧
    ptEval t 1 0 (ptDerivV ptCt_v) = 16 * t - 2 ∧
    ptEval t 1 0 (ptDerivV ptCv_v) = -2 * t ∧
    ptEval t 1 0 (ptDerivV ptC0_v) = 15 * t - 5 ∧
    ptEval t 1 0 (ptDerivV ptPG1_v) = 0 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV ptCt_v)) = -4 * t ^ 2 + 60 * t - 4 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV ptCv_v)) = -14 * t - 2 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV ptC0_v)) = 60 * t - 20 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV ptPG1_v)) = -12 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV (ptDerivV ptCt_v))) = -36 * t ^ 2 + 108 * t - 12 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV (ptDerivV ptCv_v))) = -42 * t ∧
    ptEval t 1 0 (ptDerivV (ptDerivV (ptDerivV ptC0_v))) = 90 * t - 30 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV (ptDerivV ptPG1_v))) = -24 * t - 102 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ptEval_one_zero_of_check t _ 0 2 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 0 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 0 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 0 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-2) 16 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 (-2) 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-5) 15 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 0 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-4) 60 (-4) (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-2) (-14) 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-20) 60 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-12) 0 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-12) 108 (-36) (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 (-42) 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-30) 90 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-102) (-24) 0 (by decide)]; push_cast; ring

private lemma ptEval_L2_coeffs_at_one (t : PowerSeries ℚ) :
    ptEval t 1 0 ptCG2_v = 0 ∧
    ptEval t 1 0 ptCG1_v = 0 ∧
    ptEval t 1 0 ptCG0_v = -12 * t ∧
    ptEval t 1 0 ptPG2_v = 0 ∧
    ptEval t 1 0 (ptDerivV ptCG2_v) = 0 ∧
    ptEval t 1 0 (ptDerivV ptCG1_v) = 2 * t ∧
    ptEval t 1 0 (ptDerivV ptCG0_v) = t ^ 2 - 30 * t + 1 ∧
    ptEval t 1 0 (ptDerivV ptPG2_v) = 0 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV ptCG2_v)) = 8 * t ∧
    ptEval t 1 0 (ptDerivV (ptDerivV ptCG1_v)) = -2 * t ^ 2 + 20 * t - 2 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV ptCG0_v)) = 28 * t ^ 2 - 96 * t - 20 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV ptPG2_v)) = 0 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV (ptDerivV ptCG2_v))) = -6 * t ^ 2 + 84 * t - 6 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV (ptDerivV ptCG1_v))) = -30 * t ^ 2 + 102 * t - 12 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV (ptDerivV ptCG0_v))) = 222 * t ^ 2 - 252 * t + 6 ∧
    ptEval t 1 0 (ptDerivV (ptDerivV (ptDerivV ptPG2_v))) = -126 * t - 90 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ptEval_one_zero_of_check t _ 0 0 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 0 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 (-12) 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 0 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 0 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 2 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 1 (-30) 1 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 0 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 8 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-2) 20 (-2) (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-20) (-96) 28 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 0 0 0 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-6) 84 (-6) (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-12) 102 (-30) (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ 6 (-252) 222 (by decide)]; push_cast; ring
  · rw [ptEval_one_zero_of_check t _ (-90) (-126) 0 (by decide)]; push_cast; ring

private lemma jet_eq_E1 :
    let t : PowerSeries ℚ := PowerSeries.X
    let A0 := semiAOneSeries
    let A1 := evalOne (psDvPoly semiAPolySeries)
    16 * A0 * t - 12 * A0 - 8 * A1 * t + 28 * t * thetaT A0 + 4 * t * thetaT A1 -
      4 * thetaT A0 + 12 = 0 := by
  have h := evalOne_jet2_L1Poly
  rw [L1Poly_def] at h
  have hth_ofNat : ∀ (k : ℕ) [k.AtLeastTwo] (f : PowerSeries ℚ),
      thetaT (OfNat.ofNat k * f) = OfNat.ofNat k * thetaT f := fun k _ f ↦ by
    have hk : (OfNat.ofNat k : PowerSeries ℚ) = PowerSeries.C (OfNat.ofNat k : ℚ) := rfl
    rw [hk, thetaT.leibniz, thetaT_C, smul_zero, add_zero, smul_eq_mul]
  simp only [psDvPoly_sub, psDvPoly_add, psDvPoly_mul, psDvPoly_thetaT, map_sub, map_add,
    map_mul, map_zero, evalOne_psOfPolyT, evalOne_psDvPoly_psOfPolyT,
    evalOne_psDvPoly2_psOfPolyT, evalOne_semiGPolySeries, evalOne_psDvPoly_semiGPolySeries,
    evalOne_psDvPoly2_semiGPolySeries, evalOne_thetaT, hth_ofNat] at h
  obtain ⟨hct0, hcv0, hc00, _, hct1, hcv1, hc01, hpg1, hct2, hcv2, hc02, hpg2, _, _, _, _⟩ :=
    ptEval_L1_coeffs_at_one (PowerSeries.X : PowerSeries ℚ)
  simp only [hct0, hcv0, hc00, hct1, hcv1, hc01, hpg1, hct2, hcv2, hc02, hpg2] at h
  linear_combination h

private lemma jet_eq_E4 :
    let t : PowerSeries ℚ := PowerSeries.X
    let A0 := semiAOneSeries
    let A1 := evalOne (psDvPoly semiAPolySeries)
    let A2 := evalOne (psDvPoly (psDvPoly semiAPolySeries))
    156 * A0 * t - 102 * A0 - 30 * A1 * t - 42 * A1 - 18 * A2 * t - 12 * t ^ 2 * thetaT A0 +
      264 * t * thetaT A0 + 108 * t * thetaT A1 + 6 * t * thetaT A2 + 24 * t -
      24 * thetaT A0 - 12 * thetaT A1 + 102 = 0 := by
  have h := evalOne_jet3_L1Poly
  rw [L1Poly_def] at h
  have hth_ofNat : ∀ (k : ℕ) [k.AtLeastTwo] (f : PowerSeries ℚ),
      thetaT (OfNat.ofNat k * f) = OfNat.ofNat k * thetaT f := fun k _ f ↦ by
    have hk : (OfNat.ofNat k : PowerSeries ℚ) = PowerSeries.C (OfNat.ofNat k : ℚ) := rfl
    rw [hk, thetaT.leibniz, thetaT_C, smul_zero, add_zero, smul_eq_mul]
  simp only [psDvPoly_sub, psDvPoly_add, psDvPoly_mul, psDvPoly_thetaT, map_sub, map_add,
    map_mul, map_zero, evalOne_psOfPolyT, evalOne_psDvPoly_psOfPolyT,
    evalOne_psDvPoly2_psOfPolyT, evalOne_psDvPoly3_psOfPolyT, evalOne_semiGPolySeries,
    evalOne_psDvPoly_semiGPolySeries, evalOne_psDvPoly2_semiGPolySeries,
    evalOne_psDvPoly3_semiGPolySeries, evalOne_thetaT, hth_ofNat] at h
  obtain ⟨hct0, hcv0, hc00, _, hct1, hcv1, hc01, hpg1, hct2, hcv2, hc02, _,
    hct3, hcv3, hc03, hpg3⟩ := ptEval_L1_coeffs_at_one (PowerSeries.X : PowerSeries ℚ)
  simp only [hct0, hcv0, hc00, hct1, hcv1, hc01, hpg1, hct2, hcv2, hc02,
    hct3, hcv3, hc03, hpg3] at h
  linear_combination h

private lemma jet_eq_E3 :
    let t : PowerSeries ℚ := PowerSeries.X
    let A0 := semiAOneSeries
    let A1 := evalOne (psDvPoly semiAPolySeries)
    let A2 := evalOne (psDvPoly (psDvPoly semiAPolySeries))
    36 * A0 * t ^ 2 - 18 * A0 * t - 90 * A0 - 18 * A1 * t ^ 2 + 216 * A1 * t - 18 * A1 +
      54 * A2 * t + 126 * t + 90 = 0 := by
  have h := evalOne_jet3_L2Poly
  rw [L2Poly_def] at h
  simp only [psDvPoly_sub, psDvPoly_add, psDvPoly_mul, map_sub, map_add, map_mul,
    evalOne_psOfPolyT, evalOne_psDvPoly_psOfPolyT, evalOne_psDvPoly2_psOfPolyT,
    evalOne_psDvPoly3_psOfPolyT, evalOne_semiGPolySeries, evalOne_psDvPoly_semiGPolySeries,
    evalOne_psDvPoly2_semiGPolySeries, evalOne_psDvPoly3_semiGPolySeries] at h
  obtain ⟨hcg20, hcg10, hcg00, _, hcg21, hcg11, hcg01, hpg21, hcg22, hcg12, hcg02, _,
    hcg23, hcg13, hcg03, hpg23⟩ := ptEval_L2_coeffs_at_one (PowerSeries.X : PowerSeries ℚ)
  simp only [hcg20, hcg10, hcg00, hcg21, hcg11, hcg01, hpg21, hcg22, hcg12, hcg02,
    hcg23, hcg13, hcg03, hpg23] at h
  linear_combination h

/-- Division-free second-order Euler ODE satisfied by `semiAOneSeries = A(t, 1)` in
`PowerSeries ℚ`:
`(t^2 + 11t - 1) θ_t^2 A_0 + (-t^2 + 33t - 7) θ_t A_0 + (16t - 12) A_0 + (4t + 12) = 0`. -/
theorem thetaT_ode_A0 :
    let t : PowerSeries ℚ := PowerSeries.X
    let A0 := semiAOneSeries
    (t ^ 2 + 11 * t - 1) * thetaT (thetaT A0) + (-t ^ 2 + 33 * t - 7) * thetaT A0 +
      (16 * t - 12) * A0 + (4 * t + 12) = 0 := by
  dsimp only
  set t : PowerSeries ℚ := PowerSeries.X
  set A0 := semiAOneSeries
  set A1 := evalOne (psDvPoly semiAPolySeries)
  set A2 := evalOne (psDvPoly (psDvPoly semiAPolySeries))
  have ht_th : thetaT t = t := thetaT_X
  have ht2_th : thetaT (t ^ 2) = 2 * t ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, deriv_pow_succ, ht_th]
    push_cast
    ring
  have h1_th : thetaT (1 : PowerSeries ℚ) = 0 := thetaT.map_one_eq_zero
  have hof_th : ∀ n : ℕ, thetaT (OfNat.ofNat n : PowerSeries ℚ) = 0 := by
    rintro (_ | _ | k)
    · exact map_zero thetaT
    · exact h1_th
    · exact thetaT_C (OfNat.ofNat (k + 2) : ℚ)
  have hE1 : 16 * A0 * t - 12 * A0 - 8 * A1 * t + 28 * t * thetaT A0 + 4 * t * thetaT A1 -
      4 * thetaT A0 + 12 = 0 := jet_eq_E1
  have hE4 : 156 * A0 * t - 102 * A0 - 30 * A1 * t - 42 * A1 - 18 * A2 * t -
      12 * t ^ 2 * thetaT A0 + 264 * t * thetaT A0 + 108 * t * thetaT A1 + 6 * t * thetaT A2 +
      24 * t - 24 * thetaT A0 - 12 * thetaT A1 + 102 = 0 := jet_eq_E4
  have hE3 : 36 * A0 * t ^ 2 - 18 * A0 * t - 90 * A0 - 18 * A1 * t ^ 2 + 216 * A1 * t -
      18 * A1 + 54 * A2 * t + 126 * t + 90 = 0 := jet_eq_E3
  have hdE3 : thetaT (36 * A0 * t ^ 2 - 18 * A0 * t - 90 * A0 - 18 * A1 * t ^ 2 +
      216 * A1 * t - 18 * A1 + 54 * A2 * t + 126 * t + 90) = 0 := by
    rw [hE3, map_zero]
  simp only [map_sub, map_add, thetaT.leibniz, ht_th, ht2_th, hof_th, smul_eq_mul,
    mul_zero, add_zero] at hdE3
  have hcomb :
      180 * (3 * t - 1) *
        (A0 * (3 - 6 * t) + 7 * A1 * t + 2 * t + thetaT A0 * (-t ^ 2 - 11 * t + 1) - 3) = 0 := by
    linear_combination (-9 * t ^ 2 - 378 * t + 45) * hE1 + (8 * t) * hE3 + (18 * t) * hE4 -
      (2 * t) * hdE3
  have h3t1_ne : (3 * t - 1 : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    simp [t] at hc
  have hQA1 :
      A0 * (3 - 6 * t) + 7 * A1 * t + 2 * t + thetaT A0 * (-t ^ 2 - 11 * t + 1) - 3 = 0 := by
    rcases mul_eq_zero.mp hcomb with hleft | hright
    · rcases mul_eq_zero.mp hleft with h180 | h3t
      · have h180' : PowerSeries.C (180 : ℚ) = 0 := h180
        have hc := congrArg PowerSeries.constantCoeff h180'
        rw [PowerSeries.constantCoeff_C] at hc
        norm_num at hc
      · exact absurd h3t h3t1_ne
    · exact hright
  have hdQA1 :
      thetaT (A0 * (3 - 6 * t) + 7 * A1 * t + 2 * t +
        thetaT A0 * (-t ^ 2 - 11 * t + 1) - 3) = 0 := by
    rw [hQA1, map_zero]
  simp only [map_sub, map_add, map_neg, thetaT.leibniz, ht_th, ht2_th, h1_th, hof_th,
    smul_eq_mul, mul_zero, add_zero] at hdQA1
  have h4ode :
      4 * ((t ^ 2 + 11 * t - 1) * thetaT (thetaT A0) + (-t ^ 2 + 33 * t - 7) * thetaT A0 +
        (16 * t - 12) * A0 + (4 * t + 12)) = 0 := by
    linear_combination 7 * hE1 - 4 * hdQA1 + 12 * hQA1
  rcases mul_eq_zero.mp h4ode with h4 | hode
  · have h4' : PowerSeries.C (4 : ℚ) = 0 := h4
    have hc := congrArg PowerSeries.constantCoeff h4'
    rw [PowerSeries.constantCoeff_C] at hc
    norm_num at hc
  · exact hode

private lemma coeff_semiAOneSeries (n : ℕ) :
    PowerSeries.coeff n semiAOneSeries = ((invSeqStabilizeSet n 1).card : ℚ) := by
  rw [semiAOneSeries_def, coeff_evalOne, coeff_semiAPolySeries, semiAPolyCoeff_def]
  cases n with
  | zero =>
    have h0 : invSeqStabilizeSet 0 1 = {⊥} := by
      ext σ
      have hσ : σ = (⊥ : Combinatorics.InversionSequence 0) := Subsingleton.elim σ ⊥
      subst hσ
      simp only [Finset.mem_singleton, mem_invSeqStabilizeSet_one_iff]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨?_, ?_⟩⟩
      · rintro ⟨a, _⟩; exact a.elim0
      · rintro ⟨a, _⟩; exact a.elim0
    simp [h0]
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have heval : (semiBaxterBiv (k + 1) (1 : ℚ[X]) Polynomial.X).eval 1 =
        semiBaxterBiv (k + 1) (1 : ℚ) 1 := by
      rw [semiBaxterBiv_of_pos (by omega : 1 ≤ k + 1),
        semiBaxterBiv_of_pos (by omega : 1 ≤ k + 1), ← Polynomial.coe_evalRingHom, map_sum]
      simp
    rw [heval, semiBaxterBiv_one_one (by omega : 1 ≤ k + 1)]

private lemma coeff_ode_shift (m : ℕ) :
    -(((m : ℚ) + 6) * ((m : ℚ) + 5)) * ((invSeqStabilizeSet (m + 2) 1).card : ℚ) +
      (11 * ((m : ℚ) + 2) ^ 2 + 11 * ((m : ℚ) + 2) - 6) *
        ((invSeqStabilizeSet (m + 1) 1).card : ℚ) +
      (((m : ℚ) - 1) * (m : ℚ)) * ((invSeqStabilizeSet m 1).card : ℚ) = 0 := by
  set t : PowerSeries ℚ := PowerSeries.X
  set A0 := semiAOneSeries
  have h11 : (11 : PowerSeries ℚ) = PowerSeries.C 11 := rfl
  have h33 : (33 : PowerSeries ℚ) = PowerSeries.C 33 := rfl
  have h7 : (7 : PowerSeries ℚ) = PowerSeries.C 7 := rfl
  have h16 : (16 : PowerSeries ℚ) = PowerSeries.C 16 := rfl
  have h12 : (12 : PowerSeries ℚ) = PowerSeries.C 12 := rfl
  have h4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
  have h0 :
      t ^ 2 * thetaT (thetaT A0) + PowerSeries.C 11 * (t * thetaT (thetaT A0)) -
        thetaT (thetaT A0) - t ^ 2 * thetaT A0 + PowerSeries.C 33 * (t * thetaT A0) -
        PowerSeries.C 7 * thetaT A0 + PowerSeries.C 16 * (t * A0) - PowerSeries.C 12 * A0 +
        PowerSeries.C 4 * t + PowerSeries.C 12 = 0 := by
    have hode := thetaT_ode_A0
    dsimp only at hode
    rw [h11, h33, h7, h16, h12, h4] at hode
    linear_combination hode
  have h := congrArg (PowerSeries.coeff (m + 2)) h0
  have hX2 : ∀ f : PowerSeries ℚ,
      PowerSeries.coeff (m + 2) (t ^ 2 * f) = PowerSeries.coeff m f := fun f ↦ by
    dsimp only [t]
    rw [PowerSeries.coeff_X_pow_mul']
    simp
  have hX1 : ∀ f : PowerSeries ℚ,
      PowerSeries.coeff (m + 2) (t * f) = PowerSeries.coeff (m + 1) f := fun f ↦ by
    dsimp only [t]
    rw [PowerSeries.coeff_succ_X_mul]
  have hX1_const : PowerSeries.coeff (m + 2) t = 0 := by
    dsimp only [t]
    rw [PowerSeries.coeff_X]
    simp
  simp only [map_add, map_sub, map_zero, PowerSeries.coeff_C_mul, hX2, hX1, hX1_const,
    PowerSeries.coeff_C, mul_zero, add_zero, coeff_thetaT, A0, coeff_semiAOneSeries] at h
  push_cast at h ⊢
  linear_combination h

end BoundaryJetElimination

end Papers.arxiv_2608_24476.SemiBaxter

namespace Papers.arxiv_2608_24476

open Finset
open Papers.arxiv_2608_24476.SemiBaxter

section Section5Corollary

/-- Base case $n = 0$ of the Section 5 Corollary: $|I_{0,1}| = 1$. -/
theorem card_invSeqStabilizeSet_zero_one :
    (invSeqStabilizeSet 0 1).card = 1 := by
  have h0 : invSeqStabilizeSet 0 1 = {⊥} := by
    ext σ
    have hσ : σ = (⊥ : Combinatorics.InversionSequence 0) := Subsingleton.elim σ ⊥
    subst hσ
    simp only [Finset.mem_singleton, mem_invSeqStabilizeSet_one_iff]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨a, _⟩; exact a.elim0
    · rintro ⟨a, _⟩; exact a.elim0
  rw [h0, Finset.card_singleton]

/-- Base case $n = 1$ of the Section 5 Corollary: $|I_{1,1}| = 1$. -/
theorem card_invSeqStabilizeSet_one_one :
    (invSeqStabilizeSet 1 1).card = 1 := by
  have h : ((invSeqStabilizeSet 1 1).card : ℚ) = 1 := by
    rw [← semiBaxterBiv_one_one le_rfl, semiBaxterBiv_one, one_mul]
  exact Nat.cast_injective h

/-- Section 5 Corollary (rational form, `v1.tex` line 423): for every $n \ge 2$,
$$|I_{n,1}| = \frac{11n^2 + 11n - 6}{(n + 4)(n + 3)} |I_{n-1,1}| +
  \frac{(n - 3)(n - 2)}{(n + 4)(n + 3)} |I_{n-2,1}|.$$ -/
theorem card_invSeqStabilizeSet_one_recurrence_rat {n : ℕ} (hn : 2 ≤ n) :
    ((invSeqStabilizeSet n 1).card : ℚ) =
      (11 * (n : ℚ) ^ 2 + 11 * (n : ℚ) - 6) / (((n : ℚ) + 4) * ((n : ℚ) + 3)) *
        ((invSeqStabilizeSet (n - 1) 1).card : ℚ) +
      (((n : ℚ) - 3) * ((n : ℚ) - 2)) / (((n : ℚ) + 4) * ((n : ℚ) + 3)) *
        ((invSeqStabilizeSet (n - 2) 1).card : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm := coeff_ode_shift m
  have hsub1 : 2 + m - 1 = m + 1 := by omega
  have hsub2 : 2 + m - 2 = m := by omega
  have hadd : 2 + m = m + 2 := by omega
  rw [hsub1, hsub2, hadd]
  have hden : (((m + 2 : ℕ) : ℚ) + 4) * (((m + 2 : ℕ) : ℚ) + 3) ≠ 0 := by
    push_cast
    positivity
  field_simp [hden]
  push_cast at hm ⊢
  linear_combination -hm

/-- Section 5 Corollary (cleared-denominator integer form): for every $n \ge 2$,
$$(n + 4)(n + 3)|I_{n,1}| = (11n^2 + 11n - 6)|I_{n-1,1}| + (n - 3)(n - 2)|I_{n-2,1}|.$$ -/
theorem card_invSeqStabilizeSet_one_recurrence_int {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℤ) + 4) * ((n : ℤ) + 3) * ((invSeqStabilizeSet n 1).card : ℤ) =
      (11 * (n : ℤ) ^ 2 + 11 * (n : ℤ) - 6) * ((invSeqStabilizeSet (n - 1) 1).card : ℤ) +
        ((n : ℤ) - 3) * ((n : ℤ) - 2) * ((invSeqStabilizeSet (n - 2) 1).card : ℤ) := by
  have hrat := card_invSeqStabilizeSet_one_recurrence_rat hn
  have hden : (((n : ℚ) + 4) * ((n : ℚ) + 3)) ≠ 0 := by positivity
  have hq :
      ((n : ℚ) + 4) * ((n : ℚ) + 3) * ((invSeqStabilizeSet n 1).card : ℚ) =
        (11 * (n : ℚ) ^ 2 + 11 * (n : ℚ) - 6) * ((invSeqStabilizeSet (n - 1) 1).card : ℚ) +
          ((n : ℚ) - 3) * ((n : ℚ) - 2) * ((invSeqStabilizeSet (n - 2) 1).card : ℚ) := by
    calc
      ((n : ℚ) + 4) * ((n : ℚ) + 3) * ((invSeqStabilizeSet n 1).card : ℚ)
        = ((n : ℚ) + 4) * ((n : ℚ) + 3) *
            ((11 * (n : ℚ) ^ 2 + 11 * (n : ℚ) - 6) / (((n : ℚ) + 4) * ((n : ℚ) + 3)) *
              ((invSeqStabilizeSet (n - 1) 1).card : ℚ) +
            (((n : ℚ) - 3) * ((n : ℚ) - 2)) / (((n : ℚ) + 4) * ((n : ℚ) + 3)) *
              ((invSeqStabilizeSet (n - 2) 1).card : ℚ)) := by rw [hrat]
      _ = (11 * (n : ℚ) ^ 2 + 11 * (n : ℚ) - 6) * ((invSeqStabilizeSet (n - 1) 1).card : ℚ) +
            ((n : ℚ) - 3) * ((n : ℚ) - 2) * ((invSeqStabilizeSet (n - 2) 1).card : ℚ) := by
          field_simp [hden]
  exact_mod_cast hq

/-- Section 5 Corollary (natural-number form for $n \ge 3$):
$$(n + 4)(n + 3)|I_{n,1}| = (11n^2 + 11n - 6)|I_{n-1,1}| + (n - 3)(n - 2)|I_{n-2,1}|.$$ -/
theorem card_invSeqStabilizeSet_one_recurrence_nat {n : ℕ} (hn : 3 ≤ n) :
    (n + 4) * (n + 3) * (invSeqStabilizeSet n 1).card =
      (11 * n ^ 2 + 11 * n - 6) * (invSeqStabilizeSet (n - 1) 1).card +
        (n - 3) * (n - 2) * (invSeqStabilizeSet (n - 2) 1).card := by
  have hint := card_invSeqStabilizeSet_one_recurrence_int (by omega : 2 ≤ n)
  have h1 : 6 ≤ 11 * n ^ 2 + 11 * n := by nlinarith
  have h2 : 3 ≤ n := hn
  have h3 : 2 ≤ n := by omega
  zify [h1, h2, h3]
  exact hint

/-- Small-$n$ semi-Baxter count ($n = 2$, OEIS A117106): $|I_{2,1}| = 2$. -/
theorem card_invSeqStabilizeSet_two_one :
    (invSeqStabilizeSet 2 1).card = 2 := by
  have hint := card_invSeqStabilizeSet_one_recurrence_int le_rfl
  rw [card_invSeqStabilizeSet_one_one, card_invSeqStabilizeSet_zero_one] at hint
  norm_num at hint
  omega

/-- Small-$n$ semi-Baxter count ($n = 3$, OEIS A117106): $|I_{3,1}| = 6$. -/
theorem card_invSeqStabilizeSet_three_one :
    (invSeqStabilizeSet 3 1).card = 6 := by
  have hnat := card_invSeqStabilizeSet_one_recurrence_nat le_rfl
  rw [card_invSeqStabilizeSet_two_one, card_invSeqStabilizeSet_one_one] at hnat
  omega

/-- Small-$n$ semi-Baxter count ($n = 4$, OEIS A117106): $|I_{4,1}| = 23$. -/
theorem card_invSeqStabilizeSet_four_one :
    (invSeqStabilizeSet 4 1).card = 23 := by
  have hnat := card_invSeqStabilizeSet_one_recurrence_nat (by omega : 3 ≤ 4)
  rw [card_invSeqStabilizeSet_three_one, card_invSeqStabilizeSet_two_one] at hnat
  omega

/-- Small-$n$ semi-Baxter count ($n = 5$, OEIS A117106): $|I_{5,1}| = 104$. -/
theorem card_invSeqStabilizeSet_five_one :
    (invSeqStabilizeSet 5 1).card = 104 := by
  have hnat := card_invSeqStabilizeSet_one_recurrence_nat (by omega : 3 ≤ 5)
  rw [card_invSeqStabilizeSet_four_one, card_invSeqStabilizeSet_three_one] at hnat
  omega

end Section5Corollary

end Papers.arxiv_2608_24476
