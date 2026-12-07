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

public import Papers.arxiv_2608_24476.SemiBaxterDerivations
public import Papers.arxiv_2608_24476.SemiBaxterCerts

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differential Elimination and Boundary Divisibility Invariance for Semi-Baxter Series

Chain-rule elimination of the algebraic root $w(t, V_0)$ from the first- and second-order
$v$- and $t$-derivatives of $G(V_0) - G(w) = P(V_0, w)$, `Q`-divisibility invariance for the
linear differential forms $L_1(G)$ and $L_2(G)$, exact divisibility by $X^2 (X - 1)$, and
$X$-independence of the quotients (supporting Section 5 of `arXiv:2608.24476v2`).

## Main declarations

- `Papers.arxiv_2608_24476.SemiBaxter.psOfPolyT`,
  `Papers.arxiv_2608_24476.SemiBaxter.L1Poly`,
  `Papers.arxiv_2608_24476.SemiBaxter.L2Poly`: power-series specialization of `PolyT`
  coefficients and the linear differential combinations $L_1(G), L_2(G)$ in `PowerSeries ℚ[X]`.
- `Papers.arxiv_2608_24476.SemiBaxter.evalAt_L1Poly_invariance`,
  `Papers.arxiv_2608_24476.SemiBaxter.evalAt_L2Poly_invariance`: kernel-point invariance
  $V_0^2(V_0 - 1) L_i(G)(w) = w^2(w - 1) L_i(G)(V_0)$ for $i = 1, 2$.
- `Papers.arxiv_2608_24476.SemiBaxter.coeff_L1Poly_eq_mul_boundary`,
  `Papers.arxiv_2608_24476.SemiBaxter.coeff_L2Poly_eq_mul_boundary`: exact boundary
  factorization $[t^n] L_i(G) = c_{i,n} X^2 (X - 1)$ with $c_{i,n} \in \mathbb{Q}$.

## Source correspondence

- Supporting elimination and invariance lemmas for `v1.tex`,
  Section 5: D-finite recurrence corollary for $|I_{n,1}|$.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_24476.SemiBaxter

open Finset
open Papers.arxiv_2608_24476

section ChainRuleElimination

private lemma pwDeriv_nil : pwDeriv [] = [] := rfl
private lemma pwDeriv_cons_zero (k : ℤ) (p : PolyW) : pwDeriv ((0, k) :: p) = pwDeriv p := rfl
private lemma pwDeriv_cons_succ (c : ℕ) (k : ℤ) (p : PolyW) :
    pwDeriv ((c + 1, k) :: p) = pwInsert c (k * (c + 1 : ℤ)) (pwDeriv p) := rfl

private lemma pvwDerivV_nil : pvwDerivV [] = [] := rfl
private lemma pvwDerivV_cons_zero (pw : PolyW) (p : PolyVW) :
    pvwDerivV ((0, pw) :: p) = pvwDerivV p := rfl
private lemma pvwDerivV_cons_succ (b : ℕ) (pw : PolyW) (p : PolyVW) :
    pvwDerivV ((b + 1, pw) :: p) =
      pvwInsert b (pwMul [(0, (b + 1 : ℤ))] pw) (pvwDerivV p) := rfl

private lemma pvwDerivW_nil : pvwDerivW [] = [] := rfl
private lemma pvwDerivW_cons (b : ℕ) (pw : PolyW) (p : PolyVW) :
    pvwDerivW ((b, pw) :: p) = pvwInsert b (pwDeriv pw) (pvwDerivW p) := rfl

private lemma ptDerivV_nil : ptDerivV [] = [] := rfl
private lemma ptDerivV_cons (a : ℕ) (pvw : PolyVW) (p : PolyT) :
    ptDerivV ((a, pvw) :: p) = ptInsert a (pvwDerivV pvw) (ptDerivV p) := rfl

private lemma ptDerivW_nil : ptDerivW [] = [] := rfl
private lemma ptDerivW_cons (a : ℕ) (pvw : PolyVW) (p : PolyT) :
    ptDerivW ((a, pvw) :: p) = ptInsert a (pvwDerivW pvw) (ptDerivW p) := rfl

private lemma pwEval_psDv_wSer (pw : PolyW) :
    psDv (pwEval wSer pw) = pwEval wSer (pwDeriv pw) * psDv wSer := by
  induction pw with
  | nil => simp [pwDeriv_nil]
  | cons hd tl ih =>
    rcases hd with ⟨c, k⟩
    cases c with
    | zero =>
      simp only [pwDeriv_cons_zero, pwEval_cons, pow_zero, mul_one, map_add, psDv.map_intCast,
        zero_add]
      exact ih
    | succ c' =>
      rw [pwDeriv_cons_succ, pwEval_cons, pwEval_insert, map_add, psDv.leibniz,
        psDv.map_intCast, smul_zero, smul_eq_mul, add_zero, deriv_pow_succ, ih]
      push_cast
      ring

private lemma pvwEval_psDv_V0_wSer (pvw : PolyVW) :
    psDv (pvwEval V0 wSer pvw) =
      pvwEval V0 wSer (pvwDerivV pvw) + pvwEval V0 wSer (pvwDerivW pvw) * psDv wSer := by
  induction pvw with
  | nil => simp [pvwDerivV_nil, pvwDerivW_nil]
  | cons hd tl ih =>
    rcases hd with ⟨b, pw⟩
    cases b with
    | zero =>
      simp only [pvwDerivV_cons_zero, pvwDerivW_cons, pvwEval_cons, pow_zero, mul_one, map_add,
        pwEval_psDv_wSer, pvwEval_insert, ih]
      ring
    | succ b' =>
      rw [pvwDerivV_cons_succ, pvwDerivW_cons, pvwEval_cons, pvwEval_insert,
        pwEval_mul wSer [(0, ↑b' + 1)] pw,
        map_add, psDv.leibniz, pwEval_psDv_wSer, deriv_pow_succ, pvwEval_insert, psDv_V0, mul_one,
        pwEval_cons, pwEval_nil, pow_zero, mul_one, add_zero, smul_eq_mul, ih]
      push_cast
      ring

private lemma psDv_ptEval_V0_wSer (p : PolyT) :
    psDv (ptEval PowerSeries.X V0 wSer p) =
      ptEval PowerSeries.X V0 wSer (ptDerivV p) +
        ptEval PowerSeries.X V0 wSer (ptDerivW p) * psDv wSer := by
  induction p with
  | nil => simp [ptDerivV_nil, ptDerivW_nil]
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    cases a with
    | zero =>
      simp only [ptDerivV_cons, ptDerivW_cons, ptEval_cons, ptEval_insert, pow_zero, mul_one,
        map_add, pvwEval_psDv_V0_wSer, ih]
      ring
    | succ a' =>
      rw [ptDerivV_cons, ptDerivW_cons, ptEval_cons, ptEval_insert, map_add, psDv.leibniz,
        deriv_pow_succ, psDv_X, pvwEval_psDv_V0_wSer, ptEval_insert, smul_eq_mul, smul_eq_mul,
        mul_zero, mul_zero, zero_add, ih]
      ring

private lemma pwEval_thetaT_wSer (pw : PolyW) :
    thetaT (pwEval wSer pw) = pwEval wSer (pwDeriv pw) * thetaT wSer := by
  have hint : ∀ z : ℤ, thetaT (z : PowerSeries (RatFunc ℚ)) = 0 := fun z ↦ by simp
  induction pw with
  | nil => simp [pwDeriv_nil]
  | cons hd tl ih =>
    rcases hd with ⟨c, k⟩
    cases c with
    | zero =>
      rw [pwDeriv_cons_zero, pwEval_cons, pow_zero, mul_one, map_add, hint, zero_add]
      exact ih
    | succ c' =>
      rw [pwDeriv_cons_succ, pwEval_cons, pwEval_insert, map_add, thetaT.leibniz, hint,
        smul_zero, smul_eq_mul, add_zero, deriv_pow_succ, ih]
      push_cast
      ring

private lemma pvwEval_thetaT_V0_wSer (pvw : PolyVW) :
    thetaT (pvwEval V0 wSer pvw) = pvwEval V0 wSer (pvwDerivW pvw) * thetaT wSer := by
  induction pvw with
  | nil => simp [pvwDerivW_nil]
  | cons hd tl ih =>
    rcases hd with ⟨b, pw⟩
    cases b with
    | zero =>
      simp only [pvwDerivW_cons, pvwEval_cons, pvwEval_insert, pow_zero, mul_one, map_add,
        pwEval_thetaT_wSer, ih]
      ring
    | succ b' =>
      rw [pvwDerivW_cons, pvwEval_cons, pvwEval_insert, map_add, thetaT.leibniz, deriv_pow_succ,
        thetaT_V0, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, zero_add, pwEval_thetaT_wSer, ih]
      ring

private lemma thetaT_ptEval_tZero {p : PolyT} (hp : ∀ a pvw, (a, pvw) ∈ p → a = 0) :
    thetaT (ptEval PowerSeries.X V0 wSer p) =
      ptEval PowerSeries.X V0 wSer (ptDerivW p) * thetaT wSer := by
  induction p with
  | nil => simp [ptDerivW_nil]
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    have ha : a = 0 := hp a pvw List.mem_cons_self
    subst ha
    simp only [ptDerivW_cons, ptEval_cons, ptEval_insert, pow_zero, mul_one, map_add,
      pvwEval_thetaT_V0_wSer]
    rw [ih (fun a' pvw' hm ↦ hp a' pvw' (List.mem_cons_of_mem _ hm))]
    ring

private lemma ptQ_V0_wSer_eq_zero : ptEval PowerSeries.X V0 wSer ptQ = 0 := by
  rw [ptQ_eval]
  exact wSer_quad_eq

private lemma ptQw_V0_wSer_ne_zero : ptEval PowerSeries.X V0 wSer ptQw ≠ 0 := by
  intro h0
  have hc := congrArg PowerSeries.constantCoeff h0
  rw [ptQw_eval] at hc
  simp only [map_sub, map_mul, map_one, map_ofNat, PowerSeries.constantCoeff_X, zero_mul,
    zero_sub, map_zero, V0_def, PowerSeries.constantCoeff_C, neg_eq_zero] at hc
  exact v0K_sub_one_ne_zero hc

private lemma ptQv_V0_wSer_ne_zero : ptEval PowerSeries.X V0 wSer ptQv ≠ 0 := by
  intro h0
  have hc := congrArg PowerSeries.constantCoeff h0
  rw [ptQv_eval] at hc
  simp only [map_sub, map_mul, map_one, PowerSeries.constantCoeff_X, zero_mul, zero_sub, map_zero,
    neg_eq_zero, constantCoeff_wSer] at hc
  have h1 : v0K = v0K - 1 := (div_eq_one_iff_eq v0K_sub_one_ne_zero).mp (sub_eq_zero.mp hc)
  have h01 : (0 : RatFunc ℚ) = 1 := by linear_combination -h1
  exact zero_ne_one h01

private lemma ptQw_mul_psDv_wSer :
    ptEval PowerSeries.X V0 wSer ptQw * psDv wSer = -(ptEval PowerSeries.X V0 wSer ptQv) := by
  have h0 : psDv (ptEval PowerSeries.X V0 wSer ptQ) = 0 := by
    rw [ptQ_V0_wSer_eq_zero, map_zero]
  rw [psDv_ptEval_V0_wSer, ptQ_derivV_eq, ptQ_derivW_eq] at h0
  exact eq_neg_of_add_eq_zero_right h0

private lemma ptQw_mul_thetaT_wSer :
    ptEval PowerSeries.X V0 wSer ptQw * thetaT wSer =
      -(PowerSeries.X * ptEval PowerSeries.X V0 wSer ptQt) := by
  have h0 : thetaT (ptEval PowerSeries.X V0 wSer ptQ) = 0 := by
    rw [ptQ_V0_wSer_eq_zero, map_zero]
  rw [ptQ_eval] at h0
  simp only [map_sub, thetaT.leibniz, thetaT_X, thetaT_V0, thetaT.map_one_eq_zero, smul_eq_mul,
    mul_zero, add_zero, zero_add] at h0
  have hrew :
      PowerSeries.X * (V0 * (V0 - 1) * wSer * (wSer - 1)) +
        (PowerSeries.X * V0 * (V0 - 1) * (2 * wSer - 1) - (V0 - 1)) * thetaT wSer = 0 := by
    linear_combination h0
  rw [← ptQt_eval PowerSeries.X V0 wSer, ← ptQw_eval PowerSeries.X V0 wSer] at hrew
  exact eq_neg_of_add_eq_zero_right hrew

private lemma ptQv_mul_evalAt_wSer_psDvPoly :
    ptEval PowerSeries.X V0 wSer ptQv * evalAt wSer (psDvPoly semiGPolySeries) =
      -(ptEval PowerSeries.X V0 wSer ptQw) * evalAt V0 (psDvPoly semiGPolySeries) +
        (ptEval PowerSeries.X V0 wSer ptQw * ptEval PowerSeries.X V0 wSer ptPv -
          ptEval PowerSeries.X V0 wSer ptQv * ptEval PowerSeries.X V0 wSer ptPw) := by
  have h0 : psDv (evalAt V0 semiGPolySeries - evalAt wSer semiGPolySeries) =
      psDv (ptEval PowerSeries.X V0 wSer ptP) := by
    rw [evalAt_V0_sub_evalAt_wSer_semiGPolySeries, ptP_eval]
  rw [map_sub, psDv_evalAt, psDv_evalAt, psDv_V0, mul_one, psDv_ptEval_V0_wSer,
    ptP_derivV_eq, ptP_derivW_eq] at h0
  have hmul : ptEval PowerSeries.X V0 wSer ptQw *
      (evalAt V0 (psDvPoly semiGPolySeries) -
        evalAt wSer (psDvPoly semiGPolySeries) * psDv wSer) =
      ptEval PowerSeries.X V0 wSer ptQw *
        (ptEval PowerSeries.X V0 wSer ptPv +
          ptEval PowerSeries.X V0 wSer ptPw * psDv wSer) :=
    congrArg (ptEval PowerSeries.X V0 wSer ptQw * ·) h0
  have hqw : ptEval PowerSeries.X V0 wSer ptQw * psDv wSer =
      -(ptEval PowerSeries.X V0 wSer ptQv) := ptQw_mul_psDv_wSer
  have hmul' : ptEval PowerSeries.X V0 wSer ptQw * evalAt V0 (psDvPoly semiGPolySeries) -
      evalAt wSer (psDvPoly semiGPolySeries) *
        (ptEval PowerSeries.X V0 wSer ptQw * psDv wSer) =
      ptEval PowerSeries.X V0 wSer ptQw * ptEval PowerSeries.X V0 wSer ptPv +
        ptEval PowerSeries.X V0 wSer ptPw *
          (ptEval PowerSeries.X V0 wSer ptQw * psDv wSer) := by
    linear_combination hmul
  rw [hqw] at hmul'
  linear_combination hmul'

private lemma ptQv_mul_evalAt_wSer_thetaT :
    ptEval PowerSeries.X V0 wSer ptQv * evalAt wSer (thetaT semiGPolySeries) =
      ptEval PowerSeries.X V0 wSer ptQv * evalAt V0 (thetaT semiGPolySeries) -
        PowerSeries.X * ptEval PowerSeries.X V0 wSer ptQt *
          (evalAt V0 (psDvPoly semiGPolySeries) - ptEval PowerSeries.X V0 wSer ptPv) := by
  have h0 : thetaT (evalAt V0 semiGPolySeries - evalAt wSer semiGPolySeries) =
      thetaT (ptEval PowerSeries.X V0 wSer ptP) := by
    rw [evalAt_V0_sub_evalAt_wSer_semiGPolySeries, ptP_eval]
  rw [map_sub, thetaT_evalAt, thetaT_evalAt, thetaT_V0, mul_zero, add_zero,
    thetaT_ptEval_tZero ptP_tZero, ptP_derivW_eq] at h0
  let ev := ptEval PowerSeries.X V0 wSer
  have hmul : ev ptQw * ev ptQv * (evalAt V0 (thetaT semiGPolySeries) -
      (evalAt wSer (thetaT semiGPolySeries) +
        evalAt wSer (psDvPoly semiGPolySeries) * thetaT wSer)) =
      ev ptQw * ev ptQv * (ev ptPw * thetaT wSer) := congrArg (ev ptQw * ev ptQv * ·) h0
  have hqwt : ev ptQw * thetaT wSer = -(PowerSeries.X * ev ptQt) := ptQw_mul_thetaT_wSer
  have hqvg : ev ptQv * evalAt wSer (psDvPoly semiGPolySeries) =
      -ev ptQw * evalAt V0 (psDvPoly semiGPolySeries) + (ev ptQw * ev ptPv - ev ptQv * ev ptPw) :=
    ptQv_mul_evalAt_wSer_psDvPoly
  have hcancel : ev ptQw * (ev ptQv * evalAt wSer (thetaT semiGPolySeries)) =
      ev ptQw * (ev ptQv * evalAt V0 (thetaT semiGPolySeries) -
        PowerSeries.X * ev ptQt * (evalAt V0 (psDvPoly semiGPolySeries) - ev ptPv)) := by
    calc
      ev ptQw * (ev ptQv * evalAt wSer (thetaT semiGPolySeries))
        = ev ptQw * ev ptQv * evalAt V0 (thetaT semiGPolySeries) -
            (ev ptQv * evalAt wSer (psDvPoly semiGPolySeries) + ev ptQv * ev ptPw) *
              (ev ptQw * thetaT wSer) := by linear_combination -hmul
      _ = ev ptQw * ev ptQv * evalAt V0 (thetaT semiGPolySeries) -
            (-ev ptQw * evalAt V0 (psDvPoly semiGPolySeries) + ev ptQw * ev ptPv) *
              (-(PowerSeries.X * ev ptQt)) := by rw [hqvg, hqwt]; ring
      _ = ev ptQw * (ev ptQv * evalAt V0 (thetaT semiGPolySeries) -
            PowerSeries.X * ev ptQt * (evalAt V0 (psDvPoly semiGPolySeries) - ev ptPv)) := by
          ring
  exact mul_left_cancel₀ ptQw_V0_wSer_ne_zero hcancel

private lemma ptQv_cube_mul_evalAt_wSer_psDvPoly2 :
    ptEval PowerSeries.X V0 wSer ptQv ^ 3 * evalAt wSer (psDvPoly (psDvPoly semiGPolySeries)) =
      ptEval PowerSeries.X V0 wSer ptQv * ptEval PowerSeries.X V0 wSer ptQw ^ 2 *
          evalAt V0 (psDvPoly (psDvPoly semiGPolySeries)) -
        ptEval PowerSeries.X V0 wSer ptD2 * evalAt V0 (psDvPoly semiGPolySeries) +
        (-(ptEval PowerSeries.X V0 wSer ptQv * ptEval PowerSeries.X V0 wSer ptQw ^ 2 *
              ptEval PowerSeries.X V0 wSer ptPvv) +
          2 * (ptEval PowerSeries.X V0 wSer ptQv ^ 2 * ptEval PowerSeries.X V0 wSer ptQw *
              ptEval PowerSeries.X V0 wSer ptPvw) +
          (ptEval PowerSeries.X V0 wSer ptD2 * ptEval PowerSeries.X V0 wSer ptPv -
            ptEval PowerSeries.X V0 wSer ptQv ^ 3 * ptEval PowerSeries.X V0 wSer ptPww)) := by
  have hd := congrArg psDv ptQv_mul_evalAt_wSer_psDvPoly
  simp only [psDv.leibniz, smul_eq_mul, map_add, map_sub, map_neg, psDv_evalAt, psDv_V0, mul_one,
    psDv_ptEval_V0_wSer, ptQv_derivV_eq, ptQv_derivW_eq, ptQw_derivV_eq, ptQw_derivW_eq,
    ptPv_derivV_eq, ptPv_derivW_eq, ptPw_derivV_eq, ptPw_derivW_eq] at hd
  let ev := ptEval PowerSeries.X V0 wSer
  have hmul := congrArg (ev ptQv * ev ptQw * ·) hd
  have hqw : ev ptQw * psDv wSer = -ev ptQv := ptQw_mul_psDv_wSer
  have hqvg : ev ptQv * evalAt wSer (psDvPoly semiGPolySeries) =
      -ev ptQw * evalAt V0 (psDvPoly semiGPolySeries) + (ev ptQw * ev ptPv - ev ptQv * ev ptPw) :=
    ptQv_mul_evalAt_wSer_psDvPoly
  have hd2 : ev ptD2 = ev ptQvv * ev ptQw ^ 2 - 2 * ev ptQvw * ev ptQv * ev ptQw +
      ev ptQww * ev ptQv ^ 2 := ptD2_eval PowerSeries.X V0 wSer
  dsimp only [ev] at hmul hqw hqvg hd2 ⊢
  calc
    ptEval PowerSeries.X V0 wSer ptQv ^ 3 * evalAt wSer (psDvPoly (psDvPoly semiGPolySeries))
      = -(ptEval PowerSeries.X V0 wSer ptQv ^ 2 *
            evalAt wSer (psDvPoly (psDvPoly semiGPolySeries)) *
            (ptEval PowerSeries.X V0 wSer ptQw * psDv wSer)) := by rw [hqw]; ring
    _ = ptEval PowerSeries.X V0 wSer ptQw *
            (ptEval PowerSeries.X V0 wSer ptQvv +
              ptEval PowerSeries.X V0 wSer ptQvw * psDv wSer) *
            (ptEval PowerSeries.X V0 wSer ptQv * evalAt wSer (psDvPoly semiGPolySeries)) -
          ptEval PowerSeries.X V0 wSer ptQv * ptEval PowerSeries.X V0 wSer ptQw *
            (-(ptEval PowerSeries.X V0 wSer ptQvw +
                ptEval PowerSeries.X V0 wSer ptQww * psDv wSer) *
              evalAt V0 (psDvPoly semiGPolySeries) +
              -ptEval PowerSeries.X V0 wSer ptQw *
                evalAt V0 (psDvPoly (psDvPoly semiGPolySeries)) +
              ((ptEval PowerSeries.X V0 wSer ptQvw +
                  ptEval PowerSeries.X V0 wSer ptQww * psDv wSer) *
                ptEval PowerSeries.X V0 wSer ptPv +
                ptEval PowerSeries.X V0 wSer ptQw *
                  (ptEval PowerSeries.X V0 wSer ptPvv +
                    ptEval PowerSeries.X V0 wSer ptPvw * psDv wSer) -
                ((ptEval PowerSeries.X V0 wSer ptQvv +
                    ptEval PowerSeries.X V0 wSer ptQvw * psDv wSer) *
                  ptEval PowerSeries.X V0 wSer ptPw +
                  ptEval PowerSeries.X V0 wSer ptQv *
                    (ptEval PowerSeries.X V0 wSer ptPvw +
                      ptEval PowerSeries.X V0 wSer ptPww * psDv wSer)))) := by
          linear_combination -hmul
    _ = (ptEval PowerSeries.X V0 wSer ptQvv * ptEval PowerSeries.X V0 wSer ptQw +
            ptEval PowerSeries.X V0 wSer ptQvw *
              (ptEval PowerSeries.X V0 wSer ptQw * psDv wSer)) *
            (ptEval PowerSeries.X V0 wSer ptQv * evalAt wSer (psDvPoly semiGPolySeries)) +
          ptEval PowerSeries.X V0 wSer ptQv *
            (ptEval PowerSeries.X V0 wSer ptQvw * ptEval PowerSeries.X V0 wSer ptQw +
              ptEval PowerSeries.X V0 wSer ptQww *
                (ptEval PowerSeries.X V0 wSer ptQw * psDv wSer)) *
            (evalAt V0 (psDvPoly semiGPolySeries) - ptEval PowerSeries.X V0 wSer ptPv) +
          ptEval PowerSeries.X V0 wSer ptQv * ptEval PowerSeries.X V0 wSer ptQw ^ 2 *
            evalAt V0 (psDvPoly (psDvPoly semiGPolySeries)) -
          ptEval PowerSeries.X V0 wSer ptQv * ptEval PowerSeries.X V0 wSer ptQw *
            (ptEval PowerSeries.X V0 wSer ptQw * ptEval PowerSeries.X V0 wSer ptPvv +
              ptEval PowerSeries.X V0 wSer ptPvw *
                (ptEval PowerSeries.X V0 wSer ptQw * psDv wSer)) +
          ptEval PowerSeries.X V0 wSer ptQv *
            (ptEval PowerSeries.X V0 wSer ptQvv * ptEval PowerSeries.X V0 wSer ptQw +
              ptEval PowerSeries.X V0 wSer ptQvw *
                (ptEval PowerSeries.X V0 wSer ptQw * psDv wSer)) *
            ptEval PowerSeries.X V0 wSer ptPw +
          ptEval PowerSeries.X V0 wSer ptQv ^ 2 * ptEval PowerSeries.X V0 wSer ptQw *
            ptEval PowerSeries.X V0 wSer ptPvw +
          ptEval PowerSeries.X V0 wSer ptQv ^ 2 * ptEval PowerSeries.X V0 wSer ptPww *
            (ptEval PowerSeries.X V0 wSer ptQw * psDv wSer) := by ring
    _ = ptEval PowerSeries.X V0 wSer ptQv * ptEval PowerSeries.X V0 wSer ptQw ^ 2 *
            evalAt V0 (psDvPoly (psDvPoly semiGPolySeries)) -
          (ptEval PowerSeries.X V0 wSer ptQvv * ptEval PowerSeries.X V0 wSer ptQw ^ 2 -
              2 * ptEval PowerSeries.X V0 wSer ptQvw * ptEval PowerSeries.X V0 wSer ptQv *
                ptEval PowerSeries.X V0 wSer ptQw +
              ptEval PowerSeries.X V0 wSer ptQww * ptEval PowerSeries.X V0 wSer ptQv ^ 2) *
            evalAt V0 (psDvPoly semiGPolySeries) +
          (-(ptEval PowerSeries.X V0 wSer ptQv * ptEval PowerSeries.X V0 wSer ptQw ^ 2 *
                ptEval PowerSeries.X V0 wSer ptPvv) +
            2 * (ptEval PowerSeries.X V0 wSer ptQv ^ 2 * ptEval PowerSeries.X V0 wSer ptQw *
                ptEval PowerSeries.X V0 wSer ptPvw) +
            ((ptEval PowerSeries.X V0 wSer ptQvv * ptEval PowerSeries.X V0 wSer ptQw ^ 2 -
                2 * ptEval PowerSeries.X V0 wSer ptQvw * ptEval PowerSeries.X V0 wSer ptQv *
                  ptEval PowerSeries.X V0 wSer ptQw +
                ptEval PowerSeries.X V0 wSer ptQww * ptEval PowerSeries.X V0 wSer ptQv ^ 2) *
              ptEval PowerSeries.X V0 wSer ptPv -
              ptEval PowerSeries.X V0 wSer ptQv ^ 3 * ptEval PowerSeries.X V0 wSer ptPww)) := by
          rw [hqw, hqvg]; ring
    _ = ptEval PowerSeries.X V0 wSer ptQv * ptEval PowerSeries.X V0 wSer ptQw ^ 2 *
            evalAt V0 (psDvPoly (psDvPoly semiGPolySeries)) -
          ptEval PowerSeries.X V0 wSer ptD2 * evalAt V0 (psDvPoly semiGPolySeries) +
          (-(ptEval PowerSeries.X V0 wSer ptQv * ptEval PowerSeries.X V0 wSer ptQw ^ 2 *
                ptEval PowerSeries.X V0 wSer ptPvv) +
            2 * (ptEval PowerSeries.X V0 wSer ptQv ^ 2 * ptEval PowerSeries.X V0 wSer ptQw *
                ptEval PowerSeries.X V0 wSer ptPvw) +
            (ptEval PowerSeries.X V0 wSer ptD2 * ptEval PowerSeries.X V0 wSer ptPv -
              ptEval PowerSeries.X V0 wSer ptQv ^ 3 * ptEval PowerSeries.X V0 wSer ptPww)) := by
          rw [← hd2]

end ChainRuleElimination

section KernelInvariance

/-- Specialize a `PolyT` polynomial to `PowerSeries ℚ[X]` via `(t, v, w) ↦ (X, C X, 0)`. -/
noncomputable def psOfPolyT (p : PolyT) : PowerSeries ℚ[X] :=
  ptEval PowerSeries.X (PowerSeries.C Polynomial.X) 0 p

theorem psOfPolyT_def (p : PolyT) :
    psOfPolyT p = ptEval PowerSeries.X (PowerSeries.C Polynomial.X) 0 p := by rfl

private lemma evalAt_psOfPolyT (v : PowerSeries (RatFunc ℚ)) (p : PolyT) :
    evalAt v (psOfPolyT p) = ptEval PowerSeries.X v 0 p := by
  rw [psOfPolyT]
  induction p with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    simp only [ptEval_cons, map_add, map_mul, map_pow, evalAt_X, ih]
    congr 1
    congr 1
    induction pvw with
    | nil => simp
    | cons hd' tl' ih' =>
      rcases hd' with ⟨b, pw⟩
      simp only [pvwEval_cons, map_add, map_mul, map_pow, evalAt_C, Polynomial.aeval_X, ih']
      congr 1
      congr 1
      induction pw with
      | nil => simp
      | cons hd'' tl'' ih'' =>
        rcases hd'' with ⟨c, k⟩
        simp only [pwEval_cons, map_add, map_mul, map_pow, map_intCast, map_zero, ih'']

private lemma evalAt_V0_psOfPolyT_of_vOnly {p : PolyT} (hp : ptIsVOnly p = true) :
    evalAt V0 (psOfPolyT p) = ptEval PowerSeries.X V0 wSer p := by
  rw [evalAt_psOfPolyT]
  exact ptEval_vOnly PowerSeries.X V0 0 wSer p hp

private lemma evalAt_wSer_psOfPolyT_of_vOnly {p : PolyT} (hp : ptIsVOnly p = true)
    (hlen : ∀ a pvw, (a, pvw) ∈ p → ∀ b pw, (b, pw) ∈ pvw → pw.length ≤ 1) :
    evalAt wSer (psOfPolyT p) = ptEval PowerSeries.X V0 wSer (ptVtoW p) := by
  rw [evalAt_psOfPolyT]
  exact ptEval_vOnly_toW PowerSeries.X V0 wSer p hp hlen

private lemma ptCt_w_eq : ptCt_w = ptVtoW ptCt_v := rfl
private lemma ptCv_w_eq : ptCv_w = ptVtoW ptCv_v := rfl
private lemma ptC0_w_eq : ptC0_w = ptVtoW ptC0_v := rfl
private lemma ptPG1_w_eq : ptPG1_w = ptVtoW ptPG1_v := rfl
private lemma ptCG2_w_eq : ptCG2_w = ptVtoW ptCG2_v := rfl
private lemma ptCG1_w_eq : ptCG1_w = ptVtoW ptCG1_v := rfl
private lemma ptCG0_w_eq : ptCG0_w = ptVtoW ptCG0_v := rfl
private lemma ptPG2_w_eq : ptPG2_w = ptVtoW ptPG2_v := rfl

/-- First-order linear differential combination $L_1(G)$ in `PowerSeries ℚ[X]`. -/
noncomputable def L1Poly : PowerSeries ℚ[X] :=
  psOfPolyT ptCt_v * thetaT semiGPolySeries +
    psOfPolyT ptCv_v * psDvPoly semiGPolySeries +
    psOfPolyT ptC0_v * semiGPolySeries -
    psOfPolyT ptPG1_v

theorem L1Poly_def :
    L1Poly =
      psOfPolyT ptCt_v * thetaT semiGPolySeries +
        psOfPolyT ptCv_v * psDvPoly semiGPolySeries +
        psOfPolyT ptC0_v * semiGPolySeries -
        psOfPolyT ptPG1_v := by rfl

/-- Second-order linear differential combination $L_2(G)$ in `PowerSeries ℚ[X]`. -/
noncomputable def L2Poly : PowerSeries ℚ[X] :=
  psOfPolyT ptCG2_v * psDvPoly (psDvPoly semiGPolySeries) +
    psOfPolyT ptCG1_v * psDvPoly semiGPolySeries +
    psOfPolyT ptCG0_v * semiGPolySeries -
    psOfPolyT ptPG2_v

theorem L2Poly_def :
    L2Poly =
      psOfPolyT ptCG2_v * psDvPoly (psDvPoly semiGPolySeries) +
        psOfPolyT ptCG1_v * psDvPoly semiGPolySeries +
        psOfPolyT ptCG0_v * semiGPolySeries -
        psOfPolyT ptPG2_v := by rfl

private lemma V0_sq_mul_sub_one_ne_zero : V0 ^ 2 * (V0 - 1) ≠ 0 := by
  intro h0
  have hc := congrArg PowerSeries.constantCoeff h0
  simp only [map_mul, map_pow, map_sub, map_one, map_zero, V0_def, PowerSeries.constantCoeff_C,
    mul_eq_zero, sq_eq_zero_iff] at hc
  rcases hc with h | h
  · exact v0K_ne_zero h
  · exact v0K_sub_one_ne_zero h

private lemma wSer_sq_mul_sub_one_ne_zero : wSer ^ 2 * (wSer - 1) ≠ 0 := by
  intro h0
  have hc := congrArg PowerSeries.constantCoeff h0
  simp only [map_mul, map_pow, map_zero, mul_eq_zero, sq_eq_zero_iff] at hc
  rcases hc with h | h
  · exact constantCoeff_wSer_ne_zero h
  · rw [constantCoeff_wSer_sub_one] at h
    exact one_div_ne_zero v0K_sub_one_ne_zero h

/-- Kernel-point invariance of `L1Poly`:
`V0 ^ 2 * (V0 - 1) * evalAt wSer L1Poly = wSer ^ 2 * (wSer - 1) * evalAt V0 L1Poly`. -/
theorem evalAt_L1Poly_invariance :
    V0 ^ 2 * (V0 - 1) * evalAt wSer L1Poly = wSer ^ 2 * (wSer - 1) * evalAt V0 L1Poly := by
  obtain ⟨hvo_ct, hvo_cv, hvo_c0, hvo_pg1, _, _, _, _⟩ := isVOnly_v_coeffs
  obtain ⟨hl_ct, hl_cv, hl_c0, hl_pg1, _, _, _, _⟩ := lenLeOne_v_coeffs
  have hq0 : PowerSeries.X * V0 * (V0 - 1) * wSer * (wSer - 1) - (V0 * wSer - V0 - wSer) = 0 := by
    rw [← ptQ_eval PowerSeries.X V0 wSer]
    exact ptQ_V0_wSer_eq_zero
  have hc1 : ptEval PowerSeries.X V0 wSer pt_c1_Gt * evalAt V0 (thetaT semiGPolySeries) +
      ptEval PowerSeries.X V0 wSer pt_c1_Gv * evalAt V0 (psDvPoly semiGPolySeries) +
      ptEval PowerSeries.X V0 wSer pt_c1_G * evalAt V0 semiGPolySeries +
      ptEval PowerSeries.X V0 wSer pt_c1_inhom = 0 := by
    rw [ptEval_eq_zero_of_isDivByQ PowerSeries.X V0 wSer hq0 8 _ divQ_c1_Gt,
      ptEval_eq_zero_of_isDivByQ PowerSeries.X V0 wSer hq0 8 _ divQ_c1_Gv,
      ptEval_eq_zero_of_isDivByQ PowerSeries.X V0 wSer hq0 8 _ divQ_c1_G,
      ptEval_eq_zero_of_isDivByQ PowerSeries.X V0 wSer hq0 8 _ divQ_c1_inhom]
    ring
  rw [pt_c1_Gt_eval, pt_c1_Gv_eval, pt_c1_G_eval, pt_c1_inhom_eval] at hc1
  let ev := ptEval PowerSeries.X V0 wSer
  have hL1_V0 : evalAt V0 L1Poly =
      ev ptCt_v * evalAt V0 (thetaT semiGPolySeries) +
        ev ptCv_v * evalAt V0 (psDvPoly semiGPolySeries) +
        ev ptC0_v * evalAt V0 semiGPolySeries - ev ptPG1_v := by
    simp only [L1Poly, map_sub, map_add, map_mul, evalAt_V0_psOfPolyT_of_vOnly hvo_ct,
      evalAt_V0_psOfPolyT_of_vOnly hvo_cv, evalAt_V0_psOfPolyT_of_vOnly hvo_c0,
      evalAt_V0_psOfPolyT_of_vOnly hvo_pg1]
    rfl
  have hL1_w : evalAt wSer L1Poly =
      ev ptCt_w * evalAt wSer (thetaT semiGPolySeries) +
        ev ptCv_w * evalAt wSer (psDvPoly semiGPolySeries) +
        ev ptC0_w * evalAt wSer semiGPolySeries - ev ptPG1_w := by
    simp only [L1Poly, map_sub, map_add, map_mul, ptCt_w_eq, ptCv_w_eq, ptC0_w_eq, ptPG1_w_eq,
      evalAt_wSer_psOfPolyT_of_vOnly hvo_ct hl_ct, evalAt_wSer_psOfPolyT_of_vOnly hvo_cv hl_cv,
      evalAt_wSer_psOfPolyT_of_vOnly hvo_c0 hl_c0, evalAt_wSer_psOfPolyT_of_vOnly hvo_pg1 hl_pg1]
    rfl
  have hGt := ptQv_mul_evalAt_wSer_thetaT
  have hGv := ptQv_mul_evalAt_wSer_psDvPoly
  have hG : evalAt wSer semiGPolySeries = evalAt V0 semiGPolySeries - ev ptP := by
    dsimp only [ev]
    rw [sub_eq_iff_eq_add.mp evalAt_V0_sub_evalAt_wSer_semiGPolySeries, ptP_eval]; ring
  have hmul_Qv : ev ptQv * (ev ptDenV * evalAt wSer L1Poly - ev ptDenW * evalAt V0 L1Poly) = 0 := by
    rw [hL1_V0, hL1_w]
    calc
      ev ptQv * (ev ptDenV * (ev ptCt_w * evalAt wSer (thetaT semiGPolySeries) +
            ev ptCv_w * evalAt wSer (psDvPoly semiGPolySeries) +
            ev ptC0_w * evalAt wSer semiGPolySeries - ev ptPG1_w) -
          ev ptDenW * (ev ptCt_v * evalAt V0 (thetaT semiGPolySeries) +
            ev ptCv_v * evalAt V0 (psDvPoly semiGPolySeries) +
            ev ptC0_v * evalAt V0 semiGPolySeries - ev ptPG1_v))
        = ev ptDenV * ev ptCt_w * (ev ptQv * evalAt wSer (thetaT semiGPolySeries)) +
            ev ptDenV * ev ptCv_w * (ev ptQv * evalAt wSer (psDvPoly semiGPolySeries)) +
            ev ptDenV * ev ptC0_w * ev ptQv * evalAt wSer semiGPolySeries -
            ev ptDenV * ev ptPG1_w * ev ptQv -
            ev ptQv * ev ptDenW * (ev ptCt_v * evalAt V0 (thetaT semiGPolySeries) +
              ev ptCv_v * evalAt V0 (psDvPoly semiGPolySeries) +
              ev ptC0_v * evalAt V0 semiGPolySeries - ev ptPG1_v) := by ring
      _ = ev ptDenV * ev ptCt_w * (ev ptQv * evalAt V0 (thetaT semiGPolySeries) -
              PowerSeries.X * ev ptQt * (evalAt V0 (psDvPoly semiGPolySeries) - ev ptPv)) +
            ev ptDenV * ev ptCv_w * (-ev ptQw * evalAt V0 (psDvPoly semiGPolySeries) +
              (ev ptQw * ev ptPv - ev ptQv * ev ptPw)) +
            ev ptDenV * ev ptC0_w * ev ptQv * (evalAt V0 semiGPolySeries - ev ptP) -
            ev ptDenV * ev ptPG1_w * ev ptQv -
            ev ptQv * ev ptDenW * (ev ptCt_v * evalAt V0 (thetaT semiGPolySeries) +
              ev ptCv_v * evalAt V0 (psDvPoly semiGPolySeries) +
              ev ptC0_v * evalAt V0 semiGPolySeries - ev ptPG1_v) := by rw [hGt, hGv, hG]
      _ = 0 := by linear_combination hc1
  have hdiff0 := (mul_eq_zero.mp hmul_Qv).resolve_left ptQv_V0_wSer_ne_zero
  change ev ptDenV * evalAt wSer L1Poly - ev ptDenW * evalAt V0 L1Poly = 0 at hdiff0
  dsimp only [ev] at hdiff0
  rw [ptDenV_eval, ptDenW_eval] at hdiff0
  exact sub_eq_zero.mp hdiff0

/-- Kernel-point invariance of `L2Poly`:
`V0 ^ 2 * (V0 - 1) * evalAt wSer L2Poly = wSer ^ 2 * (wSer - 1) * evalAt V0 L2Poly`. -/
theorem evalAt_L2Poly_invariance :
    V0 ^ 2 * (V0 - 1) * evalAt wSer L2Poly = wSer ^ 2 * (wSer - 1) * evalAt V0 L2Poly := by
  obtain ⟨_, _, _, _, hvo_cg2, hvo_cg1, hvo_cg0, hvo_pg2⟩ := isVOnly_v_coeffs
  obtain ⟨_, _, _, _, hl_cg2, hl_cg1, hl_cg0, hl_pg2⟩ := lenLeOne_v_coeffs
  have hq0 : PowerSeries.X * V0 * (V0 - 1) * wSer * (wSer - 1) - (V0 * wSer - V0 - wSer) = 0 := by
    rw [← ptQ_eval PowerSeries.X V0 wSer]
    exact ptQ_V0_wSer_eq_zero
  have hc2 : ptEval PowerSeries.X V0 wSer pt_c2_Gvv *
        evalAt V0 (psDvPoly (psDvPoly semiGPolySeries)) +
      ptEval PowerSeries.X V0 wSer pt_c2_Gv * evalAt V0 (psDvPoly semiGPolySeries) +
      ptEval PowerSeries.X V0 wSer pt_c2_G * evalAt V0 semiGPolySeries +
      ptEval PowerSeries.X V0 wSer pt_c2_inhom = 0 := by
    rw [ptEval_eq_zero_of_isDivByQ PowerSeries.X V0 wSer hq0 8 _ divQ_c2_Gvv,
      ptEval_eq_zero_of_isDivByQ PowerSeries.X V0 wSer hq0 8 _ divQ_c2_Gv,
      ptEval_eq_zero_of_isDivByQ PowerSeries.X V0 wSer hq0 8 _ divQ_c2_G,
      ptEval_eq_zero_of_isDivByQ PowerSeries.X V0 wSer hq0 8 _ divQ_c2_inhom]
    ring
  rw [pt_c2_Gvv_eval, pt_c2_Gv_eval, pt_c2_G_eval, pt_c2_inhom_eval] at hc2
  let ev := ptEval PowerSeries.X V0 wSer
  have hL2_V0 : evalAt V0 L2Poly =
      ev ptCG2_v * evalAt V0 (psDvPoly (psDvPoly semiGPolySeries)) +
        ev ptCG1_v * evalAt V0 (psDvPoly semiGPolySeries) +
        ev ptCG0_v * evalAt V0 semiGPolySeries - ev ptPG2_v := by
    simp only [L2Poly, map_sub, map_add, map_mul, evalAt_V0_psOfPolyT_of_vOnly hvo_cg2,
      evalAt_V0_psOfPolyT_of_vOnly hvo_cg1, evalAt_V0_psOfPolyT_of_vOnly hvo_cg0,
      evalAt_V0_psOfPolyT_of_vOnly hvo_pg2]
    rfl
  have hL2_w : evalAt wSer L2Poly =
      ev ptCG2_w * evalAt wSer (psDvPoly (psDvPoly semiGPolySeries)) +
        ev ptCG1_w * evalAt wSer (psDvPoly semiGPolySeries) +
        ev ptCG0_w * evalAt wSer semiGPolySeries - ev ptPG2_w := by
    simp only [L2Poly, map_sub, map_add, map_mul, ptCG2_w_eq, ptCG1_w_eq, ptCG0_w_eq, ptPG2_w_eq,
      evalAt_wSer_psOfPolyT_of_vOnly hvo_cg2 hl_cg2,
      evalAt_wSer_psOfPolyT_of_vOnly hvo_cg1 hl_cg1,
      evalAt_wSer_psOfPolyT_of_vOnly hvo_cg0 hl_cg0,
      evalAt_wSer_psOfPolyT_of_vOnly hvo_pg2 hl_pg2]
    rfl
  have hGvv := ptQv_cube_mul_evalAt_wSer_psDvPoly2
  have hGv := ptQv_mul_evalAt_wSer_psDvPoly
  have hG : evalAt wSer semiGPolySeries = evalAt V0 semiGPolySeries - ev ptP := by
    dsimp only [ev]
    rw [sub_eq_iff_eq_add.mp evalAt_V0_sub_evalAt_wSer_semiGPolySeries, ptP_eval]; ring
  have hmul_Qv3 :
      ev ptQv ^ 3 * (ev ptDenV * evalAt wSer L2Poly - ev ptDenW * evalAt V0 L2Poly) = 0 := by
    rw [hL2_V0, hL2_w]
    calc
      ev ptQv ^ 3 * (ev ptDenV * (ev ptCG2_w * evalAt wSer (psDvPoly (psDvPoly semiGPolySeries)) +
            ev ptCG1_w * evalAt wSer (psDvPoly semiGPolySeries) +
            ev ptCG0_w * evalAt wSer semiGPolySeries - ev ptPG2_w) -
          ev ptDenW * (ev ptCG2_v * evalAt V0 (psDvPoly (psDvPoly semiGPolySeries)) +
            ev ptCG1_v * evalAt V0 (psDvPoly semiGPolySeries) +
            ev ptCG0_v * evalAt V0 semiGPolySeries - ev ptPG2_v))
        = ev ptDenV * ev ptCG2_w * (ev ptQv ^ 3 *
              evalAt wSer (psDvPoly (psDvPoly semiGPolySeries))) +
            ev ptDenV * ev ptCG1_w * ev ptQv ^ 2 *
              (ev ptQv * evalAt wSer (psDvPoly semiGPolySeries)) +
            ev ptDenV * ev ptCG0_w * ev ptQv ^ 3 * evalAt wSer semiGPolySeries -
            ev ptDenV * ev ptPG2_w * ev ptQv ^ 3 -
            ev ptQv ^ 3 * ev ptDenW * (ev ptCG2_v *
                evalAt V0 (psDvPoly (psDvPoly semiGPolySeries)) +
              ev ptCG1_v * evalAt V0 (psDvPoly semiGPolySeries) +
              ev ptCG0_v * evalAt V0 semiGPolySeries - ev ptPG2_v) := by ring
      _ = ev ptDenV * ev ptCG2_w * (ev ptQv * ev ptQw ^ 2 *
              evalAt V0 (psDvPoly (psDvPoly semiGPolySeries)) -
            ev ptD2 * evalAt V0 (psDvPoly semiGPolySeries) +
            (-(ev ptQv * ev ptQw ^ 2 * ev ptPvv) + 2 * (ev ptQv ^ 2 * ev ptQw * ev ptPvw) +
              (ev ptD2 * ev ptPv - ev ptQv ^ 3 * ev ptPww))) +
            ev ptDenV * ev ptCG1_w * ev ptQv ^ 2 *
              (-ev ptQw * evalAt V0 (psDvPoly semiGPolySeries) +
                (ev ptQw * ev ptPv - ev ptQv * ev ptPw)) +
            ev ptDenV * ev ptCG0_w * ev ptQv ^ 3 * (evalAt V0 semiGPolySeries - ev ptP) -
            ev ptDenV * ev ptPG2_w * ev ptQv ^ 3 -
            ev ptQv ^ 3 * ev ptDenW * (ev ptCG2_v *
                evalAt V0 (psDvPoly (psDvPoly semiGPolySeries)) +
              ev ptCG1_v * evalAt V0 (psDvPoly semiGPolySeries) +
              ev ptCG0_v * evalAt V0 semiGPolySeries - ev ptPG2_v) := by rw [hGvv, hGv, hG]
      _ = 0 := by linear_combination hc2
  have hdiff0 := (mul_eq_zero.mp hmul_Qv3).resolve_left (pow_ne_zero 3 ptQv_V0_wSer_ne_zero)
  change ev ptDenV * evalAt wSer L2Poly - ev ptDenW * evalAt V0 L2Poly = 0 at hdiff0
  dsimp only [ev] at hdiff0
  rw [ptDenV_eval, ptDenW_eval] at hdiff0
  exact sub_eq_zero.mp hdiff0

end KernelInvariance

section BoundaryDivisibility

private lemma X_dvd_semiAPolyCoeff {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.X ∣ semiAPolyCoeff n := by
  rw [semiAPolyCoeff_def, ite_eq_right_iff.mpr (by omega), semiBaxterBiv_of_pos hn]
  refine Finset.dvd_sum fun σ _ ↦ ?_
  have hq : 1 ≤ semiBaxterQ σ := one_le_semiBaxterQ hn σ
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hq
  rw [hk, one_pow, one_mul, pow_add, pow_one]
  exact dvd_mul_right Polynomial.X _

private lemma X_sub_one_dvd_semiGPolyCoeff (n : ℕ) :
    (Polynomial.X - 1 : ℚ[X]) ∣ semiGPolyCoeff n := by
  rw [semiGPolyCoeff_def]
  exact ⟨Polynomial.X * semiAPolyCoeff n, by ring⟩

private lemma X_sq_mul_sub_one_dvd_semiGPolyCoeff {n : ℕ} (hn : 1 ≤ n) :
    Polynomial.X ^ 2 * (Polynomial.X - 1) ∣ semiGPolyCoeff n := by
  obtain ⟨q, hq⟩ := X_dvd_semiAPolyCoeff hn
  rw [semiGPolyCoeff_def, hq]
  exact ⟨q, by ring⟩

private lemma coeff_zero_mul_ps {R : Type*} [Semiring R] (f g : PowerSeries R) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private def ptCoeffT (n : ℕ) : PolyT → PolyT
  | [] => []
  | (a, pvw) :: rest =>
    if a == n then (0, pvw) :: ptCoeffT n rest else ptCoeffT n rest

private def ptMaxTLt : PolyT → ℕ → Bool
  | [], _ => true
  | (a, _) :: rest, k => decide (a < k) && ptMaxTLt rest k

private lemma ptMaxTLt_spec {p : PolyT} {k : ℕ} (h : ptMaxTLt p k = true) :
    ∀ a pvw, (a, pvw) ∈ p → a < k := by
  induction p with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    simp only [ptMaxTLt, Bool.and_eq_true, decide_eq_true_eq] at h
    intro a' pvw' hm
    rcases List.mem_cons.mp hm with h_eq | h_mem
    · cases h_eq; exact h.1
    · exact ih h.2 a' pvw' h_mem

private lemma pvwEval_C_X_zero (qvw : PolyVW) :
    pvwEval (PowerSeries.C Polynomial.X) (0 : PowerSeries ℚ[X]) qvw =
      PowerSeries.C (pvwEval Polynomial.X (0 : ℚ[X]) qvw) := by
  induction qvw with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨b, pw⟩
    simp only [pvwEval_cons, map_add, ih]
    congr 1
    induction pw with
    | nil => simp
    | cons hd' tl' ih' =>
      rcases hd' with ⟨c, k⟩
      cases c with
      | zero =>
        rw [pwEval_cons, pow_zero, mul_one, add_mul, ih',
          ← map_intCast (PowerSeries.C (R := ℚ[X])), ← map_pow PowerSeries.C,
          ← map_mul PowerSeries.C, ← map_add PowerSeries.C]
        rw [pwEval_cons (w := (0 : ℚ[X])), pow_zero, mul_one, add_mul]
      | succ c' => simp [ih']

private lemma coeff_psOfPolyT_eq_zero_of_lt {p : PolyT} {n : ℕ}
    (hdeg : ∀ a pvw, (a, pvw) ∈ p → a < n) :
    PowerSeries.coeff n (psOfPolyT p) = 0 := by
  rw [psOfPolyT]
  induction p with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    have ha : a < n := hdeg a pvw List.mem_cons_self
    rw [ptEval_cons, map_add, pvwEval_C_X_zero, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right_iff.mpr (by omega), mul_zero, zero_add]
    exact ih (fun a' pvw' hm ↦ hdeg a' pvw' (List.mem_cons_of_mem _ hm))

private lemma coeff_psOfPolyT (n : ℕ) (p : PolyT) :
    PowerSeries.coeff n (psOfPolyT p) = ptEval (0 : ℚ[X]) Polynomial.X 0 (ptCoeffT n p) := by
  rw [psOfPolyT]
  induction p with
  | nil => simp [ptCoeffT]
  | cons hd tl ih =>
    rcases hd with ⟨a, pvw⟩
    simp only [ptEval_cons, ptCoeffT, map_add, pvwEval_C_X_zero, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, ih]
    by_cases han : a = n
    · subst han
      simp
    · have hbeq : (a == n) = false := beq_eq_false_iff_ne.mpr han
      simp [hbeq, Ne.symm han]

private lemma eval_ptCoeffT_eq {n : ℕ} {p q : PolyT} (h : ptCoeffT n p = q) :
    PowerSeries.coeff n (psOfPolyT p) = ptEval (0 : ℚ[X]) Polynomial.X 0 q := by
  rw [coeff_psOfPolyT, h]

private lemma coeff_ptCv_v_zero :
    PowerSeries.coeff 0 (psOfPolyT ptCv_v) =
      Polynomial.X * (Polynomial.X - 1) ^ 2 * (Polynomial.X - 2) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 0 ptCv_v =
    [(0, [(4, [(0, 1)]), (3, [(0, -4)]), (2, [(0, 5)]), (1, [(0, -2)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, pow_one, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptCv_v_one :
    PowerSeries.coeff 1 (psOfPolyT ptCv_v) =
      Polynomial.X ^ 2 * (Polynomial.X - 1) * (Polynomial.X ^ 2 - 5 * Polynomial.X + 2) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 1 ptCv_v =
    [(0, [(5, [(0, 1)]), (4, [(0, -6)]), (3, [(0, 7)]), (2, [(0, -2)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptCv_v_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (psOfPolyT ptCv_v) = 0 := by
  apply coeff_psOfPolyT_eq_zero_of_lt
  intro a pvw hm
  exact lt_of_lt_of_le (ptMaxTLt_spec (by decide : ptMaxTLt ptCv_v 2 = true) a pvw hm) hn

private lemma coeff_ptC0_v_zero :
    PowerSeries.coeff 0 (psOfPolyT ptC0_v) = -5 * Polynomial.X ^ 2 * (Polynomial.X - 1) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 0 ptC0_v = [(0, [(3, [(0, -5)]), (2, [(0, 5)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptC0_v_one :
    PowerSeries.coeff 1 (psOfPolyT ptC0_v) = 15 * Polynomial.X ^ 2 * (Polynomial.X - 1) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 1 ptC0_v = [(0, [(3, [(0, 15)]), (2, [(0, -15)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptC0_v_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (psOfPolyT ptC0_v) = 0 := by
  apply coeff_psOfPolyT_eq_zero_of_lt
  intro a pvw hm
  exact lt_of_lt_of_le (ptMaxTLt_spec (by decide : ptMaxTLt ptC0_v 2 = true) a pvw hm) hn

private lemma coeff_ptPG1_v_zero :
    PowerSeries.coeff 0 (psOfPolyT ptPG1_v) =
      Polynomial.X * (Polynomial.X - 1) *
        (-3 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 7 * Polynomial.X - 2) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 0 ptPG1_v =
    [(0, [(5, [(0, -3)]), (4, [(0, 1)]), (3, [(0, 9)]), (2, [(0, -9)]), (1, [(0, 2)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, pow_one, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptPG1_v_one :
    PowerSeries.coeff 1 (psOfPolyT ptPG1_v) =
      Polynomial.X ^ 2 * (Polynomial.X - 1) * (-2 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 -
        2 * Polynomial.X ^ 3) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 1 ptPG1_v =
    [(0, [(6, [(0, -2)]), (5, [(0, 4)]), (3, [(0, -4)]), (2, [(0, 2)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptPG1_v_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (psOfPolyT ptPG1_v) = 0 := by
  apply coeff_psOfPolyT_eq_zero_of_lt
  intro a pvw hm
  exact lt_of_lt_of_le (ptMaxTLt_spec (by decide : ptMaxTLt ptPG1_v 2 = true) a pvw hm) hn

private lemma coeff_ptCG2_v_zero :
    PowerSeries.coeff 0 (psOfPolyT ptCG2_v) = -(Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 3) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 0 ptCG2_v =
    [(0, [(5, [(0, -1)]), (4, [(0, 3)]), (3, [(0, -3)]), (2, [(0, 1)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptCG2_v_dvd (n : ℕ) :
    Polynomial.X ^ 2 * (Polynomial.X - 1) ∣ PowerSeries.coeff n (psOfPolyT ptCG2_v) := by
  rcases n with _ | _ | _ | n
  · rw [coeff_ptCG2_v_zero]
    exact ⟨-(Polynomial.X - 1) ^ 2, by ring⟩
  · rw [eval_ptCoeffT_eq (by decide : ptCoeffT 1 ptCG2_v =
      [(0, [(6, [(0, 2)]), (5, [(0, -2)]), (4, [(0, -2)]), (3, [(0, 2)])])])]
    simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
      pow_zero, mul_one, add_zero]
    push_cast
    exact ⟨2 * Polynomial.X * (Polynomial.X - 1) * (Polynomial.X + 1), by ring⟩
  · rw [eval_ptCoeffT_eq (by decide : ptCoeffT 2 ptCG2_v =
      [(0, [(7, [(0, -1)]), (6, [(0, 3)]), (5, [(0, -3)]), (4, [(0, 1)])])])]
    simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
      pow_zero, mul_one, add_zero]
    push_cast
    exact ⟨-(Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2), by ring⟩
  · have h0 : PowerSeries.coeff (n + 3) (psOfPolyT ptCG2_v) = 0 := by
      apply coeff_psOfPolyT_eq_zero_of_lt
      intro a pvw hm
      exact lt_of_lt_of_le (ptMaxTLt_spec (by decide : ptMaxTLt ptCG2_v 3 = true) a pvw hm)
        (by omega)
    rw [h0]
    exact dvd_zero _

private lemma coeff_ptCG1_v_zero :
    PowerSeries.coeff 0 (psOfPolyT ptCG1_v) = -(Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 0 ptCG1_v =
    [(0, [(4, [(0, -1)]), (3, [(0, 2)]), (2, [(0, -1)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptCG1_v_dvd (n : ℕ) :
    Polynomial.X ^ 2 * (Polynomial.X - 1) ∣ PowerSeries.coeff n (psOfPolyT ptCG1_v) := by
  rcases n with _ | _ | _ | n
  · rw [coeff_ptCG1_v_zero]
    exact ⟨-(Polynomial.X - 1), by ring⟩
  · rw [eval_ptCoeffT_eq (by decide : ptCoeffT 1 ptCG1_v =
      [(0, [(5, [(0, 3)]), (4, [(0, -3)]), (3, [(0, -1)]), (2, [(0, 1)])])])]
    simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
      pow_zero, mul_one, add_zero]
    push_cast
    exact ⟨3 * Polynomial.X ^ 2 - 1, by ring⟩
  · rw [eval_ptCoeffT_eq (by decide : ptCoeffT 2 ptCG1_v =
      [(0, [(6, [(0, -2)]), (5, [(0, 5)]), (4, [(0, -4)]), (3, [(0, 1)])])])]
    simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
      pow_zero, mul_one, add_zero]
    push_cast
    exact ⟨Polynomial.X * (-2 * Polynomial.X ^ 2 + 3 * Polynomial.X - 1), by ring⟩
  · have h0 : PowerSeries.coeff (n + 3) (psOfPolyT ptCG1_v) = 0 := by
      apply coeff_psOfPolyT_eq_zero_of_lt
      intro a pvw hm
      exact lt_of_lt_of_le (ptMaxTLt_spec (by decide : ptMaxTLt ptCG1_v 3 = true) a pvw hm)
        (by omega)
    rw [h0]
    exact dvd_zero _

private lemma coeff_ptCG0_v_zero :
    PowerSeries.coeff 0 (psOfPolyT ptCG0_v) =
      (Polynomial.X - 1) * (Polynomial.X ^ 2 - 12 * Polynomial.X + 12) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 0 ptCG0_v =
    [(0, [(3, [(0, 1)]), (2, [(0, -13)]), (1, [(0, 24)]), (0, [(0, -12)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, pow_one, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptCG0_v_one :
    PowerSeries.coeff 1 (psOfPolyT ptCG0_v) =
      Polynomial.X * (-12 + 6 * Polynomial.X + 6 * Polynomial.X ^ 2 - 12 * Polynomial.X ^ 3) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 1 ptCG0_v =
    [(0, [(4, [(0, -12)]), (3, [(0, 6)]), (2, [(0, 6)]), (1, [(0, -12)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, pow_one, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptCG0_v_two :
    PowerSeries.coeff 2 (psOfPolyT ptCG0_v) =
      Polynomial.X ^ 2 * (-1 + 13 * Polynomial.X - 24 * Polynomial.X ^ 2 +
        12 * Polynomial.X ^ 3) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 2 ptCG0_v =
    [(0, [(5, [(0, 12)]), (4, [(0, -24)]), (3, [(0, 13)]), (2, [(0, -1)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptCG0_v_of_ge_three {n : ℕ} (hn : 3 ≤ n) :
    PowerSeries.coeff n (psOfPolyT ptCG0_v) = 0 := by
  apply coeff_psOfPolyT_eq_zero_of_lt
  intro a pvw hm
  exact lt_of_lt_of_le (ptMaxTLt_spec (by decide : ptMaxTLt ptCG0_v 3 = true) a pvw hm) hn

private lemma coeff_ptPG2_v_zero :
    PowerSeries.coeff 0 (psOfPolyT ptPG2_v) =
      Polynomial.X * (Polynomial.X - 1) *
        (-3 * Polynomial.X ^ 3 - 6 * Polynomial.X ^ 2 + 21 * Polynomial.X - 12) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 0 ptPG2_v =
    [(0, [(5, [(0, -3)]), (4, [(0, -3)]), (3, [(0, 27)]), (2, [(0, -33)]), (1, [(0, 12)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, pow_one, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptPG2_v_one :
    PowerSeries.coeff 1 (psOfPolyT ptPG2_v) =
      Polynomial.X ^ 2 * (Polynomial.X - 1) * (-11 + 12 * Polynomial.X + 9 * Polynomial.X ^ 2 -
        10 * Polynomial.X ^ 3) := by
  rw [eval_ptCoeffT_eq (by decide : ptCoeffT 1 ptPG2_v =
    [(0, [(6, [(0, -10)]), (5, [(0, 19)]), (4, [(0, 3)]), (3, [(0, -23)]), (2, [(0, 11)])])])]
  simp only [ptEval_cons, ptEval_nil, pvwEval_cons, pvwEval_nil, pwEval_cons, pwEval_nil,
    pow_zero, mul_one, add_zero]
  push_cast
  ring

private lemma coeff_ptPG2_v_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (psOfPolyT ptPG2_v) = 0 := by
  apply coeff_psOfPolyT_eq_zero_of_lt
  intro a pvw hm
  exact lt_of_lt_of_le (ptMaxTLt_spec (by decide : ptMaxTLt ptPG2_v 2 = true) a pvw hm) hn

private lemma X_sq_mul_sub_one_dvd_coeff_L1Poly (n : ℕ) :
    Polynomial.X ^ 2 * (Polynomial.X - 1) ∣ PowerSeries.coeff n L1Poly := by
  cases n with
  | zero =>
    have hc0 : PowerSeries.coeff 0 L1Poly = 0 := by
      simp only [L1Poly, map_sub, map_add, coeff_zero_mul_ps, coeff_thetaT,
        Nat.cast_zero, zero_mul, mul_zero, coeff_psDvPoly, coeff_semiGPolySeries,
        semiGPolyCoeff_def, semiAPolyCoeff_def, ↓reduceIte, mul_one, coeff_ptCv_v_zero,
        coeff_ptC0_v_zero, coeff_ptPG1_v_zero]
      have hderiv : Polynomial.derivative (Polynomial.X * (Polynomial.X - 1) : ℚ[X]) =
          2 * Polynomial.X - 1 := by
        simp only [Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sub,
          Polynomial.derivative_one]
        ring
      rw [hderiv]
      ring
    rw [hc0]
    exact dvd_zero _
  | succ m =>
    simp only [L1Poly, map_sub, map_add]
    refine dvd_sub (dvd_add (dvd_add ?_ ?_) ?_) ?_
    · rw [PowerSeries.coeff_mul]
      refine Finset.dvd_sum fun p _ ↦ ?_
      rw [coeff_thetaT]
      rcases p with ⟨i, j⟩
      cases j with
      | zero => simp
      | succ j' =>
        rw [coeff_semiGPolySeries]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
          (X_sq_mul_sub_one_dvd_semiGPolyCoeff (Nat.succ_pos j')) _) _
    · rw [PowerSeries.coeff_mul]
      refine Finset.dvd_sum fun p hp ↦ ?_
      rcases p with ⟨i, j⟩
      rcases i with _ | _ | i
      · have hj : 1 ≤ j := by
          have := Finset.mem_antidiagonal.mp hp
          omega
        obtain ⟨q, hq⟩ := X_sq_mul_sub_one_dvd_semiGPolyCoeff hj
        rw [coeff_ptCv_v_zero, coeff_psDvPoly, coeff_semiGPolySeries, hq]
        have hd : Polynomial.derivative (Polynomial.X ^ 2 * (Polynomial.X - 1) * q) =
            Polynomial.X * ((3 * Polynomial.X - 2) * q +
              Polynomial.X * (Polynomial.X - 1) * Polynomial.derivative q) := by
          simp only [Polynomial.derivative_mul, Polynomial.derivative_pow, Nat.cast_ofNat,
            map_ofNat, Polynomial.derivative_X, Polynomial.derivative_sub,
            Polynomial.derivative_one]
          ring
        rw [hd]
        exact ⟨(Polynomial.X - 1) * (Polynomial.X - 2) * ((3 * Polynomial.X - 2) * q +
          Polynomial.X * (Polynomial.X - 1) * Polynomial.derivative q), by ring⟩
      · rw [coeff_ptCv_v_one]
        exact ⟨(Polynomial.X ^ 2 - 5 * Polynomial.X + 2) *
          PowerSeries.coeff j (psDvPoly semiGPolySeries), by ring⟩
      · rw [coeff_ptCv_v_of_ge_two (by omega), zero_mul]
        exact dvd_zero _
    · rw [PowerSeries.coeff_mul]
      refine Finset.dvd_sum fun p _ ↦ ?_
      rcases p with ⟨i, j⟩
      rcases i with _ | _ | i
      · rw [coeff_ptC0_v_zero]
        exact ⟨-5 * PowerSeries.coeff j semiGPolySeries, by ring⟩
      · rw [coeff_ptC0_v_one]
        exact ⟨15 * PowerSeries.coeff j semiGPolySeries, by ring⟩
      · rw [coeff_ptC0_v_of_ge_two (by omega), zero_mul]
        exact dvd_zero _
    · rcases m with _ | m
      · rw [coeff_ptPG1_v_one]
        exact dvd_mul_right _ _
      · rw [coeff_ptPG1_v_of_ge_two (by omega)]
        exact dvd_zero _

private lemma X_sq_mul_sub_one_dvd_coeff_L2Poly (n : ℕ) :
    Polynomial.X ^ 2 * (Polynomial.X - 1) ∣ PowerSeries.coeff n L2Poly := by
  cases n with
  | zero =>
    have hc0 : PowerSeries.coeff 0 L2Poly = 0 := by
      simp only [L2Poly, map_sub, map_add, coeff_zero_mul_ps, coeff_psDvPoly,
        coeff_semiGPolySeries, semiGPolyCoeff_def, semiAPolyCoeff_def, ↓reduceIte, mul_one,
        coeff_ptCG2_v_zero, coeff_ptCG1_v_zero, coeff_ptCG0_v_zero, coeff_ptPG2_v_zero]
      have hd1 : Polynomial.derivative (Polynomial.X * (Polynomial.X - 1) : ℚ[X]) =
          2 * Polynomial.X - 1 := by
        simp only [Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sub,
          Polynomial.derivative_one]
        ring
      have hdc2 : Polynomial.derivative (2 : ℚ[X]) = 0 := Polynomial.derivative_C
      have hd2 : Polynomial.derivative (2 * Polynomial.X - 1 : ℚ[X]) = 2 := by
        simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_X,
          Polynomial.derivative_one, hdc2]
        ring
      rw [hd1, hd2]
      ring
    rw [hc0]
    exact dvd_zero _
  | succ m =>
    simp only [L2Poly, map_sub, map_add]
    refine dvd_sub (dvd_add (dvd_add ?_ ?_) ?_) ?_
    · rw [PowerSeries.coeff_mul]
      refine Finset.dvd_sum fun p _ ↦ dvd_mul_of_dvd_left (coeff_ptCG2_v_dvd p.1) _
    · rw [PowerSeries.coeff_mul]
      refine Finset.dvd_sum fun p _ ↦ dvd_mul_of_dvd_left (coeff_ptCG1_v_dvd p.1) _
    · rw [PowerSeries.coeff_mul]
      refine Finset.dvd_sum fun p hp ↦ ?_
      rcases p with ⟨i, j⟩
      rcases i with _ | _ | _ | i
      · have hj : 1 ≤ j := by
          have := Finset.mem_antidiagonal.mp hp
          omega
        rw [coeff_ptCG0_v_zero, coeff_semiGPolySeries]
        exact dvd_mul_of_dvd_right (X_sq_mul_sub_one_dvd_semiGPolyCoeff hj) _
      · rw [coeff_ptCG0_v_one, coeff_semiGPolySeries]
        cases j with
        | zero =>
          rw [semiGPolyCoeff_def, semiAPolyCoeff_def]
          simp only [↓reduceIte, mul_one]
          exact ⟨-12 + 6 * Polynomial.X + 6 * Polynomial.X ^ 2 - 12 * Polynomial.X ^ 3, by ring⟩
        | succ j' =>
          exact dvd_mul_of_dvd_right (X_sq_mul_sub_one_dvd_semiGPolyCoeff (Nat.succ_pos j')) _
      · rw [coeff_ptCG0_v_two, coeff_semiGPolySeries]
        obtain ⟨q, hq⟩ := X_sub_one_dvd_semiGPolyCoeff j
        rw [hq]
        exact ⟨(-1 + 13 * Polynomial.X - 24 * Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3) * q,
          by ring⟩
      · rw [coeff_ptCG0_v_of_ge_three (by omega), zero_mul]
        exact dvd_zero _
    · rcases m with _ | m
      · rw [coeff_ptPG2_v_one]
        exact dvd_mul_right _ _
      · rw [coeff_ptPG2_v_of_ge_two (by omega)]
        exact dvd_zero _

private lemma natDegree_eq_zero_of_evalAt_wSer_eq_evalAt_V0 {Φ : PowerSeries ℚ[X]}
    (hΦ : evalAt wSer Φ = evalAt V0 Φ) (n : ℕ) :
    (PowerSeries.coeff n Φ).natDegree = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hcoeff := congrArg (PowerSeries.coeff n) hΦ
    rw [coeff_evalAt, coeff_evalAt_V0, Finset.sum_range_succ] at hcoeff
    have hlow :
        (∑ k ∈ Finset.range n,
            PowerSeries.coeff (n - k) (Polynomial.aeval wSer (PowerSeries.coeff k Φ))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hdeg0 : (PowerSeries.coeff k Φ).natDegree = 0 := ih k hk
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.aeval_C,
        IsScalarTower.algebraMap_apply ℚ (RatFunc ℚ) (PowerSeries (RatFunc ℚ))]
      change PowerSeries.coeff (n - k)
        (PowerSeries.C (algebraMap ℚ (RatFunc ℚ) ((PowerSeries.coeff k Φ).coeff 0))) = 0
      rw [PowerSeries.coeff_C, ite_eq_right_iff.mpr (by omega)]
    rw [hlow, zero_add, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.aeval_eq_sum_range, map_sum] at hcoeff
    have hsum_w :
        (∑ i ∈ Finset.range ((PowerSeries.coeff n Φ).natDegree + 1),
            PowerSeries.constantCoeff (((PowerSeries.coeff n Φ).coeff i) • wSer ^ i)) =
          ∑ i ∈ Finset.range ((PowerSeries.coeff n Φ).natDegree + 1),
            algebraMap ℚ (RatFunc ℚ) ((PowerSeries.coeff n Φ).coeff i) *
              (v0K / (v0K - 1)) ^ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PowerSeries.constantCoeff_smul, map_pow, constantCoeff_wSer, Rat.smul_def]
      rfl
    rw [hsum_w] at hcoeff
    by_contra hne0
    let p : ℚ[X] := PowerSeries.coeff n Φ
    let d : ℕ := p.natDegree
    have hd : 1 ≤ d := Nat.pos_of_ne_zero hne0
    have hp_ne : p ≠ 0 := fun hp0 ↦ hne0 (by simp [p, hp0])
    have hclear :
        (v0K - 1) ^ d *
          (∑ i ∈ Finset.range (d + 1),
            algebraMap ℚ (RatFunc ℚ) (p.coeff i) * (v0K / (v0K - 1)) ^ i) =
          (v0K - 1) ^ d * algebraMap ℚ[X] (RatFunc ℚ) p := by
      congr 1
    have hsum_clear :
        (v0K - 1) ^ d *
          (∑ i ∈ Finset.range (d + 1),
            algebraMap ℚ (RatFunc ℚ) (p.coeff i) * (v0K / (v0K - 1)) ^ i) =
          algebraMap ℚ[X] (RatFunc ℚ)
            (∑ i ∈ Finset.range (d + 1),
              Polynomial.C (p.coeff i) * Polynomial.X ^ i * (Polynomial.X - 1) ^ (d - i)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hid : i ≤ d := Nat.le_of_lt_succ hi
      have hpow : (v0K - 1) ^ d = (v0K - 1) ^ (d - i) * (v0K - 1) ^ i := by
        rw [← pow_add]; congr 1; omega
      have hneX : RatFunc.X - (1 : RatFunc ℚ) ≠ 0 := by
        rw [← v0K_def]; exact v0K_sub_one_ne_zero
      rw [map_mul, map_mul, map_pow, map_pow, map_sub, map_one,
        IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ), Polynomial.algebraMap_eq, div_pow,
        hpow, v0K_def, RatFunc.algebraMap_X]
      field_simp [hneX]
    rw [hsum_clear, v0K_def, ← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)),
      ← map_sub, ← map_pow, ← map_mul] at hclear
    have hpoly_eq :
        (∑ i ∈ Finset.range (d + 1),
          Polynomial.C (p.coeff i) * Polynomial.X ^ i * (Polynomial.X - 1) ^ (d - i)) =
          (Polynomial.X - 1) ^ d * p :=
      RatFunc.algebraMap_injective ℚ hclear
    have heval1 := congrArg (Polynomial.evalRingHom 1) hpoly_eq
    rw [map_sum, Finset.sum_range_succ] at heval1
    have hsum1 :
        (∑ i ∈ Finset.range d, Polynomial.evalRingHom 1
          (Polynomial.C (p.coeff i) * Polynomial.X ^ i * (Polynomial.X - 1) ^ (d - i))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      simp [Polynomial.coe_evalRingHom, Nat.sub_ne_zero_of_lt hi]
    rw [hsum1, zero_add] at heval1
    simp only [Polynomial.coe_evalRingHom, Nat.sub_self, pow_zero, mul_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, Polynomial.eval_sub,
      Polynomial.eval_one, sub_self, zero_pow (Nat.pos_iff_ne_zero.mp hd), zero_mul] at heval1
    exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne heval1

/-- Coefficient-level boundary factorization for `L1Poly`: for every `n : ℕ`,
`PowerSeries.coeff n L1Poly = Polynomial.C (c₁ n) * (Polynomial.X ^ 2 * (Polynomial.X - 1))`. -/
theorem coeff_L1Poly_eq_mul_boundary (n : ℕ) :
    ∃ c : ℚ, PowerSeries.coeff n L1Poly =
      Polynomial.C c * (Polynomial.X ^ 2 * (Polynomial.X - 1)) := by
  let Φ : PowerSeries ℚ[X] :=
    PowerSeries.mk fun m ↦ (X_sq_mul_sub_one_dvd_coeff_L1Poly m).choose
  have hL1 : L1Poly = PowerSeries.C (Polynomial.X ^ 2 * (Polynomial.X - 1)) * Φ := by
    ext1 m
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact (X_sq_mul_sub_one_dvd_coeff_L1Poly m).choose_spec
  have hinv := evalAt_L1Poly_invariance
  rw [hL1, map_mul (evalAt wSer), map_mul (evalAt V0), evalAt_C, evalAt_C] at hinv
  have haeval_V0 : Polynomial.aeval V0 (Polynomial.X ^ 2 * (Polynomial.X - 1) : ℚ[X]) =
      V0 ^ 2 * (V0 - 1) := by simp
  have haeval_w : Polynomial.aeval wSer (Polynomial.X ^ 2 * (Polynomial.X - 1) : ℚ[X]) =
      wSer ^ 2 * (wSer - 1) := by simp
  rw [haeval_V0, haeval_w] at hinv
  have hfac :
      (V0 ^ 2 * (V0 - 1) * (wSer ^ 2 * (wSer - 1))) * evalAt wSer Φ =
        (V0 ^ 2 * (V0 - 1) * (wSer ^ 2 * (wSer - 1))) * evalAt V0 Φ := by
    linear_combination hinv
  have hΦ_eq : evalAt wSer Φ = evalAt V0 Φ :=
    mul_left_cancel₀ (mul_ne_zero V0_sq_mul_sub_one_ne_zero wSer_sq_mul_sub_one_ne_zero) hfac
  have hdeg0 := natDegree_eq_zero_of_evalAt_wSer_eq_evalAt_V0 hΦ_eq n
  refine ⟨(PowerSeries.coeff n Φ).coeff 0, ?_⟩
  rw [hL1, PowerSeries.coeff_C_mul, mul_comm]
  congr 1
  exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0

/-- Coefficient-level boundary factorization for `L2Poly`: for every `n : ℕ`,
`PowerSeries.coeff n L2Poly = Polynomial.C (c₂ n) * (Polynomial.X ^ 2 * (Polynomial.X - 1))`. -/
theorem coeff_L2Poly_eq_mul_boundary (n : ℕ) :
    ∃ c : ℚ, PowerSeries.coeff n L2Poly =
      Polynomial.C c * (Polynomial.X ^ 2 * (Polynomial.X - 1)) := by
  let Φ : PowerSeries ℚ[X] :=
    PowerSeries.mk fun m ↦ (X_sq_mul_sub_one_dvd_coeff_L2Poly m).choose
  have hL2 : L2Poly = PowerSeries.C (Polynomial.X ^ 2 * (Polynomial.X - 1)) * Φ := by
    ext1 m
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact (X_sq_mul_sub_one_dvd_coeff_L2Poly m).choose_spec
  have hinv := evalAt_L2Poly_invariance
  rw [hL2, map_mul (evalAt wSer), map_mul (evalAt V0), evalAt_C, evalAt_C] at hinv
  have haeval_V0 : Polynomial.aeval V0 (Polynomial.X ^ 2 * (Polynomial.X - 1) : ℚ[X]) =
      V0 ^ 2 * (V0 - 1) := by simp
  have haeval_w : Polynomial.aeval wSer (Polynomial.X ^ 2 * (Polynomial.X - 1) : ℚ[X]) =
      wSer ^ 2 * (wSer - 1) := by simp
  rw [haeval_V0, haeval_w] at hinv
  have hfac :
      (V0 ^ 2 * (V0 - 1) * (wSer ^ 2 * (wSer - 1))) * evalAt wSer Φ =
        (V0 ^ 2 * (V0 - 1) * (wSer ^ 2 * (wSer - 1))) * evalAt V0 Φ := by
    linear_combination hinv
  have hΦ_eq : evalAt wSer Φ = evalAt V0 Φ :=
    mul_left_cancel₀ (mul_ne_zero V0_sq_mul_sub_one_ne_zero wSer_sq_mul_sub_one_ne_zero) hfac
  have hdeg0 := natDegree_eq_zero_of_evalAt_wSer_eq_evalAt_V0 hΦ_eq n
  refine ⟨(PowerSeries.coeff n Φ).coeff 0, ?_⟩
  rw [hL2, PowerSeries.coeff_C_mul, mul_comm]
  congr 1
  exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0

end BoundaryDivisibility

end Papers.arxiv_2608_24476.SemiBaxter
