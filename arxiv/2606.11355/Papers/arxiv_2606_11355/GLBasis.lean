module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Woźny, "Dual Gauss--Legendre
   polynomials", arXiv:2606.11355 (v1), https://arxiv.org/abs/2606.11355. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11355.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Closed-Form Gauss--Legendre Weights and Gauss--Legendre Basis Expansions

Proves the closed-form formula for the Gauss--Legendre quadrature weights $\omega_i^n$,
the bridge between the Lagrange interpolation polynomials $L_i^n$ and the Legendre quotient
polynomials $P_n(x) / (x - \tau_i)$, the expansion and basis property for the auxiliary
polynomials $G_i^n$ (Lemma 3.1), and the expansion and basis property for the
Gauss--Legendre polynomials $F_i^n$ (Corollary 3.2).

## Main declarations

* `Papers.arxiv_2606_11355.derivative_jacobiPoly_eval_tauNode_ne_zero`,
  `Papers.arxiv_2606_11355.lagrangeNodePoly_eq_C_inv_deriv_mul_quotient`,
  `Papers.arxiv_2606_11355.integral_legendreQuotientPoly_mul_prev`,
  `Papers.arxiv_2606_11355.jacobiPoly_pred_eval_tauNode_mul_integral_quotient`,
  `Papers.arxiv_2606_11355.jacobiPoly_pred_eval_tauNode_ne_zero`.
* `Papers.arxiv_2606_11355.glWeight_eq_closed_form`,
  `Papers.arxiv_2606_11355.lagrangeNodePoly_eq_glWeight_mul_quotient`,
  `Papers.arxiv_2606_11355.derivative_glAuxPoly_succ_eq_inv_glWeight_mul_lagrange`,
  `Papers.arxiv_2606_11355.eval_one_glAuxPoly`.
* `Papers.arxiv_2606_11355.poly_eq_sum_glAuxPoly`,
  `Papers.arxiv_2606_11355.linearIndependent_glAuxPoly`,
  `Papers.arxiv_2606_11355.span_glAuxPoly`.
* `Papers.arxiv_2606_11355.glAuxPoly_succ_add_half_eq_sum_glPoly`,
  `Papers.arxiv_2606_11355.poly_eq_sum_glPoly`,
  `Papers.arxiv_2606_11355.linearIndependent_glPoly`,
  `Papers.arxiv_2606_11355.span_glPoly_eq_degreeLE`.

## Source correspondence

* Compiled source `GL-dual-basis.tex` (`arXiv:2606.11355v2`):
  - `\label{E:Def-omega_i}`: `glWeight_eq_closed_form`.
  - `\label{E:L^n_i-G^n_i}`: `lagrangeNodePoly_eq_glWeight_mul_quotient`.
  - `\label{L:Base-G}`: `poly_eq_sum_glAuxPoly`, `linearIndependent_glAuxPoly`,
    `span_glAuxPoly`.
  - `\label{C:Corollary-1}`: `glAuxPoly_succ_add_half_eq_sum_glPoly`, `poly_eq_sum_glPoly`,
    `linearIndependent_glPoly`, `span_glPoly_eq_degreeLE`.
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace Papers.arxiv_2606_11355

section WeightFormulaAndLagrangeBridge

/-- The derivative of the `n`-th Legendre polynomial does not vanish at any Gauss--Legendre node
`tauNode n i`. -/
theorem derivative_jacobiPoly_eval_tauNode_ne_zero {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (jacobiPoly ℝ 0 0 n).derivative.eval (tauNode n i) ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | _hn
  · omega
  · obtain ⟨a, b, hab⟩ := separable_jacobiPoly (α := 0) (β := 0) (by norm_num) (by norm_num) n
    have heval := congrArg (fun p : ℝ[X] ↦ p.eval (tauNode n i)) hab
    simp only [eval_add, eval_mul, eval_tauNode, mul_zero, zero_add, eval_one] at heval
    exact right_ne_zero_of_mul_eq_one heval

private lemma eval_tauNode_legendreQuotientPoly_self {n : ℕ} (i : Fin n) :
    (legendreQuotientPoly n i).eval (tauNode n i) =
      (jacobiPoly ℝ 0 0 n).derivative.eval (tauNode n i) := by
  have hmul := congrArg Polynomial.derivative (X_sub_tauNode_mul_legendreQuotientPoly n i)
  rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hmul
  have heval := congrArg (fun p : ℝ[X] ↦ p.eval (tauNode n i)) hmul
  simpa using heval

private lemma eval_tauNode_legendreQuotientPoly_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (legendreQuotientPoly n i).eval (tauNode n j) = 0 := by
  have hmul := congrArg (fun p : ℝ[X] ↦ p.eval (tauNode n j))
    (X_sub_tauNode_mul_legendreQuotientPoly n i)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_tauNode] at hmul
  have hne : tauNode n j - tauNode n i ≠ 0 :=
    sub_ne_zero.mpr ((strictMono_tauNode n).injective.ne hij.symm)
  exact (mul_eq_zero.mp hmul).resolve_left hne

/-- Lagrange basis polynomial `lagrangeNodePoly n i` expressed in terms of
`legendreQuotientPoly n i` and the Legendre derivative at `tauNode n i`. -/
theorem lagrangeNodePoly_eq_C_inv_deriv_mul_quotient {n : ℕ} (hn : 0 < n) (i : Fin n) :
    lagrangeNodePoly n i =
      C (((jacobiPoly ℝ 0 0 n).derivative.eval (tauNode n i))⁻¹) *
        legendreQuotientPoly n i := by
  set Q : ℝ[X] :=
    C (((jacobiPoly ℝ 0 0 n).derivative.eval (tauNode n i))⁻¹) * legendreQuotientPoly n i
  have hQdeg : Q.degree < (n : ℕ) := by
    refine (degree_mul_le _ _).trans_lt ?_
    have h1 :
        (C (((jacobiPoly ℝ 0 0 n).derivative.eval (tauNode n i))⁻¹)).degree ≤ 0 := degree_C_le
    have h2 : (legendreQuotientPoly n i).degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
      refine degree_le_natDegree.trans ?_
      rw [natDegree_legendreQuotientPoly hn i]
    refine (add_le_add h1 h2).trans_lt ?_
    rw [zero_add]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hn Nat.zero_lt_one)
  rw [poly_eq_sum_lagrangeNodePoly hQdeg]
  have hterm : ∀ j ∈ (univ : Finset (Fin n)),
      C (Q.eval (tauNode n j)) * lagrangeNodePoly n j =
        if j = i then lagrangeNodePoly n i else 0 := by
    intro j _
    by_cases hji : j = i
    · subst hji
      have hne := derivative_jacobiPoly_eval_tauNode_ne_zero hn j
      simp [Q, eval_tauNode_legendreQuotientPoly_self, inv_mul_cancel₀ hne]
    · simp [Q, eval_tauNode_legendreQuotientPoly_of_ne (Ne.symm hji), hji]
  rw [sum_congr rfl hterm, sum_ite_eq' univ i]
  simp

private lemma coeff_legendreQuotientPoly_pred {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (legendreQuotientPoly n i).coeff (n - 1) = (jacobiPoly ℝ 0 0 n).coeff n := by
  have hmul := congrArg (fun p : ℝ[X] ↦ p.coeff n) (X_sub_tauNode_mul_legendreQuotientPoly n i)
  have hsub : (X - C (tauNode n i)) * legendreQuotientPoly n i =
      legendreQuotientPoly n i * X - C (tauNode n i) * legendreQuotientPoly n i := by ring
  rw [hsub, coeff_sub, coeff_C_mul] at hmul
  have hcoeffX : (legendreQuotientPoly n i * X).coeff ((n - 1) + 1) =
      (legendreQuotientPoly n i).coeff (n - 1) := coeff_mul_X (legendreQuotientPoly n i) (n - 1)
  rw [Nat.sub_add_cancel hn] at hcoeffX
  rw [hcoeffX] at hmul
  have hgt : (legendreQuotientPoly n i).natDegree < n := by
    rw [natDegree_legendreQuotientPoly hn i]
    exact Nat.sub_lt hn Nat.zero_lt_one
  rw [coeff_eq_zero_of_natDegree_lt hgt, mul_zero, sub_zero] at hmul
  exact hmul

private lemma coeff_jacobiPoly_zero_zero_succ (m : ℕ) :
    (jacobiPoly ℝ 0 0 (m + 1)).coeff (m + 1) =
      ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * (jacobiPoly ℝ 0 0 m).coeff m := by
  rw [coeff_jacobiPoly_self, coeff_jacobiPoly_self]
  simp only [zero_add]
  have hc1 : Ring.choose (2 * ((m + 1 : ℕ) : ℝ)) (m + 1) =
      (((2 * (m + 1)).choose (m + 1) : ℕ) : ℝ) := by
    have : (2 * ((m + 1 : ℕ) : ℝ)) = ((2 * (m + 1) : ℕ) : ℝ) := by push_cast; rfl
    rw [this, Ring.choose_natCast]
  have hc0 : Ring.choose (2 * (m : ℝ)) m = (((2 * m).choose m : ℕ) : ℝ) := by
    have : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; rfl
    rw [this, Ring.choose_natCast]
  rw [hc1, hc0]
  have hchoose : (((2 * (m + 1)).choose (m + 1) : ℕ) : ℝ) * ((m : ℝ) + 1) =
      2 * (2 * (m : ℝ) + 1) * (((2 * m).choose m : ℕ) : ℝ) := by
    have hf1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
    have hf0 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    have h2m : 2 * (m + 1) - (m + 1) = m + 1 := by omega
    have h2m0 : 2 * m - m = m := by omega
    rw [h2m] at hf1
    rw [h2m0] at hf0
    have hfact : (2 * (m + 1)).factorial = 2 * (m + 1) * (2 * m + 1) * (2 * m).factorial := by
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hnat : ((2 * (m + 1)).choose (m + 1) * (m + 1)) * ((m + 1) * m.factorial * m.factorial) =
        (2 * (2 * m + 1) * (2 * m).choose m) * ((m + 1) * m.factorial * m.factorial) := by
      calc ((2 * (m + 1)).choose (m + 1) * (m + 1)) * ((m + 1) * m.factorial * m.factorial)
          = (2 * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) * ((m + 1) * m.factorial) := by
              ring
        _ = (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial := by
              rw [Nat.factorial_succ]
        _ = (2 * (m + 1)).factorial := hf1
        _ = 2 * (2 * m + 1) * (m + 1) * (2 * m).factorial := by rw [hfact]; ring
        _ = 2 * (2 * m + 1) * (m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by
              rw [← hf0]
        _ = (2 * (2 * m + 1) * (2 * m).choose m) * ((m + 1) * m.factorial * m.factorial) := by
              ring
    have hpos : 0 < (m + 1) * m.factorial * m.factorial :=
      Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) (Nat.factorial_pos m)) (Nat.factorial_pos m)
    exact_mod_cast Nat.eq_of_mul_eq_mul_right hpos hnat
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
  rw [hpow]
  field_simp
  linarith

/-- Inner product of `legendreQuotientPoly n i` with `jacobiPoly ℝ 0 0 (n - 1)` on `[-1, 1]`
equals `2 / n`. -/
theorem integral_legendreQuotientPoly_mul_prev {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ∫ x in (-1 : ℝ)..1,
      (legendreQuotientPoly n i).eval x * (jacobiPoly ℝ 0 0 (n - 1)).eval x = 2 / (n : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one]
  set c : ℝ := (2 * (m : ℝ) + 1) / ((m : ℝ) + 1)
  set R : ℝ[X] := legendreQuotientPoly (m + 1) i - C c * jacobiPoly ℝ 0 0 m
  have hRcoeff : R.coeff m = 0 := by
    have hpred := coeff_legendreQuotientPoly_pred hn i
    simp only [Nat.succ_sub_one] at hpred
    simp only [R, coeff_sub, coeff_C_mul]
    rw [hpred, coeff_jacobiPoly_zero_zero_succ m]
    exact sub_self _
  have hRdeg : R.degree < (m : ℕ) := by
    have hle : R.degree ≤ (m : WithBot ℕ) := by
      refine (degree_sub_le _ _).trans (max_le ?_ ?_)
      · refine degree_le_natDegree.trans ?_
        rw [natDegree_legendreQuotientPoly hn i]
        simp
      · refine (degree_mul_le _ _).trans ?_
        have h1 : (C c).degree ≤ 0 := degree_C_le
        have h2 := degree_jacobiPoly_le ℝ 0 0 m
        exact (add_le_add h1 h2).trans_eq (zero_add _)
    rcases eq_or_ne R 0 with hR0 | hR0
    · rw [hR0]; exact WithBot.bot_lt_coe m
    · have hnat : R.natDegree ≤ m := natDegree_le_of_degree_le hle
      have hlt : R.natDegree < m := lt_of_le_of_ne hnat fun heq ↦ by
        apply leadingCoeff_ne_zero.mpr hR0
        rw [leadingCoeff, heq, hRcoeff]
      exact (degree_eq_natDegree hR0).symm ▸ WithBot.coe_lt_coe.mpr hlt
  have horth := integral_jacobiWeight_mul_poly_eq_zero (α := 0) (β := 0)
    (by norm_num) (by norm_num) m hRdeg
  simp only [Real.rpow_zero, one_mul] at horth
  have hsplit : (fun x : ℝ ↦ (legendreQuotientPoly (m + 1) i).eval x *
      (jacobiPoly ℝ 0 0 m).eval x) =
      (fun x : ℝ ↦ R.eval x * (jacobiPoly ℝ 0 0 m).eval x +
        c * ((jacobiPoly ℝ 0 0 m).eval x) ^ 2) := by
    ext x
    simp only [R, eval_sub, eval_mul, eval_C]
    ring
  have hi1 :
      IntervalIntegrable (fun x : ℝ ↦ R.eval x * (jacobiPoly ℝ 0 0 m).eval x) volume (-1) 1 :=
    (R.continuous.mul (jacobiPoly ℝ 0 0 m).continuous).intervalIntegrable (-1) 1
  have hi2 :
      IntervalIntegrable (fun x : ℝ ↦ c * ((jacobiPoly ℝ 0 0 m).eval x) ^ 2) volume (-1) 1 :=
    (continuous_const.mul ((jacobiPoly ℝ 0 0 m).continuous.pow 2)).intervalIntegrable (-1) 1
  rw [hsplit, intervalIntegral.integral_add hi1 hi2, horth, zero_add,
    intervalIntegral.integral_const_mul]
  have hnorm : ∫ x in (-1 : ℝ)..1, ((jacobiPoly ℝ 0 0 m).eval x) ^ 2 =
      2 / (2 * (m : ℝ) + 1) := by
    have h0 := jacobiNormSq_zero_zero m
    rw [jacobiNormSq_def] at h0
    simpa [jacobiWeight_def] using h0
  rw [hnorm]
  have h2m : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [c, Nat.cast_succ]
  field_simp

/-- Identity $P_{n-1}(\tau_i) \int_{-1}^1 \frac{P_n(x)}{x - \tau_i}\,dx = \frac{2}{n}$. -/
theorem jacobiPoly_pred_eval_tauNode_mul_integral_quotient {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n i) *
      (∫ x in (-1 : ℝ)..1, (legendreQuotientPoly n i).eval x) = 2 / (n : ℝ) := by
  set y : ℝ := (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n i)
  set P : ℝ[X] := jacobiPoly ℝ 0 0 (n - 1) - C y
  have hdvd : (X - C (tauNode n i)) ∣ P := dvd_iff_isRoot.mpr (by simp [P, y])
  set R : ℝ[X] := P / (X - C (tauNode n i))
  have hmulR : (X - C (tauNode n i)) * R = P :=
    EuclideanDomain.mul_div_cancel' (X_sub_C_ne_zero _) hdvd
  have hPdeg : P.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
    refine (degree_sub_le _ _).trans (max_le (degree_jacobiPoly_le ℝ 0 0 (n - 1)) ?_)
    exact degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _))
  have hRdeg : R.degree < (n : ℕ) := by
    rcases eq_or_ne R 0 with hR0 | hR0
    · rw [hR0]; exact WithBot.bot_lt_coe n
    · have hdeg := congrArg natDegree hmulR
      rw [natDegree_mul (X_sub_C_ne_zero _) hR0, natDegree_X_sub_C] at hdeg
      have hPn : P.natDegree ≤ n - 1 := natDegree_le_of_degree_le hPdeg
      have hRn : R.natDegree < n := by omega
      exact (degree_eq_natDegree hR0).symm ▸ WithBot.coe_lt_coe.mpr hRn
  have horth := integral_jacobiWeight_mul_poly_eq_zero (α := 0) (β := 0)
    (by norm_num) (by norm_num) n hRdeg
  simp only [Real.rpow_zero, one_mul] at horth
  have hid :
      (fun x : ℝ ↦ (legendreQuotientPoly n i).eval x * (jacobiPoly ℝ 0 0 (n - 1)).eval x) =
      (fun x : ℝ ↦ y * (legendreQuotientPoly n i).eval x +
        R.eval x * (jacobiPoly ℝ 0 0 n).eval x) := by
    ext x
    have h1 := congrArg (fun q : ℝ[X] ↦ q.eval x) hmulR
    have h2 := congrArg (fun q : ℝ[X] ↦ q.eval x) (X_sub_tauNode_mul_legendreQuotientPoly n i)
    simp only [P, eval_mul, eval_sub, eval_X, eval_C] at h1 h2
    have h1' : (jacobiPoly ℝ 0 0 (n - 1)).eval x = y + (x - tauNode n i) * R.eval x := by
      linarith
    calc (legendreQuotientPoly n i).eval x * (jacobiPoly ℝ 0 0 (n - 1)).eval x
        = (legendreQuotientPoly n i).eval x * (y + (x - tauNode n i) * R.eval x) := by rw [h1']
      _ = y * (legendreQuotientPoly n i).eval x +
            ((x - tauNode n i) * (legendreQuotientPoly n i).eval x) * R.eval x := by ring
      _ = y * (legendreQuotientPoly n i).eval x + R.eval x * (jacobiPoly ℝ 0 0 n).eval x := by
            rw [h2]; ring
  have hi1 :
      IntervalIntegrable (fun x : ℝ ↦ y * (legendreQuotientPoly n i).eval x) volume (-1) 1 :=
    (continuous_const.mul (legendreQuotientPoly n i).continuous).intervalIntegrable (-1) 1
  have hi2 :
      IntervalIntegrable (fun x : ℝ ↦ R.eval x * (jacobiPoly ℝ 0 0 n).eval x) volume (-1) 1 :=
    (R.continuous.mul (jacobiPoly ℝ 0 0 n).continuous).intervalIntegrable (-1) 1
  rw [← integral_legendreQuotientPoly_mul_prev hn i, hid,
    intervalIntegral.integral_add hi1 hi2, horth, add_zero, intervalIntegral.integral_const_mul]

/-- Nonvanishing of `P_{n-1}(\tau_i)` at every `n`-th Gauss--Legendre node `tauNode n i`. -/
theorem jacobiPoly_pred_eval_tauNode_ne_zero {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n i) ≠ 0 := by
  have h := jacobiPoly_pred_eval_tauNode_mul_integral_quotient hn i
  have hne : (2 / (n : ℝ)) ≠ 0 := div_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn.ne')
  exact left_ne_zero_of_mul (h ▸ hne)

/-- Closed-form Gauss--Legendre weight formula
$\omega_i^n = \frac{2}{n P_{n-1}(\tau_i) P_n'(\tau_i)}$. -/
theorem glWeight_eq_closed_form {n : ℕ} (hn : 0 < n) (i : Fin n) :
    glWeight n i =
      2 / ((n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n i) *
        (jacobiPoly ℝ 0 0 n).derivative.eval (tauNode n i)) := by
  rw [glWeight_eq_integral_lagrangeNodePoly, lagrangeNodePoly_eq_C_inv_deriv_mul_quotient hn i]
  simp only [eval_mul, eval_C]
  rw [intervalIntegral.integral_const_mul]
  have hint := jacobiPoly_pred_eval_tauNode_mul_integral_quotient hn i
  have hp1 := jacobiPoly_pred_eval_tauNode_ne_zero hn i
  have hp2 := derivative_jacobiPoly_eval_tauNode_ne_zero hn i
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hint' : ∫ x in (-1 : ℝ)..1, (legendreQuotientPoly n i).eval x =
      (2 / (n : ℝ)) / (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n i) :=
    eq_div_of_mul_eq hp1 (by rwa [mul_comm])
  rw [hint']
  field_simp

/-- Lagrange--Legendre bridge
$L_i^n(x) = \omega_i \frac{n P_{n-1}(\tau_i)}{2} \frac{P_n(x)}{x-\tau_i}$. -/
theorem lagrangeNodePoly_eq_glWeight_mul_quotient {n : ℕ} (hn : 0 < n) (i : Fin n) :
    lagrangeNodePoly n i =
      C (glWeight n i * ((n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n i) / 2)) *
        legendreQuotientPoly n i := by
  rw [lagrangeNodePoly_eq_C_inv_deriv_mul_quotient hn i, glWeight_eq_closed_form hn i]
  congr 2
  have hp1 := jacobiPoly_pred_eval_tauNode_ne_zero hn i
  have hp2 := derivative_jacobiPoly_eval_tauNode_ne_zero hn i
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- Derivative relation $(G_{k+1}^n)' = \omega_k^{-1} L_k^n$ for `k : Fin n`. -/
theorem derivative_glAuxPoly_succ_eq_inv_glWeight_mul_lagrange {n : ℕ} (hn : 0 < n) (k : Fin n) :
    (glAuxPoly n k.succ).derivative = C ((glWeight n k)⁻¹) * lagrangeNodePoly n k := by
  rw [glAuxPoly_succ_derivative, lagrangeNodePoly_eq_glWeight_mul_quotient hn k, ← mul_assoc,
    ← map_mul]
  congr 2
  have hw := glWeight_ne_zero n k
  field_simp

/-- Right-endpoint evaluation `(glAuxPoly n i).eval 1 = 1 / 2`. -/
@[simp]
theorem eval_one_glAuxPoly (n : ℕ) (i : Fin (n + 1)) : (glAuxPoly n i).eval 1 = 1 / 2 := by
  refine Fin.cases ?_ (fun k ↦ ?_) i
  · simp
  · have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos k).ne'
    rw [glAuxPoly_succ_eval]
    have hint := jacobiPoly_pred_eval_tauNode_mul_integral_quotient hn k
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hprod : ((n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n k) / 2) *
        (∫ x in (-1 : ℝ)..1, (legendreQuotientPoly n k).eval x) = 1 := by
      calc ((n : ℝ) * (jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n k) / 2) *
            (∫ x in (-1 : ℝ)..1, (legendreQuotientPoly n k).eval x)
          = ((n : ℝ) / 2) * ((jacobiPoly ℝ 0 0 (n - 1)).eval (tauNode n k) *
              (∫ x in (-1 : ℝ)..1, (legendreQuotientPoly n k).eval x)) := by ring
        _ = ((n : ℝ) / 2) * (2 / (n : ℝ)) := by rw [hint]
        _ = 1 := by field_simp
    rw [hprod]
    norm_num

end WeightFormulaAndLagrangeBridge

section GLBasisExpansions

private lemma eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, eval_add, ih]

private lemma eq_C_add_polyAntideriv_derivative (p : ℝ[X]) :
    p = C (p.eval (-1)) + polyAntideriv p.derivative := by
  refine Polynomial.funext fun t ↦ ?_
  rw [eval_add, eval_C, eval_polyAntideriv_eq_integral]
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) t,
      HasDerivAt (fun s : ℝ ↦ p.eval s) (p.derivative.eval x) x :=
    fun x _ ↦ p.hasDerivAt x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (p.derivative.continuous.intervalIntegrable (-1) t)]
  ring

private lemma degree_derivative_lt_of_degree_le {n : ℕ} {p : ℝ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) : p.derivative.degree < (n : ℕ) := by
  rcases eq_or_ne p.derivative 0 with hd0 | hd0
  · simp [hd0]
  · have hnd0 : p.natDegree ≠ 0 := fun h0 ↦ hd0 (by
      rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
    have hnat : p.natDegree ≤ n := natDegree_le_of_degree_le hp
    have hdnat : p.derivative.natDegree < n :=
      (natDegree_derivative_lt hnd0).trans_le hnat
    exact (degree_eq_natDegree hd0).symm ▸ WithBot.coe_lt_coe.mpr hdnat

private lemma sum_derivative_tauNode_mul_glWeight {n : ℕ} {p : ℝ[X]}
    (hp : p.degree ≤ (n : WithBot ℕ)) :
    ∑ k : Fin n, p.derivative.eval (tauNode n k) * glWeight n k = p.eval 1 - p.eval (-1) := by
  have hn2 : n ≤ 2 * n := by omega
  have hdeg : p.derivative.degree < ((2 * n : ℕ) : WithBot ℕ) :=
    (degree_derivative_lt_of_degree_le hp).trans_le (WithBot.coe_le_coe.mpr hn2)
  have hq := integral_eq_glQuadrature n hdeg
  rw [glQuadrature_def] at hq
  have hd : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ p.eval s) (p.derivative.eval x) x := fun x _ ↦ p.hasDerivAt x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (p.derivative.continuous.intervalIntegrable (-1) 1)] at hq
  calc ∑ k : Fin n, p.derivative.eval (tauNode n k) * glWeight n k
      = ∑ k : Fin n, glWeight n k * p.derivative.eval (tauNode n k) :=
          sum_congr rfl fun k _ ↦ mul_comm _ _
    _ = p.eval 1 - p.eval (-1) := hq.symm

/-- Expansion of any polynomial `p` of degree `≤ n` in the auxiliary basis `glAuxPoly n`
(Lemma 3.1). -/
theorem poly_eq_sum_glAuxPoly (n : ℕ) {p : ℝ[X]} (hp : p.degree ≤ (n : WithBot ℕ)) :
    p = C (p.eval (-1) + p.eval 1) * glAuxPoly n 0 +
      ∑ k : Fin n, C (p.derivative.eval (tauNode n k) * glWeight n k) * glAuxPoly n k.succ := by
  set q : ℝ[X] := C (p.eval (-1) + p.eval 1) * glAuxPoly n 0 +
    ∑ k : Fin n, C (p.derivative.eval (tauNode n k) * glWeight n k) * glAuxPoly n k.succ
  have hderiv : p.derivative = q.derivative := by
    simp only [q, glAuxPoly_zero, derivative_add, derivative_C_mul, derivative_C, mul_zero,
      zero_add, derivative_sum]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.univ_eq_empty, sum_empty]
      have h0 : p.derivative.degree < (0 : ℕ) := degree_derivative_lt_of_degree_le hp
      cases hd : p.derivative.degree with
      | bot => exact degree_eq_bot.mp hd
      | coe d => rw [hd] at h0; exact absurd (WithBot.coe_lt_coe.mp h0) (Nat.not_lt_zero d)
    · conv_lhs => rw [poly_eq_sum_lagrangeNodePoly (degree_derivative_lt_of_degree_le hp)]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [derivative_glAuxPoly_succ_eq_inv_glWeight_mul_lagrange hn k, ← mul_assoc, ← map_mul,
        mul_assoc, mul_inv_cancel₀ (glWeight_ne_zero n k), mul_one]
  have heval : p.eval (-1) = q.eval (-1) := by
    have hqeval : q.eval (-1) = (p.eval (-1) + p.eval 1) * (1 / 2 : ℝ) +
        ∑ k : Fin n, p.derivative.eval (tauNode n k) * glWeight n k * -(1 / 2 : ℝ) := by
      simp only [q, eval_add, eval_mul, eval_C, eval_sum_poly, eval_neg_one_glAuxPoly, ↓reduceIte,
        Fin.succ_ne_zero]
    have hsum : ∑ k : Fin n,
        p.derivative.eval (tauNode n k) * glWeight n k * -(1 / 2 : ℝ) =
        -(1 / 2 : ℝ) * ∑ k : Fin n, p.derivative.eval (tauNode n k) * glWeight n k := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k _ ↦ by ring
    rw [hqeval, hsum, sum_derivative_tauNode_mul_glWeight hp]
    ring
  rw [eq_C_add_polyAntideriv_derivative p, eq_C_add_polyAntideriv_derivative q, hderiv, heval]

/-- Linear independence of the auxiliary polynomials `glAuxPoly n` over `ℝ`. -/
theorem linearIndependent_glAuxPoly (n : ℕ) : LinearIndependent ℝ (glAuxPoly n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hderiv : ∑ i : Fin (n + 1), c i • (glAuxPoly n i).derivative = 0 := by
    simpa [map_sum, map_smul] using congrArg Polynomial.derivative hc
  rw [Fin.sum_univ_succ] at hderiv
  simp only [glAuxPoly_zero, derivative_C, smul_zero, zero_add] at hderiv
  have hk : ∀ k : Fin n, c k.succ = 0 := by
    intro k
    have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos k).ne'
    have heval :
        ∑ j : Fin n, c j.succ * (glAuxPoly n j.succ).derivative.eval (tauNode n k) = 0 := by
      have h0 := congrArg (fun p : ℝ[X] ↦ p.eval (tauNode n k)) hderiv
      rw [eval_sum_poly, eval_zero] at h0
      simpa [Polynomial.eval_smul, smul_eq_mul] using h0
    have hterm : ∀ j ∈ (univ : Finset (Fin n)),
        c j.succ * (glAuxPoly n j.succ).derivative.eval (tauNode n k) =
          if j = k then c k.succ * (glWeight n k)⁻¹ else 0 := by
      intro j _
      rw [derivative_glAuxPoly_succ_eq_inv_glWeight_mul_lagrange hn j]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [eval_lagrangeNodePoly_of_ne n hjk, hjk]
    rw [sum_congr rfl hterm, sum_ite_eq' univ k] at heval
    simp only [mem_univ, ↓reduceIte] at heval
    exact (mul_eq_zero.mp heval).resolve_right (inv_ne_zero (glWeight_ne_zero n k))
  have hc0 : c 0 = 0 := by
    rw [Fin.sum_univ_succ] at hc
    simp only [hk, zero_smul, sum_const_zero, add_zero, glAuxPoly_zero] at hc
    have h0 : c 0 * (1 / 2 : ℝ) = 0 := by
      simpa [Polynomial.eval_smul, smul_eq_mul] using congrArg (fun p : ℝ[X] ↦ p.eval 0) hc
    linarith
  intro i
  refine Fin.cases hc0 hk i

/-- Span of the auxiliary polynomials `glAuxPoly n` equals `Polynomial.degreeLE ℝ n`
(Lemma 3.1). -/
theorem span_glAuxPoly (n : ℕ) :
    Submodule.span ℝ (Set.range (glAuxPoly n)) = Polynomial.degreeLE ℝ n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact Polynomial.mem_degreeLE.mpr (degree_glAuxPoly_le n i)
  · intro p hp
    rw [poly_eq_sum_glAuxPoly n (Polynomial.mem_degreeLE.mp hp)]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun k _ ↦ ?_)
    · rw [← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    · rw [← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.succ, rfl⟩)

private def glAuxSeq (n : ℕ) (m : ℕ) : ℝ[X] :=
  if h : m ≤ n then glAuxPoly n ⟨m, Nat.lt_succ_of_le h⟩ else C (-(1 / 2 : ℝ))

private lemma glPoly_eq_glAuxSeq_sub (n : ℕ) (i : Fin (n + 1)) :
    glPoly n i = glAuxSeq n (i : ℕ) - glAuxSeq n ((i : ℕ) + 1) := by
  rw [glPoly_def]
  have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
  by_cases hlt : (i : ℕ) < n
  · have hi1 : (i : ℕ) + 1 ≤ n := Nat.succ_le_of_lt hlt
    simp [glAuxSeq, hi, hi1, hlt]
  · have hi1 : ¬ (i : ℕ) + 1 ≤ n := by omega
    simp [glAuxSeq, hi, hi1, hlt]

/-- Telescoping tail sum $G_{k+1}^n + \frac{1}{2} = \sum_{j=k+1}^n F_j^n$ for `k : Fin n`. -/
theorem glAuxPoly_succ_add_half_eq_sum_glPoly (n : ℕ) (k : Fin n) :
    glAuxPoly n k.succ + C (1 / 2 : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (k : ℕ) + 1 ≤ (i : ℕ)), glPoly n j := by
  have hsum :
      (∑ j ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (k : ℕ) + 1 ≤ (i : ℕ)), glPoly n j) =
        ∑ m ∈ Finset.Ico ((k : ℕ) + 1) (n + 1), (glAuxSeq n m - glAuxSeq n (m + 1)) := by
    refine Finset.sum_bij (fun (i : Fin (n + 1)) _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi
      rw [mem_filter] at hi
      exact Finset.mem_Ico.mpr ⟨hi.2, i.isLt⟩
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩, mem_filter.mpr ⟨mem_univ _, hm.1⟩, rfl⟩
    · intro i _
      exact glPoly_eq_glAuxSeq_sub n i
  rw [hsum, Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ (Nat.le_of_lt k.isLt)),
    Finset.sum_range_sub' (glAuxSeq n) (n + 1),
    Finset.sum_range_sub' (glAuxSeq n) ((k : ℕ) + 1)]
  have hk1 : (k : ℕ) + 1 ≤ n := Nat.succ_le_of_lt k.isLt
  have hn1 : ¬ n + 1 ≤ n := by omega
  have hsucc : (⟨(k : ℕ) + 1, Nat.lt_succ_of_le hk1⟩ : Fin (n + 1)) = k.succ := rfl
  have hdiff : glAuxSeq n 0 - glAuxSeq n (n + 1) - (glAuxSeq n 0 - glAuxSeq n ((k : ℕ) + 1)) =
      glAuxSeq n ((k : ℕ) + 1) - glAuxSeq n (n + 1) := by abel
  rw [hdiff]
  simp [glAuxSeq, hk1, hn1, hsucc, sub_eq_add_neg]

/-- Expansion of any polynomial `p` of degree `≤ n` in the Gauss--Legendre basis `glPoly n`
(Corollary 3.2). -/
theorem poly_eq_sum_glPoly (n : ℕ) {p : ℝ[X]} (hp : p.degree ≤ (n : WithBot ℕ)) :
    p = ∑ i : Fin (n + 1),
      C (p.eval (-1) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < (i : ℕ)),
          p.derivative.eval (tauNode n k) * glWeight n k) * glPoly n i := by
  have hquad := sum_derivative_tauNode_mul_glWeight hp
  have hterm : ∀ k : Fin n,
      C (p.derivative.eval (tauNode n k) * glWeight n k) * glAuxPoly n k.succ =
        C (p.derivative.eval (tauNode n k) * glWeight n k) *
          (∑ j ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (k : ℕ) + 1 ≤ (i : ℕ)), glPoly n j) -
          C (p.derivative.eval (tauNode n k) * glWeight n k) * C (1 / 2 : ℝ) := by
    intro k
    rw [← glAuxPoly_succ_add_half_eq_sum_glPoly n k]
    ring
  conv_lhs => rw [poly_eq_sum_glAuxPoly n hp]
  simp_rw [hterm, sum_sub_distrib]
  have hconst : C (p.eval (-1) + p.eval 1) * glAuxPoly n 0 -
      ∑ k : Fin n, C (p.derivative.eval (tauNode n k) * glWeight n k) * C (1 / 2 : ℝ) =
      C (p.eval (-1)) := by
    rw [glAuxPoly_zero, ← Finset.sum_mul, ← map_sum, hquad, ← map_mul, ← map_mul, ← map_sub]
    congr 1
    ring
  have hdouble :
      (∑ k : Fin n, C (p.derivative.eval (tauNode n k) * glWeight n k) *
        ∑ j ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (k : ℕ) + 1 ≤ (i : ℕ)), glPoly n j) =
      ∑ i : Fin (n + 1),
        C (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < (i : ℕ)),
          p.derivative.eval (tauNode n k) * glWeight n k) * glPoly n i := by
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    have hiff : (k : ℕ) + 1 ≤ (i : ℕ) ↔ (k : ℕ) < (i : ℕ) := Nat.succ_le_iff
    by_cases hk : (k : ℕ) < (i : ℕ)
    · simp [hk, hiff.mpr hk]
    · have hk' : ¬ (k : ℕ) + 1 ≤ (i : ℕ) := fun h ↦ hk (hiff.mp h)
      simp [hk, hk']
  have hrearr :
      C (p.eval (-1) + p.eval 1) * glAuxPoly n 0 +
        ((∑ k : Fin n, C (p.derivative.eval (tauNode n k) * glWeight n k) *
          ∑ j ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (k : ℕ) + 1 ≤ (i : ℕ)), glPoly n j) -
        ∑ k : Fin n, C (p.derivative.eval (tauNode n k) * glWeight n k) * C (1 / 2 : ℝ)) =
      (C (p.eval (-1) + p.eval 1) * glAuxPoly n 0 -
        ∑ k : Fin n, C (p.derivative.eval (tauNode n k) * glWeight n k) * C (1 / 2 : ℝ)) +
      ∑ k : Fin n, C (p.derivative.eval (tauNode n k) * glWeight n k) *
        ∑ j ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (k : ℕ) + 1 ≤ (i : ℕ)), glPoly n j := by
    abel
  rw [hrearr, hconst, hdouble, ← mul_one (C (p.eval (-1))), ← sum_glPoly n, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ by rw [map_add, add_mul]

/-- Linear independence of the Gauss--Legendre polynomials `glPoly n` over `ℝ`. -/
theorem linearIndependent_glPoly (n : ℕ) : LinearIndependent ℝ (glPoly n) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : ∑ i : Fin (n + 1), c i • glPoly n i =
      (c 0 + c (Fin.last n)) • glAuxPoly n 0 +
        ∑ k : Fin n, (c k.succ - c k.castSucc) • glAuxPoly n k.succ := by
    simp_rw [glPoly_eq_glAuxSeq_sub n, smul_sub, sum_sub_distrib]
    have h1 : ∑ i : Fin (n + 1), c i • glAuxSeq n (i : ℕ) =
        c 0 • glAuxPoly n 0 + ∑ k : Fin n, c k.succ • glAuxPoly n k.succ := by
      rw [Fin.sum_univ_succ]
      have h0 : glAuxSeq n 0 = glAuxPoly n 0 := by simp [glAuxSeq]
      have hs : ∀ k : Fin n, glAuxSeq n (k.succ : ℕ) = glAuxPoly n k.succ := by
        intro k
        dsimp [glAuxSeq]
        split_ifs with hk
        · rfl
        · exact absurd (Nat.succ_le_of_lt k.isLt) hk
      simp only [Fin.val_zero, h0, hs]
    have h2 : ∑ i : Fin (n + 1), c i • glAuxSeq n ((i : ℕ) + 1) =
        (∑ k : Fin n, c k.castSucc • glAuxPoly n k.succ) + c (Fin.last n) • C (-(1 / 2 : ℝ)) := by
      rw [Fin.sum_univ_castSucc]
      have hs : ∀ k : Fin n, glAuxSeq n ((k.castSucc : ℕ) + 1) = glAuxPoly n k.succ := by
        intro k
        have hk : (k : ℕ) + 1 ≤ n := Nat.succ_le_of_lt k.isLt
        have hsucc : (⟨(k : ℕ) + 1, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = k.succ := rfl
        simp [glAuxSeq, hk, hsucc]
      have hl : glAuxSeq n ((Fin.last n : ℕ) + 1) = C (-(1 / 2 : ℝ)) := by
        have hlt : ¬ n + 1 ≤ n := by omega
        simp [glAuxSeq, Fin.val_last, hlt]
      simp_rw [hs, hl]
    have hlast_neg : -(c (Fin.last n) • C (-(1 / 2 : ℝ))) = c (Fin.last n) • glAuxPoly n 0 := by
      rw [glAuxPoly_zero, C_neg, smul_neg, neg_neg]
    rw [h1, h2]
    simp only [sub_smul, sum_sub_distrib, add_smul]
    calc c 0 • glAuxPoly n 0 + ∑ k : Fin n, c k.succ • glAuxPoly n k.succ -
          ((∑ k : Fin n, c k.castSucc • glAuxPoly n k.succ) +
            c (Fin.last n) • C (-(1 / 2 : ℝ)))
        = c 0 • glAuxPoly n 0 + -(c (Fin.last n) • C (-(1 / 2 : ℝ))) +
            ((∑ k : Fin n, c k.succ • glAuxPoly n k.succ) -
              ∑ k : Fin n, c k.castSucc • glAuxPoly n k.succ) := by abel
      _ = c 0 • glAuxPoly n 0 + c (Fin.last n) • glAuxPoly n 0 +
            ((∑ k : Fin n, c k.succ • glAuxPoly n k.succ) -
              ∑ k : Fin n, c k.castSucc • glAuxPoly n k.succ) := by rw [hlast_neg]
  rw [hsum] at hc
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_glAuxPoly n)
    (Fin.cases (c 0 + c (Fin.last n)) (fun k ↦ c k.succ - c k.castSucc))
    (by rwa [Fin.sum_univ_succ])
  have hstep : ∀ k : Fin n, c k.succ = c k.castSucc := fun k ↦ sub_eq_zero.mp (hli k.succ)
  have hconst : ∀ i : Fin (n + 1), c i = c 0 := by
    intro i
    obtain ⟨m, hm⟩ := i
    induction m with
    | zero => rfl
    | succ m ih =>
      have hk : (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin n).succ = ⟨m + 1, hm⟩ := rfl
      have hkc : (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin n).castSucc =
          ⟨m, Nat.lt_of_succ_lt hm⟩ := rfl
      rw [← hk, hstep, hkc, ih]
  have hc0 : c 0 = 0 := by
    have h0 := hli 0
    simp only [Fin.cases_zero, hconst (Fin.last n)] at h0
    linarith
  intro i
  rw [hconst i, hc0]

/-- Span of the Gauss--Legendre polynomials `glPoly n` equals `Polynomial.degreeLE ℝ n`
(Corollary 3.2). -/
theorem span_glPoly_eq_degreeLE (n : ℕ) :
    Submodule.span ℝ (Set.range (glPoly n)) = Polynomial.degreeLE ℝ n := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact Polynomial.mem_degreeLE.mpr (degree_glPoly_le n i)
  · intro p hp
    rw [poly_eq_sum_glPoly n (Polynomial.mem_degreeLE.mp hp)]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end GLBasisExpansions

end Papers.arxiv_2606_11355
