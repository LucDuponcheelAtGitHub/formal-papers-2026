module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Schulze-Halberg, "Derivative of the
   Jacobi polynomials with respect to their order and applications to indefinite integration",
   arXiv:2606.28619 (v1), https://arxiv.org/abs/2606.28619. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Papers.arxiv_2606_28619.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2606_28619.JacobiWeightIntegral
import Papers.arxiv_2606_28619.SpecialCases
import Papers.arxiv_2606_28619.WronskianIntegral

/-!
# Explicit Indefinite Integral Example ($a = b = 1, n = 2$)

Formalizes the explicit worked example from Section 3 of `arXiv:2606.28619v1`
(`jac_par.tex`, lines 322–346):

- Polynomial simplification of $7 (1 - t^2) P_2^{(1,1)}(t)^2$.
- Closed-form evaluations of $[\partial_\mu P_\mu^{(2,2)}(x)]_{\mu = 1}$ and
  $[\partial_\mu P_\mu^{(1,1)}(x)]_{\mu = 2}$ on $(-1, 3)$.
- Intermediate Wronskian representation (Equation (21)) and polynomial antiderivative
  (Equation (22)) for $W_{\partial_\mu u, u}(x, 2)$ on $(-1, 1)$, together with the
  resulting definite integral identity on $(-1, 1)$.

## Main declarations

- `Papers.arxiv_2606_28619.example_integrand_eq`: polynomial expansion of
  $7 (1 - t^2) P_2^{(1,1)}(t)^2$.
- `Papers.arxiv_2606_28619.jacobiOrderDeriv_two_two_one`: closed-form formula for
  $[\partial_\mu P_\mu^{(2,2)}(x)]_{\mu = 1}$ on $(-1, 3)$.
- `Papers.arxiv_2606_28619.jacobiOrderDeriv_one_one_two`: closed-form formula for
  $[\partial_\mu P_\mu^{(1,1)}(x)]_{\mu = 2}$ on $(-1, 3)$.
- `Papers.arxiv_2606_28619.example_wronskian_intermediate_eq`: intermediate representation
  (Equation (21)) of $W_{\partial_\mu u, u}(x, 2)$ in terms of order derivatives.
- `Papers.arxiv_2606_28619.example_wronskian_eq`: closed-form polynomial formula
  (Equation (22)) for $W_{\partial_\mu u, u}(x, 2)$ and its derivative verification on
  $(-1, 1)$.
- `Papers.arxiv_2606_28619.example_integral_eq`: definite integral evaluation for
  $a = b = 1, n = 2$ on $(-1, 1)$ via `jacobi_weight_integral_eq_wronskian`.

## Source correspondence

- `jac_par.tex` (`arXiv:2606.28619v1`, Section 3, lines 322–346):
  - Integrand expansion (line 324): `example_integrand_eq`.
  - Intermediate Wronskian Equation (21) (lines 330–333):
    `example_wronskian_intermediate_eq`.
  - Special derivatives (lines 337–338): `jacobiOrderDeriv_two_two_one`,
    `jacobiOrderDeriv_one_one_two`.
  - Final Wronskian Equation (22) and derivative check (lines 343–346):
    `example_wronskian_eq`, `example_integral_eq`.

## Formalization Notes

- In `jac_par.tex` (Section 3, line 324), the integrand on the left-hand side is printed with
  `(t^2 - 1)` instead of `(1 - t^2)`. `example_integrand_eq` uses `(1 - t^2)`, matching
  Equation (17) (line 291) and the derivative of Equation (22) (line 343).
- In `jac_par.tex` (Section 3, lines 330–333), the outer minus sign
  `-\Bigg[5 P_2^{(1,1)} \partial_\mu P^{(2,2)} + P_1^{(2,2)}[-P_2^{(1,1)} +`
  `5 \partial_\mu P^{(1,1)}]\Bigg]` negates the second bracket as well;
  `example_wronskian_intermediate_eq` applies the minus sign only to the first term
  `-5 P_2^{(1,1)} \partial_\mu P^{(2,2)}`, matching Equation (22).
-/

public section

namespace Papers.arxiv_2606_28619

open scoped BigOperators Nat Topology
open Filter Finset Real Hypergeometric MeasureTheory

private lemma abs_one_sub_div_two_lt_one_ex {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 3) :
    |(1 - x) / 2| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2]

private lemma jacobiPoly_one_one_two_eval (t : ℝ) :
    (Polynomial.jacobiPoly ℝ 1 1 2).eval t = 3 * (5 * t ^ 2 - 1) / 4 := by
  rw [Polynomial.jacobiPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  have hc30 : Ring.choose ((1 : ℝ) + (2 : ℕ)) 0 = 1 := Ring.choose_zero_right _
  have hc31 : Ring.choose ((1 : ℝ) + (2 : ℕ)) 1 = 3 := by rw [Ring.choose_one_right]; norm_num
  have hc32 : Ring.choose ((1 : ℝ) + (2 : ℕ)) 2 = 3 := by
    rw [show (1 : ℝ) + (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
  rw [hc30, hc31, hc32]; ring

/-- Algebraic simplification of the weighted integrand for `a = b = 1, n = 2`. -/
theorem example_integrand_eq (t : ℝ) :
    7 * (1 - t ^ 2) * ((Polynomial.jacobiPoly ℝ 1 1 2).eval t) ^ 2 =
      (63 - 693 * t ^ 2 + 2205 * t ^ 4 - 1575 * t ^ 6) / 16 := by
  rw [jacobiPoly_one_one_two_eval]; ring

private lemma hasSum_pow_div_add_one {z : ℝ} (hz : |z| < 1) (hz0 : z ≠ 0) :
    HasSum (fun k : ℕ ↦ z ^ k / ((k : ℝ) + 1)) (-Real.log (1 - z) / z) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one hz).mul_left z⁻¹
  rw [div_eq_inv_mul]
  exact h.congr_fun fun k ↦ by rw [pow_succ']; field_simp [hz0]

private lemma hasSum_pow_div_add_two {z : ℝ} (hz : |z| < 1) (hz0 : z ≠ 0) :
    HasSum (fun k : ℕ ↦ z ^ k / ((k : ℝ) + 2)) ((-Real.log (1 - z) - z) / z ^ 2) := by
  have h0 := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hz)
  simp only [range_one, sum_singleton, Nat.cast_zero, zero_add, pow_one, div_one] at h0
  rw [div_eq_inv_mul]
  refine (h0.mul_left (z ^ 2)⁻¹).congr_fun fun k ↦ ?_
  rw [show z ^ (k + 1 + 1) = z ^ 2 * z ^ k by rw [show k + 1 + 1 = 2 + k by omega, pow_add],
    show (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 by push_cast; ring]
  field_simp [hz0]

private lemma hasSum_pow_div_add_three {z : ℝ} (hz : |z| < 1) (hz0 : z ≠ 0) :
    HasSum (fun k : ℕ ↦ z ^ k / ((k : ℝ) + 3))
      ((-Real.log (1 - z) - z - z ^ 2 / 2) / z ^ 3) := by
  have h0 := (hasSum_nat_add_iff' 2).mpr (Real.hasSum_pow_div_log_of_abs_lt_one hz)
  simp only [Finset.sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_zero,
    Nat.cast_one, pow_one, div_one, one_add_one_eq_two] at h0
  rw [div_eq_inv_mul,
    show -Real.log (1 - z) - z - z ^ 2 / 2 = -Real.log (1 - z) - (z + z ^ 2 / 2) by ring]
  refine (h0.mul_left (z ^ 3)⁻¹).congr_fun fun k ↦ ?_
  rw [show z ^ (k + 2 + 1) = z ^ 3 * z ^ k by rw [show k + 2 + 1 = 3 + k by omega, pow_add],
    show (((k + 2 : ℕ) : ℝ) + 1) = (k : ℝ) + 3 by push_cast; ring]
  field_simp [hz0]

private lemma ascPochhammer_natCast_add_one_eq (k m : ℕ) :
    (ascPochhammer ℝ k).eval ((m : ℝ) + 1) = ((k + m)! : ℝ) / (m ! : ℝ) := by
  have hmul : (ascPochhammer ℝ k).eval ((m : ℝ) + 1) * (m ! : ℝ) = ((k + m)! : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, mul_right_comm, ih, show k + 1 + m = (k + m) + 1 by omega,
        Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr m.factorial_ne_zero) hmul

private lemma fac_add3_eq (k : ℕ) :
    ((k + 7)! : ℝ) = ((k + 4)! : ℝ) * ((k : ℝ) + 5) * ((k : ℝ) + 6) * ((k : ℝ) + 7) := by
  rw [show k + 7 = (k + 6) + 1 by omega, Nat.factorial_succ,
    show k + 6 = (k + 5) + 1 by omega, Nat.factorial_succ,
    show k + 5 = (k + 4) + 1 by omega, Nat.factorial_succ]; push_cast; ring

private lemma generalized_3F2_two_two_one {z : ℝ} (hz : |z| < 1) (hz0 : z ≠ 0) :
    generalized ![1, 1, 8] ![3, 5] z =
      (1 / 105) * (z / (1 - z) ^ 2 + 15 / (1 - z) +
        120 * (-Real.log (1 - z) / z) - 60 * ((-Real.log (1 - z) - z) / z ^ 2)) := by
  have hcoeff : ∀ k : ℕ, generalizedCoeff ![1, 1, 8] ![3, 5] z k =
      (1 / 105) * (((k : ℝ) * z ^ k + 15 * z ^ k +
        120 * (z ^ k / ((k : ℝ) + 1)) - 60 * (z ^ k / ((k : ℝ) + 2)))) := by
    intro k
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hp8 : (ascPochhammer ℝ k).eval 8 = ((k + 7)! : ℝ) / (7! : ℝ) := by
      simpa [show (8 : ℝ) = (7 : ℕ) + 1 by norm_num] using ascPochhammer_natCast_add_one_eq k 7
    have hp3 : (ascPochhammer ℝ k).eval 3 = ((k + 2)! : ℝ) / (2! : ℝ) := by
      simpa [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num] using ascPochhammer_natCast_add_one_eq k 2
    have hp5 : (ascPochhammer ℝ k).eval 5 = ((k + 4)! : ℝ) / (4! : ℝ) := by
      simpa [show (5 : ℝ) = (4 : ℕ) + 1 by norm_num] using ascPochhammer_natCast_add_one_eq k 4
    have hfac4 : ((k + 4)! : ℝ) = ((k + 2)! : ℝ) * ((k : ℝ) + 3) * ((k : ℝ) + 4) := by
      rw [show k + 4 = (k + 3) + 1 by omega, Nat.factorial_succ,
        show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hfac2 : ((k + 2)! : ℝ) = (k ! : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    rw [ascPochhammer_eval_one ℝ k, hp8, hp3, hp5, fac_add3_eq k, hfac4, hfac2]
    norm_num [Nat.factorial]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
      (by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 2 ≠ 0)]
    ring
  have hsum := (((hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs])).add
    ((hasSum_geometric_of_abs_lt_one hz).mul_left 15)).add
    ((hasSum_pow_div_add_one hz hz0).mul_left 120)).sub
    ((hasSum_pow_div_add_two hz hz0).mul_left 60)
  rw [generalized_def, div_eq_mul_inv (15 : ℝ), (hsum.mul_left (1 / 105)).tsum_eq.symm]
  exact tsum_congr fun k ↦ by rw [hcoeff k]

private lemma generalized_3F2_one_one_two {z : ℝ} (hz : |z| < 1) (hz0 : z ≠ 0) :
    generalized ![1, 1, 8] ![4, 5] z =
      (1 / 35) * ((1 - z)⁻¹ + 60 * (-Real.log (1 - z) / z) -
        60 * ((-Real.log (1 - z) - z) / z ^ 2) +
        12 * ((-Real.log (1 - z) - z - z ^ 2 / 2) / z ^ 3)) := by
  have hcoeff : ∀ k : ℕ, generalizedCoeff ![1, 1, 8] ![4, 5] z k =
      (1 / 35) * (z ^ k + 60 * (z ^ k / ((k : ℝ) + 1)) -
        60 * (z ^ k / ((k : ℝ) + 2)) + 12 * (z ^ k / ((k : ℝ) + 3))) := by
    intro k
    rw [generalizedCoeff_def, Fin.prod_univ_three, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hp8 : (ascPochhammer ℝ k).eval 8 = ((k + 7)! : ℝ) / (7! : ℝ) := by
      simpa [show (8 : ℝ) = (7 : ℕ) + 1 by norm_num] using ascPochhammer_natCast_add_one_eq k 7
    have hp4 : (ascPochhammer ℝ k).eval 4 = ((k + 3)! : ℝ) / (3! : ℝ) := by
      simpa [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num] using ascPochhammer_natCast_add_one_eq k 3
    have hp5 : (ascPochhammer ℝ k).eval 5 = ((k + 4)! : ℝ) / (4! : ℝ) := by
      simpa [show (5 : ℝ) = (4 : ℕ) + 1 by norm_num] using ascPochhammer_natCast_add_one_eq k 4
    have hfac4 : ((k + 4)! : ℝ) = ((k + 3)! : ℝ) * ((k : ℝ) + 4) := by
      rw [show k + 4 = (k + 3) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hfac3 : ((k + 3)! : ℝ) = (k ! : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) := by
      rw [show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ,
        show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [ascPochhammer_eval_one ℝ k, hp8, hp4, hp5, fac_add3_eq k, hfac4, hfac3]
    norm_num [Nat.factorial]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero,
      (by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 2 ≠ 0),
      (by positivity : (k : ℝ) + 3 ≠ 0)]
    ring
  have hsum := (((hasSum_geometric_of_abs_lt_one hz).add
    ((hasSum_pow_div_add_one hz hz0).mul_left 60)).sub
    ((hasSum_pow_div_add_two hz hz0).mul_left 60)).add
    ((hasSum_pow_div_add_three hz hz0).mul_left 12)
  rw [generalized_def, (hsum.mul_left (1 / 35)).tsum_eq.symm]
  exact tsum_congr fun k ↦ by rw [hcoeff k]

private lemma sum_icc_one_two (x : ℝ) :
    (∑ k ∈ Icc 1 2, ∑ j ∈ range k,
      ((ascPochhammer ℝ k).eval (-((2 : ℕ) : ℝ)) *
          (ascPochhammer ℝ k).eval ((1 : ℝ) + 1 + (2 : ℕ) + 1)) /
        ((k ! : ℝ) * (ascPochhammer ℝ k).eval ((1 : ℝ) + 1)) *
        (-(1 / ((j : ℝ) - (2 : ℕ))) + 1 / ((1 : ℝ) + 1 + (2 : ℕ) + 1 + (j : ℝ))) *
        ((1 - x) / 2) ^ k) =
      -(7 / 2) * ((1 - x) / 2) + (28 / 3) * ((1 - x) / 2) ^ 2 := by
  rw [show (Icc 1 2 : Finset ℕ) = {1, 2} from rfl, sum_pair (by decide)]
  simp only [Finset.sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, ascPochhammer_one, ascPochhammer_succ_eval,
    Polynomial.eval_X, Nat.factorial_one, pow_one]
  norm_num [Nat.factorial]; ring

/-- Closed-form evaluation of `jacobiOrderDeriv 2 2 1 x` on `(-1, 3)` (Section 3, line 337). -/
theorem jacobiOrderDeriv_two_two_one {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 3) :
    jacobiOrderDeriv 2 2 1 x =
      (-32 + x + 134 * x ^ 2 + 97 * x ^ 3) / (20 * (1 + x) ^ 2) +
        3 * x * Real.log ((1 + x) / 2) := by
  have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
  have hz : |(1 - x) / 2| < 1 := abs_one_sub_div_two_lt_one_ex hx
  have h2F1 : ordinaryHypergeometric (-((1 : ℕ) : ℝ)) (2 + 2 + (1 : ℕ) + 1) (2 + 1) ((1 - x) / 2) =
      x := by
    rw [ordinaryHypergeometric_eq_tsum]
    dsimp only
    rw [tsum_eq_sum (s := range 2)]
    · simp only [Finset.sum_range_succ, range_zero, sum_empty, zero_add,
        Nat.cast_one, ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X,
        pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, inv_one, mul_one, one_mul,
        smul_eq_mul]
      ring
    · intro k hk
      have h1k : 1 < k := Nat.not_le.mp fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
      have hp := ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) h1k
      rw [hp]; simp
  have hdig : Real.digamma (1 + 2 + (1 : ℕ)) - Real.digamma (1 + (1 : ℕ)) = 5 / 6 := by
    rw [show (1 : ℝ) + 2 + (1 : ℕ) = (2 : ℝ) + (2 : ℕ) by norm_num,
      show (1 : ℝ) + (1 : ℕ) = 2 by norm_num,
      Real.digamma_apply_add_nat (fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) 2]
    simp only [Finset.sum_range_succ, range_zero, sum_empty, zero_add, Nat.cast_zero, Nat.cast_one]
    norm_num
  have hGamma :
      Real.Gamma (1 + 2 + (1 : ℕ)) / (Real.Gamma (1 + 2) * Real.Gamma (1 + (1 : ℕ))) = 3 := by
    rw [show (1 : ℝ) + 2 + (1 : ℕ) = (3 : ℕ) + 1 by norm_num,
      show (1 : ℝ) + 2 = (2 : ℕ) + 1 by norm_num,
      show (1 : ℝ) + (1 : ℕ) = (1 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hGamma2 :
      Real.Gamma (2 + (1 : ℕ) + 1) / (Real.Gamma ((1 : ℕ) + 1) * Real.Gamma (2 + 1)) = 3 := by
    rw [show (2 : ℝ) + (1 : ℕ) + 1 = (1 : ℝ) + 2 + (1 : ℕ) by ring,
      show (2 : ℝ) + 1 = 1 + 2 by ring,
      show Real.Gamma ((1 : ℕ) + 1) = Real.Gamma (1 + (1 : ℕ)) by ring_nf,
      mul_comm (Real.Gamma (1 + (1 : ℕ)))]
    exact hGamma
  rw [jacobiOrderDeriv_def]; dsimp only
  rw [hdig, hGamma, hGamma2, h2F1,
    show (Icc 1 1 : Finset ℕ) = {1} from rfl, sum_singleton,
    show (range 1 : Finset ℕ) = {0} from rfl, sum_singleton]
  simp only [Nat.cast_one, one_add_one_eq_two]
  have hp1_neg1 : (ascPochhammer ℝ 1).eval (-1 : ℝ) = -1 := by simp
  have hp1_6 : (ascPochhammer ℝ 1).eval ((2 : ℝ) + 2 + 1 + 1) = 6 := by
    simp only [ascPochhammer_one, Polynomial.eval_X]; norm_num
  have hp1_3 : (ascPochhammer ℝ 1).eval ((2 : ℝ) + 1) = 3 := by
    simp only [ascPochhammer_one, Polynomial.eval_X]; norm_num
  have hp2_6 : (ascPochhammer ℝ 2).eval ((2 : ℝ) + 2 + 1 + 1) = 42 := by
    simp only [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; norm_num
  have hp2_3 : (ascPochhammer ℝ 2).eval ((2 : ℝ) + 1) = 12 := by
    simp only [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; norm_num
  have harg_num : (![1, 1, 2 + 2 + 2 + 2 * 1] : Fin 3 → ℝ) = ![1, 1, 8] := by
    funext i; fin_cases i <;> norm_num
  have harg_den : (![1 + 2, 1 + 2 + 2] : Fin 2 → ℝ) = ![3, 5] := by
    funext i; fin_cases i <;> norm_num
  rw [hp1_neg1, hp1_6, hp1_3, hp2_6, hp2_3, harg_num, harg_den]
  rcases eq_or_ne x 1 with rfl | hx_ne1
  · simp [generalized_zero]; norm_num
  · have hz0 : (1 - x) / 2 ≠ 0 := fun h ↦ hx_ne1 (by linarith)
    rw [generalized_3F2_two_two_one hz hz0, show 1 - (1 - x) / 2 = (1 + x) / 2 by ring]
    norm_num [Nat.factorial]; field_simp [hx1, hz0]; ring

/-- Closed-form evaluation of `jacobiOrderDeriv 1 1 2 x` on `(-1, 3)` (Section 3, line 338). -/
theorem jacobiOrderDeriv_one_one_two {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 3) :
    jacobiOrderDeriv 1 1 2 x =
      (-7 - 59 * x + 19 * x ^ 2 + 79 * x ^ 3) / (16 * (1 + x)) +
        (3 / 4) * (5 * x ^ 2 - 1) * Real.log ((1 + x) / 2) := by
  have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
  have hz : |(1 - x) / 2| < 1 := abs_one_sub_div_two_lt_one_ex hx
  have h2F1 : ordinaryHypergeometric (-((2 : ℕ) : ℝ)) (1 + 1 + (2 : ℕ) + 1) (1 + 1) ((1 - x) / 2) =
      (5 * x ^ 2 - 1) / 4 := by
    rw [ordinaryHypergeometric_eq_tsum]
    dsimp only
    rw [tsum_eq_sum (s := range 3)]
    · simp only [Finset.sum_range_succ, range_zero, sum_empty, zero_add,
        Nat.cast_one, Nat.cast_ofNat, ascPochhammer_zero, ascPochhammer_one,
        ascPochhammer_succ_eval, Polynomial.eval_one, Polynomial.eval_X,
        pow_zero, pow_one, Nat.factorial_zero,
        Nat.factorial_one, inv_one, mul_one, one_mul, smul_eq_mul]
      norm_num [Nat.factorial]; ring
    · intro k hk
      have h2k : 2 < k := Nat.not_le.mp fun hle ↦ hk (mem_range.mpr (Nat.lt_succ_of_le hle))
      have hp := ascPochhammer_eval_neg_natCast_of_lt (R := ℝ) h2k
      rw [hp]; simp
  have hdig : Real.digamma (1 + 1 + (2 : ℕ)) - Real.digamma (1 + (2 : ℕ)) = 1 / 3 := by
    rw [show (1 : ℝ) + 1 + (2 : ℕ) = (3 : ℝ) + (1 : ℕ) by norm_num,
      show (1 : ℝ) + (2 : ℕ) = 3 by norm_num,
      Real.digamma_apply_add_nat (fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]) 1]
    simp
  have hGamma :
      Real.Gamma (1 + 1 + (2 : ℕ)) / (Real.Gamma (1 + 1) * Real.Gamma (1 + (2 : ℕ))) = 3 := by
    rw [show (1 : ℝ) + 1 + (2 : ℕ) = (3 : ℕ) + 1 by norm_num,
      show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num,
      show (1 : ℝ) + (2 : ℕ) = (2 : ℕ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hGamma2 :
      Real.Gamma (1 + (2 : ℕ) + 1) / (Real.Gamma ((2 : ℕ) + 1) * Real.Gamma (1 + 1)) = 3 := by
    rw [show (1 : ℝ) + (2 : ℕ) + 1 = (1 : ℝ) + 1 + (2 : ℕ) by ring,
      show Real.Gamma ((2 : ℕ) + 1) = Real.Gamma (1 + (2 : ℕ)) by ring_nf,
      mul_comm (Real.Gamma (1 + (2 : ℕ)))]
    exact hGamma
  rw [jacobiOrderDeriv_def]; dsimp only
  rw [hdig, hGamma, hGamma2, h2F1, sum_icc_one_two]
  simp only [Nat.cast_ofNat]
  have hp2_neg2 : (ascPochhammer ℝ 2).eval (-2 : ℝ) = 2 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]; norm_num
  have hp3_5 : (ascPochhammer ℝ 3).eval ((1 : ℝ) + 1 + 2 + 1) = 210 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]
    norm_num
  have hp3_2 : (ascPochhammer ℝ 3).eval ((1 : ℝ) + 1) = 24 := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_one, Polynomial.eval_X]
    norm_num
  have harg_num : (![1, 1, 2 + 1 + 1 + 2 * 2] : Fin 3 → ℝ) = ![1, 1, 8] := by
    funext i; fin_cases i <;> norm_num
  have harg_den : (![2 + 2, 2 + 1 + 2] : Fin 2 → ℝ) = ![4, 5] := by
    funext i; fin_cases i <;> norm_num
  rw [hp2_neg2, hp3_5, hp3_2, harg_num, harg_den]
  rcases eq_or_ne x 1 with rfl | hx_ne1
  · simp [generalized_zero]; norm_num
  · have hz0 : (1 - x) / 2 ≠ 0 := fun h ↦ hx_ne1 (by linarith)
    rw [generalized_3F2_one_one_two hz hz0, show 1 - (1 - x) / 2 = (1 + x) / 2 by ring]
    norm_num [Nat.factorial]; field_simp [hx1, hz0]; ring

/-- Explicit evaluation of `paramWronskian (fun t ν ↦ jacobiSchrodingerSol 1 1 ν t) x 2` and its
spatial derivative on `(-1, 1)` (Section 3, line 343, Equation (22)). -/
theorem example_wronskian_eq {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    paramWronskian (fun t ν ↦ jacobiSchrodingerSol 1 1 ν t) x 2 =
      -(3 / 16) * (16 - 21 * x + 77 * x ^ 3 - 147 * x ^ 5 + 75 * x ^ 7) ∧
    deriv (fun t ↦ paramWronskian (fun s ν ↦ jacobiSchrodingerSol 1 1 ν s) t 2) x =
      7 * (1 - x ^ 2) * ((Polynomial.jacobiPoly ℝ 1 1 2).eval x) ^ 2 := by
  have ha1 : ∀ m : ℕ, (1 : ℝ) + 1 ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha2 : ∀ m : ℕ, (2 : ℝ) + 1 ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hab1 : ∀ j < 2, (1 : ℝ) + 1 + (2 : ℝ) + 1 + (j : ℕ) ≠ 0 := fun j _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hP1_eval : ∀ t : ℝ, (Polynomial.jacobiPoly ℝ 2 2 1).eval t = 3 * t := by
    intro t; rw [Polynomial.jacobiPoly_one]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
  have hW_val : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      paramWronskian (fun s ν ↦ jacobiSchrodingerSol 1 1 ν s) t 2 =
        -(3 / 16) * (16 - 21 * t + 77 * t ^ 3 - 147 * t ^ 5 + 75 * t ^ 7) := by
    intro t ht
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 3 := ⟨ht.1, lt_trans ht.2 (by norm_num)⟩
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    rw [paramWronskian_def, deriv_jacobiSchrodingerSol_mu,
      deriv_jacobiSchrodingerSol_x 1 1 2 ha1 ht, jacobiSchrodingerSol_def]
    have hpow1 : ∀ s : ℝ, (1 - s) ^ (((1 : ℝ) + 1) / ((2 : ℕ) : ℝ)) = 1 - s := fun s ↦ by
      norm_num
    have hpow2 : ∀ s : ℝ, (1 + s) ^ (((1 : ℝ) + 1) / ((2 : ℕ) : ℝ)) = 1 + s := fun s ↦ by
      norm_num
    have hpow3 : ∀ s : ℝ, (1 - s) ^ (((1 : ℝ) - 1) / ((2 : ℕ) : ℝ)) = 1 := fun s ↦ by
      norm_num
    have hpow4 : ∀ s : ℝ, (1 + s) ^ (((1 : ℝ) - 1) / ((2 : ℕ) : ℝ)) = 1 := fun s ↦ by
      norm_num
    have hext2 : jacobiOrderExt 1 1 2 t = 3 * (5 * t ^ 2 - 1) / 4 := by
      simpa using (jacobiOrderExt_natCast_eq_jacobiPoly 1 1 2 ha1 t).trans
        (jacobiPoly_one_one_two_eval t)
    have hext1 : jacobiOrderExt (1 + 1) (1 + 1) (2 - 1) t = 3 * t := by
      rw [show (2 : ℝ) - 1 = ((1 : ℕ) : ℝ) by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
      exact (jacobiOrderExt_natCast_eq_jacobiPoly 2 2 1 ha2 t).trans (hP1_eval t)
    have hmu_ev : (fun s ↦ deriv (fun ν ↦ jacobiSchrodingerSol 1 1 ν s) 2) =ᶠ[𝓝 t]
        fun s ↦ (1 - s ^ 2) *
          ((-7 - 59 * s + 19 * s ^ 2 + 79 * s ^ 3) / (16 * (1 + s)) +
            (3 / 4) * (5 * s ^ 2 - 1) * Real.log ((1 + s) / 2)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hs' : s ∈ Set.Ioo (-1 : ℝ) 3 := ⟨hs.1, lt_trans hs.2 (by norm_num)⟩
      rw [deriv_jacobiSchrodingerSol_mu,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        deriv_jacobiOrderExt_natCast (a := 1) (b := 1) hs' ha1 2 hab1,
        jacobiOrderDeriv_one_one_two hs', hpow1 s, hpow2 s]
      simp only [Nat.cast_ofNat]
      ring
    have hlog_d : HasDerivAt (fun s : ℝ ↦ Real.log ((1 + s) / 2)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (1 + s) / 2) (1 / 2) t := by
        simpa using (((hasDerivAt_id t).const_add (1 : ℝ)).div_const (2 : ℝ)).congr_deriv (by ring)
      refine ((Real.hasDerivAt_log (by positivity : (1 + t) / 2 ≠ 0)).comp t hlin).congr_deriv ?_
      field_simp [ht1]
    have hrat_d : HasDerivAt
        (fun s : ℝ ↦ (-7 - 59 * s + 19 * s ^ 2 + 79 * s ^ 3) / (16 * (1 + s)))
        (((-59 + 38 * t + 237 * t ^ 2) * (16 * (1 + t)) -
          (-7 - 59 * t + 19 * t ^ 2 + 79 * t ^ 3) * 16) / (16 * (1 + t)) ^ 2) t := by
      have hnum : HasDerivAt (fun s : ℝ ↦ -7 - 59 * s + 19 * s ^ 2 + 79 * s ^ 3)
          (-59 + 38 * t + 237 * t ^ 2) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ -7 - 59 * s) (-59) t := by
          simpa using ((hasDerivAt_id t).const_mul (59 : ℝ)).const_sub (-7 : ℝ)
        have h2 : HasDerivAt (fun s : ℝ ↦ 19 * s ^ 2) (38 * t) t := by
          simpa using ((hasDerivAt_pow 2 t).const_mul (19 : ℝ)).congr_deriv (by ring)
        have h3 : HasDerivAt (fun s : ℝ ↦ 79 * s ^ 3) (237 * t ^ 2) t := by
          simpa using ((hasDerivAt_pow 3 t).const_mul (79 : ℝ)).congr_deriv (by ring)
        exact (h1.fun_add h2).fun_add h3
      have hden : HasDerivAt (fun s : ℝ ↦ 16 * (1 + s)) 16 t := by
        simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).const_mul (16 : ℝ)
      exact hnum.fun_div hden (mul_ne_zero (by norm_num) ht1)
    have hlogterm_d : HasDerivAt
        (fun s : ℝ ↦ (3 / 4) * (5 * s ^ 2 - 1) * Real.log ((1 + s) / 2))
        (((3 / 4) * (10 * t)) * Real.log ((1 + t) / 2) +
          ((3 / 4) * (5 * t ^ 2 - 1)) * (1 / (1 + t))) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ 5 * s ^ 2 - 1) (10 * t) t := by
        simpa using
          (((hasDerivAt_pow 2 t).const_mul (5 : ℝ)).sub_const (1 : ℝ)).congr_deriv (by ring)
      exact (hsq.const_mul (3 / 4)).fun_mul hlog_d
    have hpref_d : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hmix_t : deriv (fun s ↦ deriv (fun ν ↦ jacobiSchrodingerSol 1 1 ν s) 2) t =
        (-2 * t) * ((-7 - 59 * t + 19 * t ^ 2 + 79 * t ^ 3) / (16 * (1 + t)) +
          (3 / 4) * (5 * t ^ 2 - 1) * Real.log ((1 + t) / 2)) +
        (1 - t ^ 2) *
          ((((-59 + 38 * t + 237 * t ^ 2) * (16 * (1 + t)) -
              (-7 - 59 * t + 19 * t ^ 2 + 79 * t ^ 3) * 16) / (16 * (1 + t)) ^ 2) +
            (((3 / 4) * (10 * t)) * Real.log ((1 + t) / 2) +
              ((3 / 4) * (5 * t ^ 2 - 1)) * (1 / (1 + t)))) := by
      rw [hmu_ev.deriv_eq, (hpref_d.fun_mul (hrat_d.fun_add hlogterm_d)).deriv]
    rw [hmix_t, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      deriv_jacobiOrderExt_natCast (a := 1) (b := 1) ht' ha1 2 hab1,
      jacobiOrderDeriv_one_one_two ht', hpow1 t, hpow2 t, hpow3 t, hpow4 t]
    simp only [Nat.cast_ofNat]
    rw [hext2, hext1]
    field_simp [ht1]
    ring
  refine ⟨hW_val x hx, ?_⟩
  have hev : (fun t ↦ paramWronskian (fun s ν ↦ jacobiSchrodingerSol 1 1 ν s) t 2) =ᶠ[𝓝 x]
      fun t ↦ -(3 / 16) * (16 - 21 * t + 77 * t ^ 3 - 147 * t ^ 5 + 75 * t ^ 7) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht; exact hW_val t ht
  rw [hev.deriv_eq, example_integrand_eq x]
  have hd : HasDerivAt
      (fun t : ℝ ↦ -(3 / 16) * (16 - 21 * t + 77 * t ^ 3 - 147 * t ^ 5 + 75 * t ^ 7))
      (-(3 / 16) * (-21 + 231 * x ^ 2 - 735 * x ^ 4 + 525 * x ^ 6)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 16 - 21 * t) (-21) x := by
      simpa using ((hasDerivAt_id x).const_mul (21 : ℝ)).const_sub (16 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ ↦ 77 * t ^ 3) (231 * x ^ 2) x := by
      simpa using ((hasDerivAt_pow 3 x).const_mul (77 : ℝ)).congr_deriv (by ring)
    have h5 : HasDerivAt (fun t : ℝ ↦ 147 * t ^ 5) (735 * x ^ 4) x := by
      simpa using ((hasDerivAt_pow 5 x).const_mul (147 : ℝ)).congr_deriv (by ring)
    have h7 : HasDerivAt (fun t : ℝ ↦ 75 * t ^ 7) (525 * x ^ 6) x := by
      simpa using ((hasDerivAt_pow 7 x).const_mul (75 : ℝ)).congr_deriv (by ring)
    exact (((h1.fun_add h3).fun_sub h5).fun_add h7).const_mul (-(3 / 16))
  rw [hd.deriv]; ring

/-- Intermediate Wronskian representation (Equation (21), Section 3, lines 330–333) for
`a = b = 1, n = 2` on `(-1, 1)` (with the minus sign applied only to the first term). -/
theorem example_wronskian_intermediate_eq {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    paramWronskian (fun t ν ↦ jacobiSchrodingerSol 1 1 ν t) x 2 =
      (1 / 2) * (x ^ 2 - 1) ^ 2 *
        (-(5 * (Polynomial.jacobiPoly ℝ 1 1 2).eval x * jacobiOrderDeriv 2 2 1 x) +
          (Polynomial.jacobiPoly ℝ 2 2 1).eval x *
            (-(Polynomial.jacobiPoly ℝ 1 1 2).eval x + 5 * jacobiOrderDeriv 1 1 2 x)) := by
  have hx' : x ∈ Set.Ioo (-1 : ℝ) 3 := ⟨hx.1, lt_trans hx.2 (by norm_num)⟩
  have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
  have hP1 : (Polynomial.jacobiPoly ℝ 2 2 1).eval x = 3 * x := by
    rw [Polynomial.jacobiPoly_one]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
  rw [(example_wronskian_eq hx).1, jacobiPoly_one_one_two_eval x, hP1,
    jacobiOrderDeriv_two_two_one hx', jacobiOrderDeriv_one_one_two hx']
  field_simp [hx1]
  ring

/-- Definite integral evaluation for `a = b = 1, n = 2` on `(-1, 1)` combining
`jacobi_weight_integral_eq_wronskian` with `example_wronskian_eq`. -/
theorem example_integral_eq {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    7 * ∫ t in x₀..x, (1 - t) ^ (1 : ℝ) * (1 + t) ^ (1 : ℝ) *
        ((Polynomial.jacobiPoly ℝ 1 1 2).eval t) ^ 2 =
      (-(3 / 16) * (16 - 21 * x + 77 * x ^ 3 - 147 * x ^ 5 + 75 * x ^ 7)) -
        (-(3 / 16) * (16 - 21 * x₀ + 77 * x₀ ^ 3 - 147 * x₀ ^ 5 + 75 * x₀ ^ 7)) := by
  have ha : ∀ m : ℕ, (1 : ℝ) + 1 ≠ -(m : ℝ) := fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hw := jacobi_weight_integral_eq_wronskian 1 1 ha 2 hx₀ hx
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num,
    (example_wronskian_eq hx).1, (example_wronskian_eq hx₀).1] at hw
  linarith

end Papers.arxiv_2606_28619
