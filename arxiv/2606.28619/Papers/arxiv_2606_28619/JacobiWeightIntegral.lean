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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2606_28619.SpecialCases
import Papers.arxiv_2606_28619.WronskianIntegral

/-!
# Weighted Jacobi Indefinite Integral Formula via Parametric Wronskian

Formalizes the mixed-partial regularity of `jacobiSchrodingerSol` and the weighted Jacobi
indefinite integral identity (Equation (17), line 291 of
`jac_par.tex`, `arXiv:2606.28619v1`).

## Main declarations

- `Papers.arxiv_2606_28619.jacobi_weight_integral_eq_wronskian`: closed-form evaluation of
  $(1 + a + b + 2n) \int_{x_0}^x (1 - t)^a (1 + t)^b P_n^{(a,b)}(t)^2\, dt$ as
  $W_{\partial_\mu u, u}(x, n) - W_{\partial_\mu u, u}(x_0, n)$ on $(-1, 1)$.

## Source correspondence

- `jac_par.tex` (`arXiv:2606.28619v1`, Section 3, lines 288–293):
  - Equation (17) (line 291).
-/

public section

namespace Papers.arxiv_2606_28619

open scoped BigOperators Nat Topology
open Filter Finset Real Hypergeometric MeasureTheory

private lemma abs_one_sub_div_two_lt_one_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 3) :
    |(1 - x) / 2| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2]

private lemma jacobiWeight_split {y : ℝ} (hy : y ≠ 0) (c : ℝ) :
    y ^ ((c + 1) / 2) = y ^ ((c - 1) / 2) * y := by
  rw [show (c + 1) / 2 = (c - 1) / 2 + 1 by ring, Real.rpow_add_one hy]

private lemma hasDerivAt_jacobiWeight_half' (a b : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ ((a + 1) / 2) * (1 + t) ^ ((b + 1) / 2))
      ((1 / 2) * (1 - x) ^ ((a - 1) / 2) * (1 + x) ^ ((b - 1) / 2) *
        (-(a + 1) * (1 + x) + (b + 1) * (1 - x))) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ ((a + 1) / 2))
      (-((a + 1) / 2) * (1 - x) ^ ((a - 1) / 2)) x := by
    have h := (Real.hasDerivAt_rpow_const (p := (a + 1) / 2) (Or.inl h1x.ne')).comp x
      ((hasDerivAt_id x).const_sub (1 : ℝ))
    refine h.congr_deriv ?_
    rw [show (a + 1) / 2 - 1 = (a - 1) / 2 by ring]
    ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ ((b + 1) / 2))
      (((b + 1) / 2) * (1 + x) ^ ((b - 1) / 2)) x := by
    have h := (Real.hasDerivAt_rpow_const (p := (b + 1) / 2) (Or.inl hx1.ne')).comp x
      ((hasDerivAt_id x).const_add (1 : ℝ))
    refine h.congr_deriv ?_
    rw [show (b + 1) / 2 - 1 = (b - 1) / 2 by ring]
    ring
  refine (hd1.mul hd2).congr_deriv ?_
  rw [jacobiWeight_split h1x.ne' a, jacobiWeight_split hx1.ne' b]
  ring

private lemma hasDerivAt_jacobiWeight_half_log' (a b : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ ((a + 1) / 2) * (1 + t) ^ ((b + 1) / 2))
      ((-(a + 1) / (2 * (1 - x)) + (b + 1) / (2 * (1 + x))) *
        ((1 - x) ^ ((a + 1) / 2) * (1 + x) ^ ((b + 1) / 2))) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  refine (hasDerivAt_jacobiWeight_half' a b hx).congr_deriv ?_
  rw [jacobiWeight_split h1x.ne' a, jacobiWeight_split hx1.ne' b]
  field_simp [h1x.ne', hx1.ne']

private lemma ascPochhammer_eval_eq_prod (k : ℕ) (u : ℝ) :
    (ascPochhammer ℝ k).eval u = ∏ i ∈ range k, (u + (i : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private noncomputable def ascPochhammerDeriv (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ range k, ∏ i ∈ (range k).erase j, (u + (i : ℝ))

private lemma hasDerivAt_ascPochhammer_eval (k : ℕ) (u : ℝ) :
    HasDerivAt (fun v ↦ (ascPochhammer ℝ k).eval v) (ascPochhammerDeriv k u) u := by
  have hfun : (fun v ↦ (ascPochhammer ℝ k).eval v) = fun v ↦ ∏ i ∈ range k, (v + (i : ℝ)) := by
    ext v; exact ascPochhammer_eval_eq_prod k v
  rw [hfun, ascPochhammerDeriv]
  simpa using HasDerivAt.fun_finsetProd (u := range k) (f := fun i v ↦ v + (i : ℝ))
    (f' := fun _ ↦ (1 : ℝ)) (x := u) (fun i _ ↦ (hasDerivAt_id u).add_const (i : ℝ))

private lemma abs_ascPochhammer_eval_le (k : ℕ) {u M : ℝ} (hu : |u| ≤ M) :
    |(ascPochhammer ℝ k).eval u| ≤ (ascPochhammer ℝ k).eval (M + 1) := by
  rw [ascPochhammer_eval_eq_prod, ascPochhammer_eval_eq_prod, abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ ?_)
  calc |u + (i : ℝ)| ≤ |u| + |(i : ℝ)| := abs_add_le _ _
    _ ≤ M + 1 + (i : ℝ) := by rw [Nat.abs_cast]; linarith

private lemma abs_ascPochhammerDeriv_le (k : ℕ) {u M : ℝ} (hu : |u| ≤ M) :
    |ascPochhammerDeriv k u| ≤ (k : ℝ) * (ascPochhammer ℝ k).eval (M + 1) := by
  rw [ascPochhammerDeriv]
  calc |∑ j ∈ range k, ∏ i ∈ (range k).erase j, (u + (i : ℝ))|
      ≤ ∑ j ∈ range k, |∏ i ∈ (range k).erase j, (u + (i : ℝ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range k, (ascPochhammer ℝ k).eval (M + 1) := by
        refine sum_le_sum fun j hj ↦ ?_
        rw [abs_prod, ascPochhammer_eval_eq_prod, ← mul_prod_erase (range k) _ hj]
        have hpos : ∀ i ∈ range k, 0 ≤ M + 1 + (i : ℝ) := fun i _ ↦ by
          have : 0 ≤ M := le_trans (abs_nonneg u) hu; positivity
        have h1 : 1 ≤ M + 1 + (j : ℝ) := by
          have : 0 ≤ M := le_trans (abs_nonneg u) hu; linarith [Nat.cast_nonneg (α := ℝ) j]
        calc ∏ i ∈ (range k).erase j, |u + (i : ℝ)|
            ≤ ∏ i ∈ (range k).erase j, (M + 1 + (i : ℝ)) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ ?_)
              calc |u + (i : ℝ)| ≤ |u| + |(i : ℝ)| := abs_add_le _ _
                _ ≤ M + 1 + (i : ℝ) := by rw [Nat.abs_cast]; linarith
          _ = 1 * ∏ i ∈ (range k).erase j, (M + 1 + (i : ℝ)) := (one_mul _).symm
          _ ≤ (M + 1 + (j : ℝ)) * ∏ i ∈ (range k).erase j, (M + 1 + (i : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (prod_nonneg fun i hi ↦ hpos i (mem_of_mem_erase hi))
    _ = (k : ℝ) * (ascPochhammer ℝ k).eval (M + 1) := by simp

private noncomputable def hypergeomJacobiCoeff (a b : ℝ) (k : ℕ) (ν : ℝ) : ℝ :=
  ordinaryHypergeometricCoefficient (-ν) (a + b + ν + 1) (a + 1) k

private noncomputable def hypergeomJacobiCoeffDeriv (a b : ℝ) (k : ℕ) (ν : ℝ) : ℝ :=
  (k ! : ℝ)⁻¹ *
    (-ascPochhammerDeriv k (-ν) * (ascPochhammer ℝ k).eval (a + b + ν + 1) +
      (ascPochhammer ℝ k).eval (-ν) * ascPochhammerDeriv k (a + b + ν + 1)) *
    ((ascPochhammer ℝ k).eval (a + 1))⁻¹

private lemma hasDerivAt_hypergeomJacobiCoeff (a b : ℝ) (k : ℕ) (ν : ℝ) :
    HasDerivAt (hypergeomJacobiCoeff a b k) (hypergeomJacobiCoeffDeriv a b k ν) ν := by
  have h1 : HasDerivAt (fun w ↦ (ascPochhammer ℝ k).eval (-w))
      (-ascPochhammerDeriv k (-ν)) ν := by
    simpa [Function.comp_def] using (hasDerivAt_ascPochhammer_eval k (-ν)).comp ν (hasDerivAt_neg ν)
  have h2 : HasDerivAt (fun w ↦ (ascPochhammer ℝ k).eval (a + b + w + 1))
      (ascPochhammerDeriv k (a + b + ν + 1)) ν := by
    have hlin : HasDerivAt (fun w : ℝ ↦ a + b + w + 1) 1 ν := by
      simpa using ((hasDerivAt_id ν).const_add (a + b)).add_const (1 : ℝ)
    simpa [Function.comp_def, add_assoc] using
      (hasDerivAt_ascPochhammer_eval k (a + b + ν + 1)).comp ν hlin
  have hfun : hypergeomJacobiCoeff a b k = fun w ↦
      (k ! : ℝ)⁻¹ * ((ascPochhammer ℝ k).eval (-w) * (ascPochhammer ℝ k).eval (a + b + w + 1)) *
        ((ascPochhammer ℝ k).eval (a + 1))⁻¹ := by
    ext w; simp only [hypergeomJacobiCoeff, ordinaryHypergeometricCoefficient]; ring
  rw [hfun, hypergeomJacobiCoeffDeriv]
  exact (((h1.fun_mul h2).const_mul ((k ! : ℝ)⁻¹)).mul_const _)

private lemma summable_hypergeomJacobiCoeff_bound (a b : ℝ) (_ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ))
    {M r : ℝ} (_hM : 0 ≤ M) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ u : ℕ → ℝ, Summable u ∧
      ∀ (k : ℕ) {ν : ℝ}, |ν| ≤ M →
        (|hypergeomJacobiCoeff a b k ν| * ((k : ℝ) + 1) ^ 2 * r ^ k ≤ u k ∧
         |hypergeomJacobiCoeffDeriv a b k ν| * ((k : ℝ) + 1) ^ 2 * r ^ k ≤ u k) := by
  set A : ℝ := M + 1
  set B : ℝ := |a + b + 1| + M + 1
  set r₁ : ℝ := (r + 1) / 2
  have hr₁0 : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₁1 : r₁ < 1 := by dsimp [r₁]; linarith
  have hsum_hg :=
    (hasSum_ordinaryHypergeometric (A + 1) (B + 1) (a + 1) (z := r₁)
      (by rw [Real.norm_eq_abs, abs_of_pos hr₁0]; exact hr₁1)).summable.norm
  set q : ℝ := r / r₁
  have hq0 : 0 ≤ q := div_nonneg hr0 hr₁0.le
  have hq1 : q < 1 := (div_lt_one hr₁0).mpr (by dsimp [r₁]; linarith)
  set s : ℝ := q ^ ((1 : ℝ) / 3)
  have hs0 : 0 ≤ s := Real.rpow_nonneg hq0 _
  have hs1 : s < 1 := Real.rpow_lt_one hq0 hq1 (by norm_num)
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hsq : s ^ 3 = q := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul hq0]; norm_num
  set Mq : ℝ := 2 * (8 * (1 - s)⁻¹ ^ 3 + 1)
  have hMq_pos : 0 < Mq := by positivity
  refine ⟨fun k ↦ Mq * ‖ordinaryHypergeometricCoefficient (A + 1) (B + 1) (a + 1) k • r₁ ^ k‖,
    hsum_hg.mul_left Mq, fun k ν hν ↦ ?_⟩
  have hA : |(-ν)| ≤ A := by rw [abs_neg]; dsimp [A]; linarith
  have hB : |a + b + ν + 1| ≤ B := by
    calc |a + b + ν + 1| = |(a + b + 1) + ν| := by ring_nf
      _ ≤ |a + b + 1| + |ν| := abs_add_le _ _
      _ ≤ B := by dsimp [B]; linarith
  have hP1 := abs_ascPochhammer_eval_le k hA
  have hP2 := abs_ascPochhammer_eval_le k hB
  have hD1 := abs_ascPochhammerDeriv_le k hA
  have hD2 := abs_ascPochhammerDeriv_le k hB
  have hP1_nn : 0 ≤ (ascPochhammer ℝ k).eval (A + 1) := by
    rw [ascPochhammer_eval_eq_prod]; exact prod_nonneg fun i _ ↦ by dsimp [A]; positivity
  have hP2_nn : 0 ≤ (ascPochhammer ℝ k).eval (B + 1) := by
    rw [ascPochhammer_eval_eq_prod]; exact prod_nonneg fun i _ ↦ by dsimp [B]; positivity
  have hk_fac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hgeom_s : (k : ℝ) * s ^ k ≤ (1 - s)⁻¹ := by
    have hsum_ge := sum_le_hasSum (range (k + 1)) (fun _ _ ↦ pow_nonneg hs0 _)
      (hasSum_geometric_of_abs_lt_one (by rw [abs_of_nonneg hs0]; exact hs1))
    have hterm_le : ∀ j ∈ range k, s ^ k ≤ s ^ j := fun j hj ↦
      pow_le_pow_of_le_one hs0 hs1.le (Nat.le_of_lt (mem_range.mp hj))
    have hsum_k : (k : ℝ) * s ^ k ≤ ∑ j ∈ range k, s ^ j := by simpa using sum_le_sum hterm_le
    have hrange_le : ∑ j ∈ range k, s ^ j ≤ ∑ j ∈ range (k + 1), s ^ j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ k)) (fun _ _ _ ↦ pow_nonneg hs0 _)
    exact (hsum_k.trans hrange_le).trans hsum_ge
  have hgeom_k3 : ((k : ℝ) + 1) ^ 3 * q ^ k ≤ 8 * (1 - s)⁻¹ ^ 3 + 1 := by
    rcases eq_or_ne k 0 with rfl | hk0
    · have hpos3 : 0 ≤ (1 - s)⁻¹ ^ 3 := pow_nonneg (inv_nonneg.mpr h1s.le) 3
      simp only [Nat.cast_zero, zero_add, one_pow, pow_zero, mul_one]
      linarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
      have h3 : ((k : ℝ) + 1) ^ 3 ≤ 8 * (k : ℝ) ^ 3 := by
        calc ((k : ℝ) + 1) ^ 3 ≤ (2 * (k : ℝ)) ^ 3 := by gcongr; linarith
          _ = 8 * (k : ℝ) ^ 3 := by ring
      have hkq3 : ((k : ℝ) * s ^ k) ^ 3 ≤ ((1 - s)⁻¹) ^ 3 := by gcongr
      calc ((k : ℝ) + 1) ^ 3 * q ^ k ≤ 8 * ((k : ℝ) ^ 3 * q ^ k) := by
            have : 0 ≤ q ^ k := pow_nonneg hq0 k; nlinarith
        _ = 8 * ((k : ℝ) * s ^ k) ^ 3 := by rw [← hsq]; ring
        _ ≤ 8 * (1 - s)⁻¹ ^ 3 := by gcongr
        _ ≤ 8 * (1 - s)⁻¹ ^ 3 + 1 := by linarith
  have hr_eq : r ^ k = q ^ k * r₁ ^ k := by
    dsimp [q]; rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k hr₁0.ne')]
  have hbase_eq : ‖ordinaryHypergeometricCoefficient (A + 1) (B + 1) (a + 1) k • r₁ ^ k‖ =
      ((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (A + 1) * (ascPochhammer ℝ k).eval (B + 1) *
        |(ascPochhammer ℝ k).eval (a + 1)|⁻¹) * r₁ ^ k := by
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr₁0,
      ordinaryHypergeometricCoefficient, abs_mul, abs_mul, abs_mul, abs_inv, abs_inv,
      abs_of_pos hk_fac_pos, abs_of_nonneg hP1_nn, abs_of_nonneg hP2_nn]
  have hfac_nn : 0 ≤ (k ! : ℝ)⁻¹ := inv_nonneg.mpr hk_fac_pos.le
  have h2Mq : 2 * (((k : ℝ) + 1) ^ 3 * q ^ k) ≤ Mq := by dsimp [Mq]; linarith [hgeom_k3]
  have hstep : ∀ {val c : ℝ}, 0 ≤ c → c ≤ 2 * ((k : ℝ) + 1) →
      val ≤ c * ((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (A + 1) *
        (ascPochhammer ℝ k).eval (B + 1) * |(ascPochhammer ℝ k).eval (a + 1)|⁻¹) →
      val * ((k : ℝ) + 1) ^ 2 * r ^ k ≤
        Mq * ‖ordinaryHypergeometricCoefficient (A + 1) (B + 1) (a + 1) k • r₁ ^ k‖ := by
    intro val c hc0 hc_le hval
    have h1 : c * ((k : ℝ) + 1) ^ 2 ≤ 2 * ((k : ℝ) + 1) ^ 3 := by
      have : 0 ≤ ((k : ℝ) + 1) ^ 2 := by positivity
      calc c * ((k : ℝ) + 1) ^ 2 ≤ 2 * ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 := by gcongr
        _ = 2 * ((k : ℝ) + 1) ^ 3 := by ring
    have hq_nn : 0 ≤ q ^ k := pow_nonneg hq0 k
    have hr1_nn : 0 ≤ r₁ ^ k := pow_nonneg hr₁0.le k
    set base := (k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (A + 1) *
      (ascPochhammer ℝ k).eval (B + 1) * |(ascPochhammer ℝ k).eval (a + 1)|⁻¹
    have hbase_nn : 0 ≤ base := by dsimp [base]; positivity
    rw [hbase_eq]
    calc val * ((k : ℝ) + 1) ^ 2 * r ^ k
        ≤ (c * base) * ((k : ℝ) + 1) ^ 2 * (q ^ k * r₁ ^ k) := by rw [hr_eq]; gcongr
      _ = (c * ((k : ℝ) + 1) ^ 2) * q ^ k * (base * r₁ ^ k) := by ring
      _ ≤ (2 * ((k : ℝ) + 1) ^ 3) * q ^ k * (base * r₁ ^ k) := by gcongr
      _ = (2 * (((k : ℝ) + 1) ^ 3 * q ^ k)) * (base * r₁ ^ k) := by ring
      _ ≤ Mq * (base * r₁ ^ k) := by gcongr
  refine ⟨hstep (c := 1) zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) k]) ?_,
    hstep (c := 2 * (k : ℝ)) (by positivity)
      (by have := Nat.cast_nonneg (α := ℝ) k; linarith) ?_⟩
  · rw [hypergeomJacobiCoeff, ordinaryHypergeometricCoefficient, abs_mul, abs_mul, abs_mul,
      abs_inv, abs_inv, abs_of_pos hk_fac_pos, one_mul]
    have hnum := mul_le_mul hP1 hP2 (abs_nonneg _) hP1_nn
    calc (k ! : ℝ)⁻¹ * |(ascPochhammer ℝ k).eval (-ν)| *
          |(ascPochhammer ℝ k).eval (a + b + ν + 1)| * |(ascPochhammer ℝ k).eval (a + 1)|⁻¹
        = (k ! : ℝ)⁻¹ * (|(ascPochhammer ℝ k).eval (-ν)| *
            |(ascPochhammer ℝ k).eval (a + b + ν + 1)|) *
            |(ascPochhammer ℝ k).eval (a + 1)|⁻¹ := by ring
      _ ≤ (k ! : ℝ)⁻¹ * ((ascPochhammer ℝ k).eval (A + 1) * (ascPochhammer ℝ k).eval (B + 1)) *
            |(ascPochhammer ℝ k).eval (a + 1)|⁻¹ := by gcongr
      _ = (k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (A + 1) * (ascPochhammer ℝ k).eval (B + 1) *
            |(ascPochhammer ℝ k).eval (a + 1)|⁻¹ := by ring
  · rw [hypergeomJacobiCoeffDeriv, abs_mul, abs_mul, abs_inv, abs_inv, abs_of_pos hk_fac_pos]
    have hmid : |-ascPochhammerDeriv k (-ν) * (ascPochhammer ℝ k).eval (a + b + ν + 1) +
        (ascPochhammer ℝ k).eval (-ν) * ascPochhammerDeriv k (a + b + ν + 1)| ≤
        2 * (k : ℝ) * ((ascPochhammer ℝ k).eval (A + 1) * (ascPochhammer ℝ k).eval (B + 1)) := by
      calc |-ascPochhammerDeriv k (-ν) * (ascPochhammer ℝ k).eval (a + b + ν + 1) +
            (ascPochhammer ℝ k).eval (-ν) * ascPochhammerDeriv k (a + b + ν + 1)|
          ≤ |-ascPochhammerDeriv k (-ν) * (ascPochhammer ℝ k).eval (a + b + ν + 1)| +
              |(ascPochhammer ℝ k).eval (-ν) * ascPochhammerDeriv k (a + b + ν + 1)| :=
            abs_add_le _ _
        _ = |ascPochhammerDeriv k (-ν)| * |(ascPochhammer ℝ k).eval (a + b + ν + 1)| +
              |(ascPochhammer ℝ k).eval (-ν)| * |ascPochhammerDeriv k (a + b + ν + 1)| := by
            rw [abs_mul, abs_mul, abs_neg]
        _ ≤ ((k : ℝ) * (ascPochhammer ℝ k).eval (A + 1)) * (ascPochhammer ℝ k).eval (B + 1) +
              (ascPochhammer ℝ k).eval (A + 1) * ((k : ℝ) * (ascPochhammer ℝ k).eval (B + 1)) := by
            gcongr
        _ = _ := by ring
    calc (k ! : ℝ)⁻¹ *
          |-ascPochhammerDeriv k (-ν) * (ascPochhammer ℝ k).eval (a + b + ν + 1) +
            (ascPochhammer ℝ k).eval (-ν) * ascPochhammerDeriv k (a + b + ν + 1)| *
          |(ascPochhammer ℝ k).eval (a + 1)|⁻¹
        ≤ (k ! : ℝ)⁻¹ * (2 * (k : ℝ) *
            ((ascPochhammer ℝ k).eval (A + 1) * (ascPochhammer ℝ k).eval (B + 1))) *
            |(ascPochhammer ℝ k).eval (a + 1)|⁻¹ := by gcongr
      _ = 2 * (k : ℝ) * ((k ! : ℝ)⁻¹ * (ascPochhammer ℝ k).eval (A + 1) *
            (ascPochhammer ℝ k).eval (B + 1) * |(ascPochhammer ℝ k).eval (a + 1)|⁻¹) := by ring

private lemma hasDerivAt_powerSeries_one {c u : ℕ → ℝ} {r z : ℝ} (hu : Summable u)
    (hz : |z| < r) (hc : ∀ k : ℕ, |c k| * ((k : ℝ) + 1) ^ 2 * r ^ k ≤ u k) :
    HasDerivAt (fun w : ℝ ↦ ∑' k : ℕ, c k * w ^ k)
      (∑' k : ℕ, c k * ((k : ℝ) * z ^ (k - 1))) z := by
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg z) hz
  have hz_ball : z ∈ Metric.ball (0 : ℝ) r := by simpa [Metric.mem_ball, Real.dist_eq] using hz
  have hderiv : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ c k * x ^ k) (c k * ((k : ℝ) * w ^ (k - 1))) w :=
    fun k w _ ↦ (hasDerivAt_pow k w).const_mul (c k)
  have hbound : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℝ) r,
      ‖c k * ((k : ℝ) * w ^ (k - 1))‖ ≤ u k / r := by
    intro k w hw
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, mul_zero]
      exact div_nonneg (le_trans (by positivity) (hc 0)) hr0.le
    | succ m =>
      rw [Nat.add_sub_cancel, le_div_iff₀ hr0]
      have hpow : |w| ^ m ≤ r ^ m := pow_le_pow_left₀ (abs_nonneg w) hw.le m
      have hm2 : ((m + 1 : ℕ) : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        have : 0 ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc |c (m + 1)| * (((m + 1 : ℕ) : ℝ) * |w| ^ m) * r
          ≤ |c (m + 1)| * ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 * r ^ m) * r := by gcongr
        _ = |c (m + 1)| * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * r ^ (m + 1) := by rw [pow_succ]; ring
        _ ≤ u (m + 1) := hc (m + 1)
  have hsum0 : Summable (fun k : ℕ ↦ c k * (0 : ℝ) ^ k) := by
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    cases k with
    | zero => exact absurd (Finset.mem_singleton_self 0) hk
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  exact hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) r) (y₀ := 0)
    (hu.div_const r) Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
    hderiv hbound (Metric.mem_ball_self hr0) hsum0 hz_ball

private lemma hasDerivAt_powerSeries_two {c u : ℕ → ℝ} {r z : ℝ} (hu : Summable u)
    (hz : |z| < r) (hc : ∀ k : ℕ, |c k| * ((k : ℝ) + 1) ^ 2 * r ^ k ≤ u k) :
    HasDerivAt (fun w : ℝ ↦ ∑' k : ℕ, c k * ((k : ℝ) * w ^ (k - 1)))
      (∑' k : ℕ, c k * ((k : ℝ) * ((k : ℝ) - 1) * z ^ (k - 2))) z := by
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg z) hz
  have hz_ball : z ∈ Metric.ball (0 : ℝ) r := by simpa [Metric.mem_ball, Real.dist_eq] using hz
  have hderiv : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun x : ℝ ↦ c k * ((k : ℝ) * x ^ (k - 1)))
        (c k * ((k : ℝ) * ((k : ℝ) - 1) * w ^ (k - 2))) w := by
    intro k w _
    cases k with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, mul_zero, zero_sub] using hasDerivAt_const w (0 : ℝ)
    | succ m =>
      rw [Nat.add_sub_cancel]
      have hp := ((hasDerivAt_pow m w).const_mul ((m + 1 : ℕ) : ℝ)).const_mul (c (m + 1))
      refine hp.congr_deriv ?_
      push_cast; ring
  have hbound : ∀ k : ℕ, ∀ w ∈ Metric.ball (0 : ℝ) r,
      ‖c k * ((k : ℝ) * ((k : ℝ) - 1) * w ^ (k - 2))‖ ≤ u k / r ^ 2 := by
    intro k w hw
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
    rcases k with _ | _ | m
    · simp only [Nat.cast_zero, zero_sub, mul_zero, zero_mul, norm_zero]
      exact div_nonneg (le_trans (by positivity) (hc 0)) (pow_nonneg hr0.le 2)
    · simp only [Nat.reduceAdd, Nat.cast_one, sub_self, mul_zero, zero_mul, norm_zero]
      exact div_nonneg (le_trans (by positivity) (hc 1)) (pow_nonneg hr0.le 2)
    · rw [show m + 1 + 1 - 2 = m by omega, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_pow, le_div_iff₀ (pow_pos hr0 2)]
      have hpow : |w| ^ m ≤ r ^ m := pow_le_pow_left₀ (abs_nonneg w) hw.le m
      have hk_cast : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      have h1 : |((m + 1 + 1 : ℕ) : ℝ)| = (m : ℝ) + 2 := by rw [hk_cast, abs_of_pos (by positivity)]
      have h2 : |((m + 1 + 1 : ℕ) : ℝ) - 1| = (m : ℝ) + 1 := by
        rw [hk_cast, show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring, abs_of_pos (by positivity)]
      rw [h1, h2]
      have hquad : ((m : ℝ) + 2) * ((m : ℝ) + 1) ≤ (((m + 1 + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        rw [hk_cast]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc |c (m + 1 + 1)| * (((m : ℝ) + 2) * ((m : ℝ) + 1) * |w| ^ m) * r ^ 2
          ≤ |c (m + 1 + 1)| * ((((m + 1 + 1 : ℕ) : ℝ) + 1) ^ 2 * r ^ m) * r ^ 2 := by gcongr
        _ = |c (m + 1 + 1)| * (((m + 1 + 1 : ℕ) : ℝ) + 1) ^ 2 * r ^ (m + 1 + 1) := by
            rw [show m + 1 + 1 = m + 2 by omega, pow_add]; ring
        _ ≤ u (m + 1 + 1) := hc (m + 1 + 1)
  have hsum0 : Summable (fun k : ℕ ↦ c k * ((k : ℝ) * (0 : ℝ) ^ (k - 1))) := by
    refine summable_of_ne_finset_zero (s := {1}) fun k hk ↦ ?_
    rcases k with _ | _ | m
    · simp
    · exact absurd (Finset.mem_singleton_self 1) hk
    · rw [show m + 1 + 1 - 1 = m + 1 by omega, zero_pow (Nat.succ_ne_zero m), mul_zero, mul_zero]
  exact hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℝ) r) (y₀ := 0)
    (hu.div_const (r ^ 2)) Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
    hderiv hbound (Metric.mem_ball_self hr0) hsum0 hz_ball

private lemma hasDerivAt_hypergeomJacobi_mu (a b : ℝ) (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ))
    (μ : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasDerivAt (fun ν ↦ ordinaryHypergeometric (-ν) (a + b + ν + 1) (a + 1) z)
      (∑' k : ℕ, hypergeomJacobiCoeffDeriv a b k μ * z ^ k) μ := by
  set M : ℝ := |μ| + 1
  obtain ⟨u, hu_sum, hu_bd⟩ := summable_hypergeomJacobiCoeff_bound a b ha
    (by positivity : 0 ≤ M) (abs_nonneg z) hz
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball μ 1) (y₀ := μ) hu_sum
    Metric.isOpen_ball (convex_ball μ 1).isPreconnected
    (fun k ν _ ↦ (hasDerivAt_hypergeomJacobiCoeff a b k ν).mul_const (z ^ k))
    (fun k ν hν ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hν
      have hνM : |ν| ≤ M := by
        calc |ν| = |(ν - μ) + μ| := by ring_nf
          _ ≤ |ν - μ| + |μ| := abs_add_le _ _
          _ ≤ M := by dsimp [M]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have h1 := (hu_bd k hνM).2
      have h2 : 1 ≤ ((k : ℝ) + 1) ^ 2 := by
        have : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; nlinarith
      calc |hypergeomJacobiCoeffDeriv a b k ν| * |z| ^ k
          = |hypergeomJacobiCoeffDeriv a b k ν| * 1 * |z| ^ k := by ring
        _ ≤ |hypergeomJacobiCoeffDeriv a b k ν| * ((k : ℝ) + 1) ^ 2 * |z| ^ k := by gcongr
        _ ≤ u k := h1)
    (Metric.mem_ball_self zero_lt_one)
    ((hasSum_ordinaryHypergeometric (-μ) (a + b + μ + 1) (a + 1)
      (by rwa [Real.norm_eq_abs])).summable)
    (Metric.mem_ball_self zero_lt_one)
  have hfun : (fun ν ↦ ordinaryHypergeometric (-ν) (a + b + ν + 1) (a + 1) z) =
      fun ν ↦ ∑' k : ℕ, hypergeomJacobiCoeff a b k ν * z ^ k := by
    ext ν; rw [ordinaryHypergeometric_eq_tsum]
    exact tsum_congr fun k ↦ by simp [hypergeomJacobiCoeff]
  rw [hfun]
  exact hd

private lemma hasDerivAt_hypergeomJacobi_weighted {a b μ r C : ℝ} {u : ℕ → ℝ} {α : ℕ → ℝ}
    (hu : Summable u) (hC : 0 ≤ C)
    (hbd : ∀ (k : ℕ) {ν : ℝ}, |ν| ≤ |μ| + 1 →
      |hypergeomJacobiCoeffDeriv a b k ν| * ((k : ℝ) + 1) ^ 2 * r ^ k ≤ u k)
    (hα : ∀ k : ℕ, |α k| ≤ C * (((k : ℝ) + 1) ^ 2 * r ^ k))
    (hsummable : Summable (fun k : ℕ ↦ hypergeomJacobiCoeff a b k μ * α k)) :
    HasDerivAt (fun ν ↦ ∑' k : ℕ, hypergeomJacobiCoeff a b k ν * α k)
      (∑' k : ℕ, hypergeomJacobiCoeffDeriv a b k μ * α k) μ := by
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball μ 1) (y₀ := μ)
    (hu.mul_left C) Metric.isOpen_ball (convex_ball μ 1).isPreconnected
    (fun k ν _ ↦ (hasDerivAt_hypergeomJacobiCoeff a b k ν).mul_const (α k))
    (fun k ν hν ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at hν
      have hνM : |ν| ≤ |μ| + 1 := by
        calc |ν| = |(ν - μ) + μ| := by ring_nf
          _ ≤ |ν - μ| + |μ| := abs_add_le _ _
          _ ≤ |μ| + 1 := by linarith
      rw [Real.norm_eq_abs, abs_mul]
      calc |hypergeomJacobiCoeffDeriv a b k ν| * |α k|
          ≤ |hypergeomJacobiCoeffDeriv a b k ν| * (C * (((k : ℝ) + 1) ^ 2 * r ^ k)) := by
            gcongr; exact hα k
        _ = C * (|hypergeomJacobiCoeffDeriv a b k ν| * ((k : ℝ) + 1) ^ 2 * r ^ k) := by ring
        _ ≤ C * u k := by gcongr; exact hbd k hνM)
    (Metric.mem_ball_self zero_lt_one) hsummable (Metric.mem_ball_self zero_lt_one)

private lemma jacobiSchrodingerSol_mixed_partials (a b : ℝ)
    (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ)) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (fun t ↦ jacobiSchrodingerSol a b (n : ℝ) t) x ∧
    DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ jacobiSchrodingerSol a b (n : ℝ) s) t) x ∧
    DifferentiableAt ℝ (fun ν ↦ jacobiSchrodingerSol a b ν x) (n : ℝ) ∧
    DifferentiableAt ℝ (fun t ↦ deriv (fun ν ↦ jacobiSchrodingerSol a b ν t) (n : ℝ)) x ∧
    DifferentiableAt ℝ
      (fun t ↦ deriv (fun s ↦ deriv (fun ν ↦ jacobiSchrodingerSol a b ν s) (n : ℝ)) t) x ∧
    DifferentiableAt ℝ
      (fun ν ↦ deriv (fun t ↦ deriv (fun s ↦ jacobiSchrodingerSol a b ν s) t) x) (n : ℝ) ∧
    deriv (fun t ↦ deriv (fun s ↦ deriv (fun ν ↦ jacobiSchrodingerSol a b ν s) (n : ℝ)) t) x =
      deriv (fun ν ↦ deriv (fun t ↦ deriv (fun s ↦ jacobiSchrodingerSol a b ν s) t) x) (n : ℝ) := by
  set μ : ℝ := (n : ℝ)
  set z₀ : ℝ := (1 - x) / 2
  have hz₀ : |z₀| < 1 := abs_one_sub_div_two_lt_one_of_Ioo ⟨hx.1, lt_trans hx.2 (by norm_num)⟩
  set r : ℝ := (|z₀| + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [abs_nonneg z₀]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hz₀r : |z₀| < r := by dsimp [r]; linarith
  set M : ℝ := |μ| + 1
  obtain ⟨u, hu_sum, hu_bd⟩ := summable_hypergeomJacobiCoeff_bound a b ha
    (by positivity : 0 ≤ M) hr0.le hr1
  have hμM : |μ| ≤ M := by dsimp [M]; linarith
  set F : ℝ → ℝ → ℝ := fun ν z ↦ ∑' k : ℕ, hypergeomJacobiCoeff a b k ν * z ^ k
  have hF_orig : ∀ ν z, ordinaryHypergeometric (-ν) (a + b + ν + 1) (a + 1) z = F ν z := by
    intro ν z
    rw [ordinaryHypergeometric_eq_tsum]
    exact tsum_congr fun k ↦ by simp [hypergeomJacobiCoeff]
  set F_μ : ℝ → ℝ := fun z ↦ ∑' k : ℕ, hypergeomJacobiCoeffDeriv a b k μ * z ^ k
  set F_μz : ℝ → ℝ := fun z ↦ ∑' k : ℕ, hypergeomJacobiCoeffDeriv a b k μ * ((k : ℝ) * z ^ (k - 1))
  set F_μzz : ℝ → ℝ := fun z ↦
    ∑' k : ℕ, hypergeomJacobiCoeffDeriv a b k μ * ((k : ℝ) * ((k : ℝ) - 1) * z ^ (k - 2))
  set F_z : ℝ → ℝ → ℝ := fun ν z ↦
    ∑' k : ℕ, hypergeomJacobiCoeff a b k ν * ((k : ℝ) * z ^ (k - 1))
  set F_zz : ℝ → ℝ → ℝ := fun ν z ↦
    ∑' k : ℕ, hypergeomJacobiCoeff a b k ν * ((k : ℝ) * ((k : ℝ) - 1) * z ^ (k - 2))
  have hF_μ_eq : ∀ z, |z| < r → deriv (fun ν ↦ F ν z) μ = F_μ z := by
    intro z hz
    have hfun : (fun ν ↦ F ν z) = fun ν ↦ ordinaryHypergeometric (-ν) (a + b + ν + 1) (a + 1) z :=
      funext fun ν ↦ (hF_orig ν z).symm
    rw [hfun]; exact (hasDerivAt_hypergeomJacobi_mu a b ha μ (hz.trans hr1)).deriv
  have hF_1 : ∀ ν, |ν| ≤ M → ∀ z, |z| < r → HasDerivAt (F ν) (F_z ν z) z := fun ν hν z hz ↦
    hasDerivAt_powerSeries_one hu_sum hz (fun k ↦ (hu_bd k hν).1)
  have hF_2 : ∀ ν, |ν| ≤ M → ∀ z, |z| < r → HasDerivAt (F_z ν) (F_zz ν z) z := fun ν hν z hz ↦
    hasDerivAt_powerSeries_two hu_sum hz (fun k ↦ (hu_bd k hν).1)
  have hF_μ1 : ∀ z, |z| < r → HasDerivAt F_μ (F_μz z) z := fun z hz ↦
    hasDerivAt_powerSeries_one hu_sum hz (fun k ↦ (hu_bd k hμM).2)
  have hF_μ2 : ∀ z, |z| < r → HasDerivAt F_μz (F_μzz z) z := fun z hz ↦
    hasDerivAt_powerSeries_two hu_sum hz (fun k ↦ (hu_bd k hμM).2)
  have hF_zz_eq : ∀ ν, |ν| ≤ M → ∀ z, |z| < r → deriv (deriv (F ν)) z = F_zz ν z := by
    intro ν hν z hz
    have hmem : z ∈ Metric.ball (0 : ℝ) r := by simpa [Metric.mem_ball, Real.dist_eq] using hz
    have hev : deriv (F ν) =ᶠ[𝓝 z] F_z ν := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hw
      exact (hF_1 ν hν w hw).deriv
    rw [hev.deriv_eq]; exact (hF_2 ν hν z hz).deriv
  have hα1 : ∀ k : ℕ, |(k : ℝ) * z₀ ^ (k - 1)| ≤ r⁻¹ * (((k : ℝ) + 1) ^ 2 * r ^ k) := by
    intro k
    rw [abs_mul, abs_pow, Nat.abs_cast]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      positivity
    | succ m =>
      rw [Nat.add_sub_cancel, pow_succ]
      have hpow : |z₀| ^ m ≤ r ^ m := pow_le_pow_left₀ (abs_nonneg z₀) hz₀r.le m
      have hm2 : ((m + 1 : ℕ) : ℝ) ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by
        have : 0 ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      calc ((m + 1 : ℕ) : ℝ) * |z₀| ^ m
          ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * r ^ m := by gcongr
        _ = r⁻¹ * ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (r ^ m * r)) := by
            field_simp [hr0.ne']
  have hα2 : ∀ k : ℕ, |(k : ℝ) * ((k : ℝ) - 1) * z₀ ^ (k - 2)| ≤
      (r ^ 2)⁻¹ * (((k : ℝ) + 1) ^ 2 * r ^ k) := by
    intro k
    rw [abs_mul, abs_mul, abs_pow]
    rcases k with _ | _ | m
    · simp only [Nat.cast_zero, abs_zero, zero_mul]
      positivity
    · simp only [zero_add, Nat.cast_one, sub_self, abs_zero, mul_zero, zero_mul]
      positivity
    · rw [show m + 1 + 1 - 2 = m by omega, show m + 1 + 1 = m + 2 by omega, pow_add]
      have hpow : |z₀| ^ m ≤ r ^ m := pow_le_pow_left₀ (abs_nonneg z₀) hz₀r.le m
      have hk_cast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      have h1 : |((m + 2 : ℕ) : ℝ)| = (m : ℝ) + 2 := by rw [hk_cast, abs_of_pos (by positivity)]
      have h2 : |((m + 2 : ℕ) : ℝ) - 1| = (m : ℝ) + 1 := by
        rw [hk_cast, show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring, abs_of_pos (by positivity)]
      rw [h1, h2]
      have hquad : ((m : ℝ) + 2) * ((m : ℝ) + 1) ≤ (((m + 2 : ℕ) : ℝ) + 1) ^ 2 := by
        rw [hk_cast]; nlinarith [Nat.cast_nonneg (α := ℝ) m]
      calc ((m : ℝ) + 2) * ((m : ℝ) + 1) * |z₀| ^ m
          ≤ (((m + 2 : ℕ) : ℝ) + 1) ^ 2 * r ^ m := by gcongr
        _ = (r ^ 2)⁻¹ * ((((m + 2 : ℕ) : ℝ) + 1) ^ 2 * (r ^ m * r ^ 2)) := by
            field_simp [hr0.ne']
  have hsum_z1 : Summable (fun k : ℕ ↦ hypergeomJacobiCoeff a b k μ * ((k : ℝ) * z₀ ^ (k - 1))) :=
    Summable.of_norm_bounded (g := fun k ↦ r⁻¹ * u k) (hu_sum.mul_left r⁻¹) (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |hypergeomJacobiCoeff a b k μ| * |(k : ℝ) * z₀ ^ (k - 1)|
          ≤ |hypergeomJacobiCoeff a b k μ| * (r⁻¹ * (((k : ℝ) + 1) ^ 2 * r ^ k)) := by
            gcongr; exact hα1 k
        _ = r⁻¹ * (|hypergeomJacobiCoeff a b k μ| * ((k : ℝ) + 1) ^ 2 * r ^ k) := by ring
        _ ≤ r⁻¹ * u k := by gcongr; exact (hu_bd k hμM).1)
  have hsum_z2 : Summable
      (fun k : ℕ ↦ hypergeomJacobiCoeff a b k μ * ((k : ℝ) * ((k : ℝ) - 1) * z₀ ^ (k - 2))) :=
    Summable.of_norm_bounded (g := fun k ↦ (r ^ 2)⁻¹ * u k) (hu_sum.mul_left (r ^ 2)⁻¹) (fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |hypergeomJacobiCoeff a b k μ| * |(k : ℝ) * ((k : ℝ) - 1) * z₀ ^ (k - 2)|
          ≤ |hypergeomJacobiCoeff a b k μ| * ((r ^ 2)⁻¹ * (((k : ℝ) + 1) ^ 2 * r ^ k)) := by
            gcongr; exact hα2 k
        _ = (r ^ 2)⁻¹ * (|hypergeomJacobiCoeff a b k μ| * ((k : ℝ) + 1) ^ 2 * r ^ k) := by ring
        _ ≤ (r ^ 2)⁻¹ * u k := by gcongr; exact (hu_bd k hμM).1)
  have hF_z_mu : HasDerivAt (fun ν ↦ F_z ν z₀) (F_μz z₀) μ :=
    hasDerivAt_hypergeomJacobi_weighted hu_sum (by positivity)
      (fun k ν hν ↦ (hu_bd k hν).2) hα1 hsum_z1
  have hF_zz_mu : HasDerivAt (fun ν ↦ F_zz ν z₀) (F_μzz z₀) μ :=
    hasDerivAt_hypergeomJacobi_weighted hu_sum (by positivity)
      (fun k ν hν ↦ (hu_bd k hν).2) hα2 hsum_z2
  set P : ℝ → ℝ := fun ν ↦ Real.Gamma (a + ν + 1) / (Real.Gamma (ν + 1) * Real.Gamma (a + 1))
  have hP_diff : DifferentiableAt ℝ P μ := (hasDerivAt_jacobiPrefactor ha n).differentiableAt
  set w : ℝ → ℝ := fun t ↦ (1 - t) ^ ((a + 1) / 2) * (1 + t) ^ ((b + 1) / 2)
  have hw0 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ w t := fun t ht ↦
    (hasDerivAt_jacobiWeight_half' a b ht).differentiableAt
  have hw1 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv w) t := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hev : deriv w =ᶠ[𝓝 t]
        fun s ↦ (-(a + 1) / (2 * (1 - s)) + (b + 1) / (2 * (1 + s))) * w s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hasDerivAt_jacobiWeight_half_log' a b hs).deriv
    rw [hev.differentiableAt_iff]
    have hd_sub : DifferentiableAt ℝ (fun s : ℝ ↦ 2 * (1 - s)) t :=
      ((differentiableAt_id : DifferentiableAt ℝ id t).const_sub (1 : ℝ)).const_mul 2
    have hd_add : DifferentiableAt ℝ (fun s : ℝ ↦ 2 * (1 + s)) t :=
      ((differentiableAt_id : DifferentiableAt ℝ id t).const_add (1 : ℝ)).const_mul 2
    exact (((differentiableAt_const _).fun_div hd_sub (mul_ne_zero two_ne_zero h1t.ne')).fun_add
      ((differentiableAt_const _).fun_div hd_add (mul_ne_zero two_ne_zero ht1.ne'))).fun_mul
      (hw0 t ht)
  have hlin : ∀ t, HasDerivAt (fun s : ℝ ↦ (1 - s) / 2) (-(1 / 2)) t := fun t ↦ by
    simpa using (((hasDerivAt_id t).const_sub 1).div_const 2).congr_deriv (by ring)
  have hopen_r : IsOpen {t : ℝ | |(1 - t) / 2| < r} :=
    isOpen_lt (continuous_abs.comp ((continuous_const.sub continuous_id).div_const 2))
      continuous_const
  have hball_x : ∀ᶠ t in 𝓝 x, |(1 - t) / 2| < r := hopen_r.mem_nhds hz₀r
  have hu_eq : ∀ ν t, jacobiSchrodingerSol a b ν t = w t * (P ν * F ν ((1 - t) / 2)) := by
    intro ν t; rw [jacobiSchrodingerSol_def, jacobiOrderExt_def, hF_orig]
  have hu_t_deriv : ∀ ν, |ν| ≤ M → ∀ t ∈ Set.Ioo (-1 : ℝ) 1, |(1 - t) / 2| < r →
      HasDerivAt (fun s ↦ jacobiSchrodingerSol a b ν s)
        (deriv w t * (P ν * F ν ((1 - t) / 2)) +
          w t * (P ν * (F_z ν ((1 - t) / 2) * -(1 / 2)))) t := by
    intro ν hν t ht htr
    have hfun : (fun s ↦ jacobiSchrodingerSol a b ν s) = fun s ↦ w s * (P ν * F ν ((1 - s) / 2)) :=
      funext (hu_eq ν)
    have hcomp : HasDerivAt (fun s ↦ P ν * F ν ((1 - s) / 2))
        (P ν * (F_z ν ((1 - t) / 2) * -(1 / 2))) t := by
      have h1 : HasDerivAt (fun s ↦ F ν ((1 - s) / 2)) (F_z ν ((1 - t) / 2) * -(1 / 2)) t := by
        simpa only [Function.comp_def] using (hF_1 ν hν ((1 - t) / 2) htr).comp t (hlin t)
      exact h1.const_mul (P ν)
    rw [hfun]
    exact (hw0 t ht).hasDerivAt.fun_mul hcomp
  have hu_tt_deriv : ∀ ν, |ν| ≤ M →
      deriv (fun t ↦ deriv (fun s ↦ jacobiSchrodingerSol a b ν s) t) x =
        deriv (deriv w) x * (P ν * F ν z₀) +
          2 * deriv w x * (P ν * (F_z ν z₀ * -(1 / 2))) +
          w x * (P ν * (F_zz ν z₀ * (-(1 / 2)) ^ 2)) := by
    intro ν hν
    have hev : (fun t ↦ deriv (fun s ↦ jacobiSchrodingerSol a b ν s) t) =ᶠ[𝓝 x]
        fun t ↦ deriv w t * (P ν * F ν ((1 - t) / 2)) +
          w t * (P ν * (F_z ν ((1 - t) / 2) * -(1 / 2))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx, hball_x] with t ht htr
      exact (hu_t_deriv ν hν t ht htr).deriv
    have hcomp1 : HasDerivAt (fun t ↦ P ν * F ν ((1 - t) / 2)) (P ν * (F_z ν z₀ * -(1 / 2))) x := by
      have h1 : HasDerivAt (fun t ↦ F ν ((1 - t) / 2)) (F_z ν z₀ * -(1 / 2)) x := by
        simpa only [Function.comp_def] using (hF_1 ν hν z₀ hz₀r).comp x (hlin x)
      exact h1.const_mul (P ν)
    have hcomp2 : HasDerivAt (fun t ↦ P ν * (F_z ν ((1 - t) / 2) * -(1 / 2)))
        (P ν * (F_zz ν z₀ * -(1 / 2) * -(1 / 2))) x := by
      have h1 : HasDerivAt (fun t ↦ F_z ν ((1 - t) / 2)) (F_zz ν z₀ * -(1 / 2)) x := by
        simpa only [Function.comp_def] using (hF_2 ν hν z₀ hz₀r).comp x (hlin x)
      exact (h1.mul_const (-(1 / 2))).const_mul (P ν)
    have ht1 := (hw1 x hx).hasDerivAt.fun_mul hcomp1
    have ht2 := (hw0 x hx).hasDerivAt.fun_mul hcomp2
    rw [hev.deriv_eq, (ht1.fun_add ht2).deriv]
    ring
  have hu_mu_all : ∀ t, |(1 - t) / 2| < r →
      deriv (fun ν ↦ jacobiSchrodingerSol a b ν t) μ =
        w t * (deriv P μ * F μ ((1 - t) / 2) + P μ * F_μ ((1 - t) / 2)) := by
    intro t htr
    have hfun : (fun ν ↦ jacobiSchrodingerSol a b ν t) = fun ν ↦ w t * (P ν * F ν ((1 - t) / 2)) :=
      funext fun ν ↦ hu_eq ν t
    have hF_t : HasDerivAt (fun ν ↦ F ν ((1 - t) / 2)) (F_μ ((1 - t) / 2)) μ := by
      have hfun' : (fun ν ↦ F ν ((1 - t) / 2)) =
          fun ν ↦ ordinaryHypergeometric (-ν) (a + b + ν + 1) (a + 1) ((1 - t) / 2) :=
        funext fun ν ↦ (hF_orig ν _).symm
      rw [hfun']; exact hasDerivAt_hypergeomJacobi_mu a b ha μ (htr.trans hr1)
    rw [hfun, (((hP_diff.hasDerivAt).fun_mul hF_t).const_mul (w t)).deriv]
  have hu_mu_ev : (fun t ↦ deriv (fun ν ↦ jacobiSchrodingerSol a b ν t) μ) =ᶠ[𝓝 x]
      fun t ↦ w t * (deriv P μ * F μ ((1 - t) / 2) + P μ * F_μ ((1 - t) / 2)) := by
    filter_upwards [hball_x] with t htr; exact hu_mu_all t htr
  have hF_μ_comp1 : HasDerivAt (fun t ↦ F μ ((1 - t) / 2)) (F_z μ z₀ * -(1 / 2)) x := by
    simpa only [Function.comp_def] using (hF_1 μ hμM z₀ hz₀r).comp x (hlin x)
  have hF_μ_comp2 : HasDerivAt (fun t ↦ F_μ ((1 - t) / 2)) (F_μz z₀ * -(1 / 2)) x := by
    simpa only [Function.comp_def] using (hF_μ1 z₀ hz₀r).comp x (hlin x)
  have hu_mu_t_ev :
      (fun t ↦ deriv (fun s ↦ deriv (fun ν ↦ jacobiSchrodingerSol a b ν s) μ) t) =ᶠ[𝓝 x]
      fun t ↦ deriv w t * (deriv P μ * F μ ((1 - t) / 2) + P μ * F_μ ((1 - t) / 2)) +
        w t * (deriv P μ * (F_z μ ((1 - t) / 2) * -(1 / 2)) +
          P μ * (F_μz ((1 - t) / 2) * -(1 / 2))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx, hball_x] with t ht htr
    have hsub_ev : (fun s ↦ deriv (fun ν ↦ jacobiSchrodingerSol a b ν s) μ) =ᶠ[𝓝 t]
        fun s ↦ w s * (deriv P μ * F μ ((1 - s) / 2) + P μ * F_μ ((1 - s) / 2)) := by
      filter_upwards [hopen_r.mem_nhds htr] with s hsr; exact hu_mu_all s hsr
    have hF_t1 : HasDerivAt (fun s ↦ F μ ((1 - s) / 2)) (F_z μ ((1 - t) / 2) * -(1 / 2)) t := by
      simpa only [Function.comp_def] using (hF_1 μ hμM ((1 - t) / 2) htr).comp t (hlin t)
    have hF_t2 : HasDerivAt (fun s ↦ F_μ ((1 - s) / 2)) (F_μz ((1 - t) / 2) * -(1 / 2)) t := by
      simpa only [Function.comp_def] using (hF_μ1 ((1 - t) / 2) htr).comp t (hlin t)
    rw [hsub_ev.deriv_eq]
    exact ((hw0 t ht).hasDerivAt.fun_mul
      ((hF_t1.const_mul _).fun_add (hF_t2.const_mul _))).deriv
  have hu_mu_tt : HasDerivAt
      (fun t ↦ deriv (fun s ↦ deriv (fun ν ↦ jacobiSchrodingerSol a b ν s) μ) t)
      (deriv (deriv w) x * (deriv P μ * F μ z₀ + P μ * F_μ z₀) +
        2 * deriv w x * (deriv P μ * (F_z μ z₀ * -(1 / 2)) + P μ * (F_μz z₀ * -(1 / 2))) +
        w x * (deriv P μ * (F_zz μ z₀ * (-(1 / 2)) ^ 2) +
          P μ * (F_μzz z₀ * (-(1 / 2)) ^ 2))) x := by
    rw [hu_mu_t_ev.hasDerivAt_iff]
    have hFz_comp : HasDerivAt (fun t ↦ F_z μ ((1 - t) / 2)) (F_zz μ z₀ * -(1 / 2)) x := by
      simpa only [Function.comp_def] using (hF_2 μ hμM z₀ hz₀r).comp x (hlin x)
    have hFμz_comp : HasDerivAt (fun t ↦ F_μz ((1 - t) / 2)) (F_μzz z₀ * -(1 / 2)) x := by
      simpa only [Function.comp_def] using (hF_μ2 z₀ hz₀r).comp x (hlin x)
    have ha1 := (hw1 x hx).hasDerivAt.fun_mul
      ((hF_μ_comp1.const_mul (deriv P μ)).fun_add (hF_μ_comp2.const_mul (P μ)))
    have ha2 := (hw0 x hx).hasDerivAt.fun_mul
      (((hFz_comp.mul_const (-(1 / 2))).const_mul (deriv P μ)).fun_add
        ((hFμz_comp.mul_const (-(1 / 2))).const_mul (P μ)))
    refine (ha1.fun_add ha2).congr_deriv ?_
    ring
  have hu_tt_mu : HasDerivAt
      (fun ν ↦ deriv (fun t ↦ deriv (fun s ↦ jacobiSchrodingerSol a b ν s) t) x)
      (deriv (deriv w) x * (deriv P μ * F μ z₀ + P μ * F_μ z₀) +
        2 * deriv w x * (deriv P μ * (F_z μ z₀ * -(1 / 2)) + P μ * (F_μz z₀ * -(1 / 2))) +
        w x * (deriv P μ * (F_zz μ z₀ * (-(1 / 2)) ^ 2) +
          P μ * (F_μzz z₀ * (-(1 / 2)) ^ 2))) μ := by
    have hev : (fun ν ↦ deriv (fun t ↦ deriv (fun s ↦ jacobiSchrodingerSol a b ν s) t) x) =ᶠ[𝓝 μ]
        fun ν ↦ deriv (deriv w) x * (P ν * F ν z₀) +
          2 * deriv w x * (P ν * (F_z ν z₀ * -(1 / 2))) +
          w x * (P ν * (F_zz ν z₀ * (-(1 / 2)) ^ 2)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with ν hν
      rw [Metric.mem_ball, Real.dist_eq] at hν
      exact hu_tt_deriv ν (by calc |ν| = |(ν - μ) + μ| := by ring_nf
        _ ≤ |ν - μ| + |μ| := abs_add_le _ _
        _ ≤ M := by dsimp [M]; linarith)
    rw [hev.hasDerivAt_iff]
    have hF0_mu : HasDerivAt (fun ν ↦ F ν z₀) (F_μ z₀) μ := by
      have hfun : (fun ν ↦ F ν z₀) =
          fun ν ↦ ordinaryHypergeometric (-ν) (a + b + ν + 1) (a + 1) z₀ :=
        funext fun ν ↦ (hF_orig ν _).symm
      rw [hfun]; exact hasDerivAt_hypergeomJacobi_mu a b ha μ hz₀
    have hb1 := ((hP_diff.hasDerivAt).fun_mul hF0_mu).const_mul (deriv (deriv w) x)
    have hb2 := ((hP_diff.hasDerivAt).fun_mul (hF_z_mu.mul_const (-(1 / 2)))).const_mul
      (2 * deriv w x)
    have hb3 := ((hP_diff.hasDerivAt).fun_mul (hF_zz_mu.mul_const ((-(1 / 2)) ^ 2))).const_mul
      (w x)
    refine ((hb1.fun_add hb2).fun_add hb3).congr_deriv ?_
    ring
  refine ⟨(hu_t_deriv μ hμM x hx hz₀r).differentiableAt, ?_, ?_, ?_,
    hu_mu_tt.differentiableAt, hu_tt_mu.differentiableAt, ?_⟩
  · have hev : (fun t ↦ deriv (fun s ↦ jacobiSchrodingerSol a b μ s) t) =ᶠ[𝓝 x]
        fun t ↦ deriv w t * (P μ * F μ ((1 - t) / 2)) +
          w t * (P μ * (F_z μ ((1 - t) / 2) * -(1 / 2))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx, hball_x] with t ht htr
      exact (hu_t_deriv μ hμM t ht htr).deriv
    rw [hev.differentiableAt_iff]
    have hFz_comp : DifferentiableAt ℝ (fun t ↦ F_z μ ((1 - t) / 2)) x := by
      have hd : HasDerivAt (fun t ↦ F_z μ ((1 - t) / 2)) (F_zz μ z₀ * -(1 / 2)) x := by
        simpa only [Function.comp_def] using (hF_2 μ hμM z₀ hz₀r).comp x (hlin x)
      exact hd.differentiableAt
    exact ((hw1 x hx).fun_mul (hF_μ_comp1.differentiableAt.const_mul _)).fun_add
      ((hw0 x hx).fun_mul ((hFz_comp.mul_const _).const_mul _))
  · have hfun : (fun ν ↦ jacobiSchrodingerSol a b ν x) = fun ν ↦ w x * (P ν * F ν z₀) :=
      funext fun ν ↦ hu_eq ν x
    rw [hfun]
    have hF0_diff : DifferentiableAt ℝ (fun ν ↦ F ν z₀) μ := by
      have hfun' : (fun ν ↦ F ν z₀) =
          fun ν ↦ ordinaryHypergeometric (-ν) (a + b + ν + 1) (a + 1) z₀ :=
        funext fun ν ↦ (hF_orig ν _).symm
      rw [hfun']; exact (hasDerivAt_hypergeomJacobi_mu a b ha μ hz₀).differentiableAt
    exact (hP_diff.fun_mul hF0_diff).const_mul _
  · rw [hu_mu_ev.differentiableAt_iff]
    exact (hw0 x hx).fun_mul
      ((hF_μ_comp1.differentiableAt.const_mul _).fun_add (hF_μ_comp2.differentiableAt.const_mul _))
  · rw [hu_mu_tt.deriv, hu_tt_mu.deriv]

/-- Weighted Jacobi indefinite integral (Equation (17)) expressed as a difference of parametric
Wronskians at integer order `n`. -/
theorem jacobi_weight_integral_eq_wronskian (a b : ℝ) (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ))
    (n : ℕ) {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 + a + b + 2 * (n : ℝ)) *
      ∫ t in x₀..x, (1 - t) ^ a * (1 + t) ^ b *
        ((Polynomial.jacobiPoly ℝ a b n).eval t) ^ 2 =
      paramWronskian (fun t ν ↦ jacobiSchrodingerSol a b ν t) x n -
        paramWronskian (fun t ν ↦ jacobiSchrodingerSol a b ν t) x₀ n := by
  have hI : Convex ℝ (Set.Ioo (-1 : ℝ) 1) := convex_Ioo (-1 : ℝ) 1
  have hsub : Set.uIcc x₀ x ⊆ Set.Ioo (-1 : ℝ) 1 := hI.ordConnected.uIcc_subset hx₀ hx
  have hintegrand : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      deriv (fun ν ↦ jacobiSchrodingerPotential a b ν t) (n : ℝ) *
        (jacobiSchrodingerSol a b (n : ℝ) t) ^ 2 =
      (1 + a + b + 2 * (n : ℝ)) *
        ((1 - t) ^ a * (1 + t) ^ b * ((Polynomial.jacobiPoly ℝ a b n).eval t) ^ 2) := by
    intro t ht
    have ht1 : t ≠ 1 := ne_of_lt ht.2
    have ht2 : t ≠ -1 := ne_of_gt ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have ht1' : 0 < 1 + t := by linarith [ht.1]
    have h1t2_ne : 1 - t ^ 2 ≠ 0 := by nlinarith
    rw [deriv_jacobiSchrodingerPotential_mu a b (n : ℝ) ht1 ht2, jacobiSchrodingerSol_def,
      jacobiOrderExt_natCast_eq_jacobiPoly a b n ha t]
    have hp1 : ((1 - t) ^ ((a + 1) / 2)) ^ 2 = (1 - t) ^ a * (1 - t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le,
        show (a + 1) / 2 * ((2 : ℕ) : ℝ) = a + 1 by push_cast; ring, Real.rpow_add_one h1t.ne']
    have hp2 : ((1 + t) ^ ((b + 1) / 2)) ^ 2 = (1 + t) ^ b * (1 + t) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht1'.le,
        show (b + 1) / 2 * ((2 : ℕ) : ℝ) = b + 1 by push_cast; ring, Real.rpow_add_one ht1'.ne']
    rw [mul_pow, mul_pow, hp1, hp2]
    field_simp [h1t2_ne]
    ring
  have hint_cont : ContinuousOn
      (fun t ↦ (1 + a + b + 2 * (n : ℝ)) *
        ((1 - t) ^ a * (1 + t) ^ b * ((Polynomial.jacobiPoly ℝ a b n).eval t) ^ 2))
      (Set.Ioo (-1 : ℝ) 1) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_)
    · exact ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn
        (fun t ht ↦ Or.inl (sub_pos.mpr ht.2).ne')
    · exact ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
        (fun t ht ↦ Or.inl (by linarith [ht.1] : 1 + t ≠ 0))
    · exact ((Polynomial.jacobiPoly ℝ a b n).continuous.pow 2).continuousOn
  have hw := wronskian_integral_formula (u := fun s ν ↦ jacobiSchrodingerSol a b ν s)
    hI hx₀ hx isOpen_univ (Set.mem_univ (n : ℝ))
    (fun t ht ν _ ↦ jacobiSchrodingerSol_ode a b ν ha ht)
    (fun t ht ↦ (jacobiSchrodingerSol_mixed_partials a b ha n ht).1)
    (fun t ht ↦ (jacobiSchrodingerSol_mixed_partials a b ha n ht).2.1)
    (fun t ht ↦ (jacobiSchrodingerSol_mixed_partials a b ha n ht).2.2.1)
    (fun t ht ↦ (jacobiSchrodingerSol_mixed_partials a b ha n ht).2.2.2.1)
    (fun t ht ↦ (jacobiSchrodingerSol_mixed_partials a b ha n ht).2.2.2.2.1)
    (fun t ht ↦ (jacobiSchrodingerSol_mixed_partials a b ha n ht).2.2.2.2.2.1)
    (fun t ht ↦ (hasDerivAt_jacobiSchrodingerPotential_mu a b (n : ℝ)
      (ne_of_lt ht.2) (ne_of_gt ht.1)).differentiableAt)
    (fun t ht ↦ (jacobiSchrodingerSol_mixed_partials a b ha n ht).2.2.2.2.2.2)
    (hint_cont.congr fun t ht ↦ hintegrand t ht)
  rw [← intervalIntegral.integral_const_mul, ← hw]
  exact intervalIntegral.integral_congr fun t ht ↦ (hintegrand t (hsub ht)).symm

end Papers.arxiv_2606_28619
