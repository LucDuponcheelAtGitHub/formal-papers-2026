module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Bergermann, Francesco Gravili, Valeria
   Simoncini, Martin Stoll, "Edge-based Katz centralities for spatio-temporal multiplex
   networks", arXiv:2609.24638 (v2), https://arxiv.org/abs/2609.24638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Inductions

/-!
# Chebyshev Polynomial Approximation of `1 / √x` on Positive Intervals

This module formalizes the Chebyshev polynomial approximation bound for `x ↦ 1 / √x` on a positive
compact interval `[a, b]` (`0 < a < b`), used in `SpectralHalfInverse` to establish exponential
decay bounds for `H^{-1/2}` resolvent inner products.

## Main declarations

* `exists_chebyshev_sqrt_approx`: for every degree `m : ℕ` and interval `[a, b]` (`0 < a < b`),
  there exists `p : ℝ[X]` of degree at most `m` satisfying
  `|1 - x * p.eval x| ≤ √(2 * (1 + √(b / a))² / (2 * b)) * λ^(m + 1) * √x` on `[a, b]`.

## Source correspondence

* **Section 4, Lemma 4.5 & Proposition 4.7** (`lem:lemma2`, `prop:block_decay`,
  `main.tex:476-535`): Chebyshev `1 / √x` approximation underlying the spectral `H^{-1/2}`
  resolvent decay estimates.
-/

public section

namespace Papers.arxiv_2609_24638

section ChebyshevSqrtApprox

open Polynomial

private noncomputable def chebT : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => 2 * X * chebT (n + 1) - chebT n

private noncomputable def chebU : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 2 * X
  | n + 2 => 2 * X * chebU (n + 1) - chebU n

private lemma chebT_natDegree (n : ℕ) : (chebT n).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => simp [chebT]
  | more k ih0 ih1 =>
    dsimp [chebT]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by omega))
    refine le_trans (natDegree_mul_le) ?_
    have h2x : (2 * X : ℝ[X]).natDegree ≤ 1 := by
      refine le_trans natDegree_mul_le ?_; simp
    omega

private lemma chebT_chebU_step (n : ℕ) (t : ℝ) :
    (chebT (n + 2)).eval t = t * (chebT (n + 1)).eval t - (1 - t ^ 2) * (chebU n).eval t ∧
      (chebU (n + 1)).eval t = t * (chebU n).eval t + (chebT (n + 1)).eval t := by
  induction n with
  | zero =>
    simp only [chebT, chebU, eval_sub, eval_mul, eval_ofNat, eval_X, eval_one]
    constructor <;> ring
  | succ n ih =>
    have hT : (chebT (n + 3)).eval t =
        2 * t * (chebT (n + 2)).eval t - (chebT (n + 1)).eval t := by
      simp [chebT]
    have hU : (chebU (n + 2)).eval t =
        2 * t * (chebU (n + 1)).eval t - (chebU n).eval t := by
      simp [chebU]
    constructor
    · rw [hT, ih.1, ih.2]; ring
    · rw [hU, ih.1, ih.2]; ring

private lemma chebT_sq_add_chebU_sq (n : ℕ) (t : ℝ) :
    (chebT (n + 1)).eval t ^ 2 + (1 - t ^ 2) * (chebU n).eval t ^ 2 = 1 := by
  induction n with
  | zero =>
    simp [chebT, chebU]
  | succ n ih =>
    have hstep := chebT_chebU_step n t
    rw [hstep.1, hstep.2]
    calc
      (t * (chebT (n + 1)).eval t - (1 - t ^ 2) * (chebU n).eval t) ^ 2 +
          (1 - t ^ 2) * (t * (chebU n).eval t + (chebT (n + 1)).eval t) ^ 2
          = (chebT (n + 1)).eval t ^ 2 + (1 - t ^ 2) * (chebU n).eval t ^ 2 := by ring
      _ = 1 := ih

private lemma chebT_eval_half_add_inv (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    (chebT n).eval ((z + z⁻¹) / 2) = (z ^ n + (z⁻¹) ^ n) / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => simp [chebT]
  | more k ih0 ih1 =>
    have hstep : (chebT (k + 2)).eval ((z + z⁻¹) / 2) =
        2 * ((z + z⁻¹) / 2) * (chebT (k + 1)).eval ((z + z⁻¹) / 2) -
          (chebT k).eval ((z + z⁻¹) / 2) := by
      simp [chebT]
    rw [hstep, ih0, ih1]
    have hz1 : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    calc
      2 * ((z + z⁻¹) / 2) * ((z ^ (k + 1) + (z⁻¹) ^ (k + 1)) / 2) - (z ^ k + (z⁻¹) ^ k) / 2
          = ((z ^ (k + 2) + (z⁻¹) ^ (k + 2)) +
              (z * z⁻¹) * (z ^ k + (z⁻¹) ^ k) - (z ^ k + (z⁻¹) ^ k)) / 2 := by
            simp only [pow_succ']; ring
      _ = (z ^ (k + 2) + (z⁻¹) ^ (k + 2)) / 2 := by rw [hz1]; ring

/-- Chebyshev polynomial approximation of `1 / √x` on `[a, b]` (`0 < a < b`) of degree at most
`m`, with relative error bounded by `√(2 C₀) λ^(m + 1) √x` where `C₀ = (1 + √(b/a))² / (2b)`. -/
lemma exists_chebyshev_sqrt_approx (m : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧
      ∀ x ∈ Set.Icc a b,
        |1 - x * p.eval x| ≤
          Real.sqrt (2 * ((1 + Real.sqrt (b / a)) ^ 2 / (2 * b))) *
            ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ (m + 1) * Real.sqrt x := by
  have hb : 0 < b := lt_trans ha hab
  have hba : 0 < b - a := sub_pos.mpr hab
  set κ := b / a
  have hκ1 : 1 < κ := (one_lt_div ha).mpr hab
  have hκ_pos : 0 < κ := lt_trans zero_lt_one hκ1
  set sκ := Real.sqrt κ
  have hsκ1 : 1 < sκ := Real.lt_sqrt_of_sq_lt (by simpa using hκ1)
  have hsκ_pos : 0 < sκ := lt_trans zero_lt_one hsκ1
  set lam := (sκ - 1) / (sκ + 1)
  have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hsκ1) (by linarith)
  have hlam_lt1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hsκ_sq : sκ ^ 2 = κ := Real.sq_sqrt (le_of_lt hκ_pos)
  have hlam_sum : (lam + lam⁻¹) / 2 = (b + a) / (b - a) := by
    have h1 : sκ + 1 ≠ 0 := by linarith
    have h2 : sκ - 1 ≠ 0 := by linarith
    have h3 : κ - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hκ1)
    rw [inv_div]
    have hκ_ba : (b + a) / (b - a) = (κ + 1) / (κ - 1) := by
      dsimp [κ]; field_simp [ne_of_gt ha, ne_of_gt hba]
    rw [hκ_ba]; dsimp [lam]; field_simp [h1, h2, h3]; rw [← hsκ_sq]; ring
  set tPoly : ℝ[X] := Polynomial.C ((b + a) / (b - a)) - Polynomial.C (2 / (b - a)) * X
  have htPoly_eval : ∀ x : ℝ, tPoly.eval x = ((b + a) - 2 * x) / (b - a) := by
    intro x; simp [tPoly, div_eq_mul_inv]; ring
  have hlam_affine : ∀ x : ℝ,
      1 - 2 * lam * tPoly.eval x + lam ^ 2 = (4 * lam / (b - a)) * x := by
    intro x
    have h2lam : 1 + lam ^ 2 = 2 * lam * ((b + a) / (b - a)) := by
      have := hlam_sum; field_simp [hlam_ne, ne_of_gt hba] at this ⊢; linarith
    rw [htPoly_eval]
    have hsplit : 1 - 2 * lam * (((b + a) - 2 * x) / (b - a)) + lam ^ 2 =
        (1 + lam ^ 2) - 2 * lam * ((b + a) / (b - a)) + (4 * lam / (b - a)) * x := by
      field_simp [ne_of_gt hba]; ring
    rw [hsplit, h2lam]; ring
  have htPoly_natDeg : tPoly.natDegree ≤ 1 := by
    dsimp [tPoly]
    exact le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
  set Q1 : ℝ[X] := chebT (m + 1) - Polynomial.C lam * chebT m
  have hQ1_natDeg : Q1.natDegree ≤ m + 1 := by
    dsimp [Q1]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (chebT_natDegree (m + 1)) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (chebT_natDegree m) (by omega))
  set t0 := (b + a) / (b - a)
  have ht0_eq : tPoly.eval 0 = t0 := by rw [htPoly_eval]; simp [t0]
  have hQ0_formula : Q1.eval t0 = ((1 - lam ^ 2) / 2) * lam⁻¹ ^ (m + 1) := by
    have ht0_pos : t0 = (lam + lam⁻¹) / 2 := hlam_sum.symm
    have h1inv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam_ne
    simp only [Q1, eval_sub, eval_mul, eval_C, ht0_pos,
      chebT_eval_half_add_inv (m + 1) hlam_ne, chebT_eval_half_add_inv m hlam_ne]
    have hinv1 : lam * lam⁻¹ ^ m = lam⁻¹ ^ (m + 1) * lam ^ 2 := by
      calc lam * lam⁻¹ ^ m = (lam * lam⁻¹) * (lam * lam⁻¹ ^ m) := by rw [h1inv, one_mul]
        _ = (lam⁻¹ * lam⁻¹ ^ m) * lam ^ 2 := by ring
        _ = lam⁻¹ ^ (m + 1) * lam ^ 2 := by rw [← pow_succ']
    rw [show (lam ^ (m + 1) + lam⁻¹ ^ (m + 1)) / 2 - lam * ((lam ^ m + lam⁻¹ ^ m) / 2) =
        ((lam ^ (m + 1) - lam * lam ^ m) + (lam⁻¹ ^ (m + 1) - lam * lam⁻¹ ^ m)) / 2 by ring,
      ← pow_succ', sub_self, zero_add, hinv1]
    ring
  have h1mlam2 : 0 < 1 - lam ^ 2 := by nlinarith
  have hQ0_pos : 0 < Q1.eval t0 := by rw [hQ0_formula]; positivity
  have hQ0_ne : Q1.eval t0 ≠ 0 := ne_of_gt hQ0_pos
  set R1 : ℝ[X] := 1 - Polynomial.C ((Q1.eval t0)⁻¹) * Q1.comp tPoly
  set p : ℝ[X] := R1.divX
  refine ⟨p, ?_, ?_⟩
  · have hR1_natDeg : R1.natDegree ≤ m + 1 := by
      dsimp [R1]
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) ?_)
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_comp_le ?_)
      calc Q1.natDegree * tPoly.natDegree ≤ (m + 1) * 1 := Nat.mul_le_mul hQ1_natDeg htPoly_natDeg
        _ = m + 1 := Nat.mul_one _
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    dsimp [p]; rw [Polynomial.coeff_divX]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR1_natDeg (by omega))
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hR0 : R1.eval 0 = 0 := by simp [R1, ht0_eq, inv_mul_cancel₀ hQ0_ne]
    have hXp : X * p = R1 := by
      have hdiv := Polynomial.X_mul_divX_add R1
      rwa [Polynomial.coeff_zero_eq_eval_zero, hR0, map_zero, add_zero] at hdiv
    have h1xp : 1 - x * p.eval x = Q1.eval (tPoly.eval x) / Q1.eval t0 := by
      have hev := congrArg (fun q : ℝ[X] ↦ q.eval x) hXp
      simp only [eval_mul, eval_X, R1, eval_sub, eval_one, eval_C, eval_comp] at hev
      linarith [div_eq_inv_mul (Q1.eval (tPoly.eval x)) (Q1.eval t0)]
    have htx_mem : tPoly.eval x ∈ Set.Icc (-1 : ℝ) 1 := by
      rw [htPoly_eval]; constructor
      · rw [le_div_iff₀ hba]; linarith [hx.2]
      · rw [div_le_iff₀ hba]; linarith [hx.1]
    have hQ_sq : (Q1.eval (tPoly.eval x)) ^ 2 ≤ (4 * lam / (b - a)) * x := by
      set t := tPoly.eval x
      have h1mt2 : 0 ≤ 1 - t ^ 2 := by nlinarith [htx_mem.1, htx_mem.2]
      rw [← hlam_affine x]
      cases m with
      | zero =>
        simp [Q1, chebT]
        linarith
      | succ n =>
        have hstep := chebT_chebU_step n t
        have hpyth := chebT_sq_add_chebU_sq n t
        have hcs : ((t - lam) * (chebT (n + 1)).eval t - (1 - t ^ 2) * (chebU n).eval t) ^ 2 ≤
            ((t - lam) ^ 2 + (1 - t ^ 2)) *
              ((chebT (n + 1)).eval t ^ 2 + (1 - t ^ 2) * (chebU n).eval t ^ 2) := by
          nlinarith [mul_nonneg h1mt2
            (sq_nonneg ((t - lam) * (chebU n).eval t + (chebT (n + 1)).eval t))]
        rw [hpyth, mul_one] at hcs
        have heq_eval : Q1.eval t =
            (t - lam) * (chebT (n + 1)).eval t - (1 - t ^ 2) * (chebU n).eval t := by
          simp only [Q1, eval_sub, eval_mul, eval_C, hstep.1]; ring
        rw [heq_eval]
        linarith
    set C0 := (1 + sκ) ^ 2 / (2 * b)
    have hC0_pos : 0 < C0 := by positivity
    have hconst : (4 * lam / (b - a)) / (((1 - lam ^ 2) / 2) ^ 2 * (lam⁻¹ ^ (m + 1)) ^ 2) =
        2 * C0 * (lam ^ (m + 1)) ^ 2 := by
      have h1 : sκ + 1 ≠ 0 := by linarith
      have hsκ_ne : sκ ≠ 0 := ne_of_gt hsκ_pos
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have hsm1 : sκ - 1 ≠ 0 := by linarith
      have hba_eq : b - a = a * (sκ ^ 2 - 1) := by rw [hsκ_sq]; dsimp [κ]; field_simp [ha_ne]
      have hb_eq : b = a * sκ ^ 2 := by rw [hsκ_sq]; dsimp [κ]; field_simp [ha_ne]
      have hinv_pow : ((lam⁻¹ ^ (m + 1)) ^ 2)⁻¹ = (lam ^ (m + 1)) ^ 2 := by
        rw [← inv_pow, ← inv_pow, inv_inv]
      have hpref : (4 * lam / (b - a)) / ((1 - lam ^ 2) / 2) ^ 2 = 2 * C0 := by
        dsimp [C0, lam]; rw [hba_eq, hb_eq]
        rw [show sκ ^ 2 - 1 = (sκ - 1) * (sκ + 1) by ring]
        rw [show 1 - ((sκ - 1) / (sκ + 1)) ^ 2 = 4 * sκ / (sκ + 1) ^ 2 by
          field_simp [h1]; ring]
        field_simp [h1, hsκ_ne, ha_ne, hsm1]
        ring
      calc (4 * lam / (b - a)) / (((1 - lam ^ 2) / 2) ^ 2 * (lam⁻¹ ^ (m + 1)) ^ 2)
          = ((4 * lam / (b - a)) / ((1 - lam ^ 2) / 2) ^ 2) * ((lam⁻¹ ^ (m + 1)) ^ 2)⁻¹ := by
            rw [div_mul_eq_div_div, div_eq_mul_inv]
        _ = 2 * C0 * (lam ^ (m + 1)) ^ 2 := by rw [hpref, hinv_pow]
    have hsq_final :
        (1 - x * p.eval x) ^ 2 ≤ (Real.sqrt (2 * C0) * lam ^ (m + 1) * Real.sqrt x) ^ 2 := by
      rw [h1xp, div_pow, hQ0_formula, mul_pow]
      have hdiv :=
        div_le_div_of_nonneg_right hQ_sq (sq_nonneg (((1 - lam ^ 2) / 2) * lam⁻¹ ^ (m + 1)))
      rw [mul_pow, mul_div_right_comm, hconst] at hdiv
      refine le_trans hdiv ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hx_pos)]
    exact abs_le_of_sq_le_sq hsq_final (by positivity)

end ChebyshevSqrtApprox

end Papers.arxiv_2609_24638
