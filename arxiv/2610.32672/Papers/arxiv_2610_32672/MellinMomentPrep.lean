module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.MellinMomentError

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Analytic Preparation for the Mean Square of `Q_x(t)` (§4.3)

Supporting analytic lemmas for `Proposition \ref{prop:moment-formula}` (`(4.10)`) in Section 4.3
(`\label{subsec:main-terms}`) of SeungJu Lee, *The Hardy--Littlewood asymptotic for prime pairs
of fixed even difference from a uniform zeta-ratios conjecture* (`arXiv:2610.32672`):

- `Papers.«arxiv-2610.32672».summable_vonMangoldt_sq_div_one_add`,
  `Papers.«arxiv-2610.32672».norm_vonMangoldtSqDirichletSeries_le_const`,
  `Papers.«arxiv-2610.32672».continuousOn_vonMangoldtSqDirichletSeries`:
  convergence and continuity of `D(z)` on `Re z ≥ 2η`.
- `Papers.«arxiv-2610.32672».differentiableOn_primePairEulerProduct_halfplane`,
  `Papers.«arxiv-2610.32672».continuousOn_ratiosConstantFactor`: analyticity of `A(z)` on
  `Re z > 1/16` and continuity of `C(z)` on `Re z = 2η`.
- `Papers.«arxiv-2610.32672».weightMellinG_continuousOn_strip`,
  `Papers.«arxiv-2610.32672».mellin_G_prod_integrable`: strip continuity of `G` and
  integrability of `\widetilde{W^2}(z) C(z) G(1 - z)` on `Re z = 2η`.
- `Papers.«arxiv-2610.32672».main_term_one_eval`, `Papers.«arxiv-2610.32672».main_term_two_eval`:
  Mellin-inversion evaluation of the two main terms in `(4.10)`.
- `Papers.«arxiv-2610.32672».continuous_contourRemainderQ`,
  `Papers.«arxiv-2610.32672».continuous_contourRemainderQTrunc`,
  `Papers.«arxiv-2610.32672».norm_dbl_tail_le`: continuity of `Q_x`, `Q_x^{≤K}` and double
  vertical-tail estimate.

## Formalization notes

None.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval ComplexConjugate

namespace Papers.arxiv_2610_32672

private lemma cpow_div_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    ((a : ℂ) / (b : ℂ)) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ (-z) := by
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hdiv_ne : (a : ℂ) / (b : ℂ) ≠ 0 := div_ne_zero ha_ne hb_ne
  rw [Complex.cpow_def_of_ne_zero hdiv_ne, Complex.cpow_def_of_ne_zero ha_ne,
    Complex.cpow_def_of_ne_zero hb_ne, ← Complex.exp_add, ← Complex.ofReal_div,
    ← Complex.ofReal_log (div_pos ha hb).le, ← Complex.ofReal_log ha.le,
    ← Complex.ofReal_log hb.le, Real.log_div ha.ne' hb.ne']; congr 1; push_cast; ring

lemma log_two_add_abs_add_le_prep (t y : ℝ) :
    Real.log (2 + |t + y|) ≤ (1 / Real.log 2) * Real.log (2 + |t|) * (1 + |y|) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hprod : 2 + |t + y| ≤ (2 + |t|) * (1 + |y|) := by
    have := abs_add_le t y
    nlinarith [abs_nonneg t, abs_nonneg y]
  have hlog_sum := (Real.log_le_log (by positivity) hprod).trans_eq
    (Real.log_mul (by positivity) (by positivity))
  have hlog_y : Real.log (1 + |y|) ≤ |y| := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |y|)]
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (2 + |t|) := by
    rw [one_div_mul_eq_div, one_le_div hlog2]
    exact Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_t : Real.log (2 + |t|) ≤ (1 / Real.log 2) * Real.log (2 + |t|) * 1 := by
    rw [mul_one]
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith [abs_nonneg t]))
      ((one_le_div hlog2).mpr hlog2_le)
  have hy_le : |y| ≤ (1 / Real.log 2) * Real.log (2 + |t|) * |y| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le (abs_nonneg y)
  linarith [show (1 / Real.log 2) * Real.log (2 + |t|) * (1 + |y|) =
    (1 / Real.log 2) * Real.log (2 + |t|) * 1 +
      (1 / Real.log 2) * Real.log (2 + |t|) * |y| by ring]

lemma summable_vonMangoldt_sq_div_one_add (z : ℂ) (hz : 0 < z.re) :
    Summable (fun n : ℕ ↦ ((Λ n ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ (-1 - z)) := by
  have hreal : Summable (fun n : ℕ ↦ Λ n ^ 2 * (n : ℝ) ^ (-1 - z.re)) := by
    have hpow : Summable (fun n : ℕ ↦ (16 / z.re ^ 2) * (n : ℝ) ^ (-(1 + z.re / 2))) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    refine hpow.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [ArithmeticFunction.map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, neg_add_rev]
      positivity
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hΛ : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      have hlog : Real.log n ≤ (4 / z.re) * (n : ℝ) ^ (z.re / 4) := by
        have h1 := Real.log_le_rpow_div hn_pos.le (by linarith : (0 : ℝ) < z.re / 4)
        rw [div_eq_mul_inv, inv_div, mul_comm] at h1
        exact h1
      have hsq : Λ n ^ 2 ≤ (16 / z.re ^ 2) * (n : ℝ) ^ (z.re / 2) := by
        have h1 := pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg (hΛ.trans hlog) 2
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (z.re / 4)) 2,
          ← Real.rpow_mul hn_pos.le] at h1
        have hpow_eq : (z.re / 4) * ((2 : ℕ) : ℝ) = z.re / 2 := by push_cast; ring
        have h16 : (4 / z.re) ^ 2 = 16 / z.re ^ 2 := by ring
        rwa [hpow_eq, h16] at h1
      calc Λ n ^ 2 * (n : ℝ) ^ (-1 - z.re)
          ≤ ((16 / z.re ^ 2) * (n : ℝ) ^ (z.re / 2)) * (n : ℝ) ^ (-1 - z.re) :=
            mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hn_pos.le _)
        _ = (16 / z.re ^ 2) * ((n : ℝ) ^ (z.re / 2) * (n : ℝ) ^ (-1 - z.re)) := by ring
        _ = (16 / z.re ^ 2) * (n : ℝ) ^ (-(1 + z.re / 2)) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring_nf
  refine Summable.of_norm (hreal.congr fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [show (-1 - z : ℂ) ≠ 0 by intro h1; have := congrArg Complex.re h1; simp at this; linarith,
      show (-1 - z.re : ℝ) ≠ 0 by linarith]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, neg_re, one_re]

lemma norm_vonMangoldtSqDirichletSeries_le_const :
    ∃ C_D : ℝ, 0 < C_D ∧ ∀ z : ℂ, z.re = 2 * eta →
      ‖vonMangoldtSqDirichletSeries z‖ ≤ C_D := by
  have hsum_real : Summable (fun n : ℕ ↦ Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta)) := by
    have h0 := (summable_vonMangoldt_sq_div_one_add ((2 * eta : ℝ) : ℂ)
      (by simp [eta_def])).norm
    refine h0.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [eta_def]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp [eta_def]
  have hnn_sum : 0 ≤ ∑' n : ℕ, Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta) :=
    tsum_nonneg fun n : ℕ ↦ mul_nonneg (sq_nonneg (Λ n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) (-1 - 2 * eta))
  refine ⟨(∑' n : ℕ, Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta)) + 1, by linarith, fun z hz ↦ ?_⟩
  rw [vonMangoldtSqDirichletSeries_def]
  have hterm : ∀ n : ℕ,
      ‖((Λ n : ℂ) ^ 2) * (n : ℂ) ^ (-1 - z)‖ = Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have hz_pos : 0 < z.re := by rw [hz, eta_def]; norm_num
      have hne0 : (-1 - z : ℂ) ≠ 0 := fun h1 ↦ by
        have := congrArg Complex.re h1; simp at this; linarith
      simp [hne0, eta_def]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, neg_re, one_re, hz]
  have hsum_z : Summable (fun n : ℕ ↦ ‖((Λ n : ℂ) ^ 2) * (n : ℂ) ^ (-1 - z)‖) :=
    hsum_real.congr fun n ↦ (hterm n).symm
  calc ‖∑' n : ℕ, ((Λ n : ℂ) ^ 2) * (n : ℂ) ^ (-1 - z)‖
      ≤ ∑' n : ℕ, ‖((Λ n : ℂ) ^ 2) * (n : ℂ) ^ (-1 - z)‖ := norm_tsum_le_tsum_norm hsum_z
    _ = ∑' n : ℕ, Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta) := tsum_congr hterm
    _ ≤ (∑' n : ℕ, Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta)) + 1 := by linarith

lemma continuousOn_vonMangoldtSqDirichletSeries :
    ContinuousOn vonMangoldtSqDirichletSeries {z : ℂ | 2 * eta ≤ z.re} := by
  let F : ℕ → ℂ → ℂ := fun n z ↦ ((Λ n : ℂ) ^ 2) * (n : ℂ) ^ (-1 - z)
  let u : ℕ → ℝ := fun n ↦ Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta)
  have hu_sum : Summable u := by
    have h0 := (summable_vonMangoldt_sq_div_one_add ((2 * eta : ℝ) : ℂ)
      (by simp [eta_def])).norm
    refine h0.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [u, eta_def]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      dsimp only [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp [eta_def]
  have hF_bound : ∀ n : ℕ, ∀ z ∈ {z : ℂ | 2 * eta ≤ z.re}, ‖F n z‖ ≤ u n := by
    intro n z hz
    have hz_re : 2 * eta ≤ z.re := Set.mem_ofPred_eq.mp hz
    dsimp only [F, u]
    rcases eq_or_ne n 0 with rfl | hn
    · have hz0 : (-1 - z : ℂ) ≠ 0 := by
        intro h1; have := congrArg Complex.re h1
        simp only [sub_re, neg_re, one_re, zero_re] at this
        have : (0 : ℝ) < 2 * eta := by rw [eta_def]; norm_num
        linarith
      simp [hz0, show (-1 - 2 * eta : ℝ) ≠ 0 by rw [eta_def]; norm_num]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      rw [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, neg_re, one_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (sq_nonneg _)
  have hF_cont : ∀ n : ℕ, Continuous (F n) := by
    intro n
    dsimp only [F]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [ArithmeticFunction.map_zero, ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul]
      exact continuous_const
    · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn_ne))
  have hcont := continuousOn_tsum (f := F) (s := {z : ℂ | 2 * eta ≤ z.re})
    (fun n ↦ (hF_cont n).continuousOn) hu_sum hF_bound
  have hfun : vonMangoldtSqDirichletSeries = fun z ↦ ∑' n : ℕ, F n z := by
    ext z; exact vonMangoldtSqDirichletSeries_def z
  rw [hfun]
  exact hcont

lemma differentiableOn_primePairEulerProduct_halfplane :
    DifferentiableOn ℂ primePairEulerProduct {z : ℂ | (1 / 16 : ℝ) < z.re} := by
  have hopen : IsOpen {z : ℂ | (1 / 16 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  let f : Nat.Primes → ℂ → ℂ := fun p z ↦
    -((((p : ℕ) : ℂ) ^ (-z) - 1) ^ 2 / (((p : ℕ) : ℂ) - 1) ^ 2)
  let m : Nat.Primes → ℝ := fun p ↦ 16 * ((p : ℕ) : ℝ) ^ (-(17 / 16 : ℝ))
  have hm_sum : Summable m :=
    ((Real.summable_nat_rpow.mpr (by norm_num : (-(17 / 16 : ℝ)) < -1)).comp_injective
      Subtype.val_injective).mul_left 16
  have hm_nn : ∀ p, 0 ≤ m p := fun p ↦ by dsimp only [m]; positivity
  have hM : Summable (fun S : Finset Nat.Primes ↦ ∏ p ∈ S, m p) :=
    summable_finsetProd_of_summable_norm
      (hm_sum.congr fun p ↦ (Real.norm_of_nonneg (hm_nn p)).symm)
  let F : Finset Nat.Primes → ℂ → ℂ := fun S z ↦ ∏ p ∈ S, f p z
  have hf_diff : ∀ p : Nat.Primes, Differentiable ℂ (f p) := by
    intro p
    have hp0 : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
    exact (((((Differentiable.const_cpow differentiable_id.neg (Or.inl hp0)).sub_const 1).pow
      2).div_const ((((p : ℕ) : ℂ) - 1) ^ 2))).neg
  have hF_diff :
      ∀ S : Finset Nat.Primes, DifferentiableOn ℂ (F S) {z : ℂ | (1 / 16 : ℝ) < z.re} := by
    intro S
    have hd : Differentiable ℂ (F S) := by
      dsimp only [F]
      induction S using Finset.induction_on with
      | empty => simp [differentiable_const]
      | @insert p s hp ih =>
          simp only [Finset.prod_insert hp]
          exact (hf_diff p).mul ih
    exact hd.differentiableOn
  have hf_bd : ∀ p : Nat.Primes, ∀ z ∈ {z : ℂ | (1 / 16 : ℝ) < z.re}, ‖f p z‖ ≤ m p := by
    intro p z hz
    have hz_gt : (1 / 16 : ℝ) < z.re := Set.mem_ofPred_eq.mp hz
    dsimp only [f, m]
    rw [norm_neg, norm_div]
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by linarith
    have hpz : ‖((p : ℕ) : ℂ) ^ (-z)‖ ≤ 1 := by
      rw [show (((p : ℕ) : ℂ)) = (((p : ℕ) : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hnum : ‖(((p : ℕ) : ℂ) ^ (-z) - 1) ^ 2‖ ≤ 4 := by
      rw [norm_pow]
      have htri : ‖((p : ℕ) : ℂ) ^ (-z) - 1‖ ≤ 2 := by
        have := norm_sub_le (((p : ℕ) : ℂ) ^ (-z)) 1
        simp only [norm_one] at this; linarith
      nlinarith [norm_nonneg (((p : ℕ) : ℂ) ^ (-z) - 1)]
    have hden : (1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ) ≤ ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by
      rw [norm_pow, show (((p : ℕ) : ℂ) - 1) = ((((p : ℕ) : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.rpow_two]
      nlinarith
    have hden_pos : 0 < ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by
      have : (0 : ℝ) < (1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ) := by positivity
      linarith
    rw [div_le_iff₀ hden_pos]
    have hp_rpow1 : ((p : ℕ) : ℝ) ^ (-(17 / 16 : ℝ)) * ((p : ℕ) : ℝ) ^ (17 / 16 : ℝ) = 1 := by
      rw [← Real.rpow_add hp_pos]
      have hexp : -(17 / 16 : ℝ) + 17 / 16 = 0 := by norm_num
      rw [hexp, Real.rpow_zero]
    have hp_rpow2 : ((p : ℕ) : ℝ) ^ (17 / 16 : ℝ) ≤ ((p : ℕ) : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc ‖(((p : ℕ) : ℂ) ^ (-z) - 1) ^ 2‖ ≤ 4 := hnum
      _ = 4 * (((p : ℕ) : ℝ) ^ (-(17 / 16 : ℝ)) * ((p : ℕ) : ℝ) ^ (17 / 16 : ℝ)) := by
            rw [hp_rpow1, mul_one]
      _ = (16 * ((p : ℕ) : ℝ) ^ (-(17 / 16 : ℝ))) *
            ((1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (17 / 16 : ℝ)) := by ring
      _ ≤ (16 * ((p : ℕ) : ℝ) ^ (-(17 / 16 : ℝ))) *
            ((1 / 4 : ℝ) * ((p : ℕ) : ℝ) ^ (2 : ℝ)) := by gcongr
      _ ≤ (16 * ((p : ℕ) : ℝ) ^ (-(17 / 16 : ℝ))) * ‖(((p : ℕ) : ℂ) - 1) ^ 2‖ := by gcongr
  have hF_bd : ∀ S z, z ∈ {z : ℂ | (1 / 16 : ℝ) < z.re} → ‖F S z‖ ≤ ∏ p ∈ S, m p := by
    intro S z hz
    refine (Finset.norm_prod_le _ _).trans ?_
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
        rw [Finset.prod_insert hp, Finset.prod_insert hp]
        exact mul_le_mul (hf_bd p z hz) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          ((norm_nonneg _).trans (hf_bd p z hz))
  have hP_eq : ∀ z ∈ {z : ℂ | (1 / 16 : ℝ) < z.re}, primePairEulerProduct z = ∑' S, F S z := by
    intro z hz
    rw [primePairEulerProduct_def]
    have heq : (fun p : Nat.Primes ↦ primePairEulerFactor z p) = fun p ↦ 1 + f p z := by
      ext p; rw [primePairEulerFactor_def]; dsimp only [f]; ring
    rw [heq]
    exact tprod_one_add (hM.of_norm_bounded fun S ↦ hF_bd S z hz)
  exact (Complex.differentiableOn_tsum_of_summable_norm hM hF_diff hopen hF_bd).congr hP_eq

lemma continuousOn_ratiosConstantFactor :
    ContinuousOn ratiosConstantFactor {z : ℂ | z.re = 2 * eta} := by
  have h1 : ContinuousOn (fun z : ℂ ↦ riemannZeta (1 + z)) {z : ℂ | z.re = 2 * eta} := by
    intro z hz
    have hz_re : z.re = 2 * eta := Set.mem_ofPred_eq.mp hz
    have hne : (1 + z : ℂ) ≠ 1 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp only [add_re, one_re] at this
      rw [eta_def] at hz_re; linarith
    exact ((differentiableAt_riemannZeta hne).continuousAt.comp
      (by fun_prop : Continuous fun w : ℂ ↦ 1 + w).continuousAt).continuousWithinAt
  have h2 : ContinuousOn (fun z : ℂ ↦ riemannZeta (1 - z)) {z : ℂ | z.re = 2 * eta} := by
    intro z hz
    have hz_re : z.re = 2 * eta := Set.mem_ofPred_eq.mp hz
    have hne : (1 - z : ℂ) ≠ 1 := fun h0 ↦ by
      have := congrArg Complex.re h0; simp only [sub_re, one_re] at this
      rw [eta_def] at hz_re; linarith
    exact ((differentiableAt_riemannZeta hne).continuousAt.comp
      (by fun_prop : Continuous fun w : ℂ ↦ 1 - w).continuousAt).continuousWithinAt
  have h3 : ContinuousOn primePairEulerProduct {z : ℂ | z.re = 2 * eta} :=
    differentiableOn_primePairEulerProduct_halfplane.continuousOn.mono fun z hz ↦ by
      have hre : z.re = 2 * eta := Set.mem_ofPred_eq.mp hz
      rw [eta_def] at hre; change (1 / 16 : ℝ) < z.re; linarith
  exact (h1.mul h2).mul h3

lemma weightMellinG_continuousOn_strip {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) {a b : ℝ} (ha : -1 < a) :
    ContinuousOn (weightMellinG g) {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by
  have hadm : ContDiff ℝ (⊤ : ℕ∞) g ∧ (∃ C₀ > 0, ∀ t : ℝ, |g t| ≤ C₀ * t ^ 2) ∧
      (∀ N : ℕ, ∃ C > 0, ∀ t : ℝ, |t| ^ N * |g t| ≤ C) := by
    rcases hg with rfl | rfl
    · exact ⟨timeWeightPlus_contDiff h, abs_timeWeightPlus_le_mul_sq h,
        timeWeightPlus_rapid_decay h⟩
    · exact ⟨timeWeightMinus_contDiff h, abs_timeWeightMinus_le_mul_sq h,
        timeWeightMinus_rapid_decay h⟩
  obtain ⟨hcont, ⟨C₀, hC₀, hb₀⟩, hdec⟩ := hadm
  let N : ℕ := Nat.ceil (max b 0) + 3
  obtain ⟨CN, hCN, hbN⟩ := hdec N
  let bound : ℝ → ℝ := fun v ↦
    if v ≤ 0 then 0 else if v ≤ 1 then C₀ * v ^ (a + 2 - 1) else CN * v ^ (b - 1 - (N : ℝ))
  have hbound_int : IntegrableOn bound (Set.Ioi 0) := by
    have h1 : IntegrableOn bound (Set.Ioc 0 1) := by
      have hint : IntegrableOn (fun v : ℝ ↦ C₀ * v ^ (a + 2 - 1)) (Set.Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          ((intervalIntegral.intervalIntegrable_rpow'
            (by linarith : (-1 : ℝ) < a + 2 - 1)).const_mul C₀)
      refine hint.congr_fun (fun v hv ↦ ?_) measurableSet_Ioc
      dsimp only [bound]; split_ifs <;> linarith [hv.1, hv.2]
    have h2 : IntegrableOn bound (Set.Ioi 1) := by
      have hlt : b - 1 - (N : ℝ) < -1 := by
        have : b ≤ (Nat.ceil (max b 0) : ℝ) := (le_max_left b 0).trans (Nat.le_ceil _)
        dsimp only [N]; push_cast; linarith
      have hint : IntegrableOn (fun v : ℝ ↦ CN * v ^ (b - 1 - (N : ℝ))) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt hlt zero_lt_one).const_mul CN
      refine hint.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
      have hv_gt1 : 1 < v := Set.mem_Ioi.mp hv
      dsimp only [bound]; split_ifs <;> linarith
    exact (Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)) ▸ h1.union h2
  let F : ℂ → ℝ → ℂ := fun s v ↦ (g v : ℂ) * (v : ℂ) ^ (s - 1)
  have hF_meas : ∀ s ∈ {s : ℂ | a ≤ s.re ∧ s.re ≤ b},
      AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi 0)) := by
    intro s _
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Complex.continuous_ofReal.comp hcont.continuous).continuousOn.mul ?_
    refine ContinuousOn.cpow_const continuous_ofReal.continuousOn fun v hv ↦ ?_
    exact Or.inl (by simp only [ofReal_re]; exact Set.mem_Ioi.mp hv)
  have hF_bound : ∀ s ∈ {s : ℂ | a ≤ s.re ∧ s.re ≤ b},
      ∀ᵐ v ∂(volume.restrict (Set.Ioi 0)), ‖F s v‖ ≤ bound v := by
    intro s hs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := Set.mem_Ioi.mp hv
    dsimp only [F, bound]
    rw [norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, sub_re, one_re,
      ite_eq_right_iff.mpr fun hle ↦ absurd hv_pos (not_lt.mpr hle)]
    split_ifs with hv1
    · have hfv := hb₀ v
      have hpow : v ^ (s.re - 1) ≤ v ^ (a - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hv_pos hv1 (by linarith [hs.1])
      calc |g v| * v ^ (s.re - 1) ≤ (C₀ * v ^ 2) * v ^ (a - 1) :=
            mul_le_mul hfv hpow (Real.rpow_nonneg hv_pos.le _) (by positivity)
        _ = C₀ * (v ^ (2 : ℝ) * v ^ (a - 1)) := by rw [Real.rpow_two]; ring
        _ = C₀ * v ^ (a + 2 - 1) := by rw [← Real.rpow_add hv_pos]; congr 1; ring_nf
    · push Not at hv1
      have hfv : |g v| ≤ CN * v ^ (-(N : ℝ)) := by
        have h1 := hbN v; rw [abs_of_pos hv_pos] at h1
        rw [Real.rpow_neg hv_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos hv_pos N), mul_comm]
        exact h1
      have hpow : v ^ (s.re - 1) ≤ v ^ (b - 1) :=
        Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith [hs.2])
      calc |g v| * v ^ (s.re - 1) ≤ (CN * v ^ (-(N : ℝ))) * v ^ (b - 1) :=
            mul_le_mul hfv hpow (Real.rpow_nonneg hv_pos.le _) (by positivity)
        _ = CN * (v ^ (-(N : ℝ)) * v ^ (b - 1)) := by ring
        _ = CN * v ^ (b - 1 - (N : ℝ)) := by rw [← Real.rpow_add hv_pos]; congr 1; ring_nf
  have hF_cont : ∀ᵐ v ∂(volume.restrict (Set.Ioi 0)),
      ContinuousOn (fun s ↦ F s v) {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := Set.mem_Ioi.mp hv
    dsimp only [F]
    refine continuousOn_const.mul (Continuous.continuousOn ?_)
    exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hv_pos.ne'))
  exact MeasureTheory.continuousOn_of_dominated hF_meas hF_bound hbound_int hF_cont

lemma mellin_G_prod_integrable {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    Integrable (fun u : ℝ ↦
      mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
      ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
      weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))) := by
  let W2 : ℝ → ℝ := fun v ↦ W v ^ 2
  have hW2 : IsSmoothCompactWeight h W2 := by
    have hmul : W2 = fun v ↦ W v * W v := by ext v; simp [W2, sq]
    refine ⟨hW.1.pow 2, ?_, ?_⟩
    · rw [hmul]; exact hW.2.1.mul_left
    · rw [hmul]; exact (tsupport_mul_subset_left (f := W) (g := W)).trans hW.2.2
  obtain ⟨CC, As, hCC, hAs, hC_bd⟩ := norm_ratiosConstantFactor_le
  obtain ⟨CG, hCG, hG_bd⟩ := norm_weightMellinG_le_inv hg (a := 7 / 8) (b := 7 / 8) (by norm_num)
  obtain ⟨CW2, hCW2, hW2_bd⟩ :=
    mellinTransform_smoothCompact_rpow_decay hh hW2 (2 * eta) (2 * eta) (As + 2)
  have hcont : Continuous (fun u : ℝ ↦
      mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
      ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
      weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))) := by
    have hw2_cont : Continuous (fun u : ℝ ↦
        mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I)) :=
      (mellinTransform_smoothCompact_differentiable hh hW2).continuous.comp (by fun_prop)
    have hC_cont : Continuous (fun u : ℝ ↦
        ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I)) :=
      continuousOn_ratiosConstantFactor.comp_continuous (by fun_prop) fun u ↦ by simp
    have hG_cont : Continuous (fun u : ℝ ↦
        weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))) :=
      (weightMellinG_continuousOn_strip hg (a := 7 / 8) (b := 7 / 8) (by norm_num)).comp_continuous
        (by fun_prop) fun u ↦ by simp [eta_def]; norm_num
    exact (hw2_cont.mul hC_cont).mul hG_cont
  refine (integrable_inv_one_add_sq.const_mul (2 * CW2 * CC * CG)).mono
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_mul]
  have hw2_u := hW2_bd ((2 * eta : ℝ) + (u : ℂ) * Complex.I) (by simp) (by simp)
  have him_z : ((2 * eta : ℝ) + (u : ℂ) * Complex.I).im = u := by simp
  rw [him_z] at hw2_u
  have hC_u := hC_bd ((2 * eta : ℝ) + (u : ℂ) * Complex.I) (by simp)
  rw [him_z] at hC_u
  have hG_u := hG_bd (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))
    (by simp [eta_def]; norm_num) (by simp [eta_def]; norm_num)
  have him_1mz : |(1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I)).im| = |u| := by simp
  rw [him_1mz] at hG_u
  have hG_u' : ‖weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))‖ ≤ CG :=
    hG_u.trans (mul_le_of_le_one_right hCG.le
      (inv_le_one_of_one_le₀ (by linarith [abs_nonneg u])))
  have hsq : (1 + u ^ 2) * (1 + |u|) ^ (-(As + 2)) * (1 + |u|) ^ As ≤ 2 := by
    have hu1 : 0 < 1 + |u| := by linarith [abs_nonneg u]
    have hexp : (1 + |u|) ^ (-(As + 2)) * (1 + |u|) ^ As = (1 + |u|) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hu1]; congr 1; ring
    rw [mul_assoc, hexp, Real.rpow_neg hu1.le, Real.rpow_two, ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg u, sq_abs u]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc ‖mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I)‖ *
        ‖ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I)‖ *
        ‖weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))‖ * (1 + u ^ 2)
      ≤ (CW2 * (1 + |u|) ^ (-(As + 2))) * (CC * (1 + |u|) ^ As) * CG * (1 + u ^ 2) := by gcongr
    _ = CW2 * CC * CG * ((1 + u ^ 2) * (1 + |u|) ^ (-(As + 2)) * (1 + |u|) ^ As) := by ring
    _ ≤ CW2 * CC * CG * 2 := by gcongr
    _ = 2 * CW2 * CC * CG := by ring

lemma main_term_one_eval {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h)
    {x : ℝ} (hx : 2 ≤ x) :
    let T : ℝ := 2 * Real.pi * x
    ((T : ℂ) * weightMellinG g 1) * (1 / (2 * (Real.pi : ℂ)) ^ 2) *
      ∫ y₁ : ℝ, ∫ y₂ : ℝ,
        (x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
        vonMangoldtSqDirichletSeries (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
          ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) =
      (((T / 2 : ℝ) : ℂ) * fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0) *
        ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
          ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) := by
  intro T
  have hx_pos : 0 < x := by linarith
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  rw [weightMellinG_one_eq_half_fourier_zero hg]
  have hD_norm_sum : Summable (fun n : ℕ ↦ Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta)) := by
    have h0 := (summable_vonMangoldt_sq_div_one_add ((2 * eta : ℝ) : ℂ)
      (by simp [eta_def])).norm
    refine h0.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [eta_def]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp [eta_def]
  obtain ⟨C₁, hC₁, hdec₁⟩ := mellinTransform_smoothCompact_rpow_decay hh hW eta eta 2
  let M_W : ℝ := (2 * C₁) * x ^ eta
  have hm_int : Integrable (fun y : ℝ ↦ M_W * (1 + y ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul M_W
  have hW_y_bd : ∀ y : ℝ,
      ‖(x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      M_W * (1 + y ^ 2)⁻¹ := by
    intro y
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : ((eta : ℂ) + (y : ℂ) * Complex.I).re = eta := by simp
    have him : ((eta : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [hre]
    have h1 := hdec₁ ((eta : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp)
    rw [him] at h1
    have hsq : (1 + y ^ 2) * (1 + |y|) ^ (-2 : ℝ) ≤ 2 := by
      rw [Real.rpow_neg (by linarith [abs_nonneg y]), Real.rpow_two, ← div_eq_mul_inv,
        div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg y, sq_abs y]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc x ^ eta * ‖mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)‖ *
          (1 + y ^ 2)
        ≤ x ^ eta * (C₁ * (1 + |y|) ^ (-2 : ℝ)) * (1 + y ^ 2) := by gcongr
      _ = x ^ eta * C₁ * ((1 + y ^ 2) * (1 + |y|) ^ (-2 : ℝ)) := by ring
      _ ≤ x ^ eta * C₁ * 2 := by gcongr
      _ = M_W := by dsimp only [M_W]; ring
  let φ : ℝ → ℂ := fun y ↦
    (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
      mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)
  have hφ_cont : Continuous φ :=
    (Continuous.const_cpow (by fun_prop) (Or.inl hx_ne)).mul
      ((mellinTransform_smoothCompact_differentiable hh hW).continuous.comp (by fun_prop))
  have hφ_int : Integrable φ :=
    hm_int.mono hφ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; exact hW_y_bd y)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * φ p.2) := hφ_int.mul_prod hφ_int
  let S_n : ℕ → ℝ × ℝ → ℂ := fun n p ↦
    ((Λ n ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ (-1 - (((eta : ℂ) + (p.1 : ℂ) * Complex.I) +
      ((eta : ℂ) + (p.2 : ℂ) * Complex.I))) * (φ p.1 * φ p.2)
  have hS_meas : ∀ n : ℕ, AEStronglyMeasurable (S_n n) := by
    intro n; dsimp only [S_n]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [ArithmeticFunction.map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, ofReal_zero, zero_mul]
      exact aestronglyMeasurable_const
    · have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hcont_c : Continuous fun p : ℝ × ℝ ↦
          ((Λ n ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ (-1 - (((eta : ℂ) + (p.1 : ℂ) * Complex.I) +
            ((eta : ℂ) + (p.2 : ℂ) * Complex.I))) :=
        continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn_ne))
      exact (hcont_c.mul
        (hφ_cont.comp continuous_fst |>.mul (hφ_cont.comp continuous_snd))).aestronglyMeasurable
  have hS_norm_bd : ∀ n : ℕ, ∀ᵐ p : ℝ × ℝ,
      ‖S_n n p‖ ≤ Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta) * ‖φ p.1 * φ p.2‖ := by
    intro n; refine Filter.Eventually.of_forall fun p ↦ ?_; dsimp only [S_n]; rw [norm_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [eta_def]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      have hre : (-1 - (((eta : ℂ) + (p.1 : ℂ) * Complex.I) +
          ((eta : ℂ) + (p.2 : ℂ) * Complex.I))).re = -1 - 2 * eta := by
        simp only [sub_re, neg_re, one_re, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]; ring
      rw [hre]
  have hS_sum_int : Summable (fun n : ℕ ↦ ∫ p : ℝ × ℝ, ‖S_n n p‖) := by
    have hmaj : Summable (fun n : ℕ ↦ (Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta)) *
        ∫ p : ℝ × ℝ, ‖φ p.1 * φ p.2‖) := hD_norm_sum.mul_right _
    refine hmaj.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hdom_norm : ∀ᵐ p : ℝ × ℝ,
        ‖‖S_n n p‖‖ ≤ ‖Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta) * ‖φ p.1 * φ p.2‖‖ := by
      filter_upwards [hS_norm_bd n] with p hp
      rw [norm_norm, Real.norm_of_nonneg (by positivity)]
      exact hp
    have hS_norm_int : Integrable (fun p : ℝ × ℝ ↦ ‖S_n n p‖) :=
      (hprod_int.norm.const_mul _).mono (hS_meas n).norm hdom_norm
    calc ∫ p : ℝ × ℝ, ‖S_n n p‖
        ≤ ∫ p : ℝ × ℝ, Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta) * ‖φ p.1 * φ p.2‖ :=
          integral_mono_ae hS_norm_int (hprod_int.norm.const_mul _) (hS_norm_bd n)
      _ = Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta) * ∫ p : ℝ × ℝ, ‖φ p.1 * φ p.2‖ :=
          integral_const_mul _ _
  have hS_int : ∀ n : ℕ, Integrable (S_n n) := fun n ↦ by
    refine (hprod_int.norm.const_mul (Λ n ^ 2 * (n : ℝ) ^ (-1 - 2 * eta))).mono (hS_meas n) ?_
    filter_upwards [hS_norm_bd n] with p hp
    rw [Real.norm_of_nonneg (by positivity)]; exact hp
  have hfubini := (MeasureTheory.integral_tsum_of_summable_integral_norm hS_int hS_sum_int).symm
  have hinner_eq : (∫ y₁ : ℝ, ∫ y₂ : ℝ,
        (x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
        vonMangoldtSqDirichletSeries (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
          ((eta : ℂ) + (y₂ : ℂ) * Complex.I))) =
      ∫ p : ℝ × ℝ, ∑' n : ℕ, S_n n p := by
    have hprod_sum : (fun p : ℝ × ℝ ↦ ∑' n : ℕ, S_n n p) = fun p : ℝ × ℝ ↦
        (x : ℂ) ^ (((eta : ℂ) + (p.1 : ℂ) * Complex.I) + ((eta : ℂ) + (p.2 : ℂ) * Complex.I)) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.2 : ℂ) * Complex.I) *
        vonMangoldtSqDirichletSeries (((eta : ℂ) + (p.1 : ℂ) * Complex.I) +
          ((eta : ℂ) + (p.2 : ℂ) * Complex.I)) := by
      ext p
      rw [vonMangoldtSqDirichletSeries_def]
      have hterm_eq : ∀ n : ℕ, S_n n p =
          ((Λ n : ℂ) ^ 2) * (n : ℂ) ^ (-1 - (((eta : ℂ) + (p.1 : ℂ) * Complex.I) +
            ((eta : ℂ) + (p.2 : ℂ) * Complex.I))) *
          ((x : ℂ) ^ (((eta : ℂ) + (p.1 : ℂ) * Complex.I) + ((eta : ℂ) + (p.2 : ℂ) * Complex.I)) *
            mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I) *
            mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.2 : ℂ) * Complex.I)) := by
        intro n; dsimp only [S_n, φ]
        have hcp : (x : ℂ) ^ (((eta : ℂ) + (p.1 : ℂ) * Complex.I) +
            ((eta : ℂ) + (p.2 : ℂ) * Complex.I)) =
            (x : ℂ) ^ ((eta : ℂ) + (p.1 : ℂ) * Complex.I) *
            (x : ℂ) ^ ((eta : ℂ) + (p.2 : ℂ) * Complex.I) :=
          Complex.cpow_add _ _ hx_ne
        rw [hcp]; push_cast; ring
      simp_rw [hterm_eq]; rw [tsum_mul_right, mul_comm]
    rw [hprod_sum]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦
        (x : ℂ) ^ (((eta : ℂ) + (p.1 : ℂ) * Complex.I) + ((eta : ℂ) + (p.2 : ℂ) * Complex.I)) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.2 : ℂ) * Complex.I) *
        vonMangoldtSqDirichletSeries (((eta : ℂ) + (p.1 : ℂ) * Complex.I) +
          ((eta : ℂ) + (p.2 : ℂ) * Complex.I))) := by
      obtain ⟨C_D, hC_D, hD_bd⟩ := norm_vonMangoldtSqDirichletSeries_le_const
      have hcont_prod : Continuous (fun p : ℝ × ℝ ↦
          (x : ℂ) ^ (((eta : ℂ) + (p.1 : ℂ) * Complex.I) + ((eta : ℂ) + (p.2 : ℂ) * Complex.I)) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.2 : ℂ) * Complex.I) *
          vonMangoldtSqDirichletSeries (((eta : ℂ) + (p.1 : ℂ) * Complex.I) +
            ((eta : ℂ) + (p.2 : ℂ) * Complex.I))) := by
        have hD_cont : Continuous (fun p : ℝ × ℝ ↦
            vonMangoldtSqDirichletSeries (((eta : ℂ) + (p.1 : ℂ) * Complex.I) +
              ((eta : ℂ) + (p.2 : ℂ) * Complex.I))) :=
          continuousOn_vonMangoldtSqDirichletSeries.comp_continuous (by fun_prop) fun p ↦
            show (2 * eta : ℝ) ≤ (((eta : ℂ) + (p.1 : ℂ) * Complex.I) +
              ((eta : ℂ) + (p.2 : ℂ) * Complex.I)).re by
              simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]; linarith
        have hW_diff := mellinTransform_smoothCompact_differentiable hh hW
        exact (((Continuous.const_cpow (by fun_prop) (Or.inl hx_ne)).mul
          (hW_diff.continuous.comp (by fun_prop))).mul
          (hW_diff.continuous.comp (by fun_prop))).mul hD_cont
      refine (hprod_int.norm.const_mul C_D).mono hcont_prod.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hC_D.le (norm_nonneg _)), norm_mul]
      have heq_φ :
          (x : ℂ) ^ (((eta : ℂ) + (p.1 : ℂ) * Complex.I) + ((eta : ℂ) + (p.2 : ℂ) * Complex.I)) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.2 : ℂ) * Complex.I) =
          φ p.1 * φ p.2 := by
        dsimp only [φ]; rw [Complex.cpow_add _ _ hx_ne]; ring
      rw [heq_φ]
      have hD_p := hD_bd (((eta : ℂ) + (p.1 : ℂ) * Complex.I) + ((eta : ℂ) + (p.2 : ℂ) * Complex.I))
        (by simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]; ring)
      calc ‖φ p.1 * φ p.2‖ * ‖vonMangoldtSqDirichletSeries _‖
          ≤ ‖φ p.1 * φ p.2‖ * C_D := mul_le_mul_of_nonneg_left hD_p (norm_nonneg _)
        _ = C_D * ‖φ p.1 * φ p.2‖ := mul_comm _ _
    have hint_prod' : Integrable (fun p : ℝ × ℝ ↦
        (x : ℂ) ^ (((eta : ℂ) + (p.1 : ℂ) * Complex.I) + ((eta : ℂ) + (p.2 : ℂ) * Complex.I)) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.2 : ℂ) * Complex.I) *
        vonMangoldtSqDirichletSeries (((eta : ℂ) + (p.1 : ℂ) * Complex.I) +
          ((eta : ℂ) + (p.2 : ℂ) * Complex.I))) (volume.prod volume) := by
      simpa [← Measure.volume_eq_prod] using hint_prod
    exact (MeasureTheory.integral_prod _ hint_prod').symm
  rw [hinner_eq, hfubini]
  have hterm_eval : ∀ n : ℕ,
      (1 / (2 * (Real.pi : ℂ)) ^ 2) * ∫ p : ℝ × ℝ, S_n n p =
        if 1 ≤ n ∧ n ≤ Nat.floor (2 * x) then
          ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ)
        else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [S_n]
    · have hn_pos_nat : 1 ≤ n := Nat.pos_of_ne_zero hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      let ψ : ℝ → ℂ := fun y ↦ (n : ℂ) ^ (-((eta : ℂ) + (y : ℂ) * Complex.I)) * φ y
      have hψ_int : Integrable ψ := by
        refine (hφ_int.norm.const_mul ((n : ℝ) ^ (-eta))).mono ?_
          (Filter.Eventually.of_forall fun y ↦ ?_)
        · exact (Continuous.const_cpow (by fun_prop) (Or.inl hn_ne) |>.mul
            hφ_cont).aestronglyMeasurable
        · dsimp only [ψ]
          rw [norm_mul, Real.norm_of_nonneg (by positivity),
            show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re, add_re, ofReal_re, mul_re, I_re,
            mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      have hSn_prod : (fun p : ℝ × ℝ ↦ S_n n p) = fun p : ℝ × ℝ ↦
          (((Λ n ^ 2 / (n : ℝ) : ℝ) : ℂ)) * (ψ p.1 * ψ p.2) := by
        ext p; dsimp only [S_n, ψ, φ]
        have hcp : (n : ℂ) ^ (-1 - (((eta : ℂ) + (p.1 : ℂ) * Complex.I) +
            ((eta : ℂ) + (p.2 : ℂ) * Complex.I))) =
            (n : ℂ) ^ (-1 : ℂ) * (n : ℂ) ^ (-((eta : ℂ) + (p.1 : ℂ) * Complex.I)) *
              (n : ℂ) ^ (-((eta : ℂ) + (p.2 : ℂ) * Complex.I)) := by
          rw [← Complex.cpow_add _ _ hn_ne, ← Complex.cpow_add _ _ hn_ne]
          congr 1; ring
        rw [hcp, Complex.cpow_neg_one, Complex.ofReal_div, Complex.ofReal_pow,
          Complex.ofReal_natCast, div_eq_mul_inv]
        ring
      rw [hSn_prod, integral_const_mul, Measure.volume_eq_prod ℝ ℝ,
        MeasureTheory.integral_prod_mul (f := ψ) (g := ψ)]
      have hψ_eval : (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, ψ y = (W ((n : ℝ) / x) : ℂ) := by
        have h_inv := mellinTransform_smoothCompact_inversion hh hW eta ((n : ℝ) / x)
          (div_pos hn_pos hx_pos)
        rw [← h_inv]; congr 1; congr 1 with y; dsimp only [ψ, φ]
        have hdiv_pow : ((n : ℂ) / (x : ℂ)) ^ (-((eta : ℂ) + (y : ℂ) * Complex.I)) =
            (n : ℂ) ^ (-((eta : ℂ) + (y : ℂ) * Complex.I)) *
            (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) := by
          rw [← Complex.ofReal_natCast,
            cpow_div_of_pos hn_pos hx_pos (-((eta : ℂ) + (y : ℂ) * Complex.I))]
          simp
        push_cast at hdiv_pow ⊢
        rw [hdiv_pow]; ring
      have hprod_eval : (1 / (2 * (Real.pi : ℂ)) ^ 2) *
          ((((Λ n ^ 2 / (n : ℝ) : ℝ) : ℂ)) * ((∫ y : ℝ, ψ y) * ∫ y : ℝ, ψ y)) =
          ((Λ n ^ 2 / (n : ℝ) : ℝ) : ℂ) *
            (((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, ψ y) *
             ((1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ, ψ y)) := by ring
      rw [hprod_eval, hψ_eval]
      split_ifs with hmem
      · push_cast; ring
      · have hgt : Nat.floor (2 * x) < n := by omega
        have hgt_r : 2 * x < (n : ℝ) := (Nat.lt_of_floor_lt hgt)
        have hW0 : W ((n : ℝ) / x) = 0 := by
          by_contra hne
          have hioo := hW.2.2 (subset_tsupport W (Function.mem_support.mpr hne))
          have hkappa2 : kappa h < 2 := by
            rw [kappa_def]
            have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
            have : 1 / (25 * (h : ℝ)) ≤ 1 / 25 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          have hlt2 : (n : ℝ) / x < 2 := hioo.2.trans hkappa2
          have hlt2' : (n : ℝ) < 2 * x := (div_lt_iff₀ hx_pos).mp hlt2
          linarith
        simp [hW0]
  have hsum_term : (1 / (2 * (Real.pi : ℂ)) ^ 2) * ∑' n : ℕ, ∫ p : ℝ × ℝ, S_n n p =
      ∑' n : ℕ, (1 / (2 * (Real.pi : ℂ)) ^ 2) * ∫ p : ℝ × ℝ, S_n n p := by
    rw [← tsum_mul_left]
  have htsum_eq_fin :
      (∑' n : ℕ, if 1 ≤ n ∧ n ≤ Nat.floor (2 * x) then
        ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) else 0) =
      ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
        ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (Nat.floor (2 * x)))]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn; simp [hn]
    · intro n hn; rw [Finset.mem_Icc] at hn; simp [hn]
  calc ((T : ℂ) * ((1 / 2 : ℂ) * fourierTransform (fun u ↦ (g u : ℂ)) 0)) *
        (1 / (2 * (Real.pi : ℂ)) ^ 2) * ∑' n : ℕ, ∫ p : ℝ × ℝ, S_n n p
      = ((T : ℂ) * ((1 / 2 : ℂ) * fourierTransform (fun u ↦ (g u : ℂ)) 0)) *
          ((1 / (2 * (Real.pi : ℂ)) ^ 2) * ∑' n : ℕ, ∫ p : ℝ × ℝ, S_n n p) := by ring
    _ = ((T : ℂ) * ((1 / 2 : ℂ) * fourierTransform (fun u ↦ (g u : ℂ)) 0)) *
          ∑' n : ℕ, (1 / (2 * (Real.pi : ℂ)) ^ 2) * ∫ p : ℝ × ℝ, S_n n p := by
          rw [hsum_term]
    _ = ((T : ℂ) * ((1 / 2 : ℂ) * fourierTransform (fun u ↦ (g u : ℂ)) 0)) *
          ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
            ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) := by
          simp_rw [hterm_eval, htsum_eq_fin]
    _ = (((T / 2 : ℝ) : ℂ) * fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0) *
          ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
            ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) := by
          push_cast; ring

lemma main_term_two_eval {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h)
    {x : ℝ} (hx : 2 ≤ x) :
    let T : ℝ := 2 * Real.pi * x
    (T : ℂ) * (1 / (2 * (Real.pi : ℂ)) ^ 2) *
      ∫ y₁ : ℝ, ∫ y₂ : ℝ,
        (x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
        ((2 * (Real.pi : ℂ) / (T : ℂ)) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
          ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
          ratiosConstantFactor (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
            ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
          weightMellinG g (1 - (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
            ((eta : ℂ) + (y₂ : ℂ) * Complex.I)))) =
      ((T : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ u : ℝ,
          mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
          ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
          weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I)) := by
  intro T
  have hx_pos : 0 < x := by linarith
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hpi_ne
  have hx_cancel : ∀ z : ℂ, (x : ℂ) ^ z * (2 * (Real.pi : ℂ) / (T : ℂ)) ^ z = 1 := by
    intro z
    have hdiv : (2 * (Real.pi : ℂ) / (T : ℂ)) = (1 : ℂ) / (x : ℂ) := by
      dsimp only [T]; push_cast; field_simp [hpi_ne, Complex.ofReal_ne_zero.mpr hx_pos.ne']
    rw [hdiv, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, cpow_div_of_pos zero_lt_one hx_pos]
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
      add_neg_cancel, Complex.cpow_zero]
  have hsimp : ∀ y₁ y₂ : ℝ,
        (x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
        ((2 * (Real.pi : ℂ) / (T : ℂ)) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
          ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
          ratiosConstantFactor (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
            ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
          weightMellinG g (1 - (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
            ((eta : ℂ) + (y₂ : ℂ) * Complex.I)))) =
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
        ratiosConstantFactor (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
          ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
        weightMellinG g (1 - (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
          ((eta : ℂ) + (y₂ : ℂ) * Complex.I))) := by
    intro y₁ y₂
    have h1 := hx_cancel (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I))
    calc _ = ((x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
            (2 * (Real.pi : ℂ) / (T : ℂ)) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
              ((eta : ℂ) + (y₂ : ℂ) * Complex.I))) *
            (mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
              mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
              ratiosConstantFactor (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
                ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
              weightMellinG g (1 - (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
                ((eta : ℂ) + (y₂ : ℂ) * Complex.I)))) := by ring
      _ = _ := by rw [h1, one_mul]
  have hcongr_dbl : (∫ y₁ : ℝ, ∫ y₂ : ℝ,
        (x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
        ((2 * (Real.pi : ℂ) / (T : ℂ)) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
          ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
          ratiosConstantFactor (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
            ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
          weightMellinG g (1 - (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
            ((eta : ℂ) + (y₂ : ℂ) * Complex.I))))) =
      ∫ y₁ : ℝ, ∫ y₂ : ℝ,
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
        ratiosConstantFactor (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
          ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
        weightMellinG g (1 - (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
          ((eta : ℂ) + (y₂ : ℂ) * Complex.I))) := by
    congr 1 with y₁; congr 1 with y₂; exact hsimp y₁ y₂
  rw [hcongr_dbl]
  let F : ℝ × ℝ → ℂ := fun p ↦
    mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I) *
    mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.2 - p.1 : ℝ) * Complex.I) *
    ratiosConstantFactor ((2 * eta : ℝ) + (p.2 : ℂ) * Complex.I) *
    weightMellinG g (1 - ((2 * eta : ℝ) + (p.2 : ℂ) * Complex.I))
  obtain ⟨CC, As, hCC, hAs, hC_bd⟩ := norm_ratiosConstantFactor_le
  obtain ⟨CG, hCG, hG_bd⟩ := norm_weightMellinG_le_inv hg (a := 7 / 8) (b := 7 / 8) (by norm_num)
  obtain ⟨CW1, hCW1, hW_bd1⟩ := mellinTransform_smoothCompact_rpow_decay hh hW eta eta (As + 2)
  obtain ⟨CW2, hCW2, hW_bd2⟩ := mellinTransform_smoothCompact_rpow_decay hh hW eta eta (As + 2)
  have hW_diff := mellinTransform_smoothCompact_differentiable hh hW
  have hF_cont : Continuous F := by
    dsimp only [F]
    have h1 : Continuous fun p : ℝ × ℝ ↦
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I) :=
      hW_diff.continuous.comp (by fun_prop)
    have h2 : Continuous fun p : ℝ × ℝ ↦
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.2 - p.1 : ℝ) * Complex.I) :=
      hW_diff.continuous.comp (by fun_prop)
    have h3 : Continuous fun p : ℝ × ℝ ↦
        ratiosConstantFactor ((2 * eta : ℝ) + (p.2 : ℂ) * Complex.I) :=
      continuousOn_ratiosConstantFactor.comp_continuous (by fun_prop) fun p ↦ by simp
    have h4 : Continuous fun p : ℝ × ℝ ↦
        weightMellinG g (1 - ((2 * eta : ℝ) + (p.2 : ℂ) * Complex.I)) :=
      (weightMellinG_continuousOn_strip hg (a := 7 / 8) (b := 7 / 8) (by norm_num)).comp_continuous
        (by fun_prop) fun p ↦ by simp [eta_def]; norm_num
    exact ((h1.mul h2).mul h3).mul h4
  have hF_int : Integrable F := by
    let M₁ : ℝ := 2 * CW1
    let M₂ : ℝ := 2 ^ As * 2 * CW2 * CC * CG
    have hint_g1 : Integrable (fun y : ℝ ↦ M₁ * (1 + y ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul M₁
    have hint_g2 : Integrable (fun v : ℝ ↦ M₂ * (1 + v ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul M₂
    let K : ℝ × ℝ → ℝ := fun p ↦
      (M₁ * (1 + p.1 ^ 2)⁻¹) * (M₂ * (1 + (p.2 - p.1) ^ 2)⁻¹)
    have hK_int : Integrable K := by
      have hK_cont : Continuous K := by
        dsimp only [K]
        refine Continuous.mul
          (continuous_const.mul ((continuous_const.add (continuous_fst.pow 2)).inv₀
            fun p ↦ by dsimp; positivity))
          (continuous_const.mul ((continuous_const.add
            ((continuous_snd.sub continuous_fst).pow 2)).inv₀ fun p ↦ by dsimp; positivity))
      have hK_prod : Integrable K (volume.prod volume) := by
        rw [MeasureTheory.integrable_prod_iff hK_cont.aestronglyMeasurable]
        refine ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
        · exact ((hint_g2.comp_sub_right y).const_mul (M₁ * (1 + y ^ 2)⁻¹)).congr
            (Filter.Eventually.of_forall fun _ ↦ rfl)
        · have heval : (fun y : ℝ ↦ ∫ u : ℝ, ‖K (y, u)‖) = fun y : ℝ ↦
              (M₁ * (1 + y ^ 2)⁻¹) * ∫ v : ℝ, M₂ * (1 + v ^ 2)⁻¹ := by
            ext y
            have hnn : ∀ u : ℝ, ‖K (y, u)‖ = (M₁ * (1 + y ^ 2)⁻¹ * M₂) * (1 + (u - y) ^ 2)⁻¹ :=
              fun u ↦ by rw [Real.norm_of_nonneg (by positivity)]; dsimp only [K]; ring
            simp_rw [hnn, MeasureTheory.integral_const_mul]
            rw [MeasureTheory.integral_sub_right_eq_self (G := ℝ) (E := ℝ) (μ := volume)
              (fun v : ℝ ↦ (1 + v ^ 2)⁻¹) y]
            ring
          change Integrable (fun y : ℝ ↦ ∫ u : ℝ, ‖K (y, u)‖)
          rw [heval]
          exact hint_g1.mul_const _
      simpa [Measure.volume_eq_prod] using hK_prod
    refine hK_int.mono hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    have hK_nn : 0 ≤ K p := mul_nonneg (by positivity) (by positivity)
    rw [Real.norm_of_nonneg hK_nn]
    dsimp only [F, K]
    rw [norm_mul, norm_mul, norm_mul]
    have hw1_bd := hW_bd1 ((eta : ℂ) + (p.1 : ℂ) * Complex.I) (by simp) (by simp)
    have him1 : ((eta : ℂ) + (p.1 : ℂ) * Complex.I).im = p.1 := by simp
    rw [him1] at hw1_bd
    have hw2_bd := hW_bd2 ((eta : ℂ) + (p.2 - p.1 : ℝ) * Complex.I) (by simp) (by simp)
    have him2 : ((eta : ℂ) + (p.2 - p.1 : ℝ) * Complex.I).im = p.2 - p.1 := by simp
    rw [him2] at hw2_bd
    have hC_bd' := hC_bd ((2 * eta : ℝ) + (p.2 : ℂ) * Complex.I) (by simp)
    have himC : ((2 * eta : ℝ) + (p.2 : ℂ) * Complex.I).im = p.2 := by simp
    rw [himC] at hC_bd'
    have hG_bd' := hG_bd (1 - ((2 * eta : ℝ) + (p.2 : ℂ) * Complex.I))
      (by simp [eta_def]; norm_num) (by simp [eta_def]; norm_num)
    have himG : |(1 - ((2 * eta : ℝ) + (p.2 : ℂ) * Complex.I)).im| = |p.2| := by simp
    rw [himG] at hG_bd'
    have hG_le : ‖weightMellinG g (1 - ((2 * eta : ℝ) + (p.2 : ℂ) * Complex.I))‖ ≤ CG :=
      hG_bd'.trans (mul_le_of_le_one_right hCG.le
        (inv_le_one_of_one_le₀ (by linarith [abs_nonneg p.2])))
    have hpow_tri : (1 + |p.2|) ^ As ≤ 2 ^ As * (1 + |p.1|) ^ As * (1 + |p.2 - p.1|) ^ As := by
      have h1 : 1 + |p.2| ≤ 2 * (1 + |p.1|) * (1 + |p.2 - p.1|) := by
        have htri : |p.2| ≤ |p.1| + |p.2 - p.1| := by
          calc |p.2| = |p.1 + (p.2 - p.1)| := by ring_nf
            _ ≤ |p.1| + |p.2 - p.1| := abs_add_le _ _
        nlinarith [abs_nonneg p.1, abs_nonneg (p.2 - p.1)]
      calc (1 + |p.2|) ^ As ≤ (2 * (1 + |p.1|) * (1 + |p.2 - p.1|)) ^ As :=
            Real.rpow_le_rpow (by positivity) h1 hAs
        _ = (2 * (1 + |p.1|)) ^ As * (1 + |p.2 - p.1|) ^ As :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = 2 ^ As * (1 + |p.1|) ^ As * (1 + |p.2 - p.1|) ^ As := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
    have h_inv_sq : ∀ t : ℝ, (1 + |t|) ^ (-(As + 2)) * (1 + |t|) ^ As ≤ 2 * (1 + t ^ 2)⁻¹ := by
      intro t
      have ht1 : 0 < 1 + |t| := by linarith [abs_nonneg t]
      rw [← Real.rpow_add ht1, show -(As + 2) + As = -2 by ring, Real.rpow_neg ht1.le,
        Real.rpow_two, ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [abs_nonneg t, sq_abs t]
    have hterm1 : CW1 * ((1 + |p.1|) ^ (-(As + 2)) * (1 + |p.1|) ^ As) ≤ M₁ * (1 + p.1 ^ 2)⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_left (h_inv_sq p.1) hCW1.le
      calc CW1 * ((1 + |p.1|) ^ (-(As + 2)) * (1 + |p.1|) ^ As)
          ≤ CW1 * (2 * (1 + p.1 ^ 2)⁻¹) := h1
        _ = M₁ * (1 + p.1 ^ 2)⁻¹ := by dsimp only [M₁]; ring
    have hterm2 : 2 ^ As * CW2 * CC * CG *
        ((1 + |p.2 - p.1|) ^ (-(As + 2)) * (1 + |p.2 - p.1|) ^ As) ≤
        M₂ * (1 + (p.2 - p.1) ^ 2)⁻¹ := by
      have h2 := mul_le_mul_of_nonneg_left (h_inv_sq (p.2 - p.1)) (by positivity :
        0 ≤ 2 ^ As * CW2 * CC * CG)
      calc 2 ^ As * CW2 * CC * CG *
            ((1 + |p.2 - p.1|) ^ (-(As + 2)) * (1 + |p.2 - p.1|) ^ As)
          ≤ 2 ^ As * CW2 * CC * CG * (2 * (1 + (p.2 - p.1) ^ 2)⁻¹) := h2
        _ = M₂ * (1 + (p.2 - p.1) ^ 2)⁻¹ := by dsimp only [M₂]; ring
    calc ‖mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.1 : ℂ) * Complex.I)‖ *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (p.2 - p.1 : ℝ) * Complex.I)‖ *
          ‖ratiosConstantFactor ((2 * eta : ℝ) + (p.2 : ℂ) * Complex.I)‖ *
          ‖weightMellinG g (1 - ((2 * eta : ℝ) + (p.2 : ℂ) * Complex.I))‖
        ≤ (CW1 * (1 + |p.1|) ^ (-(As + 2))) * (CW2 * (1 + |p.2 - p.1|) ^ (-(As + 2))) *
            (CC * (1 + |p.2|) ^ As) * CG := by gcongr
      _ ≤ (CW1 * (1 + |p.1|) ^ (-(As + 2))) * (CW2 * (1 + |p.2 - p.1|) ^ (-(As + 2))) *
            (CC * (2 ^ As * (1 + |p.1|) ^ As * (1 + |p.2 - p.1|) ^ As)) * CG := by gcongr
      _ = (CW1 * ((1 + |p.1|) ^ (-(As + 2)) * (1 + |p.1|) ^ As)) *
            (2 ^ As * CW2 * CC * CG *
              ((1 + |p.2 - p.1|) ^ (-(As + 2)) * (1 + |p.2 - p.1|) ^ As)) := by ring
      _ ≤ (M₁ * (1 + p.1 ^ 2)⁻¹) * (M₂ * (1 + (p.2 - p.1) ^ 2)⁻¹) :=
            mul_le_mul hterm1 hterm2 (by positivity) (by positivity)
  have houter : ∀ y₁ : ℝ, (∫ y₂ : ℝ,
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
        ratiosConstantFactor (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
          ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
        weightMellinG g (1 - (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
          ((eta : ℂ) + (y₂ : ℂ) * Complex.I)))) =
      ∫ u : ℝ, F (y₁, u) := by
    intro y₁
    rw [← MeasureTheory.integral_add_right_eq_self (fun u : ℝ ↦ F (y₁, u)) y₁]
    congr 1 with y₂
    dsimp only [F]
    have harg : ((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I) =
        ((2 * eta : ℝ) : ℂ) + ((y₂ + y₁ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hsub : (y₂ + y₁ : ℝ) - y₁ = y₂ := by ring
    rw [harg, hsub]
  simp_rw [houter]
  have hF_int_prod : Integrable F (volume.prod volume) := by
    simpa [← Measure.volume_eq_prod] using hF_int
  rw [MeasureTheory.integral_integral_swap hF_int_prod]
  have hinner_conv : (fun u : ℝ ↦ ∫ y₁ : ℝ, F (y₁, u)) = fun u : ℝ ↦
      (2 * (Real.pi : ℂ)) *
        (mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
         ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
         weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))) := by
    ext u
    have heq_f : (fun y₁ : ℝ ↦ F (y₁, u)) = fun y₁ : ℝ ↦
        (mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
          mellinTransform (fun v ↦ (W v : ℂ))
            ((((2 * eta : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
              ((eta : ℂ) + (y₁ : ℂ) * Complex.I))) *
        (ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
          weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))) := by
      ext y₁; dsimp only [F]
      have hzsub : ((((2 * eta : ℝ) : ℂ) + (u : ℂ) * Complex.I) -
          ((eta : ℂ) + (y₁ : ℂ) * Complex.I)) =
          (eta : ℂ) + ((u - y₁ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hzsub]; ring
    rw [heq_f, MeasureTheory.integral_mul_const]
    have hconv := mellinTransform_sq_eq_vertical_conv hh hW
      (z := ((2 * eta : ℝ) : ℂ) + (u : ℂ) * Complex.I) (by simp)
    have hconv' : ∫ y₁ : ℝ,
        mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        mellinTransform (fun v ↦ (W v : ℂ))
          ((((2 * eta : ℝ) : ℂ) + (u : ℂ) * Complex.I) - ((eta : ℂ) + (y₁ : ℂ) * Complex.I)) =
        (2 * (Real.pi : ℂ)) *
          mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) := by
      have harg_eq : ∀ y₁ : ℝ,
          mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
          mellinTransform (fun v ↦ (W v : ℂ))
            ((((2 * eta : ℝ) : ℂ) + (u : ℂ) * Complex.I) - ((eta : ℂ) + (y₁ : ℂ) * Complex.I)) =
          mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
          mellinTransform (fun v ↦ (W v : ℂ))
            ((2 * (eta : ℂ) + (u : ℂ) * Complex.I) - ((eta : ℂ) + (y₁ : ℂ) * Complex.I)) := by
        intro y₁; simp [Complex.ofReal_mul]
      simp_rw [harg_eq]
      have hconv_u := congrArg (fun w : ℂ ↦ (2 * (Real.pi : ℂ)) * w) hconv
      have hcancel : (2 * (Real.pi : ℂ)) * (1 / (2 * (Real.pi : ℂ)) *
          ∫ y : ℝ, mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) *
            mellinTransform (fun v ↦ (W v : ℂ))
              ((((2 * eta : ℝ) : ℂ) + (u : ℂ) * Complex.I) - ((eta : ℂ) + (y : ℂ) * Complex.I))) =
          ∫ y : ℝ, mellinTransform (fun v ↦ (W v : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) *
            mellinTransform (fun v ↦ (W v : ℂ))
              ((2 * (eta : ℂ) + (u : ℂ) * Complex.I) - ((eta : ℂ) + (y : ℂ) * Complex.I)) := by
        have hpi_cancel : (2 * (Real.pi : ℂ)) * (1 / (2 * (Real.pi : ℂ))) = 1 :=
          mul_one_div_cancel h2pi_ne
        rw [← mul_assoc, hpi_cancel, one_mul]
        congr 1 with y; simp [Complex.ofReal_mul]
      rw [← hcancel, ← hconv_u]
    rw [hconv']; ring
  rw [hinner_conv, MeasureTheory.integral_const_mul]
  have hpref : (T : ℂ) * (1 / (2 * (Real.pi : ℂ)) ^ 2) * (2 * (Real.pi : ℂ)) =
      (T : ℂ) / (2 * (Real.pi : ℂ)) := by
    field_simp [h2pi_ne]
  calc (T : ℂ) * (1 / (2 * (Real.pi : ℂ)) ^ 2) * ((2 * (Real.pi : ℂ)) *
        ∫ u : ℝ,
          mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
          ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
          weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I)))
      = ((T : ℂ) * (1 / (2 * (Real.pi : ℂ)) ^ 2) * (2 * (Real.pi : ℂ))) *
          ∫ u : ℝ,
            mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
            ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
            weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I)) := by ring
    _ = ((T : ℂ) / (2 * (Real.pi : ℂ))) *
          ∫ u : ℝ,
            mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
            ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
            weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I)) := by rw [hpref]

lemma continuous_contourRemainderQ {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν)
    {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {x : ℝ} (hx : 0 < x) : Continuous (contourRemainderQ W x) := by
  obtain ⟨C_log, hC_log, hlogd⟩ := exists_norm_logDeriv_riemannZeta_sigma0_le hrat
  obtain ⟨C_W4, hC_W4, hW_dec4⟩ := mellinTransform_smoothCompact_rpow_decay hh hW eta eta 4
  have hld_cont : ContinuousOn (logDeriv riemannZeta)
      {s : ℂ | 35 / 64 < s.re ∧ s.re < 37 / 64} := by
    refine (differentiableOn_riemannZeta.deriv isOpen_ne |>.mono fun s hs ↦ ?_).continuousOn.div
      (differentiableOn_riemannZeta.mono fun s hs ↦ ?_).continuousOn fun s hs ↦
        riemannZeta_ne_zero_of_ratios hrat (by linarith [hs.1] : (35 / 64 : ℝ) ≤ s.re)
          (by linarith [hs.2] : s.re ≤ 37 / 64)
    · intro h1; have hre := congrArg Complex.re h1; simp only [one_re] at hre; linarith [hs.2]
    · intro h1; have hre := congrArg Complex.re h1; simp only [one_re] at hre; linarith [hs.2]
  have hW_diff := mellinTransform_smoothCompact_differentiable hh hW
  let H : ℝ → ℝ → ℂ := fun t y ↦
    logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
      ((eta : ℂ) + (y : ℂ) * Complex.I)) *
    (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
    mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) * Complex.I
  have hcont_t : Continuous fun t : ℝ ↦ ∫ y : ℝ, H t y := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let B₀ : ℝ := C_log * (1 / Real.log 2) ^ 2 * (Real.log (2 + (|t₀| + 1))) ^ 2 *
      x ^ eta * (2 * C_W4)
    have hH_cont_y : ∀ y : ℝ, Continuous fun t : ℝ ↦ H t y := fun y ↦ by
      dsimp only [H]
      have h1 : Continuous fun t : ℝ ↦ logDeriv riemannZeta
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((eta : ℂ) + (y : ℂ) * Complex.I)) :=
        hld_cont.comp_continuous (by fun_prop) fun t ↦ by
          simp [eta_def]; constructor <;> norm_num
      exact ((h1.mul continuous_const).mul continuous_const).mul continuous_const
    have hH_meas : ∀ t : ℝ, AEStronglyMeasurable (H t) volume := fun t ↦ by
      have hcont_y : Continuous fun y : ℝ ↦ H t y := by
        dsimp only [H]
        exact (((hld_cont.comp_continuous (by fun_prop) fun y ↦ by
            simp [eta_def]; constructor <;> norm_num).mul
          (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))).mul
          (hW_diff.continuous.comp (by fun_prop))).mul continuous_const
      exact hcont_y.aestronglyMeasurable
    have hdom_ball : ∀ᶠ t in 𝓝 t₀, ∀ᵐ y : ℝ, ‖H t y‖ ≤ B₀ * (1 + y ^ 2)⁻¹ := by
      filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have ht_le : |t| ≤ |t₀| + 1 := by
        have := Metric.mem_ball.mp ht; rw [Real.dist_eq] at this
        linarith [abs_sub_abs_le_abs_sub t t₀]
      dsimp only [H]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre_eta : ((eta : ℂ) + (y : ℂ) * Complex.I).re = eta := by simp
      rw [hre_eta]
      have hw_eq : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((eta : ℂ) + (y : ℂ) * Complex.I) =
          (sigma0 : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I := by
        rw [sigma0_def]; push_cast; ring
      have hld := hlogd (t + y)
      have hld' : ‖logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
          ((eta : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C_log * (Real.log (2 + |t + y|)) ^ 2 := by
        rw [hw_eq]; exact hld
      have hlog_t : Real.log (2 + |t + y|) ≤ (1 / Real.log 2) * Real.log (2 + (|t₀| + 1)) *
          (1 + |y|) :=
        (log_two_add_abs_add_le_prep t y).trans (by
          have h1 : Real.log (2 + |t|) ≤ Real.log (2 + (|t₀| + 1)) :=
            Real.log_le_log (by positivity) (by linarith)
          have h2 : 0 ≤ (1 / Real.log 2) * (1 + |y|) := by positivity
          nlinarith)
      have hlog_sq := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (t + y)]))
        hlog_t 2
      have hmel := hW_dec4 ((eta : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp)
      have him_y : ((eta : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [him_y] at hmel
      have hy_comb : (1 + |y|) ^ 2 * (1 + |y|) ^ (-4 : ℝ) ≤ 2 * (1 + y ^ 2)⁻¹ := by
        have hy1 : 0 < 1 + |y| := by linarith [abs_nonneg y]
        rw [show (1 + |y|) ^ 2 = (1 + |y|) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hy1,
          show (2 : ℝ) + -4 = -2 by norm_num, Real.rpow_neg hy1.le, Real.rpow_two,
          ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [abs_nonneg y, sq_abs y]
      calc ‖logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
            ((eta : ℂ) + (y : ℂ) * Complex.I))‖ *
            x ^ eta * ‖mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (C_log * ((1 / Real.log 2) * Real.log (2 + (|t₀| + 1)) * (1 + |y|)) ^ 2) *
              x ^ eta * (C_W4 * (1 + |y|) ^ (-4 : ℝ)) := by
            refine mul_le_mul (mul_le_mul
              (hld'.trans (mul_le_mul_of_nonneg_left hlog_sq hC_log.le)) le_rfl
              (Real.rpow_nonneg hx.le _) (by positivity)) hmel (norm_nonneg _) (by positivity)
        _ = C_log * (1 / Real.log 2) ^ 2 * (Real.log (2 + (|t₀| + 1))) ^ 2 * x ^ eta * C_W4 *
              ((1 + |y|) ^ 2 * (1 + |y|) ^ (-4 : ℝ)) := by ring
        _ ≤ C_log * (1 / Real.log 2) ^ 2 * (Real.log (2 + (|t₀| + 1))) ^ 2 * x ^ eta * C_W4 *
              (2 * (1 + y ^ 2)⁻¹) := by gcongr
        _ = B₀ * (1 + y ^ 2)⁻¹ := by dsimp only [B₀]; ring
    exact MeasureTheory.continuousAt_of_dominated
      (Filter.Eventually.of_forall hH_meas) hdom_ball
      (integrable_inv_one_add_sq.const_mul B₀)
      (Filter.Eventually.of_forall fun y ↦ (hH_cont_y y).continuousAt)
  have hQ_eq : contourRemainderQ W x = fun t : ℝ ↦
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∫ y : ℝ, H t y := by
    ext t; exact contourRemainderQ_def W x t
  rw [hQ_eq]; exact continuous_const.mul hcont_t

lemma continuous_contourRemainderQTrunc {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν)
    {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {x K : ℝ} (hx : 0 < x) : Continuous (contourRemainderQTrunc W x K) := by
  obtain ⟨C_log, hC_log, hlogd⟩ := exists_norm_logDeriv_riemannZeta_sigma0_le hrat
  obtain ⟨C_W4, hC_W4, hW_dec4⟩ := mellinTransform_smoothCompact_rpow_decay hh hW eta eta 4
  have hld_cont : ContinuousOn (logDeriv riemannZeta)
      {s : ℂ | 35 / 64 < s.re ∧ s.re < 37 / 64} := by
    refine (differentiableOn_riemannZeta.deriv isOpen_ne |>.mono fun s hs ↦ ?_).continuousOn.div
      (differentiableOn_riemannZeta.mono fun s hs ↦ ?_).continuousOn fun s hs ↦
        riemannZeta_ne_zero_of_ratios hrat (by linarith [hs.1] : (35 / 64 : ℝ) ≤ s.re)
          (by linarith [hs.2] : s.re ≤ 37 / 64)
    · intro h1; have hre := congrArg Complex.re h1; simp only [one_re] at hre; linarith [hs.2]
    · intro h1; have hre := congrArg Complex.re h1; simp only [one_re] at hre; linarith [hs.2]
  have hW_diff := mellinTransform_smoothCompact_differentiable hh hW
  let H : ℝ → ℝ → ℂ := fun t y ↦
    logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
      ((eta : ℂ) + (y : ℂ) * Complex.I)) *
    (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
    mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)
  have hcont_t : Continuous fun t : ℝ ↦ ∫ y in Set.Icc (-K) K, H t y := by
    rw [continuous_iff_continuousAt]
    intro t₀
    let B₀ : ℝ := C_log * (1 / Real.log 2) ^ 2 * (Real.log (2 + (|t₀| + 1))) ^ 2 *
      x ^ eta * (2 * C_W4)
    have hH_meas : ∀ t : ℝ, AEStronglyMeasurable (H t) (volume.restrict (Set.Icc (-K) K)) := by
      intro t
      refine Continuous.aestronglyMeasurable ?_
      dsimp only [H]
      exact ((hld_cont.comp_continuous (by fun_prop) fun y ↦ by
          simp [eta_def]; constructor <;> norm_num).mul
        (Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))).mul
        (hW_diff.continuous.comp (by fun_prop))
    have hdom_ball : ∀ᶠ t in 𝓝 t₀,
        ∀ᵐ y ∂(volume.restrict (Set.Icc (-K) K)), ‖H t y‖ ≤ B₀ * (1 + y ^ 2)⁻¹ := by
      filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have ht_le : |t| ≤ |t₀| + 1 := by
        have := Metric.mem_ball.mp ht; rw [Real.dist_eq] at this
        linarith [abs_sub_abs_le_abs_sub t t₀]
      dsimp only [H]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre_eta : ((eta : ℂ) + (y : ℂ) * Complex.I).re = eta := by simp
      rw [hre_eta]
      have hw_eq : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((eta : ℂ) + (y : ℂ) * Complex.I) =
          (sigma0 : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I := by
        rw [sigma0_def]; push_cast; ring
      have hld := hlogd (t + y)
      have hld' : ‖logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
          ((eta : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C_log * (Real.log (2 + |t + y|)) ^ 2 := by
        rw [hw_eq]; exact hld
      have hlog_t : Real.log (2 + |t + y|) ≤ (1 / Real.log 2) * Real.log (2 + (|t₀| + 1)) *
          (1 + |y|) :=
        (log_two_add_abs_add_le_prep t y).trans (by
          have h1 : Real.log (2 + |t|) ≤ Real.log (2 + (|t₀| + 1)) :=
            Real.log_le_log (by positivity) (by linarith)
          have h2 : 0 ≤ (1 / Real.log 2) * (1 + |y|) := by positivity
          nlinarith)
      have hlog_sq := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (t + y)]))
        hlog_t 2
      have hmel := hW_dec4 ((eta : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp)
      have him_y : ((eta : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [him_y] at hmel
      have hy_comb : (1 + |y|) ^ 2 * (1 + |y|) ^ (-4 : ℝ) ≤ 2 * (1 + y ^ 2)⁻¹ := by
        have hy1 : 0 < 1 + |y| := by linarith [abs_nonneg y]
        rw [show (1 + |y|) ^ 2 = (1 + |y|) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hy1,
          show (2 : ℝ) + -4 = -2 by norm_num, Real.rpow_neg hy1.le, Real.rpow_two,
          ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [abs_nonneg y, sq_abs y]
      calc ‖logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
            ((eta : ℂ) + (y : ℂ) * Complex.I))‖ *
            x ^ eta * ‖mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ (C_log * ((1 / Real.log 2) * Real.log (2 + (|t₀| + 1)) * (1 + |y|)) ^ 2) *
              x ^ eta * (C_W4 * (1 + |y|) ^ (-4 : ℝ)) := by
            refine mul_le_mul (mul_le_mul
              (hld'.trans (mul_le_mul_of_nonneg_left hlog_sq hC_log.le)) le_rfl
              (Real.rpow_nonneg hx.le _) (by positivity)) hmel (norm_nonneg _) (by positivity)
        _ = C_log * (1 / Real.log 2) ^ 2 * (Real.log (2 + (|t₀| + 1))) ^ 2 * x ^ eta * C_W4 *
              ((1 + |y|) ^ 2 * (1 + |y|) ^ (-4 : ℝ)) := by ring
        _ ≤ C_log * (1 / Real.log 2) ^ 2 * (Real.log (2 + (|t₀| + 1))) ^ 2 * x ^ eta * C_W4 *
              (2 * (1 + y ^ 2)⁻¹) := by gcongr
        _ = B₀ * (1 + y ^ 2)⁻¹ := by dsimp only [B₀]; ring
    have hH_cont_y : ∀ y : ℝ, Continuous fun t : ℝ ↦ H t y := fun y ↦ by
      dsimp only [H]
      exact ((hld_cont.comp_continuous (by fun_prop) fun t ↦ by
          simp [eta_def]; constructor <;> norm_num).mul continuous_const).mul continuous_const
    exact MeasureTheory.continuousAt_of_dominated
      (Filter.Eventually.of_forall hH_meas) hdom_ball
      (integrable_inv_one_add_sq.const_mul B₀).integrableOn
      (Filter.Eventually.of_forall fun y ↦ (hH_cont_y y).continuousAt)
  have hQT_eq : contourRemainderQTrunc W x K = fun t : ℝ ↦
      -(1 / (2 * (Real.pi : ℂ))) * ∫ y in Set.Icc (-K) K, H t y := by
    ext t; rfl
  rw [hQT_eq]; exact continuous_const.mul hcont_t

lemma norm_dbl_tail_le {ν As_max C_W_tail : ℝ} (hν_lo : 0 < ν) (hAs_max_nn : 0 ≤ As_max)
    (hC_W_tail : 0 < C_W_tail) {x : ℝ} (hx : 2 ≤ x) (F : ℝ → ℝ → ℂ)
    (hF_joint : Integrable (Function.uncurry F))
    (hF_bd : ∀ y₁ y₂ : ℝ, ‖F y₁ y₂‖ ≤
      C_W_tail * (1 + |y₁|) ^ (-(As_max + (4 / ν + 4))) *
        (C_W_tail * (1 + |y₂|) ^ (-(As_max + (4 / ν + 4)))) *
        (x ^ (1 / 8 : ℝ) * ((1 + |y₁ + y₂|) ^ As_max))) :
    let M_tail : ℝ := 4 / ν + 4
    let I_inv : ℝ := ∫ y : ℝ, (1 + y ^ 2)⁻¹
    let C_tail : ℝ := 2 * (C_W_tail ^ 2 * 2 ^ As_max * 4 * I_inv ^ 2) + 1
    let K : ℝ := x ^ (ν / 4)
    ‖(∫ y₁ : ℝ, ∫ y₂ : ℝ, F y₁ y₂) -
        (∫ y₁ in Set.Icc (-K) K, ∫ y₂ in Set.Icc (-K) K, F y₁ y₂)‖ ≤
      C_tail * x ^ (1 / 8 : ℝ) * (1 + K) ^ (-(M_tail - 2)) := by
  intro M_tail I_inv C_tail K
  have hx_pos : 0 < x := by linarith
  have hK_nn : 0 ≤ K := Real.rpow_nonneg hx_pos.le _
  have hI_inv_nn : 0 ≤ I_inv := integral_nonneg fun _ ↦ by positivity
  have hpow_sum : ∀ y₁ y₂ : ℝ,
      (1 + |y₁ + y₂|) ^ As_max ≤
        2 ^ As_max * (1 + |y₁|) ^ As_max * (1 + |y₂|) ^ As_max := by
    intro y₁ y₂
    have h1 : 1 + |y₁ + y₂| ≤ 2 * (1 + |y₁|) * (1 + |y₂|) := by
      have := abs_add_le y₁ y₂; nlinarith [abs_nonneg y₁, abs_nonneg y₂]
    calc (1 + |y₁ + y₂|) ^ As_max ≤ (2 * (1 + |y₁|) * (1 + |y₂|)) ^ As_max :=
          Real.rpow_le_rpow (by positivity) h1 hAs_max_nn
      _ = (2 * (1 + |y₁|)) ^ As_max * (1 + |y₂|) ^ As_max :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = 2 ^ As_max * (1 + |y₁|) ^ As_max * (1 + |y₂|) ^ As_max := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
  have hF_dom : ∀ y₁ y₂ : ℝ, ‖F y₁ y₂‖ ≤
      (C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ)) *
        ((1 + |y₁|) ^ (-M_tail) * (1 + |y₂|) ^ (-M_tail)) := by
    intro y₁ y₂
    have hy1_pos : 0 < 1 + |y₁| := by linarith [abs_nonneg y₁]
    have hy2_pos : 0 < 1 + |y₂| := by linarith [abs_nonneg y₂]
    have h1 : (1 + |y₁|) ^ (-(As_max + M_tail)) * (1 + |y₁|) ^ As_max =
        (1 + |y₁|) ^ (-M_tail) := by rw [← Real.rpow_add hy1_pos]; congr 1; ring
    have h2 : (1 + |y₂|) ^ (-(As_max + M_tail)) * (1 + |y₂|) ^ As_max =
        (1 + |y₂|) ^ (-M_tail) := by rw [← Real.rpow_add hy2_pos]; congr 1; ring
    calc ‖F y₁ y₂‖ ≤ C_W_tail * (1 + |y₁|) ^ (-(As_max + M_tail)) *
          (C_W_tail * (1 + |y₂|) ^ (-(As_max + M_tail))) *
          (x ^ (1 / 8 : ℝ) * ((1 + |y₁ + y₂|) ^ As_max)) := hF_bd y₁ y₂
      _ ≤ C_W_tail * (1 + |y₁|) ^ (-(As_max + M_tail)) *
            (C_W_tail * (1 + |y₂|) ^ (-(As_max + M_tail))) *
            (x ^ (1 / 8 : ℝ) * (2 ^ As_max * (1 + |y₁|) ^ As_max * (1 + |y₂|) ^ As_max)) := by
          gcongr; exact hpow_sum y₁ y₂
      _ = (C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ)) *
            (((1 + |y₁|) ^ (-(As_max + M_tail)) * (1 + |y₁|) ^ As_max) *
              ((1 + |y₂|) ^ (-(As_max + M_tail)) * (1 + |y₂|) ^ As_max)) := by ring
      _ = _ := by rw [h1, h2]
  have h_inv_sq_M : ∀ t : ℝ, (1 + |t|) ^ (-M_tail) ≤ 2 * (1 + t ^ 2)⁻¹ := by
    intro t
    have ht1 : 0 < 1 + |t| := by linarith [abs_nonneg t]
    have hle2 : (1 + |t|) ^ (-M_tail) ≤ (1 + |t|) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
        (by dsimp only [M_tail]; linarith [show (0 : ℝ) < 4 / ν by positivity])
    refine hle2.trans ?_
    rw [Real.rpow_neg ht1.le, Real.rpow_two, ← one_div, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg t, sq_abs t]
  have h_inv_sq_tail : ∀ t : ℝ, K < |t| →
      (1 + |t|) ^ (-M_tail) ≤ 2 * (1 + K) ^ (-(M_tail - 2)) * (1 + t ^ 2)⁻¹ := by
    intro t ht
    have ht1 : 0 < 1 + |t| := by linarith [abs_nonneg t]
    have hsplit : (1 + |t|) ^ (-M_tail) =
        (1 + |t|) ^ (-(M_tail - 2)) * (1 + |t|) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add ht1]; congr 1; ring
    have hK_le : (1 + |t|) ^ (-(M_tail - 2)) ≤ (1 + K) ^ (-(M_tail - 2)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by
        have hM4 : 0 < 4 / ν := by positivity
        dsimp only [M_tail]; linarith)
    have hsq : (1 + |t|) ^ (-2 : ℝ) ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [Real.rpow_neg ht1.le, Real.rpow_two, ← one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [abs_nonneg t, sq_abs t]
    calc (1 + |t|) ^ (-M_tail) = (1 + |t|) ^ (-(M_tail - 2)) * (1 + |t|) ^ (-2 : ℝ) := hsplit
      _ ≤ (1 + K) ^ (-(M_tail - 2)) * (2 * (1 + t ^ 2)⁻¹) :=
          mul_le_mul hK_le hsq (by positivity) (by positivity)
      _ = 2 * (1 + K) ^ (-(M_tail - 2)) * (1 + t ^ 2)⁻¹ := by ring
  let S : Set ℝ := Set.Icc (-K) K
  have hS_meas : MeasurableSet S := measurableSet_Icc
  have hF_joint_prod : Integrable (Function.uncurry F) (volume.prod volume) := by
    simpa [← Measure.volume_eq_prod] using hF_joint
  have hdiff_eq : (∫ y₁ : ℝ, ∫ y₂ : ℝ, F y₁ y₂) - (∫ y₁ in S, ∫ y₂ in S, F y₁ y₂) =
      ∫ p in (S ×ˢ S)ᶜ, Function.uncurry F p := by
    have h1 : (∫ y₁ : ℝ, ∫ y₂ : ℝ, F y₁ y₂) = ∫ p : ℝ × ℝ, Function.uncurry F p := by
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact (MeasureTheory.integral_prod (Function.uncurry F) hF_joint_prod).symm
    have h2 : (∫ y₁ in S, ∫ y₂ in S, F y₁ y₂) = ∫ p in S ×ˢ S, Function.uncurry F p := by
      have hOn : IntegrableOn (Function.uncurry F) (S ×ˢ S) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hF_joint.integrableOn
      rw [Measure.volume_eq_prod ℝ ℝ]
      exact (MeasureTheory.setIntegral_prod (Function.uncurry F) hOn).symm
    rw [h1, h2, ← MeasureTheory.integral_add_compl (hS_meas.prod hS_meas) hF_joint]; ring
  rw [hdiff_eq]
  let B₁ : Set (ℝ × ℝ) := Sᶜ ×ˢ Set.univ
  let B₂ : Set (ℝ × ℝ) := Set.univ ×ˢ Sᶜ
  have hsub : (S ×ˢ S)ᶜ ⊆ B₁ ∪ B₂ := fun p hp ↦ by
    rw [Set.mem_compl_iff, Set.mem_prod, not_and_or] at hp
    rcases hp with h1 | h2
    · exact Or.inl ⟨h1, Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _, h2⟩
  let M : ℝ × ℝ → ℝ := fun p ↦ (C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ)) *
    ((1 + |p.1|) ^ (-M_tail) * (1 + |p.2|) ^ (-M_tail))
  have hM_nn : ∀ p : ℝ × ℝ, 0 ≤ M p := fun _ ↦ by positivity
  have hM_cont : Continuous M :=
    continuous_const.mul
      (((continuous_const.add continuous_fst.abs).rpow_const fun p ↦ Or.inl (by
        change 1 + |p.1| ≠ 0; linarith [abs_nonneg p.1])).mul
      ((continuous_const.add continuous_snd.abs).rpow_const fun p ↦ Or.inl (by
        change 1 + |p.2| ≠ 0; linarith [abs_nonneg p.2])))
  have hM_int : Integrable M := by
    have hm1 : Integrable (fun y : ℝ ↦
        (C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ) * 2) * (1 + y ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    have hm2 : Integrable (fun y : ℝ ↦ 2 * (1 + y ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul 2
    refine (hm1.mul_prod hm2).mono hM_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hM_nn p), Real.norm_of_nonneg (by positivity)]
    dsimp only [M]; have h1 := h_inv_sq_M p.1; have h2 := h_inv_sq_M p.2
    calc (C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ)) *
          ((1 + |p.1|) ^ (-M_tail) * (1 + |p.2|) ^ (-M_tail))
        ≤ (C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ)) *
            ((2 * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹)) := by gcongr
      _ = _ := by ring
  let c₁ : ℝ := C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ) * (2 * (1 + K) ^ (-(M_tail - 2)))
  have hB1_bd : ∫ p in B₁, M p ≤
      (C_W_tail ^ 2 * 2 ^ As_max * 4 * I_inv ^ 2) *
        x ^ (1 / 8 : ℝ) * (1 + K) ^ (-(M_tail - 2)) := by
    have hm1 : IntegrableOn (fun y₁ : ℝ ↦ c₁ * (1 + y₁ ^ 2)⁻¹) Sᶜ :=
      (integrable_inv_one_add_sq.const_mul c₁).integrableOn
    have hm2 : Integrable (fun y₂ : ℝ ↦ 2 * (1 + y₂ ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul 2
    have hM_le_B1 : ∀ p ∈ B₁, M p ≤ (c₁ * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹) := by
      intro p hp
      have hK_lt : K < |p.1| := by
        have hp1 : p.1 ∈ Sᶜ := hp.1
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hp1
        rcases hp1 with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      dsimp only [M, c₁]
      calc (C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ)) *
            ((1 + |p.1|) ^ (-M_tail) * (1 + |p.2|) ^ (-M_tail))
          ≤ (C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ)) *
              ((2 * (1 + K) ^ (-(M_tail - 2)) * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹)) := by
            gcongr <;> [exact h_inv_sq_tail p.1 hK_lt; exact h_inv_sq_M p.2]
        _ = _ := by ring
    have hprod_B1 : IntegrableOn
        (fun p : ℝ × ℝ ↦ (c₁ * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹)) B₁ := by
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      exact hm1.mul_prod hm2.integrableOn
    have h1 := MeasureTheory.setIntegral_mono_on hM_int.integrableOn hprod_B1
      (hS_meas.compl.prod MeasurableSet.univ) hM_le_B1
    have h2 : ∫ p in B₁, (c₁ * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹) =
        (∫ y₁ in Sᶜ, c₁ * (1 + y₁ ^ 2)⁻¹) * ∫ y₂ : ℝ, 2 * (1 + y₂ ^ 2)⁻¹ := by
      dsimp only [B₁]
      rw [Measure.volume_eq_prod ℝ ℝ,
        MeasureTheory.setIntegral_prod_mul (fun y₁ ↦ c₁ * (1 + y₁ ^ 2)⁻¹)
          (fun y₂ ↦ 2 * (1 + y₂ ^ 2)⁻¹) Sᶜ Set.univ,
        Measure.restrict_univ]
    have h3 : ∫ y₁ in Sᶜ, c₁ * (1 + y₁ ^ 2)⁻¹ ≤ c₁ * I_inv :=
      (MeasureTheory.setIntegral_le_integral (integrable_inv_one_add_sq.const_mul c₁)
        (Filter.Eventually.of_forall fun _ ↦ by positivity)).trans_eq
          (MeasureTheory.integral_const_mul c₁ _)
    have h4 : ∫ y₂ : ℝ, 2 * (1 + y₂ ^ 2)⁻¹ = 2 * I_inv := MeasureTheory.integral_const_mul _ _
    calc ∫ p in B₁, M p ≤ _ := h1
      _ = _ := h2
      _ ≤ (c₁ * I_inv) * (2 * I_inv) := by
          rw [h4]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by dsimp only [c₁]; ring
  have hB2_bd : ∫ p in B₂, M p ≤
      (C_W_tail ^ 2 * 2 ^ As_max * 4 * I_inv ^ 2) *
        x ^ (1 / 8 : ℝ) * (1 + K) ^ (-(M_tail - 2)) := by
    have hm1 : Integrable (fun y₁ : ℝ ↦ 2 * (1 + y₁ ^ 2)⁻¹) := integrable_inv_one_add_sq.const_mul 2
    have hm2 : IntegrableOn (fun y₂ : ℝ ↦ c₁ * (1 + y₂ ^ 2)⁻¹) Sᶜ :=
      (integrable_inv_one_add_sq.const_mul c₁).integrableOn
    have hM_le_B2 : ∀ p ∈ B₂, M p ≤ (2 * (1 + p.1 ^ 2)⁻¹) * (c₁ * (1 + p.2 ^ 2)⁻¹) := by
      intro p hp
      have hK_lt : K < |p.2| := by
        have hp2 : p.2 ∈ Sᶜ := hp.2
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hp2
        rcases hp2 with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      dsimp only [M, c₁]
      calc (C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ)) *
            ((1 + |p.1|) ^ (-M_tail) * (1 + |p.2|) ^ (-M_tail))
          ≤ (C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ)) *
              ((2 * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + K) ^ (-(M_tail - 2)) * (1 + p.2 ^ 2)⁻¹)) := by
            gcongr <;> [exact h_inv_sq_M p.1; exact h_inv_sq_tail p.2 hK_lt]
        _ = _ := by ring
    have hprod_B2 : IntegrableOn
        (fun p : ℝ × ℝ ↦ (2 * (1 + p.1 ^ 2)⁻¹) * (c₁ * (1 + p.2 ^ 2)⁻¹)) B₂ := by
      rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      exact hm1.integrableOn.mul_prod hm2
    have h1 := MeasureTheory.setIntegral_mono_on hM_int.integrableOn hprod_B2
      (MeasurableSet.univ.prod hS_meas.compl) hM_le_B2
    have h2 : ∫ p in B₂, (2 * (1 + p.1 ^ 2)⁻¹) * (c₁ * (1 + p.2 ^ 2)⁻¹) =
        (∫ y₁ : ℝ, 2 * (1 + y₁ ^ 2)⁻¹) * ∫ y₂ in Sᶜ, c₁ * (1 + y₂ ^ 2)⁻¹ := by
      dsimp only [B₂]
      rw [Measure.volume_eq_prod ℝ ℝ,
        MeasureTheory.setIntegral_prod_mul (fun y₁ ↦ 2 * (1 + y₁ ^ 2)⁻¹)
          (fun y₂ ↦ c₁ * (1 + y₂ ^ 2)⁻¹) Set.univ Sᶜ,
        Measure.restrict_univ]
    have h3 : ∫ y₂ in Sᶜ, c₁ * (1 + y₂ ^ 2)⁻¹ ≤ c₁ * I_inv :=
      (MeasureTheory.setIntegral_le_integral (integrable_inv_one_add_sq.const_mul c₁)
        (Filter.Eventually.of_forall fun _ ↦ by positivity)).trans_eq
          (MeasureTheory.integral_const_mul c₁ _)
    have h4 : ∫ y₁ : ℝ, 2 * (1 + y₁ ^ 2)⁻¹ = 2 * I_inv := MeasureTheory.integral_const_mul _ _
    calc ∫ p in B₂, M p ≤ _ := h1
      _ = _ := h2
      _ ≤ (2 * I_inv) * (c₁ * I_inv) := by
          rw [h4]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by dsimp only [c₁]; ring
  have hB12_union : ∫ p in B₁ ∪ B₂, M p ≤ (∫ p in B₁, M p) + ∫ p in B₂, M p := by
    rw [← Set.union_sdiff_self,
      MeasureTheory.setIntegral_union disjoint_sdiff_self_right
        ((MeasurableSet.univ.prod hS_meas.compl).diff (hS_meas.compl.prod MeasurableSet.univ))
        hM_int.integrableOn hM_int.integrableOn]
    exact add_le_add le_rfl (MeasureTheory.setIntegral_mono_set hM_int.integrableOn
      (Filter.Eventually.of_forall hM_nn) (Set.sdiff_subset (s := B₂) (t := B₁)).eventuallySubset)
  calc ‖∫ p in (S ×ˢ S)ᶜ, Function.uncurry F p‖
      ≤ ∫ p in (S ×ˢ S)ᶜ, ‖Function.uncurry F p‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ p in (S ×ˢ S)ᶜ, M p :=
        MeasureTheory.setIntegral_mono_on hF_joint.integrableOn.norm hM_int.integrableOn
          (hS_meas.prod hS_meas).compl fun p _ ↦ hF_dom p.1 p.2
    _ ≤ ∫ p in B₁ ∪ B₂, M p :=
        MeasureTheory.setIntegral_mono_set hM_int.integrableOn
          (Filter.Eventually.of_forall hM_nn) hsub.eventuallySubset
    _ ≤ (∫ p in B₁, M p) + ∫ p in B₂, M p := hB12_union
    _ ≤ 2 * (C_W_tail ^ 2 * 2 ^ As_max * 4 * I_inv ^ 2) * x ^ (1 / 8 : ℝ) *
          (1 + K) ^ (-(M_tail - 2)) := by linarith
    _ ≤ C_tail * x ^ (1 / 8 : ℝ) * (1 + K) ^ (-(M_tail - 2)) := by
        dsimp only [C_tail]; have : 0 ≤ x ^ (1 / 8 : ℝ) * (1 + K) ^ (-(M_tail - 2)) := by positivity
        nlinarith

end Papers.arxiv_2610_32672
