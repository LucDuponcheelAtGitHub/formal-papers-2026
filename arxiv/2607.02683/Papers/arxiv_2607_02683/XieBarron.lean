module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonino Favano, Mohammadamin Baniasadi,
   Ian Zieder, Luca Barletta, Alex Dytso, "The Binomial Channel: On Capacity, Optimal Inputs,
   and Beta-Binomial Approximation", arXiv:2607.02683 (v2), https://arxiv.org/abs/2607.02683v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02683.BetaBinomialMixtures
public import Papers.arxiv_2607_02683.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Papers.arxiv_2607_02683.EntropyBounds

/-!
# Xie–Barron Boundary-Corrected Mixture and Minimax Redundancy Bound

Boundary-corrected Jeffreys/arcsine mixture output distribution `xieBarronOutput n η` and uniform
Kullback–Leibler redundancy upper bound `infoDensity_xieBarronOutput_le` (repaired Theorem
`\label{thm:Barron}`, Eq. (232)) via size-biased factorial-moment expansions, Gamma-remainder
bounds, and Gaussian/AM-GM tail estimates for `arXiv:2607.02683v2` (Appendix F), formalized
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_02683

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology unitInterval

private lemma neg_log_eta_le_half {n : ℕ} (hn_pos : (0 : ℝ) < n) {η : ℝ}
    (hη_lb : (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ) ≤ η) :
    -log η ≤ (1 / 4 : ℝ) * log ((n : ℝ) * π / (2 * exp 1)) := by
  set K : ℝ := (n : ℝ) * π / (2 * exp 1)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have h1 : (2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ) = exp (-(1 / 4 : ℝ) * log K) := by
    have hinv : 2 * exp 1 / ((n : ℝ) * π) = K⁻¹ := by
      dsimp [K]; field_simp [(exp_pos 1).ne', pi_ne_zero, hn_pos.ne']
    rw [hinv, rpow_def_of_pos (inv_pos.mpr hK_pos), log_inv]; congr 1; ring
  have hlog := log_le_log (exp_pos _) (h1 ▸ hη_lb)
  rw [log_exp] at hlog; linarith

private lemma xieBarron_setup {n : ℕ} (hn : 28 ≤ n) {η K L : ℝ}
    (hK : K = (n : ℝ) * π / (2 * exp 1)) (hL : L = (1 / 2 : ℝ) * log K)
    (hη : η ∈ Ico ((2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)) (1 / 2)) :
    16 < K ∧ 0 < L ∧ 0 < η ∧ 0 < 1 - 2 * η ∧ log (1 - 2 * η) ≤ 0 ∧ -log η ≤ L / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn28 : (28 : ℝ) ≤ n := mod_cast hn
  have hK16 : 16 < K := by
    rw [hK, lt_div_iff₀ (by positivity)]; nlinarith [pi_gt_d4, exp_one_lt_d9]
  have hL_pos : 0 < L := by rw [hL]; exact mul_pos (by norm_num) (log_pos (by linarith))
  have hη_pos : 0 < η := lt_of_lt_of_le (by positivity) hη.1
  have h12η : 0 < 1 - 2 * η := by linarith [hη.2]
  exact ⟨hK16, hL_pos, hη_pos, h12η, log_nonpos h12η.le (by linarith),
    (neg_log_eta_le_half hn_pos hη.1).trans_eq (by rw [hL, hK]; ring)⟩

/-- Boundary-corrected Xie–Barron mixture output distribution
$Q_n = \eta \delta_0 + \eta \delta_n + (1 - 2\eta) P_{Y_r}$ (`binomialKernel n 0 = dirac 0` and
`binomialKernel n 1 = dirac n`). -/
noncomputable def xieBarronOutput (n : ℕ) (η : ℝ) : Measure ℕ :=
  ENNReal.ofReal η • Measure.dirac 0 + ENNReal.ofReal η • Measure.dirac n +
    ENNReal.ofReal (1 - 2 * η) • refOutputMeasure n

theorem xieBarronOutput_def (n : ℕ) (η : ℝ) : xieBarronOutput n η =
    ENNReal.ofReal η • Measure.dirac 0 + ENNReal.ofReal η • Measure.dirac n +
      ENNReal.ofReal (1 - 2 * η) • refOutputMeasure n := by rfl

/-- `xieBarronOutput n η` is a probability measure whenever `0 ≤ η ≤ 1 / 2`. -/
theorem isProbabilityMeasure_xieBarronOutput (n : ℕ) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1 / 2) : IsProbabilityMeasure (xieBarronOutput n η) := ⟨by
  rw [xieBarronOutput_def]
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hη0 hη0, ← ENNReal.ofReal_add (by positivity) (by linarith),
    show η + η + (1 - 2 * η) = 1 by ring, ENNReal.ofReal_one]⟩

private lemma xieBarronOutput_real_singleton {n y : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) :
    (xieBarronOutput n η).real {y} = (if y = 0 then η else 0) + (if y = n then η else 0) +
      (1 - 2 * η) * (refOutputMeasure n).real {y} := by
  have h12 : 0 ≤ 1 - 2 * η := by linarith
  have hsing : xieBarronOutput n η {y} = ENNReal.ofReal ((if y = 0 then η else 0) +
      (if y = n then η else 0) + (1 - 2 * η) * (refOutputMeasure n).real {y}) := by
    rw [xieBarronOutput_def]
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton y)]
    have hd (m : ℕ) : ENNReal.ofReal η * ({y} : Set ℕ).indicator 1 m =
        ENNReal.ofReal (if y = m then η else 0) := by
      by_cases hym : y = m <;> simp [hym]
    rw [hd 0, hd n, ← ofReal_measureReal (μ := refOutputMeasure n), ← ENNReal.ofReal_mul h12,
      ← ENNReal.ofReal_add (by split_ifs <;> positivity) (by split_ifs <;> positivity),
      ← ENNReal.ofReal_add (add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
        (mul_nonneg h12 measureReal_nonneg)]
  rw [Measure.real, hsing, ENNReal.toReal_ofReal (add_nonneg
    (add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
    (mul_nonneg h12 measureReal_nonneg))]

private lemma xieBarronOutput_singleton_ne_zero {n y : ℕ} {η : ℝ} (hη1 : η < 1 / 2)
    (hy : y ≤ n) : xieBarronOutput n η {y} ≠ 0 := by
  rw [xieBarronOutput_def]; simp only [add_apply, smul_apply, smul_eq_mul]
  exact fun hsum ↦ (mul_ne_zero (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    ((refOutputMeasure_singleton_ne_zero_iff n y).mpr hy)) (add_eq_zero.mp hsum).2

private lemma log_gamma_add_half_ge {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * log (2 * π) + (m : ℝ) * log (m : ℝ) - (m : ℝ) -
      1 / (24 * (m : ℝ)) - 1 / (576 * (m : ℝ) ^ 2) ≤ log (Gamma ((m : ℝ) + 1 / 2)) := by
  have hdup (k : ℕ) : Gamma ((k : ℝ) + 1 / 2) =
      ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * (k.factorial : ℝ)) * √π := by
    induction k with
    | zero => rw [Nat.cast_zero, zero_add, Gamma_one_half_eq]; simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 by ring,
        Gamma_add_one (by positivity), ih, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
      push_cast
      field_simp [(by positivity : (4 : ℝ) ^ k ≠ 0),
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℝ) ≠ 0),
        (by positivity : (k : ℝ) + 1 ≠ 0)]; ring
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m1 : 1 ≤ 2 * m := by omega
  have hfac (k : ℕ) (hk : 1 ≤ k) : log (k.factorial : ℝ) = log (Stirling.stirlingSeq k) +
      (1 / 2 : ℝ) * log (2 * (k : ℝ)) + (k : ℝ) * log (k : ℝ) - (k : ℝ) := by
    have h := Stirling.log_stirlingSeq_formula k
    rw [log_div (Nat.cast_pos.mpr hk).ne' (exp_pos 1).ne', log_exp] at h; linarith
  have hf1 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hdup m, log_mul (div_ne_zero hf1 (mul_ne_zero (by positivity) hf2)) (sqrt_pos.mpr pi_pos).ne',
    log_div hf1 (mul_ne_zero (by positivity) hf2), log_mul (by positivity) hf2, log_pow,
    log_sqrt pi_pos.le, hfac (2 * m) h2m1, hfac m hm, Nat.cast_mul, Nat.cast_ofNat]
  have hs1 := log_sqrt_pi_add_le_log_stirlingSeq h2m1
  have hs2 := log_stirlingSeq_le hm
  rw [Nat.cast_mul, Nat.cast_ofNat, log_sqrt pi_pos.le] at hs1
  rw [log_sqrt pi_pos.le] at hs2
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have hlog2m : log (2 * (m : ℝ)) = log 2 + log (m : ℝ) := log_mul two_pos.ne' hm0.ne'
  have hlog4m : log (2 * (2 * (m : ℝ))) = 2 * log 2 + log (m : ℝ) := by
    rw [log_mul two_pos.ne' (by positivity), hlog2m]; ring
  have hlog2pi : log (2 * π) = log 2 + log π := log_mul two_pos.ne' pi_pos.ne'
  have hrem : -(1 / (24 * (m : ℝ)) + 1 / (576 * (m : ℝ) ^ 2)) ≤
      1 / (12 * (2 * (m : ℝ)) + 1) - 1 / (12 * (m : ℝ)) := by
    rw [← sub_nonneg]
    have halg : 1 / (12 * (2 * (m : ℝ)) + 1) - 1 / (12 * (m : ℝ)) -
        -(1 / (24 * (m : ℝ)) + 1 / (576 * (m : ℝ) ^ 2)) =
        1 / (576 * (m : ℝ) ^ 2 * (24 * (m : ℝ) + 1)) := by
      field_simp [hm0.ne', (by positivity : 24 * (m : ℝ) + 1 ≠ 0)]; ring
    rw [halg]; positivity
  rw [hlog4, hlog4m, hlog2m, hlog2pi]; linarith

private lemma log_ge_L3 {w : ℝ} (hw : 0 < w) :
    -w ^ 2 / 6 + w - 1 / (3 * w) - 1 / 2 ≤ log w := by
  let g (t : ℝ) : ℝ := log t - (-t ^ 2 / 6 + t - 1 / (3 * t) - 1 / 2)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt g ((t - 1) ^ 3 / (3 * t ^ 2)) t := by
    have h1 : HasDerivAt (fun s ↦ -s ^ 2 / 6 + s - 1 / (3 * s) - 1 / 2)
        (-t / 3 + 1 + 1 / (3 * t ^ 2)) t := by
      have hi : HasDerivAt (fun s ↦ 1 / (3 * s)) (-3 / (3 * t) ^ 2) t := by
        simp_rw [one_div]
        exact (((hasDerivAt_id' t).const_mul 3).inv (by positivity)).congr_deriv (by ring)
      refine ((((((hasDerivAt_id' t).pow 2).neg.div_const 6).add (hasDerivAt_id' t)).sub hi).sub
        (hasDerivAt_const t (1 / 2 : ℝ))).congr_deriv ?_
      field_simp [ht.ne']; ring
    exact ((hasDerivAt_log ht.ne').sub h1).congr_deriv (by field_simp [ht.ne']; ring)
  have hg1 : g 1 = 0 := by dsimp [g]; rw [log_one]; ring
  rcases le_total 1 w with hw1 | hw1
  · have hm := monotoneOn_of_deriv_nonneg (convex_Icc 1 w)
      (fun t ht ↦ (hd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hd t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht; rw [(hd t (by linarith [ht'.1])).deriv]
        exact div_nonneg (pow_nonneg (by linarith [ht'.1]) 3) (by positivity)
    have hle := hm ⟨le_rfl, hw1⟩ ⟨hw1, le_rfl⟩ hw1
    dsimp [g] at hle hg1; linarith
  · have hm := antitoneOn_of_deriv_nonpos (convex_Icc w 1)
      (fun t ht ↦ (hd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hd t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht; rw [(hd t (by linarith [ht'.1])).deriv]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have hsub : t - 1 ≤ 0 := by linarith [ht'.2]
        nlinarith [sq_nonneg (t - 1)]
    have hle := hm ⟨le_rfl, hw1⟩ ⟨hw1, le_rfl⟩ hw1
    dsimp [g] at hle hg1; linarith

private lemma log_ge_L5 {w : ℝ} (hw : 0 < w) :
    -w ^ 4 / 20 + w ^ 3 / 3 - w ^ 2 + 2 * w - 13 / 12 - 1 / (5 * w) ≤ log w := by
  let g (t : ℝ) : ℝ := log t - (-t ^ 4 / 20 + t ^ 3 / 3 - t ^ 2 + 2 * t - 13 / 12 - 1 / (5 * t))
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt g ((t - 1) ^ 5 / (5 * t ^ 2)) t := by
    have h1 : HasDerivAt (fun s ↦ -s ^ 4 / 20 + s ^ 3 / 3 - s ^ 2 + 2 * s - 13 / 12 - 1 / (5 * s))
        (-t ^ 3 / 5 + t ^ 2 - 2 * t + 2 + 1 / (5 * t ^ 2)) t := by
      have hi : HasDerivAt (fun s ↦ 1 / (5 * s)) (-5 / (5 * t) ^ 2) t := by
        simp_rw [one_div]
        exact (((hasDerivAt_id' t).const_mul 5).inv (by positivity)).congr_deriv (by ring)
      refine ((((((((hasDerivAt_id' t).pow 4).neg.div_const 20).add
        (((hasDerivAt_id' t).pow 3).div_const 3)).sub ((hasDerivAt_id' t).pow 2)).add
        ((hasDerivAt_id' t).const_mul 2)).sub (hasDerivAt_const t (13 / 12 : ℝ))).sub
        hi).congr_deriv ?_
      field_simp [ht.ne']; ring
    exact ((hasDerivAt_log ht.ne').sub h1).congr_deriv (by field_simp [ht.ne']; ring)
  have hg1 : g 1 = 0 := by dsimp [g]; rw [log_one]; ring
  rcases le_total 1 w with hw1 | hw1
  · have hm := monotoneOn_of_deriv_nonneg (convex_Icc 1 w)
      (fun t ht ↦ (hd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hd t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht; rw [(hd t (by linarith [ht'.1])).deriv]
        exact div_nonneg (pow_nonneg (by linarith [ht'.1]) 5) (by positivity)
    have hle := hm ⟨le_rfl, hw1⟩ ⟨hw1, le_rfl⟩ hw1
    dsimp [g] at hle hg1; linarith
  · have hm := antitoneOn_of_deriv_nonpos (convex_Icc w 1)
      (fun t ht ↦ (hd t (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hd t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht; rw [(hd t (by linarith [ht'.1])).deriv]
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have hsub : t - 1 ≤ 0 := by linarith [ht'.2]
        have h4 : 0 ≤ (t - 1) ^ 4 := by positivity
        nlinarith
    have hle := hm ⟨le_rfl, hw1⟩ ⟨hw1, le_rfl⟩ hw1
    dsimp [g] at hle hg1; linarith

private lemma log_one_add_ge_quad {u : ℝ} (hu : 0 ≤ u) : u - u ^ 2 / 2 ≤ log (1 + u) := by
  let g (t : ℝ) : ℝ := log (1 + t) - (t - t ^ 2 / 2)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g (t ^ 2 / (1 + t)) t :=
    ((((hasDerivAt_id' t).const_add 1).log (by linarith)).sub
      ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2))).congr_deriv
      (by field_simp [(by linarith : 1 + t ≠ 0)]; ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun t ht ↦ (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [(hd t (interior_subset ht).1).deriv]
      exact div_nonneg (sq_nonneg _) (by linarith [(interior_subset ht).1])
  have hle := hm ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  dsimp [g] at hle; rw [add_zero, log_one] at hle; linarith

private lemma log_one_add_ge_quartic {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 ≤ log (1 + u) := by
  let g (t : ℝ) : ℝ := log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt g (t ^ 4 / (1 + t)) t :=
    ((((hasDerivAt_id' t).const_add 1).log (by linarith)).sub
      (((((hasDerivAt_id' t).sub (((hasDerivAt_id' t).pow 2).div_const 2)).add
        (((hasDerivAt_id' t).pow 3).div_const 3)).sub
        (((hasDerivAt_id' t).pow 4).div_const 4)))).congr_deriv
      (by field_simp [(by linarith : 1 + t ≠ 0)]; ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    (fun t ht ↦ (hd t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [(hd t (interior_subset ht).1).deriv]
      exact div_nonneg (by positivity) (by linarith [(interior_subset ht).1])
  have hle := hm ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  dsimp [g] at hle; rw [add_zero, log_one] at hle; linarith

private lemma sum_binomialKernel_gamma_rem {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp : 0 < (p : ℝ)) : ∑ y ∈ Finset.Icc 1 n, (binomialKernel n p).real {y} *
      (1 / (24 * (y : ℝ)) + 1 / (576 * (y : ℝ) ^ 2)) ≤
      1 / (24 * (n : ℝ) * (p : ℝ)) + 1 / (6 * ((n : ℝ) * (p : ℝ)) ^ 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnp : 0 < (n : ℝ) * (p : ℝ) := mul_pos hn0 hp
  have hshift (k y : ℕ) : (binomialKernel k p).real {y} / ((y : ℝ) + 1) =
      (binomialKernel (k + 1) p).real {y + 1} / (((k + 1 : ℕ) : ℝ) * (p : ℝ)) := by
    rw [binomialKernel_real_singleton, binomialKernel_real_singleton, Nat.add_sub_add_right,
      pow_succ (p : ℝ) y, div_eq_div_iff (by positivity) (by positivity)]
    have hch : (((k + 1).choose (y + 1) : ℝ)) * ((y : ℝ) + 1) =
        ((k : ℝ) + 1) * (k.choose y : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq k y).symm
    push_cast; linear_combination -(p : ℝ) ^ y * (p : ℝ) * (1 - (p : ℝ)) ^ (k - y) * hch
  have hpt (y : ℕ) (hy : y ∈ Finset.Icc 1 n) : (binomialKernel n p).real {y} *
      (1 / (24 * (y : ℝ)) + 1 / (576 * (y : ℝ) ^ 2)) ≤
      (binomialKernel (n + 1) p).real {y + 1} / (24 * (n : ℝ) * (p : ℝ)) +
        (binomialKernel (n + 2) p).real {y + 2} / (6 * ((n : ℝ) * (p : ℝ)) ^ 2) := by
    have hy1 : (1 : ℝ) ≤ y := mod_cast (Finset.mem_Icc.mp hy).1
    have hy0 : (0 : ℝ) < y := by linarith
    have halg : 1 / (24 * (y : ℝ)) + 1 / (576 * (y : ℝ) ^ 2) ≤
        1 / (24 * ((y : ℝ) + 1)) + 1 / (6 * ((y : ℝ) + 1) * ((y : ℝ) + 2)) := by
      rw [← sub_nonneg]
      have hd : 1 / (24 * ((y : ℝ) + 1)) + 1 / (6 * ((y : ℝ) + 1) * ((y : ℝ) + 2)) -
          (1 / (24 * (y : ℝ)) + 1 / (576 * (y : ℝ) ^ 2)) =
          ((y - 1) * (71 * y + 20) + 18) / (576 * (y : ℝ) ^ 2 * ((y : ℝ) + 1) * ((y : ℝ) + 2)) := by
        field_simp [hy0.ne', (by positivity : (y : ℝ) + 1 ≠ 0), (by positivity : (y : ℝ) + 2 ≠ 0)]
        ring
      rw [hd]; exact div_nonneg (by nlinarith) (by positivity)
    have h1 : (binomialKernel n p).real {y} * (1 / (24 * ((y : ℝ) + 1))) ≤
        (binomialKernel (n + 1) p).real {y + 1} / (24 * (n : ℝ) * (p : ℝ)) := by
      have hid : (binomialKernel n p).real {y} * (1 / (24 * ((y : ℝ) + 1))) =
          ((binomialKernel n p).real {y} / ((y : ℝ) + 1)) / 24 := by
        field_simp [(by positivity : (y : ℝ) + 1 ≠ 0)]
      rw [hid, hshift n y, div_div]
      refine div_le_div_of_nonneg_left measureReal_nonneg (by positivity) ?_
      push_cast; nlinarith [hp]
    have h2 : (binomialKernel n p).real {y} * (1 / (6 * ((y : ℝ) + 1) * ((y : ℝ) + 2))) ≤
        (binomialKernel (n + 2) p).real {y + 2} / (6 * ((n : ℝ) * (p : ℝ)) ^ 2) := by
      have heq : (binomialKernel n p).real {y} * (1 / (6 * ((y : ℝ) + 1) * ((y : ℝ) + 2))) =
          (((binomialKernel n p).real {y} / ((y : ℝ) + 1)) / (((y + 1 : ℕ) : ℝ) + 1)) / 6 := by
        push_cast
        field_simp [(by positivity : (y : ℝ) + 1 ≠ 0),
          (by positivity : (y : ℝ) + 1 + 1 ≠ 0)]; ring
      rw [heq, hshift n y, div_right_comm _ _ (((y + 1 : ℕ) : ℝ) + 1), hshift (n + 1) (y + 1),
        div_div, div_div]
      refine div_le_div_of_nonneg_left measureReal_nonneg (by positivity) ?_
      have hle1 : (n : ℝ) * (p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (p : ℝ) := by push_cast; nlinarith [hp]
      have hle2 : (n : ℝ) * (p : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * (p : ℝ) := by push_cast; nlinarith [hp]
      have hmul := mul_le_mul hle1 hle2 hnp.le (by positivity)
      nlinarith
    exact (mul_le_mul_of_nonneg_left halg measureReal_nonneg).trans (by rw [mul_add]; linarith)
  have hsub (d : ℕ) : ∑ y ∈ Finset.Icc 1 n, (binomialKernel (n + d) p).real {y + d} ≤ 1 := by
    have htot : ∑ k ∈ Finset.Iic (n + d), (binomialKernel (n + d) p).real {k} = 1 := by
      simpa only [binomialOutput_dirac] using
        sum_Iic_binomialOutput_real_singleton (n + d) (.dirac p)
    rw [← htot, ← Finset.sum_image (f := fun k ↦ (binomialKernel (n + d) p).real {k})
      (g := fun y ↦ y + d) fun _ _ _ _ h ↦ Nat.add_right_cancel h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun y hy ↦
      Finset.mem_Iic.mpr (by have := (Finset.mem_Icc.mp hy).2; omega)) fun _ _ _ ↦
        measureReal_nonneg
  calc ∑ y ∈ Finset.Icc 1 n, (binomialKernel n p).real {y} *
        (1 / (24 * (y : ℝ)) + 1 / (576 * (y : ℝ) ^ 2))
      ≤ ∑ y ∈ Finset.Icc 1 n, ((binomialKernel (n + 1) p).real {y + 1} / (24 * (n : ℝ) * (p : ℝ)) +
          (binomialKernel (n + 2) p).real {y + 2} / (6 * ((n : ℝ) * (p : ℝ)) ^ 2)) :=
        Finset.sum_le_sum hpt
    _ = (∑ y ∈ Finset.Icc 1 n, (binomialKernel (n + 1) p).real {y + 1}) / (24 * (n : ℝ) * (p : ℝ)) +
          (∑ y ∈ Finset.Icc 1 n, (binomialKernel (n + 2) p).real {y + 2}) /
            (6 * ((n : ℝ) * (p : ℝ)) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    _ ≤ 1 / (24 * (n : ℝ) * (p : ℝ)) + 1 / (6 * ((n : ℝ) * (p : ℝ)) ^ 2) :=
        add_le_add (div_le_div_of_nonneg_right (hsub 1) (by positivity))
          (div_le_div_of_nonneg_right (hsub 2) (by positivity))

private lemma sum_binomialKernel_moments (m : ℕ) (p : unitInterval) :
    let q : ℝ := 1 - (p : ℝ)
    let u (z : ℕ) : ℝ := (z : ℝ) - (m : ℝ) * (p : ℝ)
    (∑ z ∈ Finset.Iic m, (binomialKernel m p).real {z} * u z = 0) ∧
    (∑ z ∈ Finset.Iic m, (binomialKernel m p).real {z} * u z ^ 2 = (m : ℝ) * (p : ℝ) * q) ∧
    (∑ z ∈ Finset.Iic m, (binomialKernel m p).real {z} * u z ^ 3 =
      (m : ℝ) * (p : ℝ) * q * (q - (p : ℝ))) ∧
    (∑ z ∈ Finset.Iic m, (binomialKernel m p).real {z} * u z ^ 4 =
      3 * ((m : ℝ) * (p : ℝ) * q) ^ 2 + (m : ℝ) * (p : ℝ) * q * (1 - 6 * (p : ℝ) * q)) := by
  intro q u
  let b (z : ℕ) : ℝ := (binomialKernel m p).real {z}
  have hfk (k : ℕ) : ∑ z ∈ Finset.Iic m, b z * (descPochhammer ℝ k).eval (z : ℝ) =
      (descPochhammer ℝ k).eval (m : ℝ) * (p : ℝ) ^ k := by
    have h := integral_descPochhammer_binomialKernel m k p
    rw [binomialKernel_apply, integral_binomial, ← descPochhammer_eval_eq_descFactorial ℝ m k] at h
    dsimp [b]; simp_rw [binomialKernel_real_singleton]; simpa [smul_eq_mul] using h
  have hd0 (r : ℝ) : (descPochhammer ℝ 0).eval r = 1 := by simp
  have hd1 (r : ℝ) : (descPochhammer ℝ 1).eval r = r := by simp
  have hd2 (r : ℝ) : (descPochhammer ℝ 2).eval r = r * (r - 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, descPochhammer_succ_eval, hd1]; ring
  have hd3 (r : ℝ) : (descPochhammer ℝ 3).eval r = r * (r - 1) * (r - 2) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, descPochhammer_succ_eval, hd2]; push_cast; ring
  have hd4 (r : ℝ) : (descPochhammer ℝ 4).eval r = r * (r - 1) * (r - 2) * (r - 3) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, descPochhammer_succ_eval, hd3]; push_cast; ring
  have f0 : ∑ z ∈ Finset.Iic m, b z * (1 : ℝ) = 1 := by simpa [hd0] using hfk 0
  have f1 : ∑ z ∈ Finset.Iic m, b z * (z : ℝ) = (m : ℝ) * (p : ℝ) := by simpa [hd1] using hfk 1
  have f2 : ∑ z ∈ Finset.Iic m, b z * ((z : ℝ) * ((z : ℝ) - 1)) =
      (m : ℝ) * ((m : ℝ) - 1) * (p : ℝ) ^ 2 := by simpa [hd2] using hfk 2
  have f3 : ∑ z ∈ Finset.Iic m, b z * ((z : ℝ) * ((z : ℝ) - 1) * ((z : ℝ) - 2)) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * (p : ℝ) ^ 3 := by simpa [hd3] using hfk 3
  have f4 : ∑ z ∈ Finset.Iic m, b z * ((z : ℝ) * ((z : ℝ) - 1) * ((z : ℝ) - 2) * ((z : ℝ) - 3)) =
      (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * (p : ℝ) ^ 4 := by
    simpa [hd4] using hfk 4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hlin : ∑ z ∈ Finset.Iic m, b z * u z =
        (∑ z ∈ Finset.Iic m, b z * (z : ℝ)) -
          ((m : ℝ) * (p : ℝ)) * ∑ z ∈ Finset.Iic m, b z * 1 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [u]; ring
    rw [hlin, f1, f0]; ring
  · have hlin : ∑ z ∈ Finset.Iic m, b z * u z ^ 2 =
        (∑ z ∈ Finset.Iic m, b z * ((z : ℝ) * ((z : ℝ) - 1))) +
        (1 - 2 * (m : ℝ) * (p : ℝ)) * (∑ z ∈ Finset.Iic m, b z * (z : ℝ)) +
        ((m : ℝ) * (p : ℝ)) ^ 2 * ∑ z ∈ Finset.Iic m, b z * 1 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [u]; ring
    rw [hlin, f2, f1, f0]; dsimp [q]; ring
  · have hlin : ∑ z ∈ Finset.Iic m, b z * u z ^ 3 =
        (∑ z ∈ Finset.Iic m, b z * ((z : ℝ) * ((z : ℝ) - 1) * ((z : ℝ) - 2))) +
        (3 - 3 * (m : ℝ) * (p : ℝ)) * (∑ z ∈ Finset.Iic m, b z * ((z : ℝ) * ((z : ℝ) - 1))) +
        (1 - 3 * (m : ℝ) * (p : ℝ) + 3 * (m : ℝ) ^ 2 * (p : ℝ) ^ 2) *
          (∑ z ∈ Finset.Iic m, b z * (z : ℝ)) -
        ((m : ℝ) * (p : ℝ)) ^ 3 * ∑ z ∈ Finset.Iic m, b z * 1 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [u]; ring
    rw [hlin, f3, f2, f1, f0]; dsimp [q]; ring
  · have hlin : ∑ z ∈ Finset.Iic m, b z * u z ^ 4 =
        (∑ z ∈ Finset.Iic m, b z * ((z : ℝ) * ((z : ℝ) - 1) * ((z : ℝ) - 2) * ((z : ℝ) - 3))) +
        (6 - 4 * (m : ℝ) * (p : ℝ)) *
          (∑ z ∈ Finset.Iic m, b z * ((z : ℝ) * ((z : ℝ) - 1) * ((z : ℝ) - 2))) +
        (7 - 12 * (m : ℝ) * (p : ℝ) + 6 * (m : ℝ) ^ 2 * (p : ℝ) ^ 2) *
          (∑ z ∈ Finset.Iic m, b z * ((z : ℝ) * ((z : ℝ) - 1))) +
        (1 - 4 * (m : ℝ) * (p : ℝ) + 6 * (m : ℝ) ^ 2 * (p : ℝ) ^ 2 -
          4 * (m : ℝ) ^ 3 * (p : ℝ) ^ 3) * (∑ z ∈ Finset.Iic m, b z * (z : ℝ)) +
        ((m : ℝ) * (p : ℝ)) ^ 4 * ∑ z ∈ Finset.Iic m, b z * 1 := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [u]; ring
    rw [hlin, f4, f3, f2, f1, f0]; dsimp [q]; ring

private lemma size_bias_neg_mul_log {n : ℕ} (hn : 1 ≤ n) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    let m : ℕ := n - 1
    let q : ℝ := 1 - (p : ℝ)
    let μ : ℝ := (m : ℝ) * (p : ℝ) + 1
    ∑ y ∈ Finset.Icc 1 n, (binomialKernel n p).real {y} *
        (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (p : ℝ)))) =
      -(n : ℝ) * (p : ℝ) * (∑ z ∈ Finset.Iic m, (binomialKernel m p).real {z} *
          log (((z : ℝ) + 1) / μ)) -
        (n : ℝ) * (p : ℝ) * log (1 + q / ((n : ℝ) * (p : ℝ))) := by
  intro m q μ
  have hn_eq : n = m + 1 := by omega
  have hnp : 0 < (n : ℝ) * (p : ℝ) := mul_pos (Nat.cast_pos.mpr hn) hp
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hμ_eq : μ = (n : ℝ) * (p : ℝ) + q := by
    dsimp [μ, q]; rw [hn_eq]; push_cast; ring
  have hrat : μ / ((n : ℝ) * (p : ℝ)) = 1 + q / ((n : ℝ) * (p : ℝ)) := by
    rw [hμ_eq, add_div, div_self hnp.ne']
  have hprob : ∑ z ∈ Finset.Iic m, (binomialKernel m p).real {z} = 1 := by
    simpa only [binomialOutput_dirac] using sum_Iic_binomialOutput_real_singleton m (.dirac p)
  have hbij : ∑ y ∈ Finset.Icc 1 n, (binomialKernel n p).real {y} *
        (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (p : ℝ)))) =
      ∑ z ∈ Finset.Iic m, (-(n : ℝ) * (p : ℝ)) * (binomialKernel m p).real {z} *
        (log (((z : ℝ) + 1) / μ) + log (1 + q / ((n : ℝ) * (p : ℝ)))) := by
    refine Finset.sum_nbij' (fun y ↦ y - 1) (fun z ↦ z + 1)
      (fun y hy ↦ Finset.mem_Iic.mpr (by have := Finset.mem_Icc.mp hy; omega))
      (fun z hz ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_Iic.mp hz; omega⟩)
      (fun y hy ↦ by have := (Finset.mem_Icc.mp hy).1; omega)
      (fun z _ ↦ by omega) fun y hy ↦ ?_
    have hy1 := (Finset.mem_Icc.mp hy).1
    obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    have hlog_split : log (((z + 1 : ℕ) : ℝ) / ((n : ℝ) * (p : ℝ))) =
        log (((z : ℝ) + 1) / μ) + log (1 + q / ((n : ℝ) * (p : ℝ))) := by
      rw [← hrat, ← log_mul (by positivity) (by positivity), div_mul_div_cancel₀ hμ.ne']
      push_cast; rfl
    have hstep : (binomialKernel n p).real {z + 1} * ((z + 1 : ℕ) : ℝ) =
        (n : ℝ) * (p : ℝ) * (binomialKernel m p).real {z} := by
      rw [binomialKernel_real_singleton, binomialKernel_real_singleton, hn_eq,
        Nat.add_sub_add_right, pow_succ (p : ℝ) z]
      have hch : (((m + 1).choose (z + 1) : ℝ)) * ((z : ℝ) + 1) =
          ((m : ℝ) + 1) * (m.choose z : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq m z).symm
      push_cast; linear_combination (p : ℝ) ^ z * (p : ℝ) * (1 - (p : ℝ)) ^ (m - z) * hch
    rw [show z + 1 - 1 = z by omega, hlog_split]
    linear_combination -log (((z : ℝ) + 1) / μ) * hstep
      - log (1 + q / ((n : ℝ) * (p : ℝ))) * hstep
  rw [hbij]
  have hexp : ∑ z ∈ Finset.Iic m, (-(n : ℝ) * (p : ℝ)) * (binomialKernel m p).real {z} *
        (log (((z : ℝ) + 1) / μ) + log (1 + q / ((n : ℝ) * (p : ℝ)))) =
      -(n : ℝ) * (p : ℝ) * (∑ z ∈ Finset.Iic m, (binomialKernel m p).real {z} *
          log (((z : ℝ) + 1) / μ)) -
        (n : ℝ) * (p : ℝ) * (∑ z ∈ Finset.Iic m, (binomialKernel m p).real {z}) *
          log (1 + q / ((n : ℝ) * (p : ℝ))) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, hprob, mul_one]

private lemma sum_binomialKernel_inv_succ_le {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (_ : 0 < (p : ℝ)) : (n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic (n - 1),
      (binomialKernel (n - 1) p).real {z} * (1 / ((z : ℝ) + 1)) ≤ 1 := by
  set m : ℕ := n - 1
  have hn_eq : n = m + 1 := by omega
  have htot : ∑ y ∈ Finset.Iic n, (binomialKernel n p).real {y} = 1 := by
    simpa only [binomialOutput_dirac] using sum_Iic_binomialOutput_real_singleton n (.dirac p)
  rw [Finset.mul_sum]
  have hterm (z : ℕ) (_ : z ∈ Finset.Iic m) : (n : ℝ) * (p : ℝ) *
      ((binomialKernel m p).real {z} * (1 / ((z : ℝ) + 1))) =
      (binomialKernel n p).real {z + 1} := by
    rw [binomialKernel_real_singleton, binomialKernel_real_singleton, hn_eq, Nat.add_sub_add_right,
      pow_succ (p : ℝ) z, mul_one_div, ← mul_div_assoc,
      div_eq_iff (by positivity : (z : ℝ) + 1 ≠ 0)]
    have hch : (((m + 1).choose (z + 1) : ℝ)) * ((z : ℝ) + 1) =
        ((m : ℝ) + 1) * (m.choose z : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m z).symm
    push_cast; linear_combination -(p : ℝ) ^ z * (p : ℝ) * (1 - (p : ℝ)) ^ (m - z) * hch
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun y ↦ (binomialKernel n p).real {y})
    (g := fun z ↦ z + 1) fun _ _ _ _ h ↦ Nat.succ.inj h, ← htot]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun z hz ↦
    Finset.mem_Iic.mpr (by have := Finset.mem_Iic.mp hz; omega)) fun _ _ _ ↦ measureReal_nonneg

private lemma expect_neg_mul_log_div_le_L5 {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    let m : ℕ := n - 1
    let q : ℝ := 1 - (p : ℝ)
    let μ : ℝ := (m : ℝ) * (p : ℝ) + 1
    ∑ y ∈ Finset.Icc 1 n, (binomialKernel n p).real {y} *
        (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (p : ℝ)))) ≤
      -(4 / 5 : ℝ) * q + q ^ 2 / (2 * (n : ℝ) * (p : ℝ)) -
        q ^ 3 / (3 * ((n : ℝ) * (p : ℝ)) ^ 2) + q ^ 4 / (4 * ((n : ℝ) * (p : ℝ)) ^ 3) +
        (n : ℝ) * (p : ℝ) * ((3 / 10 : ℝ) * ((m : ℝ) * (p : ℝ) * q) / μ ^ 2 -
          (2 / 15 : ℝ) * ((m : ℝ) * (p : ℝ) * q * (q - (p : ℝ))) / μ ^ 3 +
          (1 / 20 : ℝ) * (3 * ((m : ℝ) * (p : ℝ) * q) ^ 2 +
            (m : ℝ) * (p : ℝ) * q * (1 - 6 * (p : ℝ) * q)) / μ ^ 4) := by
  intro m q μ
  have hnp : 0 < (n : ℝ) * (p : ℝ) := mul_pos (Nat.cast_pos.mpr hn) hp
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hq0 : 0 ≤ q := unitInterval.one_sub_nonneg p
  have hμ_eq : μ = (n : ℝ) * (p : ℝ) + q := by
    dsimp [μ, q]; rw [show (n : ℝ) = (m : ℝ) + 1 from mod_cast (by omega : n = m + 1)]; ring
  rw [size_bias_neg_mul_log hn hp]
  have hlog_u := log_one_add_ge_quartic (div_nonneg hq0 hnp.le)
  have hpart2 : -(n : ℝ) * (p : ℝ) * log (1 + q / ((n : ℝ) * (p : ℝ))) ≤
      -q + q ^ 2 / (2 * (n : ℝ) * (p : ℝ)) - q ^ 3 / (3 * ((n : ℝ) * (p : ℝ)) ^ 2) +
        q ^ 4 / (4 * ((n : ℝ) * (p : ℝ)) ^ 3) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_u hnp.le
    have halg : (n : ℝ) * (p : ℝ) * (q / ((n : ℝ) * (p : ℝ)) - (q / ((n : ℝ) * (p : ℝ))) ^ 2 / 2 +
        (q / ((n : ℝ) * (p : ℝ))) ^ 3 / 3 - (q / ((n : ℝ) * (p : ℝ))) ^ 4 / 4) =
        q - q ^ 2 / (2 * (n : ℝ) * (p : ℝ)) + q ^ 3 / (3 * ((n : ℝ) * (p : ℝ)) ^ 2) -
          q ^ 4 / (4 * ((n : ℝ) * (p : ℝ)) ^ 3) := by field_simp [hnp.ne']
    linarith
  let b (z : ℕ) : ℝ := (binomialKernel m p).real {z}
  let u (z : ℕ) : ℝ := (z : ℝ) - (m : ℝ) * (p : ℝ)
  have hprob : ∑ z ∈ Finset.Iic m, b z = 1 := by
    simpa only [b, binomialOutput_dirac] using sum_Iic_binomialOutput_real_singleton m (.dirac p)
  obtain ⟨hm1, hm2, hm3, hm4⟩ := sum_binomialKernel_moments m p
  have hinv : (n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic m, b z * (1 / (5 * (((z : ℝ) + 1) / μ))) ≤
      μ / 5 := by
    have hrew : (n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic m, b z * (1 / (5 * (((z : ℝ) + 1) / μ))) =
        (μ / 5) * ((n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic m, b z * (1 / ((z : ℝ) + 1))) := by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      field_simp [hμ.ne', (by positivity : (z : ℝ) + 1 ≠ 0)]
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left (sum_binomialKernel_inv_succ_le hn hp)
      (by positivity)).trans_eq
      (mul_one _)
  have hsum_L5 : -(n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic m, b z * log (((z : ℝ) + 1) / μ) ≤
      (1 / 5 : ℝ) * q + (n : ℝ) * (p : ℝ) * ((3 / 10 : ℝ) * ((m : ℝ) * (p : ℝ) * q) / μ ^ 2 -
        (2 / 15 : ℝ) * ((m : ℝ) * (p : ℝ) * q * (q - (p : ℝ))) / μ ^ 3 +
        (1 / 20 : ℝ) * (3 * ((m : ℝ) * (p : ℝ) * q) ^ 2 +
          (m : ℝ) * (p : ℝ) * q * (1 - 6 * (p : ℝ) * q)) / μ ^ 4) := by
    have hpt (z : ℕ) : b z * (-log (((z : ℝ) + 1) / μ)) ≤
        b z * (-(1 / 5 : ℝ) - (4 / 5 : ℝ) * (u z / μ) + (3 / 10 : ℝ) * (u z ^ 2 / μ ^ 2) -
          (2 / 15 : ℝ) * (u z ^ 3 / μ ^ 3) + (1 / 20 : ℝ) * (u z ^ 4 / μ ^ 4)) +
        b z * (1 / (5 * (((z : ℝ) + 1) / μ))) := by
      have hL5 := log_ge_L5 (show 0 < ((z : ℝ) + 1) / μ by positivity)
      have hid : -(((z : ℝ) + 1) / μ) ^ 4 / 20 + (((z : ℝ) + 1) / μ) ^ 3 / 3 -
          (((z : ℝ) + 1) / μ) ^ 2 + 2 * (((z : ℝ) + 1) / μ) - 13 / 12 =
          (1 / 5 : ℝ) + (4 / 5 : ℝ) * (u z / μ) - (3 / 10 : ℝ) * (u z ^ 2 / μ ^ 2) +
            (2 / 15 : ℝ) * (u z ^ 3 / μ ^ 3) - (1 / 20 : ℝ) * (u z ^ 4 / μ ^ 4) := by
        have hzu : (z : ℝ) + 1 = μ + u z := by dsimp [μ, u]; ring
        rw [hzu]; field_simp [hμ.ne']; ring
      have hle : -log (((z : ℝ) + 1) / μ) ≤
          (-(1 / 5 : ℝ) - (4 / 5 : ℝ) * (u z / μ) + (3 / 10 : ℝ) * (u z ^ 2 / μ ^ 2) -
            (2 / 15 : ℝ) * (u z ^ 3 / μ ^ 3) + (1 / 20 : ℝ) * (u z ^ 4 / μ ^ 4)) +
          1 / (5 * (((z : ℝ) + 1) / μ)) := by linarith
      exact (mul_le_mul_of_nonneg_left hle measureReal_nonneg).trans_eq (mul_add _ _ _)
    have hpoly : ∑ z ∈ Finset.Iic m, b z * (-(1 / 5 : ℝ) - (4 / 5 : ℝ) * (u z / μ) +
        (3 / 10 : ℝ) * (u z ^ 2 / μ ^ 2) - (2 / 15 : ℝ) * (u z ^ 3 / μ ^ 3) +
        (1 / 20 : ℝ) * (u z ^ 4 / μ ^ 4)) =
        -(1 / 5 : ℝ) + (3 / 10 : ℝ) * ((m : ℝ) * (p : ℝ) * q) / μ ^ 2 -
          (2 / 15 : ℝ) * ((m : ℝ) * (p : ℝ) * q * (q - (p : ℝ))) / μ ^ 3 +
          (1 / 20 : ℝ) * (3 * ((m : ℝ) * (p : ℝ) * q) ^ 2 +
            (m : ℝ) * (p : ℝ) * q * (1 - 6 * (p : ℝ) * q)) / μ ^ 4 := by
      have hexp : ∑ z ∈ Finset.Iic m, b z * (-(1 / 5 : ℝ) - (4 / 5 : ℝ) * (u z / μ) +
          (3 / 10 : ℝ) * (u z ^ 2 / μ ^ 2) - (2 / 15 : ℝ) * (u z ^ 3 / μ ^ 3) +
          (1 / 20 : ℝ) * (u z ^ 4 / μ ^ 4)) =
          -(1 / 5 : ℝ) * (∑ z ∈ Finset.Iic m, b z) -
          (4 / 5 : ℝ) / μ * (∑ z ∈ Finset.Iic m, b z * u z) +
          (3 / 10 : ℝ) / μ ^ 2 * (∑ z ∈ Finset.Iic m, b z * u z ^ 2) -
          (2 / 15 : ℝ) / μ ^ 3 * (∑ z ∈ Finset.Iic m, b z * u z ^ 3) +
          (1 / 20 : ℝ) / μ ^ 4 * ∑ z ∈ Finset.Iic m, b z * u z ^ 4 := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, hprob, hm1, hm2, hm3, hm4]; ring
    have hsum_le := Finset.sum_le_sum fun z (_ : z ∈ Finset.Iic m) ↦ hpt z
    rw [Finset.sum_add_distrib, hpoly] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le hnp.le
    have hlhs_eq : (n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic m, b z * (-log (((z : ℝ) + 1) / μ)) =
        -(n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic m, b z * log (((z : ℝ) + 1) / μ) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
    rw [hlhs_eq, mul_add] at hmul; linarith
  linarith

private lemma expect_neg_mul_log_div_le_L3 {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    let m : ℕ := n - 1
    let q : ℝ := 1 - (p : ℝ)
    let μ : ℝ := (m : ℝ) * (p : ℝ) + 1
    ∑ y ∈ Finset.Icc 1 n, (binomialKernel n p).real {y} *
        (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (p : ℝ)))) ≤
      -(2 / 3 : ℝ) * q + q ^ 2 / (2 * (n : ℝ) * (p : ℝ)) +
        (n : ℝ) * (p : ℝ) * ((1 / 6 : ℝ) * ((m : ℝ) * (p : ℝ) * q) / μ ^ 2) := by
  intro m q μ
  have hnp : 0 < (n : ℝ) * (p : ℝ) := mul_pos (Nat.cast_pos.mpr hn) hp
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hq0 : 0 ≤ q := unitInterval.one_sub_nonneg p
  have hμ_eq : μ = (n : ℝ) * (p : ℝ) + q := by
    dsimp [μ, q]; rw [show (n : ℝ) = (m : ℝ) + 1 from mod_cast (by omega : n = m + 1)]; ring
  rw [size_bias_neg_mul_log hn hp]
  have hlog_u := log_one_add_ge_quad (div_nonneg hq0 hnp.le)
  have hpart2 : -(n : ℝ) * (p : ℝ) * log (1 + q / ((n : ℝ) * (p : ℝ))) ≤
      -q + q ^ 2 / (2 * (n : ℝ) * (p : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_u hnp.le
    have halg : (n : ℝ) * (p : ℝ) * (q / ((n : ℝ) * (p : ℝ)) - (q / ((n : ℝ) * (p : ℝ))) ^ 2 / 2) =
        q - q ^ 2 / (2 * (n : ℝ) * (p : ℝ)) := by field_simp [hnp.ne']
    linarith
  let b (z : ℕ) : ℝ := (binomialKernel m p).real {z}
  let u (z : ℕ) : ℝ := (z : ℝ) - (m : ℝ) * (p : ℝ)
  have hprob : ∑ z ∈ Finset.Iic m, b z = 1 := by
    simpa only [b, binomialOutput_dirac] using sum_Iic_binomialOutput_real_singleton m (.dirac p)
  obtain ⟨hm1, hm2, _, _⟩ := sum_binomialKernel_moments m p
  have hinv : (n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic m, b z * (1 / (3 * (((z : ℝ) + 1) / μ))) ≤
      μ / 3 := by
    have hrew : (n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic m, b z * (1 / (3 * (((z : ℝ) + 1) / μ))) =
        (μ / 3) * ((n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic m, b z * (1 / ((z : ℝ) + 1))) := by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      field_simp [hμ.ne', (by positivity : (z : ℝ) + 1 ≠ 0)]
    rw [hrew]
    exact (mul_le_mul_of_nonneg_left (sum_binomialKernel_inv_succ_le hn hp)
      (by positivity)).trans_eq
      (mul_one _)
  have hsum_L3 : -(n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic m, b z * log (((z : ℝ) + 1) / μ) ≤
      (1 / 3 : ℝ) * q + (n : ℝ) * (p : ℝ) * ((1 / 6 : ℝ) * ((m : ℝ) * (p : ℝ) * q) / μ ^ 2) := by
    have hpt (z : ℕ) : b z * (-log (((z : ℝ) + 1) / μ)) ≤
        b z * (-(1 / 3 : ℝ) - (2 / 3 : ℝ) * (u z / μ) + (1 / 6 : ℝ) * (u z ^ 2 / μ ^ 2)) +
        b z * (1 / (3 * (((z : ℝ) + 1) / μ))) := by
      have hL3 := log_ge_L3 (show 0 < ((z : ℝ) + 1) / μ by positivity)
      have hid : -(((z : ℝ) + 1) / μ) ^ 2 / 6 + ((z : ℝ) + 1) / μ - 1 / 2 =
          (1 / 3 : ℝ) + (2 / 3 : ℝ) * (u z / μ) - (1 / 6 : ℝ) * (u z ^ 2 / μ ^ 2) := by
        have hzu : (z : ℝ) + 1 = μ + u z := by dsimp [μ, u]; ring
        rw [hzu]; field_simp [hμ.ne']; ring
      have hle : -log (((z : ℝ) + 1) / μ) ≤
          (-(1 / 3 : ℝ) - (2 / 3 : ℝ) * (u z / μ) + (1 / 6 : ℝ) * (u z ^ 2 / μ ^ 2)) +
          1 / (3 * (((z : ℝ) + 1) / μ)) := by linarith
      exact (mul_le_mul_of_nonneg_left hle measureReal_nonneg).trans_eq (mul_add _ _ _)
    have hpoly : ∑ z ∈ Finset.Iic m, b z * (-(1 / 3 : ℝ) - (2 / 3 : ℝ) * (u z / μ) +
        (1 / 6 : ℝ) * (u z ^ 2 / μ ^ 2)) =
        -(1 / 3 : ℝ) + (1 / 6 : ℝ) * ((m : ℝ) * (p : ℝ) * q) / μ ^ 2 := by
      have hexp : ∑ z ∈ Finset.Iic m, b z * (-(1 / 3 : ℝ) - (2 / 3 : ℝ) * (u z / μ) +
          (1 / 6 : ℝ) * (u z ^ 2 / μ ^ 2)) =
          -(1 / 3 : ℝ) * (∑ z ∈ Finset.Iic m, b z) -
          (2 / 3 : ℝ) / μ * (∑ z ∈ Finset.Iic m, b z * u z) +
          (1 / 6 : ℝ) / μ ^ 2 * ∑ z ∈ Finset.Iic m, b z * u z ^ 2 := by
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, hprob, hm1, hm2]; ring
    have hsum_le := Finset.sum_le_sum fun z (_ : z ∈ Finset.Iic m) ↦ hpt z
    rw [Finset.sum_add_distrib, hpoly] at hsum_le
    have hmul := mul_le_mul_of_nonneg_left hsum_le hnp.le
    have hlhs_eq : (n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic m, b z * (-log (((z : ℝ) + 1) / μ)) =
        -(n : ℝ) * (p : ℝ) * ∑ z ∈ Finset.Iic m, b z * log (((z : ℝ) + 1) / μ) := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
    rw [hlhs_eq, mul_add] at hmul; linarith
  linarith

private lemma xieBarron_poly_bound {t : ℝ} (ht : 2 ≤ t) :
    (30 + 100 * t + 165 * t ^ 2 + 224 * t ^ 3 + 196 * t ^ 4 + 50 * t ^ 5 - 5 * t ^ 6) /
      (120 * t ^ 3 * (t + 1) ^ 4) ≤ √(8 * exp (-t)) := by
  let C6 : ℝ := 30 + 100 * t + 165 * t ^ 2 + 224 * t ^ 3 + 196 * t ^ 4 + 50 * t ^ 5 - 5 * t ^ 6
  rcases le_or_gt 14 t with ht14 | ht14
  · refine le_trans ?_ (sqrt_nonneg _)
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    set v : ℝ := t - 14
    have hv : 0 ≤ v := by dsimp [v]; linarith
    have hshift : C6 = -2578518 - 4242992 * v - 1269131 * v ^ 2 - 165200 * v ^ 3 -
        11004 * v ^ 4 - 370 * v ^ 5 - 5 * v ^ 6 := by
      have ht_eq : t = 14 + v := by dsimp [v]; ring
      dsimp [C6]; rw [ht_eq]; ring
    change C6 ≤ 0; rw [hshift]
    have h2 : 0 ≤ v ^ 2 := by positivity
    have h3 : 0 ≤ v ^ 3 := by positivity
    have h4 : 0 ≤ v ^ 4 := by positivity
    have h5 : 0 ≤ v ^ 5 := by positivity
    have h6 : 0 ≤ v ^ 6 := by positivity
    linarith
  · have hC6_le : C6 / (120 * t ^ 3 * (t + 1) ^ 4) ≤ 2 / t ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : 2 * (120 * t ^ 3 * (t + 1) ^ 4) - C6 * t ^ 3 =
          t ^ 3 * (210 + 860 * t + 1275 * t ^ 2 +
            t ^ 3 * ((5 * t + 12) * (t - 31 / 5) ^ 2 + (3 / 5 : ℝ) * t + 6868 / 25)) := by
        dsimp [C6]; ring
      have hnn : 0 ≤ t ^ 3 * (210 + 860 * t + 1275 * t ^ 2 +
          t ^ 3 * ((5 * t + 12) * (t - 31 / 5) ^ 2 + (3 / 5 : ℝ) * t + 6868 / 25)) := by positivity
      linarith
    refine hC6_le.trans (Real.le_sqrt_of_sq_le ?_)
    rw [div_pow, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (exp_pos t)]
    have he : exp (1 : ℝ) < 272 / 100 := by linarith [exp_one_lt_d9]
    have hexp_le (k : ℕ) (htk : t ≤ (k : ℝ)) : exp t ≤ (272 / 100 : ℝ) ^ k :=
      (exp_le_exp.mpr htk).trans ((by simp [← exp_nat_mul] : exp (k : ℝ) = (exp 1) ^ k).trans_le
        (pow_le_pow_left₀ (exp_pos 1).le he.le k))
    have hpow6 (a : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) : a ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ ha hat 6
    have heq2 : (2 : ℝ) ^ 2 * exp t ≤ 8 * t ^ 6 := by
      rcases le_or_gt t 4 with h4 | h4
      · linarith [hexp_le 4 (by norm_num; linarith), hpow6 2 (by norm_num) ht,
          show (272 / 100 : ℝ) ^ 4 < 128 by norm_num]
      · rcases le_or_gt t 8 with h8 | h8
        · linarith [hexp_le 8 (by norm_num; linarith), hpow6 4 (by norm_num) h4.le,
            show (272 / 100 : ℝ) ^ 8 < 8192 by norm_num]
        · rcases le_or_gt t 12 with h12 | h12
          · linarith [hexp_le 12 (by norm_num; linarith), hpow6 8 (by norm_num) h8.le,
              show (272 / 100 : ℝ) ^ 12 < 524288 by norm_num]
          · linarith [hexp_le 14 (by norm_num; linarith), hpow6 12 (by norm_num) h12.le,
              show (272 / 100 : ℝ) ^ 14 < 5971968 by norm_num]
    rwa [← pow_mul]

private lemma xieBarron_boundary_case {n : ℕ} (hn : 28 ≤ n) {η : ℝ}
    (hη : η ∈ Ico ((2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)) (1 / 2))
    {z : unitInterval} (hz0 : 0 < (z : ℝ)) (hz_half : (z : ℝ) ≤ 1 / 2)
    (hnz : (n : ℝ) * (z : ℝ) ≤ 2) :
    let K : ℝ := (n : ℝ) * π / (2 * exp 1)
    let L : ℝ := (1 / 2 : ℝ) * log K
    infoDensity n z (xieBarronOutput n η) ≤ L - log (1 - 2 * η) + 5 / L := by
  intro K L
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn28 : (28 : ℝ) ≤ n := mod_cast hn
  have hpi_gt : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_lt : π < 3.1416 := pi_lt_d4
  have he_gt := exp_one_gt_d9
  have he_lt := exp_one_lt_d9
  obtain ⟨hK16, hL_pos, hη_pos, h12η, hlog12η_neg, hneg_log_η⟩ :=
    xieBarron_setup hn (K := K) (L := L) rfl rfl hη
  have hK_pos : 0 < K := by linarith
  have hL_gt1 : (1 : ℝ) < L := by
    have hpow : exp 2 < 16 := by
      have h1 : exp (1 : ℝ) < 272 / 100 := by linarith
      have h2 : (exp 1) ^ 2 < (272 / 100 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ h1 (exp_pos 1).le (by norm_num)
      have hsq : exp (2 : ℝ) = (exp 1) ^ 2 := by simp [← exp_nat_mul]
      linarith [show (272 / 100 : ℝ) ^ 2 < 16 by norm_num]
    have hlog := log_lt_log (exp_pos 2) (hpow.trans hK16)
    rw [log_exp] at hlog; dsimp [L]; linarith
  let _ : IsProbabilityMeasure (xieBarronOutput n η) :=
    isProbabilityMeasure_xieBarronOutput n hη_pos.le hη.2.le
  set Q : Measure ℕ := xieBarronOutput n η
  have hQ_ne (y : ℕ) (hy : y ≤ n) : Q {y} ≠ 0 := xieBarronOutput_singleton_ne_zero hη.2 hy
  have hQ_real (y : ℕ) : Q.real {y} = (if y = 0 then η else 0) + (if y = n then η else 0) +
      (1 - 2 * η) * (refOutputMeasure n).real {y} :=
    xieBarronOutput_real_singleton hη_pos.le hη.2.le
  set M : ℝ := L - log (1 - 2 * η)
  have hQ0_ge : η ≤ Q.real {0} := by
    rw [hQ_real 0]; simp only [ite_true]
    have hnn1 : 0 ≤ if (0 : ℕ) = n then η else 0 := by split_ifs <;> positivity
    nlinarith [(measureReal_nonneg : 0 ≤ (refOutputMeasure n).real {0})]
  have hQn_ge : η ≤ Q.real {n} := by
    rw [hQ_real n]; simp only [ite_true]
    have hnn1 : 0 ≤ if n = 0 then η else 0 := by split_ifs <;> positivity
    nlinarith [(measureReal_nonneg : 0 ≤ (refOutputMeasure n).real {n})]
  have hprob : ∑ y ∈ Finset.Iic n, (binomialKernel n z).real {y} = 1 := by
    simpa only [binomialOutput_dirac] using sum_Iic_binomialOutput_real_singleton n (.dirac z)
  have hq_pos : 0 < 1 - (z : ℝ) := by linarith
  have hqn_exp : exp (-((n : ℝ) * (z : ℝ) / (1 - (z : ℝ)))) ≤ (1 - (z : ℝ)) ^ n := by
    have h1 : exp (-((z : ℝ) / (1 - (z : ℝ)))) ≤ 1 - (z : ℝ) := by
      have := add_one_le_exp ((z : ℝ) / (1 - (z : ℝ)))
      have hinv : 1 / (1 - (z : ℝ)) ≤ exp ((z : ℝ) / (1 - (z : ℝ))) := by
        have : 1 / (1 - (z : ℝ)) = (z : ℝ) / (1 - (z : ℝ)) + 1 := by field_simp [hq_pos.ne']; ring
        linarith
      rw [exp_neg, ← one_div]
      exact (one_div_le_one_div_of_le (by positivity) hinv).trans_eq (one_div_one_div _)
    have hpow := pow_le_pow_left₀ (exp_pos _).le h1 n
    rwa [← exp_nat_mul, show (n : ℝ) * -((z : ℝ) / (1 - (z : ℝ))) =
      -((n : ℝ) * (z : ℝ) / (1 - (z : ℝ))) by ring] at hpow
  rw [infoDensity_eq_sum z hQ_ne]
  have hpt0 : (binomialKernel n z).real {0} * log ((binomialKernel n z).real {0} / Q.real {0}) ≤
      (binomialKernel n z).real {0} * (M - L / 2) := by
    have hp0 : (binomialKernel n z).real {0} = (1 - (z : ℝ)) ^ n := by
      rw [binomialKernel_real_singleton]; simp
    have hp0_pos : 0 < (binomialKernel n z).real {0} := by rw [hp0]; positivity
    refine mul_le_mul_of_nonneg_left ?_ hp0_pos.le
    rw [log_div hp0_pos.ne' (lt_of_lt_of_le hη_pos hQ0_ge).ne']
    have h1 : log ((binomialKernel n z).real {0}) ≤ 0 :=
      log_nonpos hp0_pos.le (by rw [hp0]; exact pow_le_one₀ hq_pos.le (by linarith))
    have h2 : -log (Q.real {0}) ≤ -log η := neg_le_neg (log_le_log hη_pos hQ0_ge)
    dsimp [M]; linarith
  have hpt_pos (y : ℕ) (hy : y ∈ Finset.Icc 1 n) :
      (binomialKernel n z).real {y} * log ((binomialKernel n z).real {y} / Q.real {y}) ≤
      (binomialKernel n z).real {y} * (M + 1) := by
    have hyb := Finset.mem_Icc.mp hy
    have hpy_pos : 0 < (binomialKernel n z).real {y} := by
      rw [binomialKernel_real_singleton]
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hyb.2)) (pow_pos hz0 y))
        (pow_pos hq_pos (n - y))
    refine mul_le_mul_of_nonneg_left ?_ hpy_pos.le
    by_cases hyn : y = n
    · rw [hyn, log_div (hyn ▸ hpy_pos).ne' (lt_of_lt_of_le hη_pos hQn_ge).ne']
      have h1 : log ((binomialKernel n z).real {n}) ≤ 0 :=
        log_nonpos (hyn ▸ hpy_pos).le measureReal_le_one
      have h2 : -log (Q.real {n}) ≤ -log η := neg_le_neg (log_le_log hη_pos hQn_ge)
      dsimp [M]; linarith only [h1, h2, hneg_log_η, hL_gt1, hlog12η_neg]
    · have hyn_lt : y < n := lt_of_le_of_ne hyb.2 hyn
      have hny1 : 1 ≤ n - y := by omega
      have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr hyb.1
      have hny_pos : (0 : ℝ) < ((n - y : ℕ) : ℝ) := Nat.cast_pos.mpr hny1
      have hnum_le : (binomialKernel n z).real {y} ≤
          √((n : ℝ) / (2 * π * (y : ℝ) * ((n - y : ℕ) : ℝ))) :=
        (binomialKernel_real_le_envelope hn1 hyb.2 z).trans (binomialEnvelope_le hyb.1 hyn_lt)
      have hden_ge : (1 - 2 * η) / (π * √(((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2))) ≤
          Q.real {y} := by
        rw [hQ_real y]
        simp only [show y ≠ 0 by omega, hyn, ↓reduceIte, zero_add]
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
          (inv_pi_sqrt_half_le_refOutputMeasure hyb.2) h12η.le
      have hrat_le : (binomialKernel n z).real {y} / Q.real {y} ≤
          √(K * ((9 / 4 : ℝ) * exp 1)) / (1 - 2 * η) := by
        have h1 := div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        refine h1.trans ?_
        rw [div_div_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ h12η.le
        refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
          sq_sqrt (by positivity)]
        dsimp [K]
        have hf1 : ((y : ℝ) + 1 / 2) / (y : ℝ) ≤ 3 / 2 := by
          rw [div_le_iff₀ hy_pos]; have : (1 : ℝ) ≤ y := mod_cast hyb.1; linarith
        have hf2 : (((n - y : ℕ) : ℝ) + 1 / 2) / ((n - y : ℕ) : ℝ) ≤ 3 / 2 := by
          rw [div_le_iff₀ hny_pos]; have : (1 : ℝ) ≤ ((n - y : ℕ) : ℝ) := mod_cast hny1; linarith
        have hmul := mul_le_mul hf1 hf2 (by positivity) (by norm_num)
        have hid : (n : ℝ) / (2 * π * (y : ℝ) * ((n - y : ℕ) : ℝ)) *
            (π ^ 2 * (((y : ℝ) + 1 / 2) * (((n - y : ℕ) : ℝ) + 1 / 2))) =
            ((n : ℝ) * π / 2) * ((((y : ℝ) + 1 / 2) / (y : ℝ)) *
              ((((n - y : ℕ) : ℝ) + 1 / 2) / ((n - y : ℕ) : ℝ))) := by
          field_simp [pi_ne_zero, hy_pos.ne', hny_pos.ne']
        have hid2 : (n : ℝ) * π / (2 * exp 1) * (9 / 4 * exp 1) =
            ((n : ℝ) * π / 2) * (3 / 2 * (3 / 2)) := by
          field_simp [(exp_pos 1).ne']; ring
        rw [hid, hid2]
        exact mul_le_mul_of_nonneg_left hmul (by positivity)
      have hlog_le := log_le_log (div_pos hpy_pos (lt_of_lt_of_le (by positivity) hden_ge)) hrat_le
      rw [log_div (by positivity) h12η.ne', log_sqrt (by positivity),
        log_mul hK_pos.ne' (by positivity)] at hlog_le
      have h94 : log ((9 / 4 : ℝ) * exp 1) ≤ 2 := by
        have hlt : (9 / 4 : ℝ) * exp 1 < exp 2 := by
          have hsq : (2.71 : ℝ) ^ 2 < exp 2 := by
            have h2 : (2.71 : ℝ) ^ 2 < (exp 1) ^ 2 :=
              pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
            simpa [← exp_nat_mul] using h2
          nlinarith
        exact (log_lt_log (by positivity) hlt).le.trans_eq (log_exp 2)
      dsimp [M, L] at hlog_le ⊢; linarith
  have hsum_le : ∑ y ∈ Finset.Iic n, (binomialKernel n z).real {y} *
        log ((binomialKernel n z).real {y} / Q.real {y}) ≤
      M - (1 - (z : ℝ)) ^ n * (L / 2) + 1 := by
    rw [show Finset.Iic n = insert 0 (Finset.Icc 1 n) by ext; simp; omega,
      Finset.sum_insert (by simp)]
    have hrest : ∑ y ∈ Finset.Icc 1 n, (binomialKernel n z).real {y} = 1 - (1 - (z : ℝ)) ^ n := by
      have htot := hprob
      rw [show Finset.Iic n = insert 0 (Finset.Icc 1 n) by ext; simp; omega,
        Finset.sum_insert (by simp), binomialKernel_real_singleton] at htot
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, tsub_zero] at htot
      linarith
    have hs1 := (Finset.sum_le_sum hpt_pos).trans_eq (by rw [← Finset.sum_mul, hrest])
    have hp0 : (binomialKernel n z).real {0} = (1 - (z : ℝ)) ^ n := by
      rw [binomialKernel_real_singleton]; simp
    rw [hp0] at hpt0 ⊢
    have hnn : 0 ≤ (1 - (z : ℝ)) ^ n := pow_nonneg hq_pos.le n
    linarith
  have hqn_gt : (1 / 10 : ℝ) ≤ (1 - (z : ℝ)) ^ n := by
    have hz14 : (z : ℝ) ≤ 1 / 14 := by nlinarith
    have hfrac : (n : ℝ) * (z : ℝ) / (1 - (z : ℝ)) ≤ 9 / 4 := by rw [div_le_iff₀ hq_pos]; linarith
    have hexp94 : exp (-(9 / 4 : ℝ)) ≤ (1 - (z : ℝ)) ^ n :=
      (exp_le_exp.mpr (by linarith)).trans hqn_exp
    refine le_trans ?_ hexp94
    rw [exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (exp_pos _)
      (le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by norm_num) ?_)
    have hp : exp (9 / 4 : ℝ) ^ 4 = (exp 1) ^ 9 := by rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
    rw [hp]
    exact (pow_le_pow_left₀ (exp_pos 1).le (by linarith : exp 1 ≤ 272 / 100) 9).trans (by norm_num)
  have hamgm : 1 ≤ (1 - (z : ℝ)) ^ n * (L / 2) + 5 / L := by
    have hsq : 0 ≤ (√((1 - (z : ℝ)) ^ n * (L / 2)) - √(5 / L)) ^ 2 := sq_nonneg _
    have hprod : √((1 - (z : ℝ)) ^ n * (L / 2)) * √(5 / L) =
        √((5 / 2 : ℝ) * (1 - (z : ℝ)) ^ n) := by
      rw [← sqrt_mul (by positivity)]; congr 1; field_simp [hL_pos.ne']
    have hge : 1 ≤ 2 * √((5 / 2 : ℝ) * (1 - (z : ℝ)) ^ n) := by
      have := Real.le_sqrt_of_sq_le (show (1 / 2 : ℝ) ^ 2 ≤ (5 / 2 : ℝ) * (1 - (z : ℝ)) ^ n by
        linarith)
      linarith
    nlinarith [sq_sqrt (show 0 ≤ (1 - (z : ℝ)) ^ n * (L / 2) by positivity),
      sq_sqrt (show 0 ≤ 5 / L by positivity), hprod]
  linarith

private lemma xieBarron_B1_bound {n m : ℕ} {z q t : ℝ} (hn1 : 1 ≤ n) (hm : m = n - 1)
    (hz0 : 0 < z) (hz_half : z ≤ 1 / 2) (hq_pos : 0 < q) (hq_def : q = 1 - z) (ht_ge2 : 2 ≤ t)
    (hnz_eq : (n : ℝ) * z = q * t) :
    -(4 / 5 : ℝ) * q + q ^ 2 / (2 * (n : ℝ) * z) - q ^ 3 / (3 * ((n : ℝ) * z) ^ 2) +
      q ^ 4 / (4 * ((n : ℝ) * z) ^ 3) +
      (n : ℝ) * z * ((3 / 10 : ℝ) * ((m : ℝ) * z * q) / ((m : ℝ) * z + 1) ^ 2 -
        (2 / 15 : ℝ) * ((m : ℝ) * z * q * (q - z)) / ((m : ℝ) * z + 1) ^ 3 +
        (1 / 20 : ℝ) * (3 * ((m : ℝ) * z * q) ^ 2 +
          (m : ℝ) * z * q * (1 - 6 * z * q)) / ((m : ℝ) * z + 1) ^ 4) ≤
      q * (-(4 / 5 : ℝ) + 1 / (2 * t) - 1 / (3 * t ^ 2) + 1 / (4 * t ^ 3) +
        (3 / 10 : ℝ) * t ^ 2 / (t + 1) ^ 2 - (2 / 15 : ℝ) * t ^ 2 / (t + 1) ^ 3 +
        (1 / 20 : ℝ) * (3 * t ^ 3 + t ^ 2) / (t + 1) ^ 4) + 2 / (15 * (n : ℝ)) := by
  set μ₁ : ℝ := (m : ℝ) * z + 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by rw [hm, Nat.cast_sub hn1, Nat.cast_one]
  have hμ₁_eq : μ₁ = q * (t + 1) := by dsimp [μ₁]; rw [hm_eq]; linear_combination hnz_eq - hq_def
  have hq1 : q ≤ 1 := by linarith
  have hlogq : q ^ 2 / (2 * (n : ℝ) * z) - q ^ 3 / (3 * ((n : ℝ) * z) ^ 2) +
      q ^ 4 / (4 * ((n : ℝ) * z) ^ 3) =
      q * (1 / (2 * t) - 1 / (3 * t ^ 2) + 1 / (4 * t ^ 3)) := by
    rw [mul_assoc 2, hnz_eq]; field_simp [hq_pos.ne', (by linarith : t ≠ 0)]
  have he2 : (m : ℝ) * z * q ≤ q ^ 2 * t := by
    have : (m : ℝ) * z * q - q ^ 2 * t = -z * q := by rw [hm_eq]; linear_combination q * hnz_eq
    nlinarith [mul_pos hz0 hq_pos]
  have hm2_le : (n : ℝ) * z * ((3 / 10 : ℝ) * ((m : ℝ) * z * q) / μ₁ ^ 2) ≤
      q * ((3 / 10 : ℝ) * t ^ 2 / (t + 1) ^ 2) := by
    rw [hμ₁_eq, hnz_eq, mul_div_assoc', div_le_iff₀ (by positivity)]
    have hid : q * ((3 / 10 : ℝ) * t ^ 2 / (t + 1) ^ 2) * (q * (t + 1)) ^ 2 =
        q * t * ((3 / 10 : ℝ) * (q ^ 2 * t)) := by field_simp [(by linarith : t + 1 ≠ 0)]
    rw [hid]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he2 (by norm_num))
      (by positivity)
  have hm3_le : -(n : ℝ) * z * ((2 / 15 : ℝ) * ((m : ℝ) * z * q * (q - z)) / μ₁ ^ 3) ≤
      -q * ((2 / 15 : ℝ) * t ^ 2 / (t + 1) ^ 3) + 2 / (15 * (n : ℝ)) := by
    have he3 : q ^ 3 * t - q ^ 2 * z * (t + 1) ≤ (m : ℝ) * z * q * (q - z) := by
      have hid : (m : ℝ) * z * q * (q - z) - (q ^ 3 * t - q ^ 2 * z * (t + 1)) = z ^ 2 * q := by
        rw [hm_eq]; linear_combination (q * (q - z)) * hnz_eq
      nlinarith [mul_nonneg (sq_nonneg z) hq_pos.le]
    have h1 : (n : ℝ) * z * ((2 / 15 : ℝ) * (q ^ 3 * t - q ^ 2 * z * (t + 1)) / μ₁ ^ 3) ≤
        (n : ℝ) * z * ((2 / 15 : ℝ) * ((m : ℝ) * z * q * (q - z)) / μ₁ ^ 3) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left he3 (by norm_num)) (by positivity)) (by positivity)
    have h2 : (n : ℝ) * z * ((2 / 15 : ℝ) * (q ^ 3 * t - q ^ 2 * z * (t + 1)) / μ₁ ^ 3) =
        q * ((2 / 15 : ℝ) * t ^ 2 / (t + 1) ^ 3) - (2 / 15 : ℝ) * z * t / (t + 1) ^ 2 := by
      rw [hμ₁_eq, hnz_eq]; field_simp [hq_pos.ne', (by linarith : t + 1 ≠ 0)]
    have h3 : (2 / 15 : ℝ) * z * t / (t + 1) ^ 2 ≤ 2 / (15 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have ht2 : t ^ 2 ≤ (t + 1) ^ 2 := by nlinarith only [ht_ge2]
      have hmul : (n : ℝ) * z * t ≤ (t + 1) ^ 2 := by
        rw [hnz_eq]; nlinarith only [hq1, ht2, ht_ge2]
      linarith only [hmul]
    linarith only [h1, h2, h3]
  have hm4_le : (n : ℝ) * z * ((1 / 20 : ℝ) * (3 * ((m : ℝ) * z * q) ^ 2 +
      (m : ℝ) * z * q * (1 - 6 * z * q)) / μ₁ ^ 4) ≤
      q * ((1 / 20 : ℝ) * (3 * t ^ 3 + t ^ 2) / (t + 1) ^ 4) := by
    have h16 : 1 - 6 * z * q ≤ q ^ 2 := by rw [hq_def]; nlinarith only [hz0, hz_half]
    have he4 : 3 * ((m : ℝ) * z * q) ^ 2 + (m : ℝ) * z * q * (1 - 6 * z * q) ≤
        q ^ 4 * (3 * t ^ 2 + t) := by
      have hsq : ((m : ℝ) * z * q) ^ 2 ≤ (q ^ 2 * t) ^ 2 := pow_le_pow_left₀ (by positivity) he2 2
      have hlin : (m : ℝ) * z * q * (1 - 6 * z * q) ≤ q ^ 2 * t * q ^ 2 :=
        (mul_le_mul_of_nonneg_left h16 (by positivity)).trans
          (mul_le_mul_of_nonneg_right he2 (sq_nonneg q))
      linarith only [hsq, hlin]
    rw [hμ₁_eq, hnz_eq, mul_div_assoc', div_le_iff₀ (by positivity)]
    have hid : q * ((1 / 20 : ℝ) * (3 * t ^ 3 + t ^ 2) / (t + 1) ^ 4) * (q * (t + 1)) ^ 4 =
        q * t * ((1 / 20 : ℝ) * (q ^ 4 * (3 * t ^ 2 + t))) := by
      field_simp [(by linarith : t + 1 ≠ 0)]
    rw [hid]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he4 (by norm_num))
      (by positivity)
  have hdist : (n : ℝ) * z * ((3 / 10 : ℝ) * ((m : ℝ) * z * q) / μ₁ ^ 2 -
      (2 / 15 : ℝ) * ((m : ℝ) * z * q * (q - z)) / μ₁ ^ 3 +
      (1 / 20 : ℝ) * (3 * ((m : ℝ) * z * q) ^ 2 +
        (m : ℝ) * z * q * (1 - 6 * z * q)) / μ₁ ^ 4) =
      (n : ℝ) * z * ((3 / 10 : ℝ) * ((m : ℝ) * z * q) / μ₁ ^ 2) +
      -(n : ℝ) * z * ((2 / 15 : ℝ) * ((m : ℝ) * z * q * (q - z)) / μ₁ ^ 3) +
      (n : ℝ) * z * ((1 / 20 : ℝ) * (3 * ((m : ℝ) * z * q) ^ 2 +
        (m : ℝ) * z * q * (1 - 6 * z * q)) / μ₁ ^ 4) := by ring
  have hrhs_dist : q * (-(4 / 5 : ℝ) + 1 / (2 * t) - 1 / (3 * t ^ 2) + 1 / (4 * t ^ 3) +
      (3 / 10 : ℝ) * t ^ 2 / (t + 1) ^ 2 - (2 / 15 : ℝ) * t ^ 2 / (t + 1) ^ 3 +
      (1 / 20 : ℝ) * (3 * t ^ 3 + t ^ 2) / (t + 1) ^ 4) =
      -(4 / 5 : ℝ) * q + q * (1 / (2 * t) - 1 / (3 * t ^ 2) + 1 / (4 * t ^ 3)) +
      q * ((3 / 10 : ℝ) * t ^ 2 / (t + 1) ^ 2) +
      (-q * ((2 / 15 : ℝ) * t ^ 2 / (t + 1) ^ 3)) +
      q * ((1 / 20 : ℝ) * (3 * t ^ 3 + t ^ 2) / (t + 1) ^ 4) := by ring
  linarith only [hlogq, hm2_le, hm3_le, hm4_le, hdist, hrhs_dist]

private lemma xieBarron_G1_bound {n : ℕ} {z q t : ℝ} (hn_pos : (0 : ℝ) < n)
    (hz0 : 0 < z) (hq_pos : 0 < q) (hq1 : q ≤ 1) (hq_def : q = 1 - z)
    (hnz2 : 2 ≤ (n : ℝ) * z) (ht_ge2 : 2 ≤ t) (hnz_eq : (n : ℝ) * z = q * t) :
    1 / (24 * (n : ℝ) * z) + 1 / (6 * ((n : ℝ) * z) ^ 2) ≤
      q / (24 * t) + q / (6 * t ^ 2) + 1 / (3 * (n : ℝ)) := by
  have ht0 : t ≠ 0 := by linarith only [ht_ge2]
  have h1 : 1 / (24 * (n : ℝ) * z) ≤ q / (24 * t) + 1 / (12 * (n : ℝ)) := by
    have hid : 1 / (24 * (n : ℝ) * z) - q / (24 * t) = z * (2 - z) / (24 * (n : ℝ) * z) := by
      rw [mul_assoc 24, hnz_eq]; field_simp [hq_pos.ne', ht0, hz0.ne', hn_pos.ne']
      rw [hq_def]; ring
    have hle : z * (2 - z) / (24 * (n : ℝ) * z) ≤ 1 / (12 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnz_pos : 0 < (n : ℝ) * z := mul_pos hn_pos hz0
      nlinarith only [hz0, hnz_pos]
    linarith only [hid, hle]
  have h2 : 1 / (6 * ((n : ℝ) * z) ^ 2) ≤ q / (6 * t ^ 2) + 1 / (4 * (n : ℝ)) := by
    have hid : 1 / (6 * ((n : ℝ) * z) ^ 2) - q / (6 * t ^ 2) =
        z * (1 + q + q ^ 2) / (6 * ((n : ℝ) * z) ^ 2) := by
      rw [hnz_eq]; field_simp [hq_pos.ne', ht0, hz0.ne', hn_pos.ne']; rw [hq_def]; ring
    have hle : z * (1 + q + q ^ 2) / (6 * ((n : ℝ) * z) ^ 2) ≤ 1 / (4 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 1 + q + q ^ 2 ≤ 3 := by nlinarith only [hq_pos, hq1]
      have hnz_pos : 0 < (n : ℝ) * z := mul_pos hn_pos hz0
      nlinarith only [h3, hnz2, hn_pos, hnz_pos, hz0]
    linarith only [hid, hle]
  have hadd : 1 / (12 * (n : ℝ)) + 1 / (4 * (n : ℝ)) = 1 / (3 * (n : ℝ)) := by
    field_simp [hn_pos.ne']; ring
  linarith only [h1, h2, hadd]

private lemma xieBarron_interior_alg {n m : ℕ} {z q t : ℝ} (hn28 : 28 ≤ n) (hm : m = n - 1)
    (hz0 : 0 < z) (hq_pos : 0 < q) (hq_ge : 1 / 2 ≤ q) (hq_def : q = 1 - z)
    (hnz2 : 2 ≤ (n : ℝ) * z) (ht_ge2 : 2 ≤ t) (hnz_eq : (n : ℝ) * z = q * t) :
    (1 / 2 + 1 / (12 * (n : ℝ))) +
      (-(4 / 5 : ℝ) * q + q ^ 2 / (2 * (n : ℝ) * z) - q ^ 3 / (3 * ((n : ℝ) * z) ^ 2) +
        q ^ 4 / (4 * ((n : ℝ) * z) ^ 3) +
        (n : ℝ) * z * ((3 / 10 : ℝ) * ((m : ℝ) * z * q) / ((m : ℝ) * z + 1) ^ 2 -
          (2 / 15 : ℝ) * ((m : ℝ) * z * q * (q - z)) / ((m : ℝ) * z + 1) ^ 3 +
          (1 / 20 : ℝ) * (3 * ((m : ℝ) * z * q) ^ 2 +
            (m : ℝ) * z * q * (1 - 6 * z * q)) / ((m : ℝ) * z + 1) ^ 4)) +
      (-(2 / 3 : ℝ) * z + z ^ 2 / (2 * (n : ℝ) * q) +
        (n : ℝ) * q * ((1 / 6 : ℝ) * ((m : ℝ) * q * z) / ((m : ℝ) * q + 1) ^ 2)) +
      (1 / (24 * (n : ℝ) * z) + 1 / (6 * ((n : ℝ) * z) ^ 2)) +
      (1 / (24 * (n : ℝ) * q) + 1 / (6 * ((n : ℝ) * q) ^ 2)) ≤
      √(8 * exp (-t)) + 2 / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn28r : (28 : ℝ) ≤ n := mod_cast hn28
  have hm_le : (m : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have hm_eq : (m : ℝ) = (n : ℝ) - 1 := by rw [hm, Nat.cast_sub hn1, Nat.cast_one]
  have hq1 : q ≤ 1 := by linarith only [hq_def, hz0]
  have hz_half : z ≤ 1 / 2 := by linarith only [hq_def, hq_ge]
  have hB1 := xieBarron_B1_bound hn1 hm hz0 hz_half hq_pos hq_def ht_ge2 hnz_eq
  have hG1_simp := xieBarron_G1_bound hn_pos hz0 hq_pos hq1 hq_def hnz2 ht_ge2 hnz_eq
  have hB2_simp : -(2 / 3 : ℝ) * z + z ^ 2 / (2 * (n : ℝ) * q) +
      (n : ℝ) * q * ((1 / 6 : ℝ) * ((m : ℝ) * q * z) / ((m : ℝ) * q + 1) ^ 2) ≤
      -(1 / 2 : ℝ) * z + 1 / (4 * (n : ℝ)) := by
    have hμ₂_ge : (n : ℝ) * q ≤ (m : ℝ) * q + 1 := by rw [hm_eq]; linarith only [hq1]
    have h1 : (n : ℝ) * q * ((1 / 6 : ℝ) * ((m : ℝ) * q * z) / ((m : ℝ) * q + 1) ^ 2) ≤
        (1 / 6 : ℝ) * z := by
      have hnum : (n : ℝ) * q * ((1 / 6 : ℝ) * ((m : ℝ) * q * z)) ≤
          (1 / 6 : ℝ) * z * ((n : ℝ) * q) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hm_le (show 0 ≤ (1 / 6 : ℝ) * z * (n : ℝ) * q ^ 2
          by positivity)
        linarith
      have hden : ((n : ℝ) * q) ^ 2 ≤ ((m : ℝ) * q + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hμ₂_ge 2
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      exact hnum.trans (mul_le_mul_of_nonneg_left hden (by positivity))
    have h2 : z ^ 2 / (2 * (n : ℝ) * q) ≤ 1 / (4 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hz2 : z ^ 2 ≤ 1 / 4 := by nlinarith only [hz0, hz_half]
      have hnq2 : (n : ℝ) ≤ 2 * (n : ℝ) * q := by nlinarith only [hn_pos, hq_ge]
      nlinarith only [hz2, hnq2, hn_pos]
    linarith only [h1, h2]
  have hG2_simp : 1 / (24 * (n : ℝ) * q) + 1 / (6 * ((n : ℝ) * q) ^ 2) ≤ 1 / (8 * (n : ℝ)) := by
    have hnq : (n : ℝ) / 2 ≤ (n : ℝ) * q := by nlinarith only [hn_pos, hq_ge]
    have h1 : 1 / (24 * (n : ℝ) * q) ≤ 1 / (12 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hnq])
    have h2 : 1 / (6 * ((n : ℝ) * q) ^ 2) ≤ 1 / (24 * (n : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith only [hnq, hn28r])
    have hadd : 1 / (12 * (n : ℝ)) + 1 / (24 * (n : ℝ)) = 1 / (8 * (n : ℝ)) := by
      field_simp [hn_pos.ne']; ring
    linarith only [h1, h2, hadd]
  have hcomb_t : q * (1 / 2 + (-(4 / 5 : ℝ) + 1 / (2 * t) - 1 / (3 * t ^ 2) + 1 / (4 * t ^ 3) +
        (3 / 10 : ℝ) * t ^ 2 / (t + 1) ^ 2 - (2 / 15 : ℝ) * t ^ 2 / (t + 1) ^ 3 +
        (1 / 20 : ℝ) * (3 * t ^ 3 + t ^ 2) / (t + 1) ^ 4) + 1 / (24 * t) + 1 / (6 * t ^ 2)) =
      q * ((30 + 100 * t + 165 * t ^ 2 + 224 * t ^ 3 + 196 * t ^ 4 + 50 * t ^ 5 - 5 * t ^ 6) /
        (120 * t ^ 3 * (t + 1) ^ 4)) := by
    congr 1; field_simp [(by linarith : t ≠ 0), (by linarith : t + 1 ≠ 0)]; ring
  have hq_poly : q * ((30 + 100 * t + 165 * t ^ 2 + 224 * t ^ 3 + 196 * t ^ 4 + 50 * t ^ 5 -
      5 * t ^ 6) / (120 * t ^ 3 * (t + 1) ^ 4)) ≤ √(8 * exp (-t)) :=
    (mul_le_mul_of_nonneg_left (xieBarron_poly_bound ht_ge2) hq_pos.le).trans
      (mul_le_of_le_one_left (sqrt_nonneg _) hq1)
  have h1n_sum : 1 / (12 * (n : ℝ)) + 1 / (4 * (n : ℝ)) + 1 / (3 * (n : ℝ)) +
      1 / (8 * (n : ℝ)) + 2 / (15 * (n : ℝ)) ≤ 2 / (n : ℝ) := by
    have : 1 / (12 * (n : ℝ)) + 1 / (4 * (n : ℝ)) + 1 / (3 * (n : ℝ)) +
        1 / (8 * (n : ℝ)) + 2 / (15 * (n : ℝ)) = (111 / 120 : ℝ) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
  have hhalf_q : (1 / 2 : ℝ) - (1 / 2 : ℝ) * z = (1 / 2 : ℝ) * q := by rw [hq_def]; ring
  have hq_fac : (1 / 2 : ℝ) * q + q * (-(4 / 5 : ℝ) + 1 / (2 * t) - 1 / (3 * t ^ 2) +
        1 / (4 * t ^ 3) +
        (3 / 10 : ℝ) * t ^ 2 / (t + 1) ^ 2 - (2 / 15 : ℝ) * t ^ 2 / (t + 1) ^ 3 +
        (1 / 20 : ℝ) * (3 * t ^ 3 + t ^ 2) / (t + 1) ^ 4) + q / (24 * t) + q / (6 * t ^ 2) =
      q * (1 / 2 + (-(4 / 5 : ℝ) + 1 / (2 * t) - 1 / (3 * t ^ 2) + 1 / (4 * t ^ 3) +
        (3 / 10 : ℝ) * t ^ 2 / (t + 1) ^ 2 - (2 / 15 : ℝ) * t ^ 2 / (t + 1) ^ 3 +
        (1 / 20 : ℝ) * (3 * t ^ 3 + t ^ 2) / (t + 1) ^ 4) + 1 / (24 * t) +
        1 / (6 * t ^ 2)) := by ring
  linarith only [hB1, hB2_simp, hG1_simp, hG2_simp, hcomb_t, hq_poly, h1n_sum, hhalf_q, hq_fac]

private lemma sum_Iic_binomialKernel_symm (n : ℕ) (z : unitInterval) (f : ℕ → ℝ) :
    ∑ y ∈ Finset.Iic n, (binomialKernel n z).real {y} * f (n - y) =
      ∑ k ∈ Finset.Iic n, (binomialKernel n (unitInterval.symm z)).real {k} * f k :=
  Finset.sum_nbij (fun y ↦ n - y) (fun _ _ ↦ Finset.mem_Iic.mpr (Nat.sub_le n _))
    (fun y₁ hy₁ y₂ hy₂ h ↦ by
      dsimp at h; have := Finset.mem_Iic.mp hy₁; have := Finset.mem_Iic.mp hy₂; omega)
    (fun k hk ↦ ⟨n - k, Finset.mem_Iic.mpr (Nat.sub_le n k),
      Nat.sub_sub_self (Finset.mem_Iic.mp hk)⟩)
    fun y hy ↦ by rw [binomialKernel_real_singleton_symm z (Finset.mem_Iic.mp hy)]

private lemma xieBarron_interior_case {n : ℕ} (hn : 28 ≤ n) {η : ℝ}
    (hη : η ∈ Ico ((2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)) (1 / 2))
    {z : unitInterval} (hz0 : 0 < (z : ℝ)) (hz_half : (z : ℝ) ≤ 1 / 2)
    (hnz : 2 < (n : ℝ) * (z : ℝ)) :
    let K : ℝ := (n : ℝ) * π / (2 * exp 1)
    let L : ℝ := (1 / 2 : ℝ) * log K
    infoDensity n z (xieBarronOutput n η) ≤ L - log (1 - 2 * η) + 5 / L := by
  intro K L
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn28 : (28 : ℝ) ≤ n := mod_cast hn
  have hpi_gt : (3.1415 : ℝ) < π := pi_gt_d4
  have hpi_lt : π < 3.1416 := pi_lt_d4
  have he_gt := exp_one_gt_d9
  have he_lt := exp_one_lt_d9
  obtain ⟨hK16, hL_pos, hη_pos, h12η, hlog12η_neg, hneg_log_η⟩ :=
    xieBarron_setup hn (K := K) (L := L) rfl rfl hη
  have hK_pos : 0 < K := by linarith
  let _ : IsProbabilityMeasure (xieBarronOutput n η) :=
    isProbabilityMeasure_xieBarronOutput n hη_pos.le hη.2.le
  set Q : Measure ℕ := xieBarronOutput n η
  have hQ_ne (y : ℕ) (hy : y ≤ n) : Q {y} ≠ 0 := xieBarronOutput_singleton_ne_zero hη.2 hy
  have hQ_real (y : ℕ) : Q.real {y} = (if y = 0 then η else 0) + (if y = n then η else 0) +
      (1 - 2 * η) * (refOutputMeasure n).real {y} :=
    xieBarronOutput_real_singleton hη_pos.le hη.2.le
  set M : ℝ := L - log (1 - 2 * η)
  have hQ0_ge : η ≤ Q.real {0} := by
    rw [hQ_real 0]; simp only [ite_true]
    have hnn1 : 0 ≤ if (0 : ℕ) = n then η else 0 := by split_ifs <;> positivity
    nlinarith [(measureReal_nonneg : 0 ≤ (refOutputMeasure n).real {0})]
  have hQn_ge : η ≤ Q.real {n} := by
    rw [hQ_real n]; simp only [ite_true]
    have hnn1 : 0 ≤ if n = 0 then η else 0 := by split_ifs <;> positivity
    nlinarith [(measureReal_nonneg : 0 ≤ (refOutputMeasure n).real {n})]
  have hprob : ∑ y ∈ Finset.Iic n, (binomialKernel n z).real {y} = 1 := by
    simpa only [binomialOutput_dirac] using sum_Iic_binomialOutput_real_singleton n (.dirac z)
  set q : ℝ := 1 - (z : ℝ)
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_ge : (1 / 2 : ℝ) ≤ q := by dsimp [q]; linarith
  set t : ℝ := (n : ℝ) * (z : ℝ) / q
  have ht_ge2 : 2 ≤ t := by dsimp [t]; rw [le_div_iff₀ hq_pos]; nlinarith
  have hqn_exp : exp (-t) ≤ q ^ n := by
    have h1 : exp (-((z : ℝ) / q)) ≤ q := by
      have := add_one_le_exp ((z : ℝ) / q)
      have hinv : 1 / q ≤ exp ((z : ℝ) / q) := by
        have : 1 / q = (z : ℝ) / q + 1 := by
          have hq_ne : 1 - (z : ℝ) ≠ 0 := hq_pos.ne'
          dsimp [q]; field_simp [hq_ne]; ring
        linarith
      rw [exp_neg, ← one_div]
      exact (one_div_le_one_div_of_le (by positivity) hinv).trans_eq (one_div_one_div _)
    have hpow := pow_le_pow_left₀ (exp_pos _).le h1 n
    rwa [← exp_nat_mul, show (n : ℝ) * -((z : ℝ) / q) = -t by dsimp [t]; ring] at hpow
  rw [infoDensity_eq_sum z hQ_ne]
  let p (y : ℕ) : ℝ := (binomialKernel n z).real {y}
  have hpy_pos (y : ℕ) (hy : y ≤ n) : 0 < p y := by
    dsimp [p]; rw [binomialKernel_real_singleton]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hy)) (pow_pos hz0 y))
      (pow_pos hq_pos (n - y))
  let gRem (k : ℕ) : ℝ := if k = 0 then 0 else 1 / (24 * (k : ℝ)) + 1 / (576 * (k : ℝ) ^ 2)
  have hend_le : log ((refOutputMeasure n).real {0}) - log η + (1 / 2 : ℝ) * log 2 ≤ -L / 2 := by
    have href0 : (refOutputMeasure n).real {0} ≤ 2 / (π * √(n : ℝ)) := by
      refine (refOutputMeasure_le_inv_pi_sqrt_quarter (Nat.zero_le n)).trans ?_
      rw [Nat.cast_zero, zero_add, Nat.sub_zero,
        show (2 : ℝ) / (π * √(n : ℝ)) = 1 / (π * √((1 / 4 : ℝ) * (n : ℝ))) by
          rw [sqrt_mul (by norm_num), show √(1 / 4 : ℝ) = 1 / 2 by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
          field_simp [pi_ne_zero, (sqrt_pos.mpr hn_pos).ne']]
      exact one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) pi_pos.le)
    have hpos0 : 0 < (refOutputMeasure n).real {0} := ENNReal.toReal_pos
      ((refOutputMeasure_singleton_ne_zero_iff n 0).mpr (Nat.zero_le n)) (measure_ne_top _ _)
    have hlog0 := log_le_log hpos0 href0
    rw [log_div two_pos.ne' (by positivity), log_mul pi_pos.ne' (sqrt_pos.mpr hn_pos).ne',
      log_sqrt hn_pos.le] at hlog0
    have h4 : log 4 < log (π * exp 1) := log_lt_log (by norm_num) (by nlinarith)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow, Nat.cast_ofNat,
      log_mul pi_pos.ne' (exp_pos 1).ne', log_exp] at h4
    have hL_exp : L = (1 / 2 : ℝ) * log (n : ℝ) + (1 / 2 : ℝ) * log π - (1 / 2 : ℝ) * log 2 -
        1 / 2 := by
      dsimp [L, K]; rw [log_div (mul_pos hn_pos pi_pos).ne' (by positivity),
        log_mul hn_pos.ne' pi_pos.ne', log_mul two_pos.ne' (exp_pos 1).ne', log_exp]; ring
    have hL_def : L = (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1)) := rfl
    linarith only [hlog0, h4, hL_exp, hneg_log_η, hL_def]
  have hfac_n : log (n.factorial : ℝ) ≤ (1 / 2 : ℝ) * log (2 * π * (n : ℝ)) +
      (n : ℝ) * log (n : ℝ) - (n : ℝ) + 1 / (12 * (n : ℝ)) := by
    have hf := Stirling.log_stirlingSeq_formula n
    rw [log_div hn_pos.ne' (exp_pos 1).ne', log_exp, log_mul two_pos.ne' hn_pos.ne'] at hf
    have hs := log_stirlingSeq_le hn1
    rw [log_sqrt pi_pos.le] at hs
    rw [log_mul (mul_pos two_pos pi_pos).ne' hn_pos.ne', log_mul two_pos.ne' pi_pos.ne']
    linarith only [hf, hs]
  have hpt_all (y : ℕ) (hy : y ∈ Finset.Iic n) : p y * (log (p y / Q.real {y}) - M) ≤
      -(if y = 0 then p 0 * (L / 2) else 0) + p y * (1 / 2 + 1 / (12 * (n : ℝ)) +
        (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (z : ℝ)))) +
        (-((n - y : ℕ) : ℝ) * log (((n - y : ℕ) : ℝ) / ((n : ℝ) * q))) +
        gRem y + gRem (n - y)) := by
    have hy' := Finset.mem_Iic.mp hy
    have hpy0 := hpy_pos y hy'
    have href_pos : 0 < (refOutputMeasure n).real {y} := ENNReal.toReal_pos
      ((refOutputMeasure_singleton_ne_zero_iff n y).mpr hy') (measure_ne_top _ _)
    have hQ_pos : 0 < Q.real {y} := by
      rw [hQ_real y]
      have h1 : 0 ≤ if y = 0 then η else 0 := by split_ifs <;> positivity
      have h2 : 0 ≤ if y = n then η else 0 := by split_ifs <;> positivity
      nlinarith
    have hratio_ref : log (p y / (refOutputMeasure n).real {y}) =
        log π + log (n.factorial : ℝ) + (y : ℝ) * log (z : ℝ) + ((n - y : ℕ) : ℝ) * log q -
        log (Gamma ((y : ℝ) + 1 / 2)) - log (Gamma (((n - y : ℕ) : ℝ) + 1 / 2)) := by
      have hch_fac : (n.choose y : ℝ) * (y.factorial : ℝ) * ((n - y).factorial : ℝ) =
          n.factorial := mod_cast Nat.choose_mul_factorial_mul_factorial hy'
      have hrat_eq : p y / (refOutputMeasure n).real {y} =
          π * (n.factorial : ℝ) * (z : ℝ) ^ y * q ^ (n - y) /
            (Gamma ((y : ℝ) + 1 / 2) * Gamma (((n - y : ℕ) : ℝ) + 1 / 2)) := by
        dsimp [p, q]; rw [binomialKernel_real_singleton, refOutputMeasure_real_singleton hy',
          Gamma_nat_eq_factorial y, Gamma_nat_eq_factorial (n - y)]
        rw [div_div_eq_mul_div, div_eq_div_iff (mul_ne_zero (Gamma_pos_of_pos (by positivity)).ne'
            (Gamma_pos_of_pos (by positivity)).ne')
          (mul_ne_zero (Gamma_pos_of_pos (by positivity)).ne'
            (Gamma_pos_of_pos (by positivity)).ne')]
        linear_combination π * (z : ℝ) ^ y * (1 - (z : ℝ)) ^ (n - y) *
          Gamma ((y : ℝ) + 1 / 2) * Gamma (((n - y : ℕ) : ℝ) + 1 / 2) * hch_fac
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [hrat_eq, log_div (by positivity) (mul_ne_zero (Gamma_pos_of_pos (by positivity)).ne'
          (Gamma_pos_of_pos (by positivity)).ne'),
        log_mul (by positivity) (pow_pos hq_pos _).ne',
        log_mul (by positivity) (pow_pos hz0 _).ne',
        log_mul pi_pos.ne' hnf, log_pow, log_pow,
        log_mul (Gamma_pos_of_pos (by positivity)).ne' (Gamma_pos_of_pos (by positivity)).ne']
      ring
    have hgam_lb (k : ℕ) : (1 / 2 : ℝ) * log (2 * π) + (k : ℝ) * log (k : ℝ) - (k : ℝ) -
        gRem k - (if k = 0 then (1 / 2 : ℝ) * log 2 else 0) ≤ log (Gamma ((k : ℝ) + 1 / 2)) := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [Nat.cast_zero, zero_add, Gamma_one_half_eq, log_sqrt pi_pos.le, zero_mul,
          sub_zero, gRem, ite_true, log_mul two_pos.ne' pi_pos.ne']; ring_nf; exact le_rfl
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        have := log_gamma_add_half_ge hk1
        simp only [gRem, hk, ↓reduceIte]; linarith
    have hcore : log (p y / (refOutputMeasure n).real {y}) - L ≤
        1 / 2 + 1 / (12 * (n : ℝ)) + (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (z : ℝ)))) +
        (-((n - y : ℕ) : ℝ) * log (((n - y : ℕ) : ℝ) / ((n : ℝ) * q))) +
        gRem y + gRem (n - y) + (if y = 0 then (1 / 2 : ℝ) * log 2 else 0) +
        (if n - y = 0 then (1 / 2 : ℝ) * log 2 else 0) := by
      have hL_exp : L = (1 / 2 : ℝ) * log (n : ℝ) + (1 / 2 : ℝ) * log π - (1 / 2 : ℝ) * log 2 -
          1 / 2 := by
        dsimp [L, K]; rw [log_div (mul_pos hn_pos pi_pos).ne' (by positivity),
          log_mul hn_pos.ne' pi_pos.ne', log_mul two_pos.ne' (exp_pos 1).ne', log_exp]; ring
      have hsum_cast : (y : ℝ) + ((n - y : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.cast_sub hy']; ring
      have hterm_y : (y : ℝ) * log (n : ℝ) + (y : ℝ) * log (z : ℝ) - (y : ℝ) * log (y : ℝ) =
          -(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (z : ℝ))) := by
        rcases eq_or_ne y 0 with rfl | hy0; · simp
        rw [log_div (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy0)).ne' (mul_pos hn_pos hz0).ne',
          log_mul hn_pos.ne' hz0.ne']; ring
      have hterm_ny : ((n - y : ℕ) : ℝ) * log (n : ℝ) + ((n - y : ℕ) : ℝ) * log q -
          ((n - y : ℕ) : ℝ) * log ((n - y : ℕ) : ℝ) =
          -((n - y : ℕ) : ℝ) * log (((n - y : ℕ) : ℝ) / ((n : ℝ) * q)) := by
        rcases eq_or_ne (n - y) 0 with h0 | hny0; · rw [h0]; simp
        rw [log_div (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hny0)).ne' (mul_pos hn_pos hq_pos).ne',
          log_mul hn_pos.ne' hq_pos.ne']; ring
      have h2pi : log (2 * π) = log 2 + log π := log_mul two_pos.ne' pi_pos.ne'
      have h2pin : log (2 * π * (n : ℝ)) = log 2 + log π + log (n : ℝ) := by
        rw [log_mul (mul_pos two_pos pi_pos).ne' hn_pos.ne', h2pi]
      have hgy := hgam_lb y; have hgny := hgam_lb (n - y)
      rw [h2pi] at hgy hgny; rw [h2pin] at hfac_n
      have hnsplit : (n : ℝ) * log (n : ℝ) = (y : ℝ) * log (n : ℝ) +
          ((n - y : ℕ) : ℝ) * log (n : ℝ) := by rw [← add_mul, hsum_cast]
      linarith only [hratio_ref, hfac_n, hgy, hgny, hL_exp, hsum_cast, hterm_y, hterm_ny, hnsplit]
    have hlink : log (p y / Q.real {y}) - M =
        (log (p y / (refOutputMeasure n).real {y}) - L) +
        log ((refOutputMeasure n).real {y} / Q.real {y}) + log (1 - 2 * η) := by
      dsimp [M]
      rw [log_div hpy0.ne' hQ_pos.ne', log_div hpy0.ne' href_pos.ne',
        log_div href_pos.ne' hQ_pos.ne']; ring
    have hstep : log (p y / Q.real {y}) - M ≤ -(if y = 0 then L / 2 else 0) +
        (1 / 2 + 1 / (12 * (n : ℝ)) + (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (z : ℝ)))) +
        (-((n - y : ℕ) : ℝ) * log (((n - y : ℕ) : ℝ) / ((n : ℝ) * q))) +
        gRem y + gRem (n - y)) := by
      rw [hlink]
      by_cases hy0 : y = 0
      · subst hy0
        have hny_ne : n - 0 ≠ 0 := by omega
        simp only [hny_ne, ↓reduceIte] at hcore ⊢
        have hqle : log ((refOutputMeasure n).real {0} / Q.real {0}) ≤
            log ((refOutputMeasure n).real {0}) - log η := by
          rw [log_div href_pos.ne' hQ_pos.ne']; linarith [log_le_log hη_pos hQ0_ge]
        linarith only [hcore, hqle, hend_le, hlog12η_neg]
      · by_cases hyn : y = n
        · have hny0 : n - y = 0 := by omega
          simp only [hy0, hny0, ↓reduceIte] at hcore ⊢
          have href_symm : (refOutputMeasure n).real {y} = (refOutputMeasure n).real {0} := by
            rw [hyn, refOutputMeasure_real_singleton le_rfl,
              refOutputMeasure_real_singleton (Nat.zero_le n), Nat.sub_self, Nat.sub_zero]; ring
          have hqle : log ((refOutputMeasure n).real {y} / Q.real {y}) ≤
              log ((refOutputMeasure n).real {0}) - log η := by
            rw [log_div href_pos.ne' hQ_pos.ne', href_symm, hyn]
            linarith [log_le_log hη_pos hQn_ge]
          have hL_def : L = (1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1)) := rfl
          linarith only [hcore, hqle, hend_le, hlog12η_neg, hL_pos, hL_def]
        · have hny_ne : n - y ≠ 0 := by omega
          simp only [hy0, hny_ne, ↓reduceIte] at hcore ⊢
          have hQy_eq : Q.real {y} = (1 - 2 * η) * (refOutputMeasure n).real {y} := by
            rw [hQ_real y]; simp only [hy0, hyn, ↓reduceIte]; ring
          have hqeq : log ((refOutputMeasure n).real {y} / Q.real {y}) = -log (1 - 2 * η) := by
            rw [hQy_eq, log_div href_pos.ne' (mul_pos h12η href_pos).ne',
              log_mul h12η.ne' href_pos.ne']; ring
          linarith only [hcore, hqeq]
    have hmul := mul_le_mul_of_nonneg_left hstep hpy0.le
    refine hmul.trans_eq ?_; split_ifs with h0
    · subst h0; ring
    · ring
  have hsum_all : ∑ y ∈ Finset.Iic n, p y * (log (p y / Q.real {y}) - M) ≤
      -q ^ n * (L / 2) + (1 / 2 + 1 / (12 * (n : ℝ))) +
      (∑ y ∈ Finset.Icc 1 n, p y * (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (z : ℝ))))) +
      (∑ k ∈ Finset.Icc 1 n, (binomialKernel n (unitInterval.symm z)).real {k} *
        (-(k : ℝ) * log ((k : ℝ) / ((n : ℝ) * q)))) +
      (∑ y ∈ Finset.Icc 1 n, p y * (1 / (24 * (y : ℝ)) + 1 / (576 * (y : ℝ) ^ 2))) +
      (∑ k ∈ Finset.Icc 1 n, (binomialKernel n (unitInterval.symm z)).real {k} *
        (1 / (24 * (k : ℝ)) + 1 / (576 * (k : ℝ) ^ 2))) := by
    have hsum_step := Finset.sum_le_sum hpt_all
    have h0_sum : ∑ y ∈ Finset.Iic n, -(if y = 0 then p 0 * (L / 2) else 0) = -q ^ n * (L / 2) := by
      rw [Finset.sum_eq_single 0 (fun y _ hy0 ↦ by simp [hy0]) (by simp)]
      have hp0 : p 0 = q ^ n := by dsimp [p, q]; rw [binomialKernel_real_singleton]; simp
      simp only [ite_true, hp0]; ring
    have hsub0 (f : ℕ → ℝ) (hf0 : f 0 = 0) :
        ∑ k ∈ Finset.Iic n, f k = ∑ k ∈ Finset.Icc 1 n, f k :=
      (Finset.sum_subset (fun k hk ↦ Finset.mem_Iic.mpr (Finset.mem_Icc.mp hk).2) fun k hk hnk ↦ by
        have := Finset.mem_Iic.mp hk; simp only [Finset.mem_Icc, not_and, not_le] at hnk
        rw [show k = 0 by omega]; exact hf0).symm
    have hs1 : ∑ y ∈ Finset.Iic n, p y * (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (z : ℝ)))) =
        ∑ y ∈ Finset.Icc 1 n, p y * (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (z : ℝ)))) :=
      hsub0 _ (by simp)
    have hs2 : ∑ y ∈ Finset.Iic n, p y * (-((n - y : ℕ) : ℝ) *
          log (((n - y : ℕ) : ℝ) / ((n : ℝ) * q))) =
        ∑ k ∈ Finset.Icc 1 n, (binomialKernel n (unitInterval.symm z)).real {k} *
          (-(k : ℝ) * log ((k : ℝ) / ((n : ℝ) * q))) :=
      (sum_Iic_binomialKernel_symm n z fun k ↦ -(k : ℝ) * log ((k : ℝ) / ((n : ℝ) * q))).trans
        (hsub0 _ (by simp))
    have hg1 : ∑ y ∈ Finset.Iic n, p y * gRem y =
        ∑ y ∈ Finset.Icc 1 n, p y * (1 / (24 * (y : ℝ)) + 1 / (576 * (y : ℝ) ^ 2)) :=
      (hsub0 _ (by simp [gRem])).trans <| Finset.sum_congr rfl fun y hy ↦ by
        simp [gRem, show y ≠ 0 by have := (Finset.mem_Icc.mp hy).1; omega]
    have hg2 : ∑ y ∈ Finset.Iic n, p y * gRem (n - y) =
        ∑ k ∈ Finset.Icc 1 n, (binomialKernel n (unitInterval.symm z)).real {k} *
          (1 / (24 * (k : ℝ)) + 1 / (576 * (k : ℝ) ^ 2)) :=
      ((sum_Iic_binomialKernel_symm n z gRem).trans (hsub0 _ (by simp [gRem]))).trans <|
        Finset.sum_congr rfl fun k hk ↦ by
          simp [gRem, show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega]
    have hexp_sum : ∑ y ∈ Finset.Iic n, (-(if y = 0 then p 0 * (L / 2) else 0) +
        p y * (1 / 2 + 1 / (12 * (n : ℝ)) +
          (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (z : ℝ)))) +
          (-((n - y : ℕ) : ℝ) * log (((n - y : ℕ) : ℝ) / ((n : ℝ) * q))) +
          gRem y + gRem (n - y))) =
        (∑ y ∈ Finset.Iic n, -(if y = 0 then p 0 * (L / 2) else 0)) +
        (∑ y ∈ Finset.Iic n, p y) * (1 / 2 + 1 / (12 * (n : ℝ))) +
        (∑ y ∈ Finset.Iic n, p y * (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (z : ℝ))))) +
        (∑ y ∈ Finset.Iic n, p y * (-((n - y : ℕ) : ℝ) *
          log (((n - y : ℕ) : ℝ) / ((n : ℝ) * q)))) +
        (∑ y ∈ Finset.Iic n, p y * gRem y) + (∑ y ∈ Finset.Iic n, p y * gRem (n - y)) := by
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp_sum, h0_sum, hprob, one_mul, hs1, hs2, hg1, hg2] at hsum_step
    exact hsum_step
  have hB1 := expect_neg_mul_log_div_le_L5 hn1 hz0
  have hB2 := expect_neg_mul_log_div_le_L3 hn1 (show 0 < ((unitInterval.symm z : unitInterval) : ℝ)
    by rw [unitInterval.coe_symm_eq]; exact hq_pos)
  rw [unitInterval.coe_symm_eq, sub_sub_cancel] at hB2
  have hG1 := sum_binomialKernel_gamma_rem hn1 hz0
  have hG2 := sum_binomialKernel_gamma_rem hn1 (show 0 < ((unitInterval.symm z : unitInterval) : ℝ)
    by rw [unitInterval.coe_symm_eq]; exact hq_pos)
  rw [unitInterval.coe_symm_eq] at hG2
  have halg := xieBarron_interior_alg hn rfl hz0 hq_pos hq_ge rfl hnz.le ht_ge2
    (show (n : ℝ) * (z : ℝ) = q * t by dsimp [t]; field_simp [hq_pos.ne'])
  have htot_alg : -q ^ n * (L / 2) + (1 / 2 + 1 / (12 * (n : ℝ))) +
      (∑ y ∈ Finset.Icc 1 n, p y * (-(y : ℝ) * log ((y : ℝ) / ((n : ℝ) * (z : ℝ))))) +
      (∑ k ∈ Finset.Icc 1 n, (binomialKernel n (unitInterval.symm z)).real {k} *
        (-(k : ℝ) * log ((k : ℝ) / ((n : ℝ) * q)))) +
      (∑ y ∈ Finset.Icc 1 n, p y * (1 / (24 * (y : ℝ)) + 1 / (576 * (y : ℝ) ^ 2))) +
      (∑ k ∈ Finset.Icc 1 n, (binomialKernel n (unitInterval.symm z)).real {k} *
        (1 / (24 * (k : ℝ)) + 1 / (576 * (k : ℝ) ^ 2))) ≤
      -q ^ n * (L / 2) + (√(8 * exp (-t)) + 2 / (n : ℝ)) := by
    linarith only [hB1, hB2, hG1, hG2, halg]
  have hsub_le := hsum_all.trans htot_alg
  have h1L : 2 / (n : ℝ) ≤ 1 / L := by
    have hK_lt_n : K < n := by
      dsimp [K]; rw [div_lt_iff₀ (by positivity)]
      nlinarith only [hn_pos, hpi_lt, he_gt]
    have hL_lt : L < (n : ℝ) / 2 := by
      have hlog_lt := (log_lt_log hK_pos hK_lt_n).trans_le (log_le_sub_one_of_pos hn_pos)
      dsimp [L]; linarith only [hlog_lt]
    rw [div_le_div_iff₀ hn_pos hL_pos]; linarith only [hL_lt]
  have hamgm2 : √(8 * exp (-t)) ≤ q ^ n * (L / 2) + 4 / L := by
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hsq : 0 ≤ (√(q ^ n * (L / 2)) - √(4 / L)) ^ 2 := sq_nonneg _
    have hprod : √(q ^ n * (L / 2)) * √(4 / L) = √(2 * q ^ n) := by
      rw [← sqrt_mul (by positivity)]; congr 1; field_simp [hL_ne]; ring
    have h2sq : √(8 * exp (-t)) ≤ 2 * √(2 * q ^ n) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, sq_sqrt (by positivity)]; linarith only [hqn_exp]
    have hs1 := sq_sqrt (show 0 ≤ q ^ n * (L / 2) by positivity)
    have hs2 := sq_sqrt (show 0 ≤ 4 / L by positivity)
    nlinarith only [hsq, hprod, h2sq, hs1, hs2]
  have hlhs_sub : ∑ y ∈ Finset.Iic n, p y * log (p y / Q.real {y}) - M =
      ∑ y ∈ Finset.Iic n, p y * (log (p y / Q.real {y}) - M) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hprob, one_mul]
  have h5L_split : (5 : ℝ) / L = 1 / L + 4 / L := by ring
  have hM_def : M = L - log (1 - 2 * η) := rfl
  linarith only [hlhs_sub, hsub_le, h1L, hamgm2, h5L_split, hM_def]

/-- **Repaired Xie–Barron Minimax Redundancy Bound** (`\label{thm:Barron}`, Eq. (232)):
for all `28 ≤ n`, `η ∈ [(2 e / (n π)) ^ (1 / 4), 1 / 2)`, `c ∈ (0, (1 / 2) * log (n π / (2 e))]`,
and `x ∈ [0, 1]`, the boundary-corrected mixture `xieBarronOutput n η` satisfies Equation (232). -/
theorem infoDensity_xieBarronOutput_le {n : ℕ} (hn : 28 ≤ n) {η c : ℝ}
    (hη : η ∈ Ico ((2 * exp 1 / ((n : ℝ) * π)) ^ (1 / 4 : ℝ)) (1 / 2))
    (hc : c ∈ Ioc 0 ((1 / 2 : ℝ) * log ((n : ℝ) * π / (2 * exp 1)))) (x : unitInterval) :
    infoDensity n x (xieBarronOutput n η) ≤
      (1 / 2 : ℝ) * log ((n : ℝ) / (2 * π * exp 1)) + log (π / (1 - 2 * η)) + 5 / c := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set K : ℝ := (n : ℝ) * π / (2 * exp 1)
  set L : ℝ := (1 / 2 : ℝ) * log K
  obtain ⟨hK16, hL_pos, hη_pos, h12η, hlog12η_neg, hneg_log_η⟩ :=
    xieBarron_setup hn (K := K) (L := L) rfl rfl hη
  have h5c : 5 / L ≤ 5 / c := div_le_div_of_nonneg_left (by norm_num) hc.1 hc.2
  let _ : IsProbabilityMeasure (xieBarronOutput n η) :=
    isProbabilityMeasure_xieBarronOutput n hη_pos.le hη.2.le
  set Q : Measure ℕ := xieBarronOutput n η
  have hQ_ne (y : ℕ) (hy : y ≤ n) : Q {y} ≠ 0 := xieBarronOutput_singleton_ne_zero hη.2 hy
  have hrhs_eq : (1 / 2 : ℝ) * log ((n : ℝ) / (2 * π * exp 1)) + log (π / (1 - 2 * η)) + 5 / c =
      L - log (1 - 2 * η) + 5 / c := by
    dsimp [L, K]
    rw [log_div hn_pos.ne' (by positivity), log_mul (mul_pos two_pos pi_pos).ne' (exp_pos 1).ne',
      log_mul two_pos.ne' pi_pos.ne', log_div pi_pos.ne' h12η.ne',
      log_div (mul_pos hn_pos pi_pos).ne' (by positivity), log_mul hn_pos.ne' pi_pos.ne',
      log_mul two_pos.ne' (exp_pos 1).ne']; ring
  rw [hrhs_eq]
  suffices hhalf : ∀ z : unitInterval, (z : ℝ) ≤ 1 / 2 →
      infoDensity n z Q ≤ L - log (1 - 2 * η) + 5 / L by
    refine le_trans ?_ (by linarith : L - log (1 - 2 * η) + 5 / L ≤ L - log (1 - 2 * η) + 5 / c)
    rcases le_total (x : ℝ) (1 / 2) with hx_le | hx_ge
    · exact hhalf x hx_le
    · have hsymm : infoDensity n x Q = infoDensity n (unitInterval.symm x) Q := by
        rw [infoDensity_eq_sum x hQ_ne, infoDensity_eq_sum (unitInterval.symm x) hQ_ne]
        refine Finset.sum_nbij (fun y ↦ n - y)
          (fun _ _ ↦ Finset.mem_Iic.mpr (Nat.sub_le n _))
          (fun y₁ hy₁ y₂ hy₂ h ↦ by
            dsimp at h; have := Finset.mem_Iic.mp hy₁; have := Finset.mem_Iic.mp hy₂; omega)
          (fun k hk ↦ ⟨n - k, Finset.mem_Iic.mpr (Nat.sub_le n k),
            Nat.sub_sub_self (Finset.mem_Iic.mp hk)⟩) fun y hy ↦ ?_
        have hy' := Finset.mem_Iic.mp hy
        have hQ_symm : Q.real {y} = Q.real {n - y} := by
          rw [xieBarronOutput_real_singleton hη_pos.le hη.2.le,
            xieBarronOutput_real_singleton hη_pos.le hη.2.le, refOutputMeasure_real_singleton hy',
            refOutputMeasure_real_singleton (Nat.sub_le n y), Nat.sub_sub_self hy']
          have h0 : (n - y = 0) ↔ (y = n) := by omega
          have hn' : (n - y = n) ↔ (y = 0) := by omega
          simp only [h0, hn']; ring
        rw [binomialKernel_real_singleton_symm x hy', hQ_symm]
      rw [hsymm]
      exact hhalf (unitInterval.symm x) (by rw [unitInterval.coe_symm_eq]; linarith)
  intro z hz_half
  rcases eq_or_lt_of_le (unitInterval.nonneg z) with hz0 | hz0
  · have hz_eq : z = 0 := Subtype.ext hz0.symm
    have hQ0_ge : η ≤ Q.real {0} := by
      rw [xieBarronOutput_real_singleton hη_pos.le hη.2.le]; simp only [ite_true]
      have hnn1 : 0 ≤ if (0 : ℕ) = n then η else 0 := by split_ifs <;> positivity
      nlinarith [(measureReal_nonneg : 0 ≤ (refOutputMeasure n).real {0})]
    rw [hz_eq, infoDensity_eq_sum 0 hQ_ne, Finset.sum_eq_single 0
      (fun y _ hy0 ↦ by rw [binomialKernel_real_singleton]; simp [zero_pow hy0]) (by simp),
      binomialKernel_real_singleton]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, tsub_zero,
      Set.Icc.coe_zero, one_pow, one_div, log_inv]
    have hlog_le : -log (Q.real {0}) ≤ -log η := neg_le_neg (log_le_log hη_pos hQ0_ge)
    linarith [div_pos (by norm_num : (0 : ℝ) < 5) hL_pos]
  · rcases le_or_gt ((n : ℝ) * (z : ℝ)) 2 with hnz | hnz
    · exact xieBarron_boundary_case hn hη hz0 hz_half hnz
    · exact xieBarron_interior_case hn hη hz0 hz_half hnz


end Papers.arxiv_2607_02683
