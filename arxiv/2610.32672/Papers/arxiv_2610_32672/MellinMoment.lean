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

public import Papers.arxiv_2610_32672.MellinMomentBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Evaluation of the Mean Square of `Q_x(t)` (`Proposition \ref{prop:moment-formula}`, `(4.10)`)

Formalization of Section 4.3 (`\label{subsec:main-terms}`) and
`Proposition \ref{prop:moment-formula}` (`(4.10)`) of SeungJu Lee, *The Hardy--Littlewood
asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture*
(`arXiv:2610.32672`):

- `Papers.«arxiv-2610.32672».contourRemainder_weighted_mean_sq_asymptotic`:
  `∫_0^∞ g(t / T) |Q_x(t)|^2 dt = (T / 2) φ(0) ∑_n (Λ(n)^2 / n) W(n / x)^2 +`
  `(T / (2 π i)) ∫_{(2 η)} \widetilde{W^2}(z) C(z) G(1 - z) dz + O_{W, g, ε}(x^{ϑ + 1/8 + ε})`.

## Formalization notes

None.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval ComplexConjugate

namespace Papers.arxiv_2610_32672

private lemma prod_ker_integrableOn {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν)
    {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {g : ℝ → ℝ} (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h)
    {C_g4 : ℝ} (hg4 : ∀ T : ℝ, 2 ≤ T →
      IntegrableOn (fun t : ℝ ↦ |g (t / T)| * (Real.log (2 + t)) ^ 4) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), |g (t / T)| * (Real.log (2 + t)) ^ 4 ≤
        C_g4 * T * (Real.log (2 + T)) ^ 4)
    (C_log : ℝ) (hC_log : 0 < C_log)
    (hlogd : ∀ v : ℝ, ‖logDeriv riemannZeta ((sigma0 : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      C_log * (Real.log (2 + |v|)) ^ 2)
    (C_W4 : ℝ) (hC_W4 : 0 < C_W4)
    (hW_dec4 : ∀ s : ℂ, eta ≤ s.re → s.re ≤ eta →
      ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖ ≤ C_W4 * (1 + |s.im|) ^ (-4 : ℝ))
    {x : ℝ} (hx2 : 2 ≤ x) {K : ℝ} (hK_nn : 0 ≤ K) :
    let T : ℝ := 2 * Real.pi * x
    let S_K : Set ℝ := Set.Icc (-K) K
    let a_pt : ℝ → ℂ := fun y₁ ↦ (eta : ℂ) + (y₁ : ℂ) * Complex.I
    let b_pt : ℝ → ℂ := fun y₂ ↦ (eta : ℂ) + (y₂ : ℂ) * Complex.I
    let H_ker : ℝ → ℝ → ℝ → ℂ := fun y₁ y₂ t ↦
      (g (t / T) : ℂ) *
        ((x : ℂ) ^ (a_pt y₁ + b_pt y₂) *
          mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁) *
          mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂) *
          (logDeriv riemannZeta ((1 / 2 : ℂ) + a_pt y₁ + (t : ℂ) * Complex.I) *
           logDeriv riemannZeta ((1 / 2 : ℂ) + b_pt y₂ - (t : ℂ) * Complex.I)))
    Continuous (fun q : ℝ × ℝ × ℝ ↦ H_ker q.2.1 q.2.2 q.1) ∧
    IntegrableOn (fun q : ℝ × ℝ × ℝ ↦ H_ker q.2.1 q.2.2 q.1)
      (Set.Ioi 0 ×ˢ (S_K ×ˢ S_K)) := by
  intro T S_K a_pt b_pt H_ker
  have _ := hK_nn
  have hx_pos : 0 < x := by linarith
  have hT_ge2 : 2 ≤ T := by dsimp only [T]; nlinarith [Real.pi_gt_three]
  have hg_cont : ContDiff ℝ (⊤ : ℕ∞) g := by
    rcases hg with rfl | rfl
    · exact timeWeightPlus_contDiff h
    · exact timeWeightMinus_contDiff h
  have hld_cont : ContinuousOn (logDeriv riemannZeta)
      {s : ℂ | 35 / 64 < s.re ∧ s.re < 37 / 64} := by
    refine (differentiableOn_riemannZeta.deriv isOpen_ne |>.mono fun s hs ↦ ?_).continuousOn.div
      (differentiableOn_riemannZeta.mono fun s hs ↦ ?_).continuousOn fun s hs ↦
        riemannZeta_ne_zero_of_ratios hrat (by linarith [hs.1] : (35 / 64 : ℝ) ≤ s.re)
          (by linarith [hs.2] : s.re ≤ 37 / 64)
    · intro h1; have hre := congrArg Complex.re h1; simp only [one_re] at hre; linarith [hs.2]
    · intro h1; have hre := congrArg Complex.re h1; simp only [one_re] at hre; linarith [hs.2]
  have hW_diff := mellinTransform_smoothCompact_differentiable hh hW
  have hker_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ H_ker q.2.1 q.2.2 q.1) := by
    have h1 : Continuous fun q : ℝ × ℝ × ℝ ↦ (g (q.1 / T) : ℂ) :=
      Complex.continuous_ofReal.comp (hg_cont.continuous.comp (continuous_fst.div_const T))
    have h2 : Continuous fun q : ℝ × ℝ × ℝ ↦ (x : ℂ) ^ (a_pt q.2.1 + b_pt q.2.2) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
    have h3 : Continuous fun q : ℝ × ℝ × ℝ ↦ mellinTransform (fun u ↦ (W u : ℂ)) (a_pt q.2.1) :=
      hW_diff.continuous.comp (by fun_prop)
    have h4 : Continuous fun q : ℝ × ℝ × ℝ ↦ mellinTransform (fun u ↦ (W u : ℂ)) (b_pt q.2.2) :=
      hW_diff.continuous.comp (by fun_prop)
    have h5 : Continuous fun q : ℝ × ℝ × ℝ ↦
        logDeriv riemannZeta ((1 / 2 : ℂ) + a_pt q.2.1 + (q.1 : ℂ) * Complex.I) :=
      hld_cont.comp_continuous (by fun_prop) fun q ↦ by
        simp [a_pt, eta_def]; constructor <;> norm_num
    have h6 : Continuous fun q : ℝ × ℝ × ℝ ↦
        logDeriv riemannZeta ((1 / 2 : ℂ) + b_pt q.2.2 - (q.1 : ℂ) * Complex.I) :=
      hld_cont.comp_continuous (by fun_prop) fun q ↦ by
        simp [b_pt, eta_def]; constructor <;> norm_num
    exact h1.mul (((h2.mul h3).mul h4).mul (h5.mul h6))
  refine ⟨hker_cont, ?_⟩
  let M_ker : ℝ :=
    x ^ (2 * eta) * C_log ^ 2 * (1 / Real.log 2) ^ 4 * (1 + K) ^ 4 * (2 * C_W4) ^ 2 + 1
  have hm_t : IntegrableOn (fun t : ℝ ↦ |g (t / T)| * (Real.log (2 + t)) ^ 4) (Set.Ioi 0) :=
    (hg4 T hT_ge2).1
  have hm_y : IntegrableOn (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) S_K :=
    integrable_inv_one_add_sq.integrableOn
  have hm_prod : IntegrableOn (fun q : ℝ × ℝ × ℝ ↦
      (M_ker * (|g (q.1 / T)| * (Real.log (2 + q.1)) ^ 4)) *
        ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹)) (Set.Ioi 0 ×ˢ (S_K ×ˢ S_K)) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict, ← Measure.prod_restrict]
    exact (hm_t.const_mul M_ker).mul_prod (hm_y.mul_prod hm_y)
  refine hm_prod.mono' hker_cont.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem
    (measurableSet_Ioi.prod (measurableSet_Icc.prod measurableSet_Icc))] with q hq
  have ht_pos : 0 < q.1 := Set.mem_Ioi.mp hq.1
  have hy1_K : |q.2.1| ≤ K := abs_le.mpr (Set.mem_Icc.mp hq.2.1)
  have hy2_K : |q.2.2| ≤ K := abs_le.mpr (Set.mem_Icc.mp hq.2.2)
  have hpow_x : ‖(x : ℂ) ^ (a_pt q.2.1 + b_pt q.2.2)‖ = x ^ (2 * eta) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have : (a_pt q.2.1 + b_pt q.2.2).re = 2 * eta := by simp [a_pt, b_pt]; ring
    rw [this]
  have hlog1 : Real.log (2 + |q.1 + q.2.1|) ≤
      (1 / Real.log 2) * Real.log (2 + q.1) * (1 + K) := by
    have h1 := log_two_add_abs_add_le_prep q.1 q.2.1
    rw [abs_of_pos ht_pos] at h1
    have hlog_nn : 0 ≤ Real.log (2 + q.1) := Real.log_nonneg (by linarith)
    exact h1.trans (by gcongr)
  have hlog2 : Real.log (2 + |q.2.2 - q.1|) ≤
      (1 / Real.log 2) * Real.log (2 + q.1) * (1 + K) := by
    have h1 := log_two_add_abs_add_le_prep (-q.1) q.2.2
    rw [abs_neg, abs_of_pos ht_pos, show -q.1 + q.2.2 = q.2.2 - q.1 by ring] at h1
    have hlog_nn : 0 ≤ Real.log (2 + q.1) := Real.log_nonneg (by linarith)
    exact h1.trans (by gcongr)
  have hld1 := hlogd (q.1 + q.2.1)
  have hld1_eq : (1 / 2 : ℂ) + a_pt q.2.1 + (q.1 : ℂ) * Complex.I =
      (sigma0 : ℂ) + ((q.1 + q.2.1 : ℝ) : ℂ) * Complex.I := by
    rw [sigma0_def]; dsimp only [a_pt]; push_cast; ring
  rw [← hld1_eq] at hld1
  have hld2 := hlogd (q.2.2 - q.1)
  have hld2_eq : (1 / 2 : ℂ) + b_pt q.2.2 - (q.1 : ℂ) * Complex.I =
      (sigma0 : ℂ) + ((q.2.2 - q.1 : ℝ) : ℂ) * Complex.I := by
    rw [sigma0_def]; dsimp only [b_pt]; push_cast; ring
  rw [← hld2_eq] at hld2
  have hlog_nn : 0 ≤ Real.log (2 + q.1) := Real.log_nonneg (by linarith)
  have hld_prod : ‖logDeriv riemannZeta ((1 / 2 : ℂ) + a_pt q.2.1 + (q.1 : ℂ) * Complex.I)‖ *
        ‖logDeriv riemannZeta ((1 / 2 : ℂ) + b_pt q.2.2 - (q.1 : ℂ) * Complex.I)‖ ≤
      C_log ^ 2 * (1 / Real.log 2) ^ 4 * (1 + K) ^ 4 * (Real.log (2 + q.1)) ^ 4 := by
    have hp1 : Real.log (2 + |q.1 + q.2.1|) ^ 2 ≤
        (1 / Real.log 2) ^ 2 * Real.log (2 + q.1) ^ 2 * (1 + K) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (q.1 + q.2.1)])) hlog1 2
      exact h.trans_eq (by ring)
    have hp2 : Real.log (2 + |q.2.2 - q.1|) ^ 2 ≤
        (1 / Real.log 2) ^ 2 * Real.log (2 + q.1) ^ 2 * (1 + K) ^ 2 := by
      have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (q.2.2 - q.1)])) hlog2 2
      exact h.trans_eq (by ring)
    have hb1 := hld1.trans (mul_le_mul_of_nonneg_left hp1 hC_log.le)
    have hb2 := hld2.trans (mul_le_mul_of_nonneg_left hp2 hC_log.le)
    calc _ ≤ ((C_log * ((1 / Real.log 2) ^ 2 * (Real.log (2 + q.1)) ^ 2 * (1 + K) ^ 2)) *
            (C_log * ((1 / Real.log 2) ^ 2 * (Real.log (2 + q.1)) ^ 2 * (1 + K) ^ 2))) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hW_inv : ∀ y : ℝ, ‖mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      (2 * C_W4) * (1 + y ^ 2)⁻¹ := by
    intro y
    have h1 := hW_dec4 ((eta : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp)
    have him : ((eta : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him] at h1
    have hsq : (1 + y ^ 2) * (1 + |y|) ^ (-4 : ℝ) ≤ 2 := by
      have hy1 : 0 < 1 + |y| := by linarith [abs_nonneg y]
      have hle2 : (1 + |y|) ^ (-4 : ℝ) ≤ (1 + |y|) ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (by norm_num)
      have hsq2 : (1 + y ^ 2) * (1 + |y|) ^ (-2 : ℝ) ≤ 2 := by
        rw [Real.rpow_neg hy1.le, Real.rpow_two, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg y, sq_abs y]
      exact (mul_le_mul_of_nonneg_left hle2 (by positivity)).trans hsq2
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)‖ * (1 + y ^ 2)
        ≤ (C_W4 * (1 + |y|) ^ (-4 : ℝ)) * (1 + y ^ 2) := by gcongr
      _ = C_W4 * ((1 + y ^ 2) * (1 + |y|) ^ (-4 : ℝ)) := by ring
      _ ≤ C_W4 * 2 := by gcongr
      _ = 2 * C_W4 := by ring
  dsimp only [H_ker]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, hpow_x]
  calc ‖g (q.1 / T)‖ * (x ^ (2 * eta) *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) (a_pt q.2.1)‖ *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) (b_pt q.2.2)‖ *
          (‖logDeriv riemannZeta ((1 / 2 : ℂ) + a_pt q.2.1 + (q.1 : ℂ) * Complex.I)‖ *
           ‖logDeriv riemannZeta ((1 / 2 : ℂ) + b_pt q.2.2 - (q.1 : ℂ) * Complex.I)‖))
      = |g (q.1 / T)| * (x ^ (2 * eta) *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) (a_pt q.2.1)‖ *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) (b_pt q.2.2)‖ *
          (‖logDeriv riemannZeta ((1 / 2 : ℂ) + a_pt q.2.1 + (q.1 : ℂ) * Complex.I)‖ *
           ‖logDeriv riemannZeta ((1 / 2 : ℂ) + b_pt q.2.2 - (q.1 : ℂ) * Complex.I)‖)) := by
        rw [Real.norm_eq_abs]
    _ ≤ |g (q.1 / T)| * (x ^ (2 * eta) *
          ((2 * C_W4) * (1 + q.2.1 ^ 2)⁻¹) *
          ((2 * C_W4) * (1 + q.2.2 ^ 2)⁻¹) *
          (C_log ^ 2 * (1 / Real.log 2) ^ 4 * (1 + K) ^ 4 * (Real.log (2 + q.1)) ^ 4)) := by
        have hW1 := hW_inv q.2.1; have hW2 := hW_inv q.2.2; gcongr
    _ = ((x ^ (2 * eta) * C_log ^ 2 * (1 / Real.log 2) ^ 4 * (1 + K) ^ 4 * (2 * C_W4) ^ 2) *
          (|g (q.1 / T)| * (Real.log (2 + q.1)) ^ 4)) *
          ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹) := by ring
    _ ≤ (M_ker * (|g (q.1 / T)| * (Real.log (2 + q.1)) ^ 4)) *
          ((1 + q.2.1 ^ 2)⁻¹ * (1 + q.2.2 ^ 2)⁻¹) := by
        gcongr; dsimp only [M_ker]; linarith

private lemma one_add_abs_add_rpow_le {A : ℝ} (hA : 0 ≤ A) (y₁ y₂ : ℝ) :
    (1 + |y₁ + y₂|) ^ A ≤ 2 ^ A * (1 + |y₁|) ^ A * (1 + |y₂|) ^ A := by
  have h1 : 1 + |y₁ + y₂| ≤ 1 + |y₁| + |y₂| := by linarith [abs_add_le y₁ y₂]
  have h2 : 1 + |y₁| + |y₂| ≤ 2 * (1 + |y₁|) * (1 + |y₂|) := by
    nlinarith [abs_nonneg y₁, abs_nonneg y₂]
  calc (1 + |y₁ + y₂|) ^ A ≤ (2 * (1 + |y₁|) * (1 + |y₂|)) ^ A :=
        Real.rpow_le_rpow (by positivity) (h1.trans h2) hA
    _ = (2 * (1 + |y₁|)) ^ A * (1 + |y₂|) ^ A :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = 2 ^ A * (1 + |y₁|) ^ A * (1 + |y₂|) ^ A := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]

private lemma one_add_abs_rpow_neg_le_inv_sq {M : ℝ} (hM : 2 ≤ M) (t : ℝ) :
    (1 + |t|) ^ (-M) ≤ 2 * (1 + t ^ 2)⁻¹ := by
  have ht1 : 0 < 1 + |t| := by linarith [abs_nonneg t]
  have hle2 : (1 + |t|) ^ (-M) ≤ (1 + |t|) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
  refine hle2.trans ?_
  rw [Real.rpow_neg ht1.le, Real.rpow_two, ← one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  nlinarith [abs_nonneg t, sq_abs t, sq_nonneg (1 - |t|)]

private lemma moment_ibp_err_bound {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ}
    {W : ℝ → ℝ} {g : ℝ → ℝ} (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h)
    {As As_max C_ibp C_W ε x : ℝ} (hx2 : 2 ≤ x) (hAs : 0 ≤ As) (hAs_le : As ≤ As_max)
    (hC_ibp : 0 < C_ibp) (hC_W : 0 < C_W)
    (hW_dec : ∀ s : ℂ, eta ≤ s.re → s.re ≤ eta →
      ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖ ≤ C_W * (1 + |s.im|) ^ (-(As_max + 4)))
    (hibp_x : ∀ a b : ℂ, a.re = eta → b.re = eta →
      |a.im| ≤ x ^ (ν / 4) → |b.im| ≤ x ^ (ν / 4) →
      ‖∫ U in Set.Ioi (0 : ℝ), ((deriv g (U / (2 * Real.pi * x)) / (2 * Real.pi * x) : ℝ) : ℂ) *
        ((∫ t in (0 : ℝ)..U,
          logDeriv riemannZeta ((1 / 2 : ℂ) + a + (t : ℂ) * Complex.I) *
          logDeriv riemannZeta ((1 / 2 : ℂ) + b - (t : ℂ) * Complex.I)) -
          ((U : ℂ) * vonMangoldtSqDirichletSeries (a + b) +
            (2 * (Real.pi : ℂ)) ^ (a + b) * ratiosConstantFactor (a + b) *
              ((U : ℂ) ^ (1 - (a + b)) / (1 - (a + b)))))‖ ≤
        C_ibp * (1 + |a.im + b.im|) ^ As * (2 * Real.pi * x) ^ (ϑ + ε))
    (F_err : ℝ → ℝ → ℂ)
    (hF_def : ∀ y₁ y₂ : ℝ, F_err y₁ y₂ =
      ((x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
      ((∫ t in Set.Ioi (0 : ℝ), (g (t / (2 * Real.pi * x)) : ℂ) *
          (logDeriv riemannZeta ((1 / 2 : ℂ) + ((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
              (t : ℂ) * Complex.I) *
           logDeriv riemannZeta ((1 / 2 : ℂ) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I) -
              (t : ℂ) * Complex.I))) -
        (∫ t in Set.Ioi (0 : ℝ), (g (t / (2 * Real.pi * x)) : ℂ) *
          (vonMangoldtSqDirichletSeries
              (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) +
            (2 * (Real.pi : ℂ)) ^
                (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
              ratiosConstantFactor
                (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
              (t : ℂ) ^ (-(((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
                  ((eta : ℂ) + (y₂ : ℂ) * Complex.I)))))))
    (hF_int : IntegrableOn (Function.uncurry F_err)
      (Set.Icc (-(x ^ (ν / 4))) (x ^ (ν / 4)) ×ˢ Set.Icc (-(x ^ (ν / 4))) (x ^ (ν / 4)))) :
    ‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ∫ y₁ in Set.Icc (-(x ^ (ν / 4))) (x ^ (ν / 4)),
        ∫ y₂ in Set.Icc (-(x ^ (ν / 4))) (x ^ (ν / 4)), F_err y₁ y₂‖ ≤
    ((2 * Real.pi) ^ (ϑ + ε - 2) * C_ibp * C_W ^ 2 * 2 ^ As_max *
      (2 * ∫ y : ℝ, (1 + y ^ 2)⁻¹) ^ 2) * x ^ (ϑ + 1 / 8 + ε) := by
  let T : ℝ := 2 * Real.pi * x
  let K : ℝ := x ^ (ν / 4)
  let S_K : Set ℝ := Set.Icc (-K) K
  let I_inv : ℝ := ∫ y : ℝ, (1 + y ^ 2)⁻¹
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by positivity
  have hAs_max_nn : 0 ≤ As_max := hAs.trans hAs_le
  have hx_eta : x ^ (2 * eta) = x ^ (1 / 8 : ℝ) := by rw [eta_def]; norm_num
  have hI_inv_nn : 0 ≤ I_inv := integral_nonneg fun _ ↦ by positivity
  have hpt : ∀ p ∈ S_K ×ˢ S_K, ‖F_err p.1 p.2‖ ≤
      (x ^ (2 * eta) * C_ibp * C_W ^ 2 * 2 ^ As_max * T ^ (ϑ + ε)) *
        ((2 * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹)) := by
    intro p hp
    let a : ℂ := (eta : ℂ) + (p.1 : ℂ) * Complex.I
    let b : ℂ := (eta : ℂ) + (p.2 : ℂ) * Complex.I
    have ha_re : a.re = eta := by simp [a]
    have hb_re : b.re = eta := by simp [b]
    have ha_im : |a.im| ≤ K := by
      simp only [a, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, add_zero, zero_add]
      exact abs_le.mpr (Set.mem_Icc.mp hp.1)
    have hb_im : |b.im| ≤ K := by
      simp only [b, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, add_zero, zero_add]
      exact abs_le.mpr (Set.mem_Icc.mp hp.2)
    obtain ⟨_, _, _, hibp_eq⟩ := ibp_shift_time_integral hrat hg hT_pos ha_re hb_re
    have hibp_ineq := hibp_x a b ha_re hb_re ha_im hb_im
    have him_sum : a.im + b.im = p.1 + p.2 := by simp [a, b]
    rw [him_sum] at hibp_ineq
    have hdiff_norm :
        ‖(∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) *
            (logDeriv riemannZeta ((1 / 2 : ℂ) + a + (t : ℂ) * Complex.I) *
             logDeriv riemannZeta ((1 / 2 : ℂ) + b - (t : ℂ) * Complex.I))) -
          (∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) *
            (vonMangoldtSqDirichletSeries (a + b) +
              (2 * (Real.pi : ℂ)) ^ (a + b) *
                ratiosConstantFactor (a + b) * (t : ℂ) ^ (-(a + b))))‖ ≤
        C_ibp * (1 + |p.1 + p.2|) ^ As * T ^ (ϑ + ε) := by
      rw [hibp_eq, norm_neg]; exact hibp_ineq
    have hW1 := hW_dec a (by simp [a]) (by simp [a])
    have hW2 := hW_dec b (by simp [b]) (by simp [b])
    have him1 : a.im = p.1 := by simp [a]
    have him2 : b.im = p.2 := by simp [b]
    rw [him1] at hW1; rw [him2] at hW2
    have hpow_x : ‖(x : ℂ) ^ (a + b)‖ = x ^ (2 * eta) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have : (a + b).re = 2 * eta := by simp [a, b]; ring
      rw [this]
    have hpow_sum : (1 + |p.1 + p.2|) ^ As ≤
        2 ^ As_max * (1 + |p.1|) ^ As_max * (1 + |p.2|) ^ As_max :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (p.1 + p.2)]) hAs_le).trans
        (one_add_abs_add_rpow_le hAs_max_nn p.1 p.2)
    have h_inv_sq_4 : ∀ t : ℝ, (1 + |t|) ^ (-(As_max + 4)) * (1 + |t|) ^ As_max ≤
        2 * (1 + t ^ 2)⁻¹ := by
      intro t
      have ht1 : 0 < 1 + |t| := by linarith [abs_nonneg t]
      have hsum_exp : -(As_max + 4) + As_max = -4 := by ring
      have hmul_rpow := (Real.rpow_add ht1 (-(As_max + 4)) As_max).symm
      rw [hsum_exp] at hmul_rpow
      exact hmul_rpow.trans_le (one_add_abs_rpow_neg_le_inv_sq (M := 4) (by norm_num) t)
    have hleft :
        x ^ (2 * eta) * ‖mellinTransform (fun u ↦ (W u : ℂ)) a‖ *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) b‖ ≤
        x ^ (2 * eta) * (C_W * (1 + |p.1|) ^ (-(As_max + 4))) *
          (C_W * (1 + |p.2|) ^ (-(As_max + 4))) := by gcongr
    have hright := hdiff_norm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow_sum hC_ibp.le) (by positivity))
    rw [hF_def p.1 p.2]
    change ‖((x : ℂ) ^ (a + b) * mellinTransform (fun u ↦ (W u : ℂ)) a *
        mellinTransform (fun u ↦ (W u : ℂ)) b) * _‖ ≤ _
    rw [norm_mul, norm_mul, norm_mul, hpow_x]
    calc (x ^ (2 * eta) * ‖mellinTransform (fun u ↦ (W u : ℂ)) a‖ *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) b‖) * _
        ≤ (x ^ (2 * eta) * (C_W * (1 + |p.1|) ^ (-(As_max + 4))) *
            (C_W * (1 + |p.2|) ^ (-(As_max + 4)))) *
            (C_ibp * (2 ^ As_max * (1 + |p.1|) ^ As_max * (1 + |p.2|) ^ As_max) *
              T ^ (ϑ + ε)) := mul_le_mul hleft hright (norm_nonneg _) (by positivity)
      _ = (x ^ (2 * eta) * C_ibp * C_W ^ 2 * 2 ^ As_max * T ^ (ϑ + ε)) *
            (((1 + |p.1|) ^ (-(As_max + 4)) * (1 + |p.1|) ^ As_max) *
              ((1 + |p.2|) ^ (-(As_max + 4)) * (1 + |p.2|) ^ As_max)) := by ring
      _ ≤ (x ^ (2 * eta) * C_ibp * C_W ^ 2 * 2 ^ As_max * T ^ (ϑ + ε)) *
            ((2 * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (h_inv_sq_4 p.1) (h_inv_sq_4 p.2) (by positivity) (by positivity))
            (by positivity)
  have hint_norm :
      ‖∫ y₁ in S_K, ∫ y₂ in S_K, F_err y₁ y₂‖ ≤
      (x ^ (2 * eta) * C_ibp * C_W ^ 2 * 2 ^ As_max * T ^ (ϑ + ε)) * (2 * I_inv) ^ 2 := by
    have hm_full := (integrable_inv_one_add_sq.const_mul 2).mul_prod
      (integrable_inv_one_add_sq.const_mul 2)
    have hm_full_mul : Integrable (fun p : ℝ × ℝ ↦
        (x ^ (2 * eta) * C_ibp * C_W ^ 2 * 2 ^ As_max * T ^ (ϑ + ε)) *
          ((2 * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹))) :=
      (hm_full.const_mul (x ^ (2 * eta) * C_ibp * C_W ^ 2 * 2 ^ As_max * T ^ (ϑ + ε)))
    have hF_err_prod : IntegrableOn (fun p : ℝ × ℝ ↦ F_err p.1 p.2) (S_K ×ˢ S_K)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hF_int
    have hset : ∫ p in S_K ×ˢ S_K, F_err p.1 p.2 = ∫ y₁ in S_K, ∫ y₂ in S_K, F_err y₁ y₂ := by
      rw [Measure.volume_eq_prod ℝ ℝ]; exact MeasureTheory.setIntegral_prod _ hF_err_prod
    rw [← hset]
    have h1 := (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.setIntegral_mono_on hF_int.norm hm_full_mul.integrableOn
        (measurableSet_Icc.prod measurableSet_Icc) hpt)
    have h2 := MeasureTheory.setIntegral_le_integral (s := S_K ×ˢ S_K) hm_full_mul
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
    have h3 : ∫ p : ℝ × ℝ, (x ^ (2 * eta) * C_ibp * C_W ^ 2 * 2 ^ As_max * T ^ (ϑ + ε)) *
          ((2 * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹)) =
        (x ^ (2 * eta) * C_ibp * C_W ^ 2 * 2 ^ As_max * T ^ (ϑ + ε)) * (2 * I_inv) ^ 2 := by
      rw [MeasureTheory.integral_const_mul, Measure.volume_eq_prod ℝ ℝ,
        MeasureTheory.integral_prod_mul (f := fun y : ℝ ↦ 2 * (1 + y ^ 2)⁻¹)
          (g := fun y : ℝ ↦ 2 * (1 + y ^ 2)⁻¹),
        MeasureTheory.integral_const_mul]
      dsimp only [I_inv]; ring
    exact h1.trans (h2.trans_eq h3)
  have hT_pow_eq : T ^ (ϑ + ε) = (2 * Real.pi) ^ (ϑ + ε) * x ^ (ϑ + ε) := by
    dsimp only [T]; exact Real.mul_rpow (by positivity) hx_pos.le
  have hpow_tot : x ^ (2 * eta) * x ^ (ϑ + ε) = x ^ (ϑ + 1 / 8 + ε) := by
    rw [hx_eta, ← Real.rpow_add hx_pos]; congr 1; ring
  have hpi_norm : ‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ)‖ = (2 * Real.pi) ^ (-(2 : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div,
      Real.rpow_neg (by positivity), Real.rpow_two]
  rw [norm_mul, hpi_norm]
  have hpi_comb : (2 * Real.pi) ^ (-(2 : ℝ)) * (2 * Real.pi) ^ (ϑ + ε) =
      (2 * Real.pi) ^ (ϑ + ε - 2) := by
    rw [← Real.rpow_add (by positivity : 0 < 2 * Real.pi)]; congr 1; ring
  calc (2 * Real.pi) ^ (-(2 : ℝ)) * ‖∫ y₁ in S_K, ∫ y₂ in S_K, F_err y₁ y₂‖
      ≤ (2 * Real.pi) ^ (-(2 : ℝ)) *
          ((x ^ (2 * eta) * C_ibp * C_W ^ 2 * 2 ^ As_max * T ^ (ϑ + ε)) * (2 * I_inv) ^ 2) :=
        mul_le_mul_of_nonneg_left hint_norm (by positivity)
    _ = ((2 * Real.pi) ^ (-(2 : ℝ)) * (2 * Real.pi) ^ (ϑ + ε)) * C_ibp * C_W ^ 2 *
          2 ^ As_max * (2 * I_inv) ^ 2 * (x ^ (2 * eta) * x ^ (ϑ + ε)) := by
        rw [hT_pow_eq]; ring
    _ = ((2 * Real.pi) ^ (ϑ + ε - 2) * C_ibp * C_W ^ 2 * 2 ^ As_max * (2 * I_inv) ^ 2) *
          x ^ (ϑ + 1 / 8 + ε) := by
        rw [hpi_comb, hpow_tot]

private lemma moment_F1_F2_integrable {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) {ν As_max CC CG C_D C_W_tail x : ℝ}
    (hν_lo : 0 < ν) (hAs_max_nn : 0 ≤ As_max) (hCC : 0 < CC) (hCG : 0 < CG)
    (hC_D : 0 < C_D) (hC_W_tail : 0 < C_W_tail) (hx2 : 2 ≤ x)
    (hC_bd : ∀ s : ℂ, s.re = 2 * eta →
      ‖ratiosConstantFactor s‖ ≤ CC * (1 + |s.im|) ^ As_max)
    (hG_bd : ∀ s : ℂ, 7 / 8 ≤ s.re → s.re ≤ 7 / 8 →
      ‖weightMellinG g s‖ ≤ CG * (1 + |s.im|)⁻¹)
    (hD_bd : ∀ s : ℂ, s.re = 2 * eta → ‖vonMangoldtSqDirichletSeries s‖ ≤ C_D)
    (hW_dec_tail : ∀ s : ℂ, eta ≤ s.re → s.re ≤ eta →
      ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖ ≤
        C_W_tail * (1 + |s.im|) ^ (-(As_max + (4 / ν + 4)))) :
    let T : ℝ := 2 * Real.pi * x
    let a_pt : ℝ → ℂ := fun y₁ ↦ (eta : ℂ) + (y₁ : ℂ) * Complex.I
    let b_pt : ℝ → ℂ := fun y₂ ↦ (eta : ℂ) + (y₂ : ℂ) * Complex.I
    let F₁ : ℝ → ℝ → ℂ := fun y₁ y₂ ↦
      (T : ℂ) * weightMellinG g 1 *
        ((x : ℂ) ^ (a_pt y₁ + b_pt y₂) *
          mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁) *
          mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂) *
          vonMangoldtSqDirichletSeries (a_pt y₁ + b_pt y₂))
    let F₂ : ℝ → ℝ → ℂ := fun y₁ y₂ ↦
      (T : ℂ) *
        ((x : ℂ) ^ (a_pt y₁ + b_pt y₂) *
          mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁) *
          mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂) *
          ((2 * (Real.pi : ℂ) / (T : ℂ)) ^ (a_pt y₁ + b_pt y₂) *
            ratiosConstantFactor (a_pt y₁ + b_pt y₂) *
            weightMellinG g (1 - (a_pt y₁ + b_pt y₂))))
    Integrable (Function.uncurry F₁) ∧
    Integrable (Function.uncurry F₂) ∧
    (∀ y₁ y₂ : ℝ, ‖(1 / (T : ℂ)) * F₁ y₁ y₂‖ ≤
      (‖weightMellinG g 1‖ * C_D) *
        (C_W_tail * (1 + |y₁|) ^ (-(As_max + (4 / ν + 4))) *
          (C_W_tail * (1 + |y₂|) ^ (-(As_max + (4 / ν + 4)))) *
          (x ^ (1 / 8 : ℝ) * ((1 + |y₁ + y₂|) ^ As_max)))) ∧
    (∀ y₁ y₂ : ℝ, ‖(1 / (T : ℂ)) * F₂ y₁ y₂‖ ≤
      (CC * CG) *
        (C_W_tail * (1 + |y₁|) ^ (-(As_max + (4 / ν + 4))) *
          (C_W_tail * (1 + |y₂|) ^ (-(As_max + (4 / ν + 4)))) *
          (x ^ (1 / 8 : ℝ) * ((1 + |y₁ + y₂|) ^ As_max)))) ∧
    Integrable (Function.uncurry (fun y₁ y₂ ↦
      (1 / ((T * (‖weightMellinG g 1‖ * C_D + 1) : ℝ) : ℂ)) * F₁ y₁ y₂)) ∧
    Integrable (Function.uncurry (fun y₁ y₂ ↦
      (1 / ((T * (CC * CG + 1) : ℝ) : ℂ)) * F₂ y₁ y₂)) := by
  intro T a_pt b_pt F₁ F₂
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith
  have hT_pos : 0 < T := by positivity
  let M_tail : ℝ := 4 / ν + 4
  have hW_diff : Differentiable ℂ (mellinTransform (fun u ↦ (W u : ℂ))) :=
    mellinTransform_smoothCompact_differentiable hh hW
  have hF₁_cont : Continuous (Function.uncurry F₁) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ (x : ℂ) ^ (a_pt p.1 + b_pt p.2) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
    have h2 : Continuous fun p : ℝ × ℝ ↦ mellinTransform (fun u ↦ (W u : ℂ)) (a_pt p.1) :=
      hW_diff.continuous.comp (by fun_prop)
    have h3 : Continuous fun p : ℝ × ℝ ↦ mellinTransform (fun u ↦ (W u : ℂ)) (b_pt p.2) :=
      hW_diff.continuous.comp (by fun_prop)
    have h4 : Continuous fun p : ℝ × ℝ ↦ vonMangoldtSqDirichletSeries (a_pt p.1 + b_pt p.2) :=
      continuousOn_vonMangoldtSqDirichletSeries.comp_continuous (by fun_prop) fun p ↦ by
        simp [a_pt, b_pt]; ring_nf; exact le_rfl
    exact continuous_const.mul (((h1.mul h2).mul h3).mul h4)
  have hF₂_cont : Continuous (Function.uncurry F₂) := by
    have h1 : Continuous fun p : ℝ × ℝ ↦ (x : ℂ) ^ (a_pt p.1 + b_pt p.2) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
    have h2 : Continuous fun p : ℝ × ℝ ↦ mellinTransform (fun u ↦ (W u : ℂ)) (a_pt p.1) :=
      hW_diff.continuous.comp (by fun_prop)
    have h3 : Continuous fun p : ℝ × ℝ ↦ mellinTransform (fun u ↦ (W u : ℂ)) (b_pt p.2) :=
      hW_diff.continuous.comp (by fun_prop)
    have h4 : Continuous fun p : ℝ × ℝ ↦
        (2 * (Real.pi : ℂ) / (T : ℂ)) ^ (a_pt p.1 + b_pt p.2) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (div_ne_zero
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        (Complex.ofReal_ne_zero.mpr hT_pos.ne')))
    have h5 : Continuous fun p : ℝ × ℝ ↦ ratiosConstantFactor (a_pt p.1 + b_pt p.2) :=
      continuousOn_ratiosConstantFactor.comp_continuous (by fun_prop) fun p ↦ by
        simp [a_pt, b_pt]; ring
    have h6 : Continuous fun p : ℝ × ℝ ↦ weightMellinG g (1 - (a_pt p.1 + b_pt p.2)) :=
      (weightMellinG_continuousOn_strip hg (a := 7 / 8) (b := 7 / 8) (by norm_num)).comp_continuous
        (by fun_prop) fun p ↦ by simp [a_pt, b_pt, eta_def]; norm_num
    exact continuous_const.mul (((h1.mul h2).mul h3).mul ((h4.mul h5).mul h6))
  have hF₁_bd : ∀ y₁ y₂ : ℝ, ‖(1 / (T : ℂ)) * F₁ y₁ y₂‖ ≤
      (‖weightMellinG g 1‖ * C_D) *
        (C_W_tail * (1 + |y₁|) ^ (-(As_max + M_tail)) *
          (C_W_tail * (1 + |y₂|) ^ (-(As_max + M_tail))) *
          (x ^ (1 / 8 : ℝ) * ((1 + |y₁ + y₂|) ^ As_max))) := by
    intro y₁ y₂
    have hpow_x : ‖(x : ℂ) ^ (a_pt y₁ + b_pt y₂)‖ = x ^ (1 / 8 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have : (a_pt y₁ + b_pt y₂).re = 1 / 8 := by simp [a_pt, b_pt, eta_def]; norm_num
      rw [this]
    have hW1 := hW_dec_tail (a_pt y₁) (by simp [a_pt]) (by simp [a_pt])
    have hW2 := hW_dec_tail (b_pt y₂) (by simp [b_pt]) (by simp [b_pt])
    have him1 : (a_pt y₁).im = y₁ := by simp [a_pt]
    have him2 : (b_pt y₂).im = y₂ := by simp [b_pt]
    rw [him1] at hW1; rw [him2] at hW2
    have hD1 := hD_bd (a_pt y₁ + b_pt y₂) (by simp [a_pt, b_pt]; ring)
    have hAs1 : 1 ≤ (1 + |y₁ + y₂|) ^ As_max :=
      Real.one_le_rpow (by linarith [abs_nonneg (y₁ + y₂)]) hAs_max_nn
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
    have hsimpl : (1 / (T : ℂ)) * F₁ y₁ y₂ = weightMellinG g 1 *
        ((x : ℂ) ^ (a_pt y₁ + b_pt y₂) *
          mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁) *
          mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂) *
          vonMangoldtSqDirichletSeries (a_pt y₁ + b_pt y₂)) := by
      dsimp only [F₁]; field_simp [hT_ne]
    rw [hsimpl, norm_mul, norm_mul, norm_mul, norm_mul, hpow_x]
    calc ‖weightMellinG g 1‖ *
          (x ^ (1 / 8 : ℝ) * ‖mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁)‖ *
            ‖mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂)‖ *
            ‖vonMangoldtSqDirichletSeries (a_pt y₁ + b_pt y₂)‖)
        ≤ ‖weightMellinG g 1‖ *
            (x ^ (1 / 8 : ℝ) * (C_W_tail * (1 + |y₁|) ^ (-(As_max + M_tail))) *
              (C_W_tail * (1 + |y₂|) ^ (-(As_max + M_tail))) * C_D) := by gcongr
      _ ≤ ‖weightMellinG g 1‖ *
            (x ^ (1 / 8 : ℝ) * (C_W_tail * (1 + |y₁|) ^ (-(As_max + M_tail))) *
              (C_W_tail * (1 + |y₂|) ^ (-(As_max + M_tail))) * C_D) *
            ((1 + |y₁ + y₂|) ^ As_max) := le_mul_of_one_le_right (by positivity) hAs1
      _ = _ := by ring
  have hF₂_bd : ∀ y₁ y₂ : ℝ, ‖(1 / (T : ℂ)) * F₂ y₁ y₂‖ ≤
      (CC * CG) *
        (C_W_tail * (1 + |y₁|) ^ (-(As_max + M_tail)) *
          (C_W_tail * (1 + |y₂|) ^ (-(As_max + M_tail))) *
          (x ^ (1 / 8 : ℝ) * ((1 + |y₁ + y₂|) ^ As_max))) := by
    intro y₁ y₂
    have hpow_cancel : (x : ℂ) ^ (a_pt y₁ + b_pt y₂) *
        (2 * (Real.pi : ℂ) / (T : ℂ)) ^ (a_pt y₁ + b_pt y₂) = 1 := by
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
      have hxinv_pos : 0 < x⁻¹ := inv_pos.mpr hx_pos
      have hdiv : (2 * (Real.pi : ℂ) / (T : ℂ)) = ((x⁻¹ : ℝ) : ℂ) := by
        dsimp only [T]; push_cast; field_simp [hpi_ne, hx_ne]
      rw [hdiv, ← Complex.mul_cpow_ofReal_nonneg hx_pos.le hxinv_pos.le,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hx_pos.ne', Complex.ofReal_one, Complex.one_cpow]
    have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT_pos.ne'
    have hsimpl : (1 / (T : ℂ)) * F₂ y₁ y₂ =
        mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁) *
        mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂) *
        ratiosConstantFactor (a_pt y₁ + b_pt y₂) *
        weightMellinG g (1 - (a_pt y₁ + b_pt y₂)) := by
      dsimp only [F₂]
      calc (1 / (T : ℂ)) * ((T : ℂ) * ((x : ℂ) ^ (a_pt y₁ + b_pt y₂) *
              mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁) *
              mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂) *
              ((2 * (Real.pi : ℂ) / (T : ℂ)) ^ (a_pt y₁ + b_pt y₂) *
                ratiosConstantFactor (a_pt y₁ + b_pt y₂) *
                weightMellinG g (1 - (a_pt y₁ + b_pt y₂)))))
          = ((x : ℂ) ^ (a_pt y₁ + b_pt y₂) *
              (2 * (Real.pi : ℂ) / (T : ℂ)) ^ (a_pt y₁ + b_pt y₂)) *
              (mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁) *
                mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂) *
                ratiosConstantFactor (a_pt y₁ + b_pt y₂) *
                weightMellinG g (1 - (a_pt y₁ + b_pt y₂))) := by
              field_simp [hT_ne]
        _ = _ := by rw [hpow_cancel, one_mul]
    have hW1 := hW_dec_tail (a_pt y₁) (by simp [a_pt]) (by simp [a_pt])
    have hW2 := hW_dec_tail (b_pt y₂) (by simp [b_pt]) (by simp [b_pt])
    have him1 : (a_pt y₁).im = y₁ := by simp [a_pt]
    have him2 : (b_pt y₂).im = y₂ := by simp [b_pt]
    rw [him1] at hW1; rw [him2] at hW2
    have hC1 := hC_bd (a_pt y₁ + b_pt y₂) (by simp [a_pt, b_pt]; ring)
    have himC : (a_pt y₁ + b_pt y₂).im = y₁ + y₂ := by simp [a_pt, b_pt]
    rw [himC] at hC1
    have hG1 := hG_bd (1 - (a_pt y₁ + b_pt y₂)) (by simp [a_pt, b_pt, eta_def]; norm_num)
      (by simp [a_pt, b_pt, eta_def]; norm_num)
    have hG1' : ‖weightMellinG g (1 - (a_pt y₁ + b_pt y₂))‖ ≤ CG :=
      hG1.trans (mul_le_of_le_one_right hCG.le
        (inv_le_one_of_one_le₀ (by linarith [abs_nonneg (1 - (a_pt y₁ + b_pt y₂)).im])))
    have hx_ge_one : 1 ≤ x ^ (1 / 8 : ℝ) := Real.one_le_rpow hx_ge1 (by norm_num)
    rw [hsimpl, norm_mul, norm_mul, norm_mul]
    calc ‖mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁)‖ *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂)‖ *
          ‖ratiosConstantFactor (a_pt y₁ + b_pt y₂)‖ *
          ‖weightMellinG g (1 - (a_pt y₁ + b_pt y₂))‖
        ≤ (C_W_tail * (1 + |y₁|) ^ (-(As_max + M_tail))) *
            (C_W_tail * (1 + |y₂|) ^ (-(As_max + M_tail))) *
            (CC * (1 + |y₁ + y₂|) ^ As_max) * CG := by gcongr
      _ ≤ (C_W_tail * (1 + |y₁|) ^ (-(As_max + M_tail))) *
            (C_W_tail * (1 + |y₂|) ^ (-(As_max + M_tail))) *
            (CC * (1 + |y₁ + y₂|) ^ As_max) * CG * x ^ (1 / 8 : ℝ) :=
          le_mul_of_one_le_right (by positivity) hx_ge_one
      _ = _ := by ring
  have hjoint_of_bd : ∀ (G : ℝ → ℝ → ℂ) (K₀ : ℝ), 0 ≤ K₀ →
      Continuous (Function.uncurry G) →
      (∀ y₁ y₂ : ℝ, ‖G y₁ y₂‖ ≤ K₀ * (C_W_tail * (1 + |y₁|) ^ (-(As_max + M_tail)) *
        (C_W_tail * (1 + |y₂|) ^ (-(As_max + M_tail))) *
        (x ^ (1 / 8 : ℝ) * ((1 + |y₁ + y₂|) ^ As_max)))) →
      Integrable (Function.uncurry G) := by
    intro G K₀ _ hG_cont hG_bd
    let M_maj : ℝ := K₀ * C_W_tail ^ 2 * 2 ^ As_max * 4 * x ^ (1 / 8 : ℝ) + 1
    have hm1 : Integrable (fun y : ℝ ↦ M_maj * (1 + y ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul M_maj
    refine (hm1.mul_prod integrable_inv_one_add_sq).mono hG_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : (1 + |p.1 + p.2|) ^ As_max ≤
        2 ^ As_max * (1 + |p.1|) ^ As_max * (1 + |p.2|) ^ As_max :=
      one_add_abs_add_rpow_le hAs_max_nn p.1 p.2
    have h_inv_sq : ∀ t : ℝ, (1 + |t|) ^ (-M_tail) ≤ 2 * (1 + t ^ 2)⁻¹ := fun t ↦
      one_add_abs_rpow_neg_le_inv_sq
        (by dsimp only [M_tail]; linarith [div_pos (by norm_num : (0 : ℝ) < 4) hν_lo]) t
    have hy1_pos : 0 < 1 + |p.1| := by linarith [abs_nonneg p.1]
    have hy2_pos : 0 < 1 + |p.2| := by linarith [abs_nonneg p.2]
    have hr1 : (1 + |p.1|) ^ (-(As_max + M_tail)) * (1 + |p.1|) ^ As_max =
        (1 + |p.1|) ^ (-M_tail) := by rw [← Real.rpow_add hy1_pos]; congr 1; ring
    have hr2 : (1 + |p.2|) ^ (-(As_max + M_tail)) * (1 + |p.2|) ^ As_max =
        (1 + |p.2|) ^ (-M_tail) := by rw [← Real.rpow_add hy2_pos]; congr 1; ring
    calc ‖G p.1 p.2‖
        ≤ K₀ * (C_W_tail * (1 + |p.1|) ^ (-(As_max + M_tail)) *
            (C_W_tail * (1 + |p.2|) ^ (-(As_max + M_tail))) *
            (x ^ (1 / 8 : ℝ) * ((1 + |p.1 + p.2|) ^ As_max))) := hG_bd p.1 p.2
      _ ≤ K₀ * (C_W_tail * (1 + |p.1|) ^ (-(As_max + M_tail)) *
            (C_W_tail * (1 + |p.2|) ^ (-(As_max + M_tail))) *
            (x ^ (1 / 8 : ℝ) * (2 ^ As_max * (1 + |p.1|) ^ As_max * (1 + |p.2|) ^ As_max))) := by
          gcongr
      _ = (K₀ * C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ)) *
            ((1 + |p.1|) ^ (-M_tail) * (1 + |p.2|) ^ (-M_tail)) := by rw [← hr1, ← hr2]; ring
      _ ≤ (K₀ * C_W_tail ^ 2 * 2 ^ As_max * x ^ (1 / 8 : ℝ)) *
            ((2 * (1 + p.1 ^ 2)⁻¹) * (2 * (1 + p.2 ^ 2)⁻¹)) := by
          gcongr <;> [exact h_inv_sq p.1; exact h_inv_sq p.2]
      _ = ((K₀ * C_W_tail ^ 2 * 2 ^ As_max * 4 * x ^ (1 / 8 : ℝ)) * (1 + p.1 ^ 2)⁻¹) *
            (1 + p.2 ^ 2)⁻¹ := by ring
      _ ≤ (M_maj * (1 + p.1 ^ 2)⁻¹) * (1 + p.2 ^ 2)⁻¹ := by
          gcongr; dsimp only [M_maj]; linarith
  have hG₁_int : Integrable (Function.uncurry (fun y₁ y₂ ↦ (1 / (T : ℂ)) * F₁ y₁ y₂)) :=
    hjoint_of_bd _ (‖weightMellinG g 1‖ * C_D) (by positivity)
      (continuous_const.mul hF₁_cont) hF₁_bd
  have hG₂_int : Integrable (Function.uncurry (fun y₁ y₂ ↦ (1 / (T : ℂ)) * F₂ y₁ y₂)) :=
    hjoint_of_bd _ (CC * CG) (by positivity) (continuous_const.mul hF₂_cont) hF₂_bd
  have hF₁_int : Integrable (Function.uncurry F₁) := by
    have heq : Function.uncurry F₁ = fun p : ℝ × ℝ ↦
        (T : ℂ) * ((1 / (T : ℂ)) * Function.uncurry F₁ p) := by
      ext p; field_simp [Complex.ofReal_ne_zero.mpr hT_pos.ne']
    rw [heq]; exact hG₁_int.const_mul (T : ℂ)
  have hF₂_int : Integrable (Function.uncurry F₂) := by
    have heq : Function.uncurry F₂ = fun p : ℝ × ℝ ↦
        (T : ℂ) * ((1 / (T : ℂ)) * Function.uncurry F₂ p) := by
      ext p; field_simp [Complex.ofReal_ne_zero.mpr hT_pos.ne']
    rw [heq]; exact hG₂_int.const_mul (T : ℂ)
  let K₁ : ℝ := ‖weightMellinG g 1‖ * C_D + 1
  let K₂ : ℝ := CC * CG + 1
  have hG₁_int_K : Integrable
      (Function.uncurry (fun y₁ y₂ ↦ (1 / ((T * K₁ : ℝ) : ℂ)) * F₁ y₁ y₂)) := by
    have heq : Function.uncurry (fun y₁ y₂ ↦ (1 / ((T * K₁ : ℝ) : ℂ)) * F₁ y₁ y₂) =
        fun p : ℝ × ℝ ↦ (1 / (K₁ : ℂ)) * ((1 / (T : ℂ)) * Function.uncurry F₁ p) := by
      ext p; simp only [Function.uncurry, Complex.ofReal_mul, one_div, mul_inv]; ring
    rw [heq]; exact hG₁_int.const_mul _
  have hG₂_int_K : Integrable
      (Function.uncurry (fun y₁ y₂ ↦ (1 / ((T * K₂ : ℝ) : ℂ)) * F₂ y₁ y₂)) := by
    have heq : Function.uncurry (fun y₁ y₂ ↦ (1 / ((T * K₂ : ℝ) : ℂ)) * F₂ y₁ y₂) =
        fun p : ℝ × ℝ ↦ (1 / (K₂ : ℂ)) * ((1 / (T : ℂ)) * Function.uncurry F₂ p) := by
      ext p; simp only [Function.uncurry, Complex.ofReal_mul, one_div, mul_inv]; ring
    rw [heq]; exact hG₂_int.const_mul _
  exact ⟨hF₁_int, hF₂_int, hF₁_bd, hF₂_bd, hG₁_int_K, hG₂_int_K⟩

private lemma moment_fubini_split_eq {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ}
    (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) {C_g4 C_log C_W4 x : ℝ}
    (hg4 : ∀ T : ℝ, 2 ≤ T →
      IntegrableOn (fun t : ℝ ↦ |g (t / T)| * (Real.log (2 + t)) ^ 4) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), |g (t / T)| * (Real.log (2 + t)) ^ 4 ≤
        C_g4 * T * (Real.log (2 + T)) ^ 4)
    (hC_log : 0 < C_log)
    (hlogd : ∀ v : ℝ, ‖logDeriv riemannZeta ((sigma0 : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      C_log * (Real.log (2 + |v|)) ^ 2)
    (hC_W4 : 0 < C_W4)
    (hW_dec4 : ∀ s : ℂ, eta ≤ s.re → s.re ≤ eta →
      ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖ ≤ C_W4 * (1 + |s.im|) ^ (-4 : ℝ))
    (hx2 : 2 ≤ x)
    (hQT_intOn : IntegrableOn (fun t : ℝ ↦ g (t / (2 * Real.pi * x)) *
      ‖contourRemainderQTrunc W x (x ^ (ν / 4)) t‖ ^ 2) (Set.Ioi 0))
    (F₁ F₂ F_err : ℝ → ℝ → ℂ)
    (hF₁_eq : ∀ y₁ y₂ : ℝ, F₁ y₁ y₂ =
      ((2 * Real.pi * x : ℝ) : ℂ) * weightMellinG g 1 *
        ((x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
          vonMangoldtSqDirichletSeries
            (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I))))
    (hF₂_eq : ∀ y₁ y₂ : ℝ, F₂ y₁ y₂ =
      ((2 * Real.pi * x : ℝ) : ℂ) *
        ((x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
          ((2 * (Real.pi : ℂ) / ((2 * Real.pi * x : ℝ) : ℂ)) ^
              (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
            ratiosConstantFactor
              (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
            weightMellinG g (1 - (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
              ((eta : ℂ) + (y₂ : ℂ) * Complex.I))))))
    (hFerr_eq : ∀ y₁ y₂ : ℝ, F_err y₁ y₂ =
      ((x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
      ((∫ t in Set.Ioi (0 : ℝ), (g (t / (2 * Real.pi * x)) : ℂ) *
          (logDeriv riemannZeta ((1 / 2 : ℂ) + ((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
              (t : ℂ) * Complex.I) *
           logDeriv riemannZeta ((1 / 2 : ℂ) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I) -
              (t : ℂ) * Complex.I))) -
        (∫ t in Set.Ioi (0 : ℝ), (g (t / (2 * Real.pi * x)) : ℂ) *
          (vonMangoldtSqDirichletSeries
              (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) +
            (2 * (Real.pi : ℂ)) ^
                (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
              ratiosConstantFactor
                (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
              (t : ℂ) ^ (-(((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
                  ((eta : ℂ) + (y₂ : ℂ) * Complex.I)))))))
    (hF₁_int : Integrable (Function.uncurry F₁))
    (hF₂_int : Integrable (Function.uncurry F₂)) :
    let T : ℝ := 2 * Real.pi * x
    let K : ℝ := x ^ (ν / 4)
    let S_K : Set ℝ := Set.Icc (-K) K
    IntegrableOn (Function.uncurry F_err) (S_K ×ˢ S_K) ∧
    ((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQTrunc W x K t‖ ^ 2 : ℝ) : ℂ) -
    ((((T / 2 : ℝ) : ℂ) * fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0) *
        ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
          ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) +
      ((T : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ u : ℝ,
          mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
          ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
          weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))) =
    -((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₁ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₁ y₁ y₂)) -
    ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₂ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₂ y₁ y₂)) +
    ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ∫ y₁ in S_K, ∫ y₂ in S_K, F_err y₁ y₂ := by
  intro T K S_K
  have hx_pos : 0 < x := by linarith
  have hT_pos : 0 < T := by positivity
  have hK_nn : 0 ≤ K := Real.rpow_nonneg hx_pos.le _
  let a_pt : ℝ → ℂ := fun y₁ ↦ (eta : ℂ) + (y₁ : ℂ) * Complex.I
  let b_pt : ℝ → ℂ := fun y₂ ↦ (eta : ℂ) + (y₂ : ℂ) * Complex.I
  let H_ker : ℝ → ℝ → ℝ → ℂ := fun y₁ y₂ t ↦
    (g (t / T) : ℂ) *
      ((x : ℂ) ^ (a_pt y₁ + b_pt y₂) *
        mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁) *
        mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂) *
        (logDeriv riemannZeta ((1 / 2 : ℂ) + a_pt y₁ + (t : ℂ) * Complex.I) *
         logDeriv riemannZeta ((1 / 2 : ℂ) + b_pt y₂ - (t : ℂ) * Complex.I)))
  have hQT_eq_dbl :
      ((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQTrunc W x K t‖ ^ 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ∫ t in Set.Ioi (0 : ℝ), ∫ y₁ in S_K, ∫ y₂ in S_K, H_ker y₁ y₂ t := by
    have hcomp := Complex.ofRealCLM.integral_comp_comm hQT_intOn
    simp only [Complex.ofRealCLM_apply] at hcomp
    rw [← hcomp, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Complex.ofReal_mul, norm_sq_contourRemainderQTrunc_eq W hx_pos hK_nn t, ← mul_assoc,
      mul_comm (g (t / T) : ℂ) ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ), mul_assoc,
      ← MeasureTheory.integral_const_mul]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y₁ _ ↦ ?_
    rw [← MeasureTheory.integral_const_mul]
  obtain ⟨hker_cont, hker_intOn⟩ :=
    prod_ker_integrableOn hrat hh hW hg hg4 C_log hC_log hlogd C_W4 hC_W4 hW_dec4 hx2 hK_nn
  have hker_pair : Integrable (fun q : ℝ × ℝ × ℝ ↦ H_ker q.2.1 q.2.2 q.1)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (S_K ×ˢ S_K))) := by
    rw [Measure.prod_restrict]; exact hker_intOn
  have hfub_1 :
      (∫ t in Set.Ioi (0 : ℝ), ∫ y₁ in S_K, ∫ y₂ in S_K, H_ker y₁ y₂ t) =
      ∫ y₁ in S_K, ∫ y₂ in S_K, ∫ t in Set.Ioi (0 : ℝ), H_ker y₁ y₂ t := by
    have hswap1 :
        (∫ t in Set.Ioi (0 : ℝ), ∫ p in S_K ×ˢ S_K, H_ker p.1 p.2 t) =
        ∫ p in S_K ×ˢ S_K, ∫ t in Set.Ioi (0 : ℝ), H_ker p.1 p.2 t :=
      MeasureTheory.integral_integral_swap hker_pair
    have hinner1 : ∀ t : ℝ, (∫ p in S_K ×ˢ S_K, H_ker p.1 p.2 t) =
        ∫ y₁ in S_K, ∫ y₂ in S_K, H_ker y₁ y₂ t := by
      intro t
      have hcont_t : Continuous (fun p : ℝ × ℝ ↦ H_ker p.1 p.2 t) :=
        hker_cont.comp (Continuous.prodMk continuous_const (continuous_fst.prodMk continuous_snd))
      have hint_t : IntegrableOn (fun p : ℝ × ℝ ↦ H_ker p.1 p.2 t) (S_K ×ˢ S_K)
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact hcont_t.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      rw [Measure.volume_eq_prod ℝ ℝ]; exact MeasureTheory.setIntegral_prod _ hint_t
    have hinner2 :
        (∫ p in S_K ×ˢ S_K, ∫ t in Set.Ioi (0 : ℝ), H_ker p.1 p.2 t) =
        ∫ y₁ in S_K, ∫ y₂ in S_K, ∫ t in Set.Ioi (0 : ℝ), H_ker y₁ y₂ t := by
      have hint_outer : IntegrableOn (fun p : ℝ × ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), H_ker p.1 p.2 t)
          (S_K ×ˢ S_K) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hker_pair.integral_prod_right
      rw [Measure.volume_eq_prod ℝ ℝ]; exact MeasureTheory.setIntegral_prod _ hint_outer
    simp_rw [← hinner1, hswap1, hinner2]
  have hinner_split : ∀ y₁ y₂ : ℝ,
      (∫ t in Set.Ioi (0 : ℝ), H_ker y₁ y₂ t) = F₁ y₁ y₂ + F₂ y₁ y₂ + F_err y₁ y₂ := by
    intro y₁ y₂
    have hM'_eval := ibp_shift_main_eval hg hT_pos (a_pt y₁ + b_pt y₂)
      (by simp [a_pt, b_pt]; ring)
    have hpull : (∫ t in Set.Ioi (0 : ℝ), H_ker y₁ y₂ t) =
        ((x : ℂ) ^ (a_pt y₁ + b_pt y₂) *
          mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁) *
          mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂)) *
        ∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) *
          (logDeriv riemannZeta ((1 / 2 : ℂ) + a_pt y₁ + (t : ℂ) * Complex.I) *
           logDeriv riemannZeta ((1 / 2 : ℂ) + b_pt y₂ - (t : ℂ) * Complex.I)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        dsimp only [H_ker]; ring
    rw [hF₁_eq y₁ y₂, hF₂_eq y₁ y₂, hFerr_eq y₁ y₂]
    dsimp only [a_pt, b_pt, T] at hpull hM'_eval ⊢
    rw [hpull, hM'_eval]; ring
  have hF_err_int : IntegrableOn (Function.uncurry F_err) (S_K ×ˢ S_K) := by
    have hH_outer : IntegrableOn (fun p : ℝ × ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), H_ker p.1 p.2 t)
        (S_K ×ˢ S_K) := hker_pair.integral_prod_right
    have hrew : Function.uncurry F_err = fun p : ℝ × ℝ ↦
        (∫ t in Set.Ioi (0 : ℝ), H_ker p.1 p.2 t) -
          (Function.uncurry F₁ p + Function.uncurry F₂ p) := by
      ext ⟨y₁, y₂⟩
      have hs := hinner_split y₁ y₂
      change F_err y₁ y₂ = (∫ t in Set.Ioi (0 : ℝ), H_ker y₁ y₂ t) - (F₁ y₁ y₂ + F₂ y₁ y₂)
      rw [hs]; ring
    rw [hrew]
    exact hH_outer.sub (hF₁_int.integrableOn.add hF₂_int.integrableOn)
  refine ⟨hF_err_int, ?_⟩
  have hF_sum_eq :
      (∫ y₁ in S_K, ∫ y₂ in S_K, ∫ t in Set.Ioi (0 : ℝ), H_ker y₁ y₂ t) =
      (∫ y₁ in S_K, ∫ y₂ in S_K, F₁ y₁ y₂) +
      (∫ y₁ in S_K, ∫ y₂ in S_K, F₂ y₁ y₂) +
      (∫ y₁ in S_K, ∫ y₂ in S_K, F_err y₁ y₂) := by
    have h1 := MeasureTheory.setIntegral_prod (s := S_K) (t := S_K) (fun p : ℝ × ℝ ↦ F₁ p.1 p.2)
      (by rw [← Measure.volume_eq_prod]; exact hF₁_int.integrableOn)
    have h2 := MeasureTheory.setIntegral_prod (s := S_K) (t := S_K) (fun p : ℝ × ℝ ↦ F₂ p.1 p.2)
      (by rw [← Measure.volume_eq_prod]; exact hF₂_int.integrableOn)
    have h3 := MeasureTheory.setIntegral_prod (s := S_K) (t := S_K) (fun p : ℝ × ℝ ↦ F_err p.1 p.2)
      (by rw [← Measure.volume_eq_prod]; exact hF_err_int)
    have h0 : (∫ p in S_K ×ˢ S_K, ∫ t in Set.Ioi (0 : ℝ), H_ker p.1 p.2 t) =
        ∫ y₁ in S_K, ∫ y₂ in S_K, ∫ t in Set.Ioi (0 : ℝ), H_ker y₁ y₂ t := by
      have houter : IntegrableOn (fun p : ℝ × ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), H_ker p.1 p.2 t)
          (S_K ×ˢ S_K) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hker_pair.integral_prod_right
      rw [Measure.volume_eq_prod ℝ ℝ]; exact MeasureTheory.setIntegral_prod _ houter
    rw [← Measure.volume_eq_prod ℝ ℝ] at h1 h2 h3
    dsimp only at h1 h2 h3
    rw [← h0, ← h1, ← h2, ← h3]
    have hsum123 :
        (∫ p in S_K ×ˢ S_K, F₁ p.1 p.2) + (∫ p in S_K ×ˢ S_K, F₂ p.1 p.2) +
          (∫ p in S_K ×ˢ S_K, F_err p.1 p.2) =
        ∫ p in S_K ×ˢ S_K, (F₁ p.1 p.2 + F₂ p.1 p.2 + F_err p.1 p.2) := by
      have h12 : (∫ p in S_K ×ˢ S_K, F₁ p.1 p.2) + (∫ p in S_K ×ˢ S_K, F₂ p.1 p.2) =
          ∫ p in S_K ×ˢ S_K, (F₁ p.1 p.2 + F₂ p.1 p.2) :=
        (MeasureTheory.integral_add
          (f := fun p : ℝ × ℝ ↦ F₁ p.1 p.2) (g := fun p : ℝ × ℝ ↦ F₂ p.1 p.2)
          hF₁_int.integrableOn hF₂_int.integrableOn).symm
      rw [h12]
      exact (MeasureTheory.integral_add
        (f := fun p : ℝ × ℝ ↦ F₁ p.1 p.2 + F₂ p.1 p.2)
        (g := fun p : ℝ × ℝ ↦ F_err p.1 p.2)
        (hF₁_int.integrableOn.add hF₂_int.integrableOn) hF_err_int).symm
    rw [hsum123]
    exact MeasureTheory.setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
      fun p _ ↦ hinner_split p.1 p.2
  have hm1_eq : ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∫ y₁ : ℝ, ∫ y₂ : ℝ, F₁ y₁ y₂ =
      (((T / 2 : ℝ) : ℂ) * fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0) *
        ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
          ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) := by
    have h := main_term_one_eval hh hW hg hx2
    dsimp only at h
    have hpull : (∫ y₁ : ℝ, ∫ y₂ : ℝ, F₁ y₁ y₂) =
        ((T : ℂ) * weightMellinG g 1) *
          ∫ y₁ : ℝ, ∫ y₂ : ℝ,
            (x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
            mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
            mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
            vonMangoldtSqDirichletSeries (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
              ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) := by
      simp_rw [hF₁_eq, ← MeasureTheory.integral_const_mul]; rfl
    rw [hpull]
    have hcoeff : ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((T : ℂ) * weightMellinG g 1) =
        ((2 * Real.pi * x : ℝ) : ℂ) * weightMellinG g 1 * (1 / (2 * (Real.pi : ℂ)) ^ 2) := by
      dsimp only [T]; push_cast; ring
    rw [← mul_assoc, hcoeff]
    exact h
  have hm2_eq : ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) * ∫ y₁ : ℝ, ∫ y₂ : ℝ, F₂ y₁ y₂ =
      ((T : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ u : ℝ,
          mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
          ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
          weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I)) := by
    have h := main_term_two_eval hh hW hg hx2
    dsimp only at h
    have hpull : (∫ y₁ : ℝ, ∫ y₂ : ℝ, F₂ y₁ y₂) =
        (T : ℂ) *
          ∫ y₁ : ℝ, ∫ y₂ : ℝ,
            (x : ℂ) ^ (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
            mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₁ : ℂ) * Complex.I) *
            mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y₂ : ℂ) * Complex.I) *
            ((2 * (Real.pi : ℂ) / ((2 * Real.pi * x : ℝ) : ℂ)) ^
                (((eta : ℂ) + (y₁ : ℂ) * Complex.I) + ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
              ratiosConstantFactor (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
                ((eta : ℂ) + (y₂ : ℂ) * Complex.I)) *
              weightMellinG g (1 - (((eta : ℂ) + (y₁ : ℂ) * Complex.I) +
                ((eta : ℂ) + (y₂ : ℂ) * Complex.I)))) := by
      simp_rw [hF₂_eq, ← MeasureTheory.integral_const_mul]; rfl
    rw [hpull]
    have hcoeff : ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) * (T : ℂ) =
        ((2 * Real.pi * x : ℝ) : ℂ) * (1 / (2 * (Real.pi : ℂ)) ^ 2) := by
      dsimp only [T]; push_cast; ring
    rw [← mul_assoc, hcoeff]
    exact h
  rw [hQT_eq_dbl, hfub_1, hF_sum_eq, ← hm1_eq, ← hm2_eq]; ring

/-- **`Proposition \ref{prop:moment-formula}`, `(4.10)`**: under `ZetaRatiosHypothesis ϑ ν`,
`∫_0^∞ g(t / T) |Q_x(t)|^2 dt` equals `(T / 2) φ(0) ∑_n (Λ(n)^2 / n) W(n / x)^2` plus
`(T / (2 π i)) ∫_{(2 η)} \widetilde{W^2}(z) C(z) G(1 - z) dz` up to
`O_{W, g, ε}(x^{ϑ + 1/8 + ε})`. -/
theorem contourRemainder_weighted_mean_sq_asymptotic {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {g : ℝ → ℝ} (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h)
    {ε : ℝ} (hε_lo : 0 < ε) (hε_hi : ε < 7 / 8 - ϑ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
      let T : ℝ := 2 * Real.pi * x
      IntegrableOn (fun t : ℝ ↦ g (t / T) * ‖contourRemainderQ W x t‖ ^ 2) (Set.Ioi 0) ∧
      Integrable (fun u : ℝ ↦
        mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
        ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
        weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))) ∧
      ‖((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2 : ℝ) : ℂ) -
        ((((T / 2 : ℝ) : ℂ) * fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0) *
            ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
              ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) +
          ((T : ℂ) / (2 * (Real.pi : ℂ))) *
            ∫ u : ℝ,
              mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
              ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
              weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I)))‖ ≤
        C * x ^ (ϑ + 1 / 8 + ε) := by
  have _ := (⟨hϑ_hi, hε_hi⟩ : _ ∧ _)
  have hint_main : Integrable (fun u : ℝ ↦
      mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
      ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
      weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))) :=
    mellin_G_prod_integrable hh hW hg
  obtain ⟨C_Q, hC_Q, hQ_bd⟩ := norm_contourRemainderQ_le hϑ_lo hϑ_hi hν_lo hν_hi hrat hh hW
  obtain ⟨C_g4, hC_g4, hg4⟩ := admissible_timeWeight_integral_log_pow_le hg
  obtain ⟨C_log, hC_log, hlogd⟩ := exists_norm_logDeriv_riemannZeta_sigma0_le hrat
  let M : ℝ := 8 / ν + 4
  have hM_nn : 0 ≤ M := by positivity
  obtain ⟨C_tr, hC_tr, htr⟩ := norm_contourRemainderQ_sub_trunc_le hrat hh hW hM_nn
  obtain ⟨C_ibp, As, x₀_ibp, hC_ibp, hAs, hx₀_ibp, hibp_bd⟩ :=
    norm_ibp_error_le hϑ_lo hϑ_hi hν_lo hν_hi hrat hg hε_lo hε_hi
  obtain ⟨CC, As_C, hCC, hAs_C, hC_bd⟩ := norm_ratiosConstantFactor_le
  obtain ⟨CG, hCG, hG_bd⟩ := norm_weightMellinG_le_inv hg (a := 7 / 8) (b := 7 / 8) (by norm_num)
  obtain ⟨C_D, hC_D, hD_bd⟩ := norm_vonMangoldtSqDirichletSeries_le_const
  let As_max : ℝ := max As As_C
  have hAs_max_nn : 0 ≤ As_max := le_max_of_le_left hAs
  obtain ⟨C_W, hC_W, hW_dec⟩ :=
    mellinTransform_smoothCompact_rpow_decay hh hW eta eta (As_max + 4)
  obtain ⟨C_W4, hC_W4, hW_dec4⟩ := mellinTransform_smoothCompact_rpow_decay hh hW eta eta 4
  let M_tail : ℝ := 4 / ν + 4
  obtain ⟨C_W_tail, hC_W_tail, hW_dec_tail⟩ :=
    mellinTransform_smoothCompact_rpow_decay hh hW eta eta (As_max + M_tail)
  let I_inv : ℝ := ∫ y : ℝ, (1 + y ^ 2)⁻¹
  have hI_inv_nn : 0 ≤ I_inv := integral_nonneg fun _ ↦ by positivity
  let C_tail : ℝ := 2 * (C_W_tail ^ 2 * 2 ^ As_max * 4 * I_inv ^ 2) + 1
  let K_M : ℝ := 2 * C_tr * C_Q + C_tr ^ 2 + 1
  let C_trunc_err : ℝ := 16384 * K_M * C_g4 * 2 * Real.pi
  let C_ibp_err : ℝ :=
    (2 * Real.pi) ^ (ϑ + ε - 2) * C_ibp * C_W ^ 2 * 2 ^ As_max * (2 * I_inv) ^ 2
  let C_tail1 : ℝ := (1 / (2 * Real.pi)) * (‖weightMellinG g 1‖ * C_D + 1) * C_tail
  let C_tail2 : ℝ := (1 / (2 * Real.pi)) * (CC * CG + 1) * C_tail
  let C_tot : ℝ := C_trunc_err + C_ibp_err + C_tail1 + C_tail2 + 1
  refine ⟨C_tot, max 2 x₀_ibp, by positivity, le_max_left 2 x₀_ibp, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left 2 x₀_ibp).trans hx
  have hx_ibp : x₀_ibp ≤ x := (le_max_right 2 x₀_ibp).trans hx
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : 1 ≤ x := by linarith
  let T : ℝ := 2 * Real.pi * x
  let K : ℝ := x ^ (ν / 4)
  let S_K : Set ℝ := Set.Icc (-K) K
  let a_pt : ℝ → ℂ := fun y₁ ↦ (eta : ℂ) + (y₁ : ℂ) * Complex.I
  let b_pt : ℝ → ℂ := fun y₂ ↦ (eta : ℂ) + (y₂ : ℂ) * Complex.I
  let F₁ : ℝ → ℝ → ℂ := fun y₁ y₂ ↦
    (T : ℂ) * weightMellinG g 1 *
      ((x : ℂ) ^ (a_pt y₁ + b_pt y₂) *
        mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁) *
        mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂) *
        vonMangoldtSqDirichletSeries (a_pt y₁ + b_pt y₂))
  let F₂ : ℝ → ℝ → ℂ := fun y₁ y₂ ↦
    (T : ℂ) *
      ((x : ℂ) ^ (a_pt y₁ + b_pt y₂) *
        mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁) *
        mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂) *
        ((2 * (Real.pi : ℂ) / (T : ℂ)) ^ (a_pt y₁ + b_pt y₂) *
          ratiosConstantFactor (a_pt y₁ + b_pt y₂) *
          weightMellinG g (1 - (a_pt y₁ + b_pt y₂))))
  let F_err : ℝ → ℝ → ℂ := fun y₁ y₂ ↦
    ((x : ℂ) ^ (a_pt y₁ + b_pt y₂) *
      mellinTransform (fun u ↦ (W u : ℂ)) (a_pt y₁) *
      mellinTransform (fun u ↦ (W u : ℂ)) (b_pt y₂)) *
    ((∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) *
        (logDeriv riemannZeta ((1 / 2 : ℂ) + a_pt y₁ + (t : ℂ) * Complex.I) *
         logDeriv riemannZeta ((1 / 2 : ℂ) + b_pt y₂ - (t : ℂ) * Complex.I))) -
      (∫ t in Set.Ioi (0 : ℝ), (g (t / T) : ℂ) *
        (vonMangoldtSqDirichletSeries (a_pt y₁ + b_pt y₂) +
          (2 * (Real.pi : ℂ)) ^ (a_pt y₁ + b_pt y₂) *
            ratiosConstantFactor (a_pt y₁ + b_pt y₂) *
            (t : ℂ) ^ (-(a_pt y₁ + b_pt y₂)))))
  obtain ⟨hQ_intOn, hQT_intOn, htrunc_err⟩ := moment_trunc_err_bound hϑ_lo hν_lo hrat hh hW hg
    hε_lo hx2 hQ_bd hg4 htr hC_Q hC_g4 hC_tr
  refine ⟨hQ_intOn, hint_main, ?_⟩
  have hC_bd_max : ∀ s : ℂ, s.re = 2 * eta →
      ‖ratiosConstantFactor s‖ ≤ CC * (1 + |s.im|) ^ As_max := fun s hs ↦
    (hC_bd s hs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (le_max_right _ _)) hCC.le)
  obtain ⟨hF₁_int, hF₂_int, hF₁_bd, hF₂_bd, hG₁_int_K, hG₂_int_K⟩ :=
    moment_F1_F2_integrable hh hW hg hν_lo hAs_max_nn hCC hCG hC_D hC_W_tail hx2
      hC_bd_max hG_bd hD_bd hW_dec_tail
  obtain ⟨hF_err_int, hQT_decomp⟩ :=
    moment_fubini_split_eq hrat hh hW hg hg4 hC_log hlogd hC_W4 hW_dec4 hx2 hQT_intOn
      F₁ F₂ F_err (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hF₁_int hF₂_int
  have hF_err_bd : ‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ∫ y₁ in S_K, ∫ y₂ in S_K, F_err y₁ y₂‖ ≤ C_ibp_err * x ^ (ϑ + 1 / 8 + ε) :=
    moment_ibp_err_bound hrat hg hx2 hAs (le_max_left _ _) hC_ibp hC_W hW_dec
      (hibp_bd x hx_ibp) F_err (fun _ _ ↦ rfl) hF_err_int
  let K₁ : ℝ := ‖weightMellinG g 1‖ * C_D + 1
  let K₂ : ℝ := CC * CG + 1
  have htail1_raw := moment_tail_scaled_bound hν_lo hAs_max_nn hC_W_tail hx2 rfl F₁ K₁
    (by positivity) hG₁_int_K fun y₁ y₂ ↦ (hF₁_bd y₁ y₂).trans (by
      have : ‖weightMellinG g 1‖ * C_D ≤ K₁ := by dsimp only [K₁]; linarith
      gcongr)
  have htail2_raw := moment_tail_scaled_bound hν_lo hAs_max_nn hC_W_tail hx2 rfl F₂ K₂
    (by positivity) hG₂_int_K fun y₁ y₂ ↦ (hF₂_bd y₁ y₂).trans (by
      have : CC * CG ≤ K₂ := by dsimp only [K₂]; linarith
      gcongr)
  have hpow_18_le : x ^ (1 / 8 : ℝ) ≤ x ^ (ϑ + 1 / 8 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith [hϑ_lo, hε_lo])
  have htail1 : ‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₁ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₁ y₁ y₂))‖ ≤
      C_tail1 * x ^ (ϑ + 1 / 8 + ε) :=
    htail1_raw.trans (by
      dsimp only [C_tail1, K₁]; exact mul_le_mul_of_nonneg_left hpow_18_le (by positivity))
  have htail2 : ‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
      ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₂ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₂ y₁ y₂))‖ ≤
      C_tail2 * x ^ (ϑ + 1 / 8 + ε) :=
    htail2_raw.trans (by
      dsimp only [C_tail2, K₂]; exact mul_le_mul_of_nonneg_left hpow_18_le (by positivity))
  have hsplit_all :
      ‖((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2 : ℝ) : ℂ) -
        ((((T / 2 : ℝ) : ℂ) * fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0) *
            ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
              ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) +
          ((T : ℂ) / (2 * (Real.pi : ℂ))) *
            ∫ u : ℝ,
              mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
              ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
              weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I)))‖ ≤
      ‖((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2 : ℝ) : ℂ) -
        ((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQTrunc W x K t‖ ^ 2 : ℝ) : ℂ)‖ +
      (‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
          ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₁ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₁ y₁ y₂))‖ +
       ‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
          ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₂ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₂ y₁ y₂))‖ +
       ‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
          ∫ y₁ in S_K, ∫ y₂ in S_K, F_err y₁ y₂‖) := by
    have htri1 := norm_add_le
      (((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2 : ℝ) : ℂ) -
        ((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQTrunc W x K t‖ ^ 2 : ℝ) : ℂ))
      (((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQTrunc W x K t‖ ^ 2 : ℝ) : ℂ) -
        ((((T / 2 : ℝ) : ℂ) * fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0) *
            ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
              ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) +
          ((T : ℂ) / (2 * (Real.pi : ℂ))) *
            ∫ u : ℝ,
              mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ))
                ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
              ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
              weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))))
    have hrew1 : ((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2 : ℝ) : ℂ) -
        ((((T / 2 : ℝ) : ℂ) * fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0) *
            ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
              ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) +
          ((T : ℂ) / (2 * (Real.pi : ℂ))) *
            ∫ u : ℝ,
              mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ))
                ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
              ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
              weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I))) =
        (((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2 : ℝ) : ℂ) -
          ((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQTrunc W x K t‖ ^ 2 : ℝ) : ℂ)) +
        (((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQTrunc W x K t‖ ^ 2 : ℝ) : ℂ) -
          ((((T / 2 : ℝ) : ℂ) * fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0) *
              ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
                ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) +
            ((T : ℂ) / (2 * (Real.pi : ℂ))) *
              ∫ u : ℝ,
                mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ))
                  ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
                ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
                weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I)))) := by ring
    rw [hrew1]
    refine htri1.trans (add_le_add le_rfl ?_)
    have htri2 := norm_add_le
      (-((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₁ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₁ y₁ y₂)) -
        ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
          ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₂ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₂ y₁ y₂)))
      (((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ∫ y₁ in S_K, ∫ y₂ in S_K, F_err y₁ y₂)
    have htri3 := norm_sub_le
      (-((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₁ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₁ y₁ y₂)))
      (((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₂ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₂ y₁ y₂)))
    have hneg_eq : ‖-((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₁ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₁ y₁ y₂))‖ =
        ‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
        ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₁ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₁ y₁ y₂))‖ := by
      rw [neg_mul, norm_neg]
    rw [hneg_eq] at htri3
    have hbound : ‖-((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
          ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₁ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₁ y₁ y₂)) -
        ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
          ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₂ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₂ y₁ y₂)) +
        ((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
          ∫ y₁ in S_K, ∫ y₂ in S_K, F_err y₁ y₂‖ ≤
        ‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
            ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₁ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₁ y₁ y₂))‖ +
          ‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
            ((∫ y₁ : ℝ, ∫ y₂ : ℝ, F₂ y₁ y₂) - (∫ y₁ in S_K, ∫ y₂ in S_K, F₂ y₁ y₂))‖ +
          ‖((1 / (2 * Real.pi) ^ 2 : ℝ) : ℂ) *
            ∫ y₁ in S_K, ∫ y₂ in S_K, F_err y₁ y₂‖ :=
      calc _ ≤ _ := htri2
        _ ≤ _ := add_le_add htri3 le_rfl
    exact hQT_decomp ▸ hbound
  calc ‖((∫ t in Set.Ioi (0 : ℝ), g (t / T) * ‖contourRemainderQ W x t‖ ^ 2 : ℝ) : ℂ) -
        ((((T / 2 : ℝ) : ℂ) * fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0) *
            ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
              ((Λ n ^ 2 / (n : ℝ) * W ((n : ℝ) / x) ^ 2 : ℝ) : ℂ) +
          ((T : ℂ) / (2 * (Real.pi : ℂ))) *
            ∫ u : ℝ,
              mellinTransform (fun v ↦ ((W v ^ 2 : ℝ) : ℂ)) ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
              ratiosConstantFactor ((2 * eta : ℝ) + (u : ℂ) * Complex.I) *
              weightMellinG g (1 - ((2 * eta : ℝ) + (u : ℂ) * Complex.I)))‖
      ≤ _ := hsplit_all
    _ ≤ C_trunc_err * x ^ (ϑ + 1 / 8 + ε) +
          (C_tail1 * x ^ (ϑ + 1 / 8 + ε) + C_tail2 * x ^ (ϑ + 1 / 8 + ε) +
            C_ibp_err * x ^ (ϑ + 1 / 8 + ε)) := by gcongr
    _ = (C_trunc_err + C_ibp_err + C_tail1 + C_tail2) * x ^ (ϑ + 1 / 8 + ε) := by ring
    _ ≤ C_tot * x ^ (ϑ + 1 / 8 + ε) := by
          dsimp only [C_tot]; have : 0 ≤ x ^ (ϑ + 1 / 8 + ε) := Real.rpow_nonneg hx_pos.le _
          nlinarith

end Papers.arxiv_2610_32672
