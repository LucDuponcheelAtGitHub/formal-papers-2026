module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Tan, Zhen Zhang, Qing-Long Zhou, "Metric
   Poissonian Pair Correlation Property Part 1: The Case \(n+\log n\)", arXiv:2610.22836 (v2),
   https://arxiv.org/abs/2610.22836. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22836.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Mean Square of the Gap Dirichlet Sum

This module formalizes Subsection 3.4, Lemma 3.5 of Bo Tan, Zhen Zhang, and Qing-Long Zhou,
*Metric Poissonian Pair
Correlation Property Part 1: The Case $n + \log n$* (`arXiv:2610.22836v2`).

## Main declarations

- `Papers.arxiv_2610_22836.exists_setIntegral_norm_sq_gapDirichletSum_le_gaussian_sum`:
  Gaussian energy upper bound for $\int_{\pi a J H / 2}^{64 \pi b J H} |Z_H(t)|^2\,dt$
  via Gaussian majorization, the Gaussian Fourier transform, and the logarithmic gap comparison
  $|\log \Delta_h(n) - \log \Delta_y(m)| \ge |\Delta_h(n) - \Delta_y(m)| / (4H)$.
- `Papers.arxiv_2610_22836.exists_setIntegral_norm_sq_gapDirichletSum_le`:
  mean square bound
  $\int_{\pi a J H / 2}^{64 \pi b J H} |Z_H(t)|^2\,dt \le C H (J + N) \#\mathcal{E}_N(2/N)$
  obtained by $1/N$-binning of the gap values $\Delta_h(n)$, shifted Cauchy diagonalization, and
  comparison of the discrete Gaussian tail with $\int_0^\infty e^{-A^2 x^2}\,dx$.

## Source correspondence

- Subsection 3.4, Gaussian energy inequality (`\label{eq:gaussian-energy}`, lines 981--1001):
  `Papers.arxiv_2610_22836.exists_setIntegral_norm_sq_gapDirichletSum_le_gaussian_sum`.
- Subsection 3.4, Lemma 3.5 (`\label{lem:gap-mean-square}`, lines 973--1038):
  `Papers.arxiv_2610_22836.exists_setIntegral_norm_sq_gapDirichletSum_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_22836

/-! ### Gaussian majorization and Fourier transform of $|Z_H(t)|^2$ -/

private lemma abs_sub_div_le_abs_log_sub_of_le {x y M : ℝ} (hx : 0 < x) (hyM : y ≤ M)
    (hxy : x ≤ y) :
    |x - y| / M ≤ |Real.log x - Real.log y| := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hlog : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hlog
  have h1 : (y - x) / y = 1 - x / y := by
    rw [one_sub_div hy.ne']
  have h2 : (y - x) / M ≤ (y - x) / y :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy hyM
  have h3 : |x - y| = y - x := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
  have h4 : |Real.log x - Real.log y| = Real.log y - Real.log x := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx hxy))]
  rw [h3, h4]
  linarith

private lemma abs_sub_div_le_abs_log_sub {x y M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxM : x ≤ M) (hyM : y ≤ M) :
    |x - y| / M ≤ |Real.log x - Real.log y| := by
  rcases le_total x y with hxy | hyx
  · exact abs_sub_div_le_abs_log_sub_of_le hx hyM hxy
  · rw [abs_sub_comm x y, abs_sub_comm (Real.log x) (Real.log y)]
    exact abs_sub_div_le_abs_log_sub_of_le hy hxM hyx

private lemma norm_sq_gapDirichletSum_eq (N H : ℕ) (t : ℝ) :
    ‖gapDirichletSum N H t‖ ^ 2 =
      ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
        (Complex.exp (Complex.I *
          ((Real.log (gapNAddLog p.2 (p.1 : ℝ)) -
            Real.log (gapNAddLog q.2 (q.1 : ℝ)) : ℝ) : ℂ) *
          (t : ℂ))).re := by
  let f : ℕ × ℕ → ℂ := fun p ↦
    Complex.exp (Complex.I * (t : ℂ) * (Real.log (gapNAddLog p.2 (p.1 : ℝ)) : ℂ))
  have hsq : ‖gapDirichletSum N H t‖ ^ 2 =
      ((gapDirichletSum N H t) * starRingEnd ℂ (gapDirichletSum N H t)).re := by
    have h := congr_arg Complex.re (Complex.mul_conj' (gapDirichletSum N H t))
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact h.symm
  rw [hsq, gapDirichletSum_def]
  change ((∑ p ∈ gapBlock N H, f p) * starRingEnd ℂ (∑ q ∈ gapBlock N H, f q)).re = _
  rw [map_sum, Finset.sum_mul_sum]
  simp_rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hconj : starRingEnd ℂ (f q) =
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log (gapNAddLog q.2 (q.1 : ℝ)) : ℂ)) := by
    dsimp only [f]
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [hconj]
  dsimp only [f]
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

private lemma integrable_gaussian_mul_norm_sq_gapDirichletSum (N H : ℕ) {T : ℝ} (hT : 0 < T) :
    MeasureTheory.Integrable
      (fun t : ℝ ↦ Real.exp (-(1 / T ^ 2) * t ^ 2) * ‖gapDirichletSum N H t‖ ^ 2) := by
  have hcont : Continuous
      (fun t : ℝ ↦ Real.exp (-(1 / T ^ 2) * t ^ 2) * ‖gapDirichletSum N H t‖ ^ 2) := by
    fun_prop
  have hdom : MeasureTheory.Integrable
      (fun t : ℝ ↦ (N * H : ℝ) ^ 2 * Real.exp (-(1 / T ^ 2) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_gapDirichletSum_le N H t) 2)
    (Real.exp_pos _).le

private lemma integrable_cexp_fourier_gaussian {T : ℝ} (hT : 0 < T) (δ : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ ↦
      Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) *
        Complex.exp (-((1 / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by
  have hcont : Continuous (fun t : ℝ ↦
      Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) *
        Complex.exp (-((1 / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by
    fun_prop
  have hdom : MeasureTheory.Integrable (fun t : ℝ ↦ Real.exp (-(1 / T ^ 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul,
    show Complex.I * (δ : ℂ) * (t : ℂ) = ((δ * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul,
    show -((1 / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 = ((-(1 / T ^ 2) * t ^ 2 : ℝ) : ℂ) by
      push_cast; ring,
    Complex.norm_exp_ofReal]

private lemma integral_re_cexp_fourier_gaussian {T : ℝ} (hT : 0 < T) (δ : ℝ) :
    ∫ t : ℝ, (Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) *
        Complex.exp (-((1 / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)).re =
      Real.sqrt Real.pi * T * Real.exp (-(T ^ 2 / 4) * δ ^ 2) := by
  have hint := integrable_cexp_fourier_gaussian hT δ
  change ∫ t : ℝ, RCLike.re (Complex.exp (Complex.I * (δ : ℂ) * (t : ℂ)) *
      Complex.exp (-((1 / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) = _
  rw [integral_re hint]
  have hfg := fourierIntegral_gaussian
    (b := ((1 / T ^ 2 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) (δ : ℂ)
  rw [hfg]
  have h1 : (Real.pi : ℂ) / ((1 / T ^ 2 : ℝ) : ℂ) = ((Real.pi * T ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  have h2 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  have hsqrt : (((Real.pi * T ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt Real.pi * T : ℝ) : ℂ) := by
    rw [← h2, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hT.le]
  have h3 : -(δ : ℂ) ^ 2 / (4 * ((1 / T ^ 2 : ℝ) : ℂ)) =
      ((-(T ^ 2 / 4) * δ ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [h1, hsqrt, h3, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rfl

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i)) :
    MeasureTheory.Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i)) :
    ∫ t : ℝ, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 : MeasureTheory.Integrable (fun t ↦ f a t) := hf a (Finset.mem_insert_self a s)
    have h2 : MeasureTheory.Integrable (fun t ↦ ∑ i ∈ s, f i t) :=
      integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [MeasureTheory.integral_add h1 h2]
    exact congrArg (fun x ↦ (∫ t : ℝ, f a t) + x)
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_gaussian_mul_norm_sq_gapDirichletSum (N H : ℕ) {T : ℝ} (hT : 0 < T) :
    ∫ t : ℝ, Real.exp (-(1 / T ^ 2) * t ^ 2) * ‖gapDirichletSum N H t‖ ^ 2 =
      Real.sqrt Real.pi * T *
        ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
          Real.exp (-(T ^ 2 / 4) *
            (Real.log (gapNAddLog p.2 (p.1 : ℝ)) -
              Real.log (gapNAddLog q.2 (q.1 : ℝ))) ^ 2) := by
  have heq : (fun t : ℝ ↦ Real.exp (-(1 / T ^ 2) * t ^ 2) * ‖gapDirichletSum N H t‖ ^ 2) =
      fun t : ℝ ↦ ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
        (Complex.exp (Complex.I *
            ((Real.log (gapNAddLog p.2 (p.1 : ℝ)) -
              Real.log (gapNAddLog q.2 (q.1 : ℝ)) : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((1 / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)).re := by
    ext t
    rw [norm_sq_gapDirichletSum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hexp : ((Real.exp (-(1 / T ^ 2) * t ^ 2) : ℝ) : ℂ) =
        Complex.exp (-((1 / T ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp]
      push_cast
      ring
    rw [← hexp, mul_comm (Real.exp _)]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [heq, integral_finset_sum_real]
  · simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [integral_finset_sum_real]
    · refine Finset.sum_congr rfl fun q _ ↦ ?_
      exact integral_re_cexp_fourier_gaussian hT _
    · intro q _
      exact (integrable_cexp_fourier_gaussian hT _).re
  · intro p _
    exact integrable_finset_sum_real (gapBlock N H) _ fun q _ ↦
      (integrable_cexp_fourier_gaussian hT _).re

private lemma setIntegral_norm_sq_gapDirichletSum_le_of_pos (N H : ℕ) {t₀ T : ℝ} (ht₀ : 0 ≤ t₀)
    (hT : 0 < T) :
    ∫ t in Set.Icc t₀ T, ‖gapDirichletSum N H t‖ ^ 2 ≤
      Real.exp 1 *
        ∫ t : ℝ, Real.exp (-(1 / T ^ 2) * t ^ 2) * ‖gapDirichletSum N H t‖ ^ 2 := by
  let w : ℝ → ℝ := fun t ↦ Real.exp (-(1 / T ^ 2) * t ^ 2)
  have hint_full : MeasureTheory.Integrable (fun t : ℝ ↦ w t * ‖gapDirichletSum N H t‖ ^ 2) :=
    integrable_gaussian_mul_norm_sq_gapDirichletSum N H hT
  have hint_Icc1 :
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ ‖gapDirichletSum N H t‖ ^ 2) (Set.Icc t₀ T) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hint_Icc2 : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ Real.exp 1 * (w t * ‖gapDirichletSum N H t‖ ^ 2)) (Set.Icc t₀ T) :=
    (hint_full.const_mul (Real.exp 1)).integrableOn
  have hmono : ∫ t in Set.Icc t₀ T, ‖gapDirichletSum N H t‖ ^ 2 ≤
      ∫ t in Set.Icc t₀ T, Real.exp 1 * (w t * ‖gapDirichletSum N H t‖ ^ 2) := by
    refine MeasureTheory.setIntegral_mono_on hint_Icc1 hint_Icc2 measurableSet_Icc fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht₀.trans ht.1
    have htT : t ≤ T := ht.2
    have hsq : (1 / T ^ 2) * t ^ 2 ≤ 1 := by
      have htsq : t ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ ht0 htT 2
      rw [one_div, inv_mul_eq_div, div_le_one (sq_pos_of_pos hT)]
      exact htsq
    have hexp : Real.exp (-1) ≤ w t := Real.exp_le_exp.mpr (by linarith)
    calc ‖gapDirichletSum N H t‖ ^ 2
        = Real.exp 1 * (Real.exp (-1) * ‖gapDirichletSum N H t‖ ^ 2) := by
            rw [← mul_assoc, ← Real.exp_add]
            simp
      _ ≤ Real.exp 1 * (w t * ‖gapDirichletSum N H t‖ ^ 2) := by
            gcongr
  calc ∫ t in Set.Icc t₀ T, ‖gapDirichletSum N H t‖ ^ 2
      ≤ ∫ t in Set.Icc t₀ T, Real.exp 1 * (w t * ‖gapDirichletSum N H t‖ ^ 2) := hmono
    _ = Real.exp 1 * ∫ t in Set.Icc t₀ T, w t * ‖gapDirichletSum N H t‖ ^ 2 :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ Real.exp 1 * ∫ t : ℝ, w t * ‖gapDirichletSum N H t‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
        exact MeasureTheory.setIntegral_le_integral hint_full
          (Filter.Eventually.of_forall fun t ↦ by positivity)

/-- **Gaussian energy upper bound**: for any $0 < a \le b$, there exist constants $C > 0$ and
$\kappa > 0$ such that for all integers $N \ge 2$, $1 \le H \le N$, and $1 \le J \le N^2$,
$$\int_{\pi a J H / 2}^{64 \pi b J H} |Z_H(t)|^2\,dt \le
  C J H \sum_{(n, h), (m, y) \in \mathcal{B}_H}
    \exp\bigl(-\kappa J^2 |\Delta_h(n) - \Delta_y(m)|^2\bigr).$$ -/
theorem exists_setIntegral_norm_sq_gapDirichletSum_le_gaussian_sum {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (N H J : ℕ), 2 ≤ N → 1 ≤ H → H ≤ N → 1 ≤ J → J ≤ N ^ 2 →
      ∫ t in Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
          (64 * Real.pi * b * (J : ℝ) * (H : ℝ)),
        ‖gapDirichletSum N H t‖ ^ 2 ≤
        C * ((J : ℝ) * (H : ℝ)) *
          ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
            Real.exp (-κ * (J : ℝ) ^ 2 *
              |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  refine ⟨64 * Real.pi * b * Real.exp 1 * Real.sqrt Real.pi, 64 * Real.pi ^ 2 * b ^ 2,
    by positivity, by positivity, fun N H J _ hH1 _ hJ1 _ ↦ ?_⟩
  set T : ℝ := 64 * Real.pi * b * (J : ℝ) * (H : ℝ)
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH1
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ1
  have hT_pos : 0 < T := by positivity
  have ht0_nn : 0 ≤ Real.pi * a * (J : ℝ) * (H : ℝ) / 2 := by positivity
  have h1 := setIntegral_norm_sq_gapDirichletSum_le_of_pos N H ht0_nn hT_pos
  rw [integral_gaussian_mul_norm_sq_gapDirichletSum N H hT_pos] at h1
  have hpref : Real.exp 1 * (Real.sqrt Real.pi * T) =
      (64 * Real.pi * b * Real.exp 1 * Real.sqrt Real.pi) * ((J : ℝ) * (H : ℝ)) := by
    dsimp only [T]
    ring
  have hsum : ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
        Real.exp (-(T ^ 2 / 4) *
          (Real.log (gapNAddLog p.2 (p.1 : ℝ)) -
            Real.log (gapNAddLog q.2 (q.1 : ℝ))) ^ 2) ≤
      ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
        Real.exp (-(64 * Real.pi ^ 2 * b ^ 2) * (J : ℝ) ^ 2 *
          |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2) := by
    refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
    have hp_rng := gapNAddLog_mem_Icc_of_mem_gapBlock (n := p.1) (h := p.2) (by simpa using hp) hH1
    have hq_rng := gapNAddLog_mem_Icc_of_mem_gapBlock (n := q.1) (h := q.2) (by simpa using hq) hH1
    have hp_pos : 0 < gapNAddLog p.2 (p.1 : ℝ) := lt_of_lt_of_le hH_pos hp_rng.1
    have hq_pos : 0 < gapNAddLog q.2 (q.1 : ℝ) := lt_of_lt_of_le hH_pos hq_rng.1
    have hlog := abs_sub_div_le_abs_log_sub hp_pos hq_pos hp_rng.2 hq_rng.2
    have hlog_sq : (|gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| / (4 * (H : ℝ))) ^ 2 ≤
        (Real.log (gapNAddLog p.2 (p.1 : ℝ)) - Real.log (gapNAddLog q.2 (q.1 : ℝ))) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hlog 2
      simpa only [sq_abs] using hsq
    have hcoeff : T ^ 2 / 4 *
        (|gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| / (4 * (H : ℝ))) ^ 2 =
        64 * Real.pi ^ 2 * b ^ 2 * (J : ℝ) ^ 2 *
          |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2 := by
      dsimp only [T]
      field_simp [hH_pos.ne']
      ring
    have hexp_le : -(T ^ 2 / 4) *
        (Real.log (gapNAddLog p.2 (p.1 : ℝ)) - Real.log (gapNAddLog q.2 (q.1 : ℝ))) ^ 2 ≤
        -(64 * Real.pi ^ 2 * b ^ 2) * (J : ℝ) ^ 2 *
          |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hlog_sq (by positivity : 0 ≤ T ^ 2 / 4)
      linarith [hcoeff]
    exact Real.exp_le_exp.mpr hexp_le
  calc ∫ t in Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2) T,
        ‖gapDirichletSum N H t‖ ^ 2
      ≤ Real.exp 1 * (Real.sqrt Real.pi * T *
          ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
            Real.exp (-(T ^ 2 / 4) *
              (Real.log (gapNAddLog p.2 (p.1 : ℝ)) -
                Real.log (gapNAddLog q.2 (q.1 : ℝ))) ^ 2)) := h1
    _ = (Real.exp 1 * (Real.sqrt Real.pi * T)) *
          ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
            Real.exp (-(T ^ 2 / 4) *
              (Real.log (gapNAddLog p.2 (p.1 : ℝ)) -
                Real.log (gapNAddLog q.2 (q.1 : ℝ))) ^ 2) := by ring
    _ ≤ (64 * Real.pi * b * Real.exp 1 * Real.sqrt Real.pi) * ((J : ℝ) * (H : ℝ)) *
          ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
            Real.exp (-(64 * Real.pi ^ 2 * b ^ 2) * (J : ℝ) ^ 2 *
              |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2) := by
        rw [hpref]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-! ### $1/N$-binning, shifted Cauchy bound, and discrete Gaussian tail -/

private noncomputable def gapBinIdx (N : ℕ) (p : ℕ × ℕ) : ℕ :=
  ⌊(N : ℝ) * gapNAddLog p.2 (p.1 : ℝ)⌋₊

private noncomputable def gapBin (N H k : ℕ) : Finset (ℕ × ℕ) :=
  (gapBlock N H).filter (fun p ↦ gapBinIdx N p = k)

private lemma gapBinIdx_lt_of_mem_gapBlock {N H : ℕ} (hH : 1 ≤ H) {p : ℕ × ℕ}
    (hp : p ∈ gapBlock N H) :
    gapBinIdx N p < 4 * N * H + 1 := by
  have hp_rng := gapNAddLog_mem_Icc_of_mem_gapBlock (n := p.1) (h := p.2) (by simpa using hp) hH
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hmul_le : (N : ℝ) * gapNAddLog p.2 (p.1 : ℝ) ≤ ((4 * N * H : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hp_rng.2 hN_nn
    simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h1
  have hfl : ((gapBinIdx N p : ℕ) : ℝ) ≤ ((4 * N * H : ℕ) : ℝ) :=
    (Nat.floor_le (mul_nonneg hN_nn ((Nat.cast_nonneg H).trans hp_rng.1))).trans hmul_le
  exact Nat.lt_succ_of_le (Nat.cast_le.mp hfl)

private lemma abs_gap_sub_lt_of_mem_gapBin {N H k : ℕ} (hN : 2 ≤ N) {p q : ℕ × ℕ}
    (hp : p ∈ gapBin N H k) (hq : q ∈ gapBin N H k) :
    |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| < 2 / (N : ℝ) := by
  rw [gapBin, Finset.mem_filter] at hp hq
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_mem := mem_gapBlock.mp hp.1
  have hq_mem := mem_gapBlock.mp hq.1
  have hp_nn : 0 ≤ (N : ℝ) * gapNAddLog p.2 (p.1 : ℝ) := by
    have hlt := lt_gapNAddLog (show 1 ≤ p.2 by omega) (Nat.cast_pos.mpr hp_mem.1)
    have hp2_nn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg p.2
    nlinarith
  have hq_nn : 0 ≤ (N : ℝ) * gapNAddLog q.2 (q.1 : ℝ) := by
    have hlt := lt_gapNAddLog (show 1 ≤ q.2 by omega) (Nat.cast_pos.mpr hq_mem.1)
    have hq2_nn : (0 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_nonneg q.2
    nlinarith
  have hp_lo : (k : ℝ) ≤ (N : ℝ) * gapNAddLog p.2 (p.1 : ℝ) := by
    rw [← hp.2]
    exact Nat.floor_le hp_nn
  have hp_hi : (N : ℝ) * gapNAddLog p.2 (p.1 : ℝ) < (k : ℝ) + 1 := by
    rw [← hp.2]
    exact Nat.lt_floor_add_one _
  have hq_lo : (k : ℝ) ≤ (N : ℝ) * gapNAddLog q.2 (q.1 : ℝ) := by
    rw [← hq.2]
    exact Nat.floor_le hq_nn
  have hq_hi : (N : ℝ) * gapNAddLog q.2 (q.1 : ℝ) < (k : ℝ) + 1 := by
    rw [← hq.2]
    exact Nat.lt_floor_add_one _
  have hdiff : |(N : ℝ) * (gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ))| < 1 := by
    rw [mul_sub, abs_lt]
    constructor <;> linarith
  rw [abs_mul, abs_of_pos hN_pos] at hdiff
  have hdiv : |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| < 1 / (N : ℝ) := by
    rw [lt_div_iff₀ hN_pos, mul_comm]
    exact hdiff
  have h12 : 1 / (N : ℝ) < 2 / (N : ℝ) := div_lt_div_of_pos_right one_lt_two hN_pos
  exact hdiv.trans h12

private lemma sum_sq_card_gapBin_le_card_approxEnergySet (N H : ℕ) (hN : 2 ≤ N) :
    ∑ k ∈ Finset.range (4 * N * H + 1), ((gapBin N H k).card : ℝ) ^ 2 ≤
      ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by
  let φ : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ := fun pq ↦
    (pq.1.1 + pq.1.2, pq.1.1, pq.2.1, pq.2.1 + pq.2.2)
  let S : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (Finset.range (4 * N * H + 1)).biUnion (fun k ↦ gapBin N H k ×ˢ gapBin N H k)
  have hdisj : (Finset.range (4 * N * H + 1) : Set ℕ).PairwiseDisjoint
      (fun k ↦ gapBin N H k ×ˢ gapBin N H k) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨p, q⟩ hpq₁ hpq₂
    rw [Finset.mem_product, gapBin, Finset.mem_filter] at hpq₁ hpq₂
    exact hne (hpq₁.1.2.symm.trans hpq₂.1.2)
  have hcard_S : (S.card : ℝ) =
      ∑ k ∈ Finset.range (4 * N * H + 1), ((gapBin N H k).card : ℝ) ^ 2 := by
    dsimp only [S]
    rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_product, Nat.cast_mul, sq]
  have hinj : Set.InjOn φ (S : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    rintro ⟨⟨n₁, h₁⟩, ⟨m₁, y₁⟩⟩ _ ⟨⟨n₂, h₂⟩, ⟨m₂, y₂⟩⟩ _ h
    dsimp only [φ] at h
    injection h with hA hB
    injection hB with hC hD
    injection hD with hE hF
    have hh : h₁ = h₂ := by omega
    have hy : y₁ = y₂ := by omega
    subst hC hh hE hy
    rfl
  have himg : S.image φ ⊆ approxEnergySet N (2 / (N : ℝ)) := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨⟨p, q⟩, hpqS, rfl⟩
    rw [Finset.mem_biUnion] at hpqS
    rcases hpqS with ⟨k, _, hpq_bin⟩
    rw [Finset.mem_product] at hpq_bin
    have hp_blk : p ∈ gapBlock N H := (Finset.mem_filter.mp hpq_bin.1).1
    have hq_blk : q ∈ gapBlock N H := (Finset.mem_filter.mp hpq_bin.2).1
    obtain ⟨hp1, hpN, -, -, hp_sum⟩ := mem_gapBlock.mp hp_blk
    obtain ⟨hq1, hqN, -, -, hq_sum⟩ := mem_gapBlock.mp hq_blk
    have hdiff := abs_gap_sub_lt_of_mem_gapBin hN hpq_bin.1 hpq_bin.2
    rw [gapNAddLog_natCast_eq_sub hp1 p.2,
      gapNAddLog_natCast_eq_sub hq1 q.2] at hdiff
    rw [mem_approxEnergySet]
    refine ⟨Nat.le_add_right_of_le hp1, hp_sum, hp1, hpN,
      hq1, hqN, Nat.le_add_right_of_le hq1, hq_sum, ?_⟩
    have habs_eq :
        |seqNAddLog (p.1 + p.2) - seqNAddLog p.1 + seqNAddLog q.1 - seqNAddLog (q.1 + q.2)| =
        |(seqNAddLog (p.1 + p.2) - seqNAddLog p.1) -
          (seqNAddLog (q.1 + q.2) - seqNAddLog q.1)| := by
      congr 1
      ring
    dsimp only [φ]
    rw [habs_eq]
    exact hdiff
  rw [← hcard_S]
  calc (S.card : ℝ)
      = ((S.image φ).card : ℝ) := by rw [Finset.card_image_of_injOn hinj]
    _ ≤ ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card himg)

private lemma shift_sq_sum_le (M : ℕ) (c : ℕ → ℝ) (r : ℤ) :
    ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
      (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ * c k₂ else 0) ≤
      ∑ k ∈ Finset.range M, c k ^ 2 := by
  have hpt : ∀ k₁ k₂ : ℕ,
      (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ * c k₂ else 0) ≤
        (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ ^ 2 else 0) / 2 +
          (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₂ ^ 2 else 0) / 2 := by
    intro k₁ k₂
    split_ifs
    · have h : 0 ≤ (c k₁ - c k₂) ^ 2 := sq_nonneg _
      linarith
    · norm_num
  have h1 : ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
      (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ ^ 2 else 0) / 2 ≤
      (∑ k ∈ Finset.range M, c k ^ 2) / 2 := by
    simp_rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k₁ _ ↦ ?_) (by norm_num)
    by_cases h : ∃ k₂ ∈ Finset.range M, (k₁ : ℤ) - (k₂ : ℤ) = r
    · rcases h with ⟨k₂₀, hk₂₀, hr⟩
      rw [Finset.sum_eq_single k₂₀]
      · simp [hr]
      · intro k₂ _ hne
        rw [ite_eq_right_iff]
        intro heq
        omega
      · intro hnot
        exact absurd hk₂₀ hnot
    · push Not at h
      have hz : ∑ k₂ ∈ Finset.range M, (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun k₂ hk₂ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq (h k₂ hk₂)
      rw [hz]
      exact sq_nonneg _
  have h2 : ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
      (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₂ ^ 2 else 0) / 2 ≤
      (∑ k ∈ Finset.range M, c k ^ 2) / 2 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k₂ _ ↦ ?_) (by norm_num)
    by_cases h : ∃ k₁ ∈ Finset.range M, (k₁ : ℤ) - (k₂ : ℤ) = r
    · rcases h with ⟨k₁₀, hk₁₀, hr⟩
      rw [Finset.sum_eq_single k₁₀]
      · simp [hr]
      · intro k₁ _ hne
        rw [ite_eq_right_iff]
        intro heq
        omega
      · intro hnot
        exact absurd hk₁₀ hnot
    · push Not at h
      have hz : ∑ k₁ ∈ Finset.range M, (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₂ ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun k₁ hk₁ ↦ ite_eq_right_iff.mpr fun heq ↦ absurd heq (h k₁ hk₁)
      rw [hz]
      exact sq_nonneg _
  calc ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
        (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ * c k₂ else 0)
      ≤ ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
          ((if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ ^ 2 else 0) / 2 +
            (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₂ ^ 2 else 0) / 2) :=
        Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦ hpt k₁ k₂
    _ = (∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
          (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ ^ 2 else 0) / 2) +
        (∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
          (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₂ ^ 2 else 0) / 2) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ (∑ k ∈ Finset.range M, c k ^ 2) / 2 + (∑ k ∈ Finset.range M, c k ^ 2) / 2 :=
        add_le_add h1 h2
    _ = ∑ k ∈ Finset.range M, c k ^ 2 := add_halves _

private lemma bin_separation_le_abs_gap_sub {N H k₁ k₂ : ℕ} (hN : 2 ≤ N) {p q : ℕ × ℕ}
    (hp : p ∈ gapBin N H k₁) (hq : q ∈ gapBin N H k₂) :
    max (|((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| - 1) 0 / (N : ℝ) ≤
      |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases le_or_gt |((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| 1 with hr | hr
  · rw [max_eq_right (sub_nonpos.mpr hr), zero_div]
    exact abs_nonneg _
  rw [gapBin, Finset.mem_filter] at hp hq
  have hp_mem := mem_gapBlock.mp hp.1
  have hq_mem := mem_gapBlock.mp hq.1
  have hp_nn : 0 ≤ (N : ℝ) * gapNAddLog p.2 (p.1 : ℝ) := by
    have hlt := lt_gapNAddLog (show 1 ≤ p.2 by omega) (Nat.cast_pos.mpr hp_mem.1)
    have hp2_nn : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg p.2
    nlinarith
  have hq_nn : 0 ≤ (N : ℝ) * gapNAddLog q.2 (q.1 : ℝ) := by
    have hlt := lt_gapNAddLog (show 1 ≤ q.2 by omega) (Nat.cast_pos.mpr hq_mem.1)
    have hq2_nn : (0 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_nonneg q.2
    nlinarith
  have hp_lo : (k₁ : ℝ) ≤ (N : ℝ) * gapNAddLog p.2 (p.1 : ℝ) := hp.2 ▸ Nat.floor_le hp_nn
  have hp_hi : (N : ℝ) * gapNAddLog p.2 (p.1 : ℝ) < (k₁ : ℝ) + 1 := hp.2 ▸ Nat.lt_floor_add_one _
  have hq_lo : (k₂ : ℝ) ≤ (N : ℝ) * gapNAddLog q.2 (q.1 : ℝ) := hq.2 ▸ Nat.floor_le hq_nn
  have hq_hi : (N : ℝ) * gapNAddLog q.2 (q.1 : ℝ) < (k₂ : ℝ) + 1 := hq.2 ▸ Nat.lt_floor_add_one _
  rw [max_eq_left (sub_nonneg.mpr hr.le), div_le_iff₀ hN_pos]
  rcases le_total (k₂ : ℝ) (k₁ : ℝ) with h21 | h12
  · have habs : |((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| = (k₁ : ℝ) - (k₂ : ℝ) := by
      push_cast
      exact abs_of_nonneg (sub_nonneg.mpr h21)
    rw [habs]
    have h1 : (k₁ : ℝ) - (k₂ : ℝ) - 1 ≤
        (N : ℝ) * (gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)) := by
      linarith
    calc (k₁ : ℝ) - (k₂ : ℝ) - 1
        ≤ (N : ℝ) * (gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)) := h1
      _ ≤ |(N : ℝ) * (gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ))| := le_abs_self _
      _ = |(N : ℝ)| * |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| := abs_mul _ _
      _ = |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| * (N : ℝ) := by
          rw [abs_of_pos hN_pos, mul_comm]
  · have habs : |((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| = (k₂ : ℝ) - (k₁ : ℝ) := by
      push_cast
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr h12)
    rw [habs]
    have h1 : (k₂ : ℝ) - (k₁ : ℝ) - 1 ≤
        (N : ℝ) * (gapNAddLog q.2 (q.1 : ℝ) - gapNAddLog p.2 (p.1 : ℝ)) := by
      linarith
    calc (k₂ : ℝ) - (k₁ : ℝ) - 1
        ≤ (N : ℝ) * (gapNAddLog q.2 (q.1 : ℝ) - gapNAddLog p.2 (p.1 : ℝ)) := h1
      _ ≤ |(N : ℝ) * (gapNAddLog q.2 (q.1 : ℝ) - gapNAddLog p.2 (p.1 : ℝ))| := le_abs_self _
      _ = |(N : ℝ)| * |gapNAddLog q.2 (q.1 : ℝ) - gapNAddLog p.2 (p.1 : ℝ)| := abs_mul _ _
      _ = |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| * (N : ℝ) := by
          rw [abs_of_pos hN_pos, abs_sub_comm, mul_comm]

private lemma sum_Icc_exp_neg_sq_le_integral_Ioi {A : ℝ} (hA : 0 < A) (M : ℕ) :
    ∑ q ∈ Finset.Icc 1 M, Real.exp (-A ^ 2 * (q : ℝ) ^ 2) ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-A ^ 2 * x ^ 2) := by
  let s : ℕ → Set ℝ := fun q ↦ Set.Ioc ((q : ℝ) - 1) (q : ℝ)
  have hs_meas : ∀ q ∈ Finset.Icc 1 M, MeasurableSet (s q) := fun _ _ ↦ measurableSet_Ioc
  have hs_disj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint s := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (q₁ : ℝ) ≤ (q₂ : ℝ) - 1 := by
        have : q₁ ≤ q₂ - 1 := by omega
        have hq₂ : 1 ≤ q₂ := by omega
        exact_mod_cast this
      linarith [hx₁.2, hx₂.1]
    · have hle : (q₂ : ℝ) ≤ (q₁ : ℝ) - 1 := by
        have : q₂ ≤ q₁ - 1 := by omega
        have hq₁ : 1 ≤ q₁ := by omega
        exact_mod_cast this
      linarith [hx₂.2, hx₁.1]
  have hf_int : ∀ q ∈ Finset.Icc 1 M,
      MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.exp (-A ^ 2 * x ^ 2)) (s q) :=
    fun _ _ ↦ (integrable_exp_neg_mul_sq (sq_pos_of_pos hA)).integrableOn
  have hstep : ∀ q ∈ Finset.Icc 1 M,
      Real.exp (-A ^ 2 * (q : ℝ) ^ 2) ≤
        ∫ x in s q, Real.exp (-A ^ 2 * x ^ 2) := by
    intro q hq
    have hq_bounds := Finset.mem_Icc.mp hq
    have hq_sub : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_bounds.1
      linarith
    have hvol : MeasureTheory.volume.real (s q) = 1 := by
      dsimp only [s]
      rw [Real.volume_real_Ioc_of_le (by linarith)]
      ring
    have hconst : Real.exp (-A ^ 2 * (q : ℝ) ^ 2) =
        ∫ _ in s q, Real.exp (-A ^ 2 * (q : ℝ) ^ 2) := by
      rw [MeasureTheory.setIntegral_const, hvol, one_smul]
    rw [hconst]
    refine MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (by simp [s]))
      (hf_int q hq) measurableSet_Ioc fun x hx ↦ ?_
    have hx0 : 0 ≤ x := hq_sub.trans hx.1.le
    have hxq : x ≤ (q : ℝ) := hx.2
    have hsq : x ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ hx0 hxq 2
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg A])
  have hsub : (⋃ q ∈ Finset.Icc 1 M, s q) ⊆ Set.Ioi (0 : ℝ) := by
    intro x hx
    rw [Set.mem_iUnion₂] at hx
    rcases hx with ⟨q, hq, hx_sq⟩
    rw [Finset.mem_Icc] at hq
    have hq_sub : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq.1
      linarith
    exact lt_of_le_of_lt hq_sub hx_sq.1
  calc ∑ q ∈ Finset.Icc 1 M, Real.exp (-A ^ 2 * (q : ℝ) ^ 2)
      ≤ ∑ q ∈ Finset.Icc 1 M, ∫ x in s q, Real.exp (-A ^ 2 * x ^ 2) :=
        Finset.sum_le_sum hstep
    _ = ∫ x in ⋃ q ∈ Finset.Icc 1 M, s q, Real.exp (-A ^ 2 * x ^ 2) :=
        (MeasureTheory.integral_biUnion_finset (Finset.Icc 1 M) hs_meas hs_disj hf_int).symm
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), Real.exp (-A ^ 2 * x ^ 2) :=
        MeasureTheory.setIntegral_mono_set
          (integrable_exp_neg_mul_sq (sq_pos_of_pos hA)).integrableOn
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
          hsub.eventuallySubset

private lemma sum_Icc_int_exp_neg_sq_le {A : ℝ} (hA : 0 < A) (M : ℕ) :
    ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      Real.exp (-A ^ 2 * (max (|(r : ℝ)| - 1) 0) ^ 2) ≤
      3 + Real.sqrt Real.pi / A := by
  let f : ℤ → ℝ := fun r ↦ Real.exp (-A ^ 2 * (max (|(r : ℝ)| - 1) 0) ^ 2)
  let S0 : Finset ℤ := {-1, 0, 1}
  let S1 : Finset ℤ := (Finset.Icc 1 M).image (fun q : ℕ ↦ (q : ℤ) + 1)
  let S2 : Finset ℤ := (Finset.Icc 1 M).image (fun q : ℕ ↦ -((q : ℤ) + 1))
  have hcov : Finset.Icc (-(M : ℤ)) (M : ℤ) ⊆ S0 ∪ (S1 ∪ S2) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [Finset.mem_union, Finset.mem_union]
    rcases le_or_gt 2 r with hr2 | hr2
    · right; left
      rw [Finset.mem_image]
      refine ⟨(r - 1).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rcases le_or_gt r (-2) with hrn2 | hrn2
      · right; right
        rw [Finset.mem_image]
        refine ⟨(-r - 1).toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · left
        have : r = -1 ∨ r = 0 ∨ r = 1 := by omega
        rcases this with rfl | rfl | rfl <;> simp [S0]
  have hf_nn : ∀ r : ℤ, 0 ≤ f r := fun _ ↦ (Real.exp_pos _).le
  have hf0 : ∑ r ∈ S0, f r ≤ 3 := by
    have hcard : (S0.card : ℝ) ≤ 3 := by
      have : S0.card ≤ 3 := by decide
      exact_mod_cast this
    calc ∑ r ∈ S0, f r
        ≤ ∑ _r ∈ S0, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          dsimp only [f]
          rw [Real.exp_le_one_iff]
          nlinarith [sq_nonneg A, sq_nonneg (max (|(r : ℝ)| - 1) 0)]
      _ = (S0.card : ℝ) := by simp
      _ ≤ 3 := hcard
  have hf1 : ∑ r ∈ S1, f r = ∑ q ∈ Finset.Icc 1 M, Real.exp (-A ^ 2 * (q : ℝ) ^ 2) := by
    dsimp only [S1]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_Icc] at hq
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      dsimp only [f]
      have habs : |(((q : ℤ) + 1 : ℤ) : ℝ)| = (q : ℝ) + 1 := by
        push_cast
        exact abs_of_nonneg (by linarith)
      rw [habs, add_sub_cancel_right, max_eq_left hq_nn]
    · intro a _ b _ hab
      dsimp only at hab
      exact Nat.cast_injective (by omega : (a : ℤ) = (b : ℤ))
  have hf2 : ∑ r ∈ S2, f r = ∑ q ∈ Finset.Icc 1 M, Real.exp (-A ^ 2 * (q : ℝ) ^ 2) := by
    dsimp only [S2]
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_Icc] at hq
      have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      dsimp only [f]
      have habs : |((-((q : ℤ) + 1) : ℤ) : ℝ)| = (q : ℝ) + 1 := by
        push_cast
        rw [abs_neg]
        exact abs_of_nonneg (by linarith)
      rw [habs, add_sub_cancel_right, max_eq_left hq_nn]
    · intro a _ b _ hab
      dsimp only at hab
      exact Nat.cast_injective (by omega : (a : ℤ) = (b : ℤ))
  have hint : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-A ^ 2 * x ^ 2) =
      Real.sqrt Real.pi / (2 * A) := by
    rw [integral_gaussian_Ioi (A ^ 2), Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hA.le]
    ring
  have hsum_union_le : ∀ (U V : Finset ℤ), ∑ r ∈ U ∪ V, f r ≤ ∑ r ∈ U, f r + ∑ r ∈ V, f r := by
    intro U V
    have := Finset.sum_union_inter (s₁ := U) (s₂ := V) (f := f)
    have hnn : 0 ≤ ∑ r ∈ U ∩ V, f r := Finset.sum_nonneg fun r _ ↦ hf_nn r
    linarith
  have htail := sum_Icc_exp_neg_sq_le_integral_Ioi hA M
  rw [hint] at htail
  calc ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f r
      ≤ ∑ r ∈ S0 ∪ (S1 ∪ S2), f r :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun r _ _ ↦ hf_nn r
    _ ≤ ∑ r ∈ S0, f r + ∑ r ∈ S1 ∪ S2, f r := hsum_union_le S0 (S1 ∪ S2)
    _ ≤ ∑ r ∈ S0, f r + (∑ r ∈ S1, f r + ∑ r ∈ S2, f r) :=
        add_le_add le_rfl (hsum_union_le S1 S2)
    _ ≤ 3 + (Real.sqrt Real.pi / (2 * A) + Real.sqrt Real.pi / (2 * A)) := by
        rw [hf1, hf2]
        exact add_le_add hf0 (add_le_add htail htail)
    _ = 3 + Real.sqrt Real.pi / A := by ring

private lemma sum_gapBlock_gaussian_le {N H J : ℕ} (hN : 2 ≤ N) (hH : 1 ≤ H) (hJ : 1 ≤ J)
    {κ : ℝ} (hκ : 0 < κ) :
    ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
      Real.exp (-κ * (J : ℝ) ^ 2 *
        |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2) ≤
      (3 + Real.sqrt Real.pi / (Real.sqrt κ * ((J : ℝ) / (N : ℝ)))) *
        ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by
  let M : ℕ := 4 * N * H + 1
  let c : ℕ → ℝ := fun k ↦ ((gapBin N H k).card : ℝ)
  let A : ℝ := Real.sqrt κ * ((J : ℝ) / (N : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hA_pos : 0 < A := by positivity
  have hA_sq : A ^ 2 = κ * ((J : ℝ) / (N : ℝ)) ^ 2 := by
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt hκ.le]
  have hpart : ∀ (g : ℕ × ℕ → ℝ),
      ∑ p ∈ gapBlock N H, g p = ∑ k ∈ Finset.range M, ∑ p ∈ gapBin N H k, g p := by
    intro g
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun p hp ↦ ?_) g
    rw [Finset.mem_range]
    exact gapBinIdx_lt_of_mem_gapBlock hH hp
  have hdecomp' : ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
        Real.exp (-κ * (J : ℝ) ^ 2 *
          |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2) =
      ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
        ∑ p ∈ gapBin N H k₁, ∑ q ∈ gapBin N H k₂,
          Real.exp (-κ * (J : ℝ) ^ 2 *
            |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2) := by
    rw [hpart]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    trans ∑ p ∈ gapBin N H k₁, ∑ k₂ ∈ Finset.range M, ∑ q ∈ gapBin N H k₂,
        Real.exp (-κ * (J : ℝ) ^ 2 *
          |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2)
    · refine Finset.sum_congr rfl fun p _ ↦ hpart _
    · exact Finset.sum_comm
  have hbin_le : ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
        ∑ p ∈ gapBin N H k₁, ∑ q ∈ gapBin N H k₂,
          Real.exp (-κ * (J : ℝ) ^ 2 *
            |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2) ≤
      ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
        c k₁ * c k₂ * Real.exp (-A ^ 2 * (max (|((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| - 1) 0) ^ 2) := by
    refine Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦ ?_
    calc ∑ p ∈ gapBin N H k₁, ∑ q ∈ gapBin N H k₂,
          Real.exp (-κ * (J : ℝ) ^ 2 *
            |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2)
        ≤ ∑ _p ∈ gapBin N H k₁, ∑ _q ∈ gapBin N H k₂,
            Real.exp (-A ^ 2 * (max (|((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| - 1) 0) ^ 2) := by
          refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
          have hsep := bin_separation_le_abs_gap_sub hN hp hq
          have hsep_sq := pow_le_pow_left₀ (by positivity) hsep 2
          have hcoeff : A ^ 2 * (max (|((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| - 1) 0) ^ 2 =
              κ * (J : ℝ) ^ 2 * (max (|((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| - 1) 0 / (N : ℝ)) ^ 2 := by
            rw [hA_sq]
            ring
          refine Real.exp_le_exp.mpr ?_
          have hmul := mul_le_mul_of_nonneg_left hsep_sq (by positivity : 0 ≤ κ * (J : ℝ) ^ 2)
          linarith [hcoeff]
      _ = c k₁ * c k₂ * Real.exp (-A ^ 2 * (max (|((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| - 1) 0) ^ 2) := by
          simp [c, mul_assoc]
  have hgroup : ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
        c k₁ * c k₂ * Real.exp (-A ^ 2 * (max (|((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| - 1) 0) ^ 2) =
      ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
          (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ * c k₂ else 0)) *
          Real.exp (-A ^ 2 * (max (|(r : ℝ)| - 1) 0) ^ 2) := by
    have hsplit : ∀ k₁ ∈ Finset.range M, ∀ k₂ ∈ Finset.range M,
        c k₁ * c k₂ * Real.exp (-A ^ 2 * (max (|((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| - 1) 0) ^ 2) =
          ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ * c k₂ else 0) *
              Real.exp (-A ^ 2 * (max (|(r : ℝ)| - 1) 0) ^ 2) := by
      intro k₁ hk₁ k₂ hk₂
      rw [Finset.mem_range] at hk₁ hk₂
      rw [Finset.sum_eq_single ((k₁ : ℤ) - (k₂ : ℤ))]
      · simp
      · intro r _ hne
        simp [hne.symm]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_Icc]
        omega
    calc ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
          c k₁ * c k₂ * Real.exp (-A ^ 2 * (max (|((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| - 1) 0) ^ 2)
        = ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
            ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ * c k₂ else 0) *
                Real.exp (-A ^ 2 * (max (|(r : ℝ)| - 1) 0) ^ 2) :=
          Finset.sum_congr rfl fun k₁ hk₁ ↦ Finset.sum_congr rfl fun k₂ hk₂ ↦
            hsplit k₁ hk₁ k₂ hk₂
      _ = ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
              (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ * c k₂ else 0) *
                Real.exp (-A ^ 2 * (max (|(r : ℝ)| - 1) 0) ^ 2) := by
          rw [Finset.sum_comm]
          trans ∑ k₂ ∈ Finset.range M, ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
              ∑ k₁ ∈ Finset.range M,
                (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ * c k₂ else 0) *
                  Real.exp (-A ^ 2 * (max (|(r : ℝ)| - 1) 0) ^ 2)
          · refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            (∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
              (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ * c k₂ else 0)) *
              Real.exp (-A ^ 2 * (max (|(r : ℝ)| - 1) 0) ^ 2) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [Finset.sum_mul]
  have hshift : ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
          (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ * c k₂ else 0)) *
          Real.exp (-A ^ 2 * (max (|(r : ℝ)| - 1) 0) ^ 2) ≤
      (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Real.exp (-A ^ 2 * (max (|(r : ℝ)| - 1) 0) ^ 2)) *
        (∑ k ∈ Finset.range M, c k ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (shift_sq_sum_le M c r) (Real.exp_pos _).le
  have htail := sum_Icc_int_exp_neg_sq_le hA_pos M
  have henergy := sum_sq_card_gapBin_le_card_approxEnergySet N H hN
  calc ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
        Real.exp (-κ * (J : ℝ) ^ 2 *
          |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2)
      = ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
          ∑ p ∈ gapBin N H k₁, ∑ q ∈ gapBin N H k₂,
            Real.exp (-κ * (J : ℝ) ^ 2 *
              |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2) := hdecomp'
    _ ≤ ∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
          c k₁ * c k₂ * Real.exp (-A ^ 2 * (max (|((k₁ : ℤ) - (k₂ : ℤ) : ℝ)| - 1) 0) ^ 2) :=
        hbin_le
    _ = ∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          (∑ k₁ ∈ Finset.range M, ∑ k₂ ∈ Finset.range M,
            (if (k₁ : ℤ) - (k₂ : ℤ) = r then c k₁ * c k₂ else 0)) *
            Real.exp (-A ^ 2 * (max (|(r : ℝ)| - 1) 0) ^ 2) := hgroup
    _ ≤ (∑ r ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          Real.exp (-A ^ 2 * (max (|(r : ℝ)| - 1) 0) ^ 2)) *
          (∑ k ∈ Finset.range M, c k ^ 2) := hshift
    _ ≤ (3 + Real.sqrt Real.pi / A) * ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) :=
        mul_le_mul htail henergy (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity)

/-- **Mean square of the gap Dirichlet sum**: for any $0 < a \le b$, there exists a constant $C > 0$
such that for all integers $N \ge 2$, $1 \le H \le N$, and $1 \le J \le N^2$,
$$\int_{\pi a J H / 2}^{64 \pi b J H} |Z_H(t)|^2\,dt \le
  C H (J + N) \#\mathcal{E}_N(2/N).$$ -/
theorem exists_setIntegral_norm_sq_gapDirichletSum_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N H J : ℕ), 2 ≤ N → 1 ≤ H → H ≤ N → 1 ≤ J → J ≤ N ^ 2 →
      ∫ t in Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
          (64 * Real.pi * b * (J : ℝ) * (H : ℝ)),
        ‖gapDirichletSum N H t‖ ^ 2 ≤
        C * (H : ℝ) * ((J : ℝ) + (N : ℝ)) *
          ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by
  obtain ⟨C₁, κ, hC₁, hκ, hgauss⟩ :=
    exists_setIntegral_norm_sq_gapDirichletSum_le_gaussian_sum ha hab
  let K : ℝ := max 3 (Real.sqrt Real.pi / Real.sqrt κ)
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨C₁ * K, mul_pos hC₁ hK_pos, fun N H J hN2 hH1 hHN hJ1 hJN2 ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ1
  have hsum := sum_gapBlock_gaussian_le (H := H) (J := J) hN2 hH1 hJ1 hκ
  have h1 := hgauss N H J hN2 hH1 hHN hJ1 hJN2
  have hJN_eq : (J : ℝ) * (3 + Real.sqrt Real.pi / (Real.sqrt κ * ((J : ℝ) / (N : ℝ)))) =
      3 * (J : ℝ) + (Real.sqrt Real.pi / Real.sqrt κ) * (N : ℝ) := by
    have hsk : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
    field_simp [hJ_pos.ne', hN_pos.ne', hsk]
  have hJN_le : (J : ℝ) * (3 + Real.sqrt Real.pi / (Real.sqrt κ * ((J : ℝ) / (N : ℝ)))) ≤
      K * ((J : ℝ) + (N : ℝ)) := by
    rw [hJN_eq, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hJ_nn)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hN_pos.le)
  calc ∫ t in Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
          (64 * Real.pi * b * (J : ℝ) * (H : ℝ)),
        ‖gapDirichletSum N H t‖ ^ 2
      ≤ C₁ * ((J : ℝ) * (H : ℝ)) *
          ∑ p ∈ gapBlock N H, ∑ q ∈ gapBlock N H,
            Real.exp (-κ * (J : ℝ) ^ 2 *
              |gapNAddLog p.2 (p.1 : ℝ) - gapNAddLog q.2 (q.1 : ℝ)| ^ 2) := h1
    _ ≤ C₁ * ((J : ℝ) * (H : ℝ)) *
          ((3 + Real.sqrt Real.pi / (Real.sqrt κ * ((J : ℝ) / (N : ℝ)))) *
            ((approxEnergySet N (2 / (N : ℝ))).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C₁ * (H : ℝ) *
          ((J : ℝ) * (3 + Real.sqrt Real.pi / (Real.sqrt κ * ((J : ℝ) / (N : ℝ))))) *
          ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by ring
    _ ≤ C₁ * (H : ℝ) * (K * ((J : ℝ) + (N : ℝ))) *
          ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hJN_le (mul_nonneg hC₁.le hH_nn)
    _ = C₁ * K * (H : ℝ) * ((J : ℝ) + (N : ℝ)) *
          ((approxEnergySet N (2 / (N : ℝ))).card : ℝ) := by ring

end Papers.arxiv_2610_22836
