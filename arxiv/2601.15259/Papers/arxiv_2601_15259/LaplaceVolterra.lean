module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15259.PlasmaDispersionRoots

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volterra Picard Series for the Macroscopic BGK Density Mode

Constructive Volterra integral kernel and Picard series for the macroscopic mass density
$\hat{\rho}_k(t)$ on $[0, \infty)$, with factorial contraction bounds, $L^\infty$ bound,
real-valuedness, continuity, and the Volterra integral equation for `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.volterraDensityKernel`, `Papers.arxiv_2601_15259.volterraPicard`:
  Volterra integral kernel $K_{\tau, r}(s) = \tau^{-1} e^{-s/\tau - r^2 s^2 / 2}$ and Picard
  iterates $\rho^{(n)}(t)$, with factorial contraction `norm_volterraPicard_le`.
* `Papers.arxiv_2601_15259.bgkDensityMode`: Volterra Picard sum $\hat{\rho}(t)$ on
  $[0, \infty)$, with `norm_bgkDensityMode_le`, `bgkDensityMode_im_eq_zero`,
  `continuousOn_bgkDensityMode`, and `bgkDensityMode_volterra_eq`.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 4.2
  (time-domain Volterra representation of eqs. 396--404).

## Formalization Notes

* None in this module (frequency-space denominator and asymptotic errata are recorded in
  `LaplaceSolution.lean` and `LaplaceInversion.lean`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped Interval

namespace Papers.arxiv_2601_15259

/-! ### 1. Constructive Volterra Kernel, Picard Series, and Macroscopic Density Mode -/

/-- Volterra integral kernel $K_{\tau, r}(s) = \tau^{-1} e^{-s/\tau - r^2 s^2 / 2}$ for the
macroscopic BGK density equation. -/
def volterraDensityKernel (τ r s : ℝ) : ℝ := τ⁻¹ * Real.exp (-s / τ - r ^ 2 * s ^ 2 / 2)
theorem volterraDensityKernel_def : volterraDensityKernel =
    fun τ r s : ℝ ↦ τ⁻¹ * Real.exp (-s / τ - r ^ 2 * s ^ 2 / 2) := (rfl)
theorem volterraDensityKernel_apply (τ r s : ℝ) :
    volterraDensityKernel τ r s = τ⁻¹ * Real.exp (-s / τ - r ^ 2 * s ^ 2 / 2) := (rfl)
theorem volterraDensityKernel_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (r s : ℝ) :
    0 ≤ volterraDensityKernel τ r s := by
  rw [volterraDensityKernel_apply]; positivity
theorem continuous_volterraDensityKernel (τ r : ℝ) : Continuous (volterraDensityKernel τ r) := by
  rw [volterraDensityKernel_def]; fun_prop

/-- Picard iterates $\rho^{(n)}(t)$ of the Volterra integral equation for the BGK density mode. -/
def volterraPicard (A τ r : ℝ) : ℕ → ℝ → ℂ
  | 0, t => (A : ℂ) * (Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) : ℂ)
  | n + 1, t => ∫ u in (0 : ℝ)..t,
      (volterraDensityKernel τ r (t - u) : ℂ) * volterraPicard A τ r n u
@[simp] theorem volterraPicard_zero (A τ r t : ℝ) :
    volterraPicard A τ r 0 t = (A : ℂ) * (Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) : ℂ) := (rfl)
theorem volterraPicard_succ (A τ r : ℝ) (n : ℕ) (t : ℝ) :
    volterraPicard A τ r (n + 1) t = ∫ u in (0 : ℝ)..t,
      (volterraDensityKernel τ r (t - u) : ℂ) * volterraPicard A τ r n u := (rfl)

@[simp] theorem volterraPicard_eval_zero (A τ r : ℝ) :
    ∀ n : ℕ, volterraPicard A τ r n 0 = if n = 0 then (A : ℂ) else 0
  | 0 => by simp
  | n + 1 => by simp [volterraPicard_succ]

theorem volterraPicard_neg_r (A τ r : ℝ) :
    ∀ n : ℕ, ∀ t : ℝ, volterraPicard A τ (-r) n t = volterraPicard A τ r n t
  | 0, t => by simp [volterraPicard_zero]
  | n + 1, t => by
      simp only [volterraPicard_succ, volterraDensityKernel_apply, neg_sq]
      exact intervalIntegral.integral_congr fun u _ ↦ by
        rw [volterraPicard_neg_r A τ r n u]

theorem continuous_volterraPicard (A τ r : ℝ) : ∀ n : ℕ, Continuous (volterraPicard A τ r n)
  | 0 => by
      rw [show volterraPicard A τ r 0 = fun t : ℝ ↦
        (A : ℂ) * (Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) : ℂ) from
        funext (volterraPicard_zero A τ r)]
      exact continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))
  | n + 1 => by
      simp_rw [funext (volterraPicard_succ A τ r n)]
      have hcont_u : Continuous (volterraPicard A τ r n) := continuous_volterraPicard A τ r n
      have hF : Continuous (Function.uncurry fun t u : ℝ ↦
          (volterraDensityKernel τ r (t - u) : ℂ) * volterraPicard A τ r n u) :=
        (Complex.continuous_ofReal.comp ((continuous_volterraDensityKernel τ r).comp
          (continuous_fst.sub continuous_snd))).mul (hcont_u.comp continuous_snd)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF continuous_id

theorem volterraPicard_im_eq_zero (A τ r : ℝ) :
    ∀ n : ℕ, ∀ t : ℝ, (volterraPicard A τ r n t).im = 0
  | 0, t => by rw [volterraPicard_zero, ← Complex.ofReal_mul, Complex.ofReal_im]
  | n + 1, t => by
      rw [volterraPicard_succ]
      have hint : IntervalIntegrable (fun u : ℝ ↦
          (volterraDensityKernel τ r (t - u) : ℂ) * volterraPicard A τ r n u) volume 0 t :=
        ((Complex.continuous_ofReal.comp ((continuous_volterraDensityKernel τ r).comp
          (continuous_const.sub continuous_id))).mul
          (continuous_volterraPicard A τ r n)).intervalIntegrable 0 t
      have hcomm := Complex.imCLM.intervalIntegral_comp_comm hint
      rw [Complex.imCLM_apply] at hcomm
      rw [← hcomm]
      exact (intervalIntegral.integral_congr fun u _ ↦ by
        simp [Complex.imCLM_apply, volterraPicard_im_eq_zero A τ r n u]).trans
        intervalIntegral.integral_zero

/-- Pointwise factorial contraction bound
$\|\rho^{(n)}(t)\| \le |A|\,e^{-t/\tau}\frac{(t/\tau)^n}{n!}$ for $t \ge 0$, $\tau > 0$. -/
theorem norm_volterraPicard_le (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    ∀ n : ℕ, ∀ {t : ℝ}, 0 ≤ t →
      ‖volterraPicard A τ r n t‖ ≤
        |A| * Real.exp (-t / τ) * (t / τ) ^ n / (Nat.factorial n : ℝ)
  | 0, t, ht => by
      have hexp : Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) ≤ Real.exp (-t / τ) :=
        Real.exp_le_exp.mpr (by linarith [show 0 ≤ r ^ 2 * t ^ 2 / 2 by positivity])
      rw [volterraPicard_zero, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, mul_one, Nat.factorial_zero,
        Nat.cast_one, div_one]
      exact mul_le_mul_of_nonneg_left hexp (abs_nonneg A)
  | n + 1, t, ht => by
      rw [volterraPicard_succ]
      have hdom : IntervalIntegrable (fun u : ℝ ↦
          |A| * Real.exp (-t / τ) * (τ⁻¹ * (u / τ) ^ n / (Nat.factorial n : ℝ))) volume 0 t :=
        ((continuous_const.mul ((continuous_id.div_const τ).pow n)).div_const _).const_mul _
          |>.intervalIntegrable 0 t
      have hint : IntervalIntegrable (fun u : ℝ ↦
          ‖(volterraDensityKernel τ r (t - u) : ℂ) * volterraPicard A τ r n u‖) volume 0 t :=
        (((Complex.continuous_ofReal.comp ((continuous_volterraDensityKernel τ r).comp
          (continuous_const.sub continuous_id))).mul
          (continuous_volterraPicard A τ r n)).norm).intervalIntegrable 0 t
      have hle := (intervalIntegral.norm_integral_le_integral_norm ht).trans
        (intervalIntegral.integral_mono_on ht hint hdom fun u hu ↦ ?_)
      · have hderiv : ∀ u ∈ uIcc (0 : ℝ) t,
            HasDerivAt (fun x : ℝ ↦ (x / τ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
              (τ⁻¹ * (u / τ) ^ n / (Nat.factorial n : ℝ)) u := fun u _ ↦ by
          have h1 := ((hasDerivAt_pow (n + 1) (u / τ)).comp u
            ((hasDerivAt_id' u).div_const τ)).div_const (Nat.factorial (n + 1) : ℝ)
          refine h1.congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.succ_sub_one]
          have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hfn : (Nat.factorial n : ℝ) ≠ 0 := by positivity
          field_simp [hn1, hfn]
        have heval : ∫ u in (0 : ℝ)..t,
            |A| * Real.exp (-t / τ) * (τ⁻¹ * (u / τ) ^ n / (Nat.factorial n : ℝ)) =
            |A| * Real.exp (-t / τ) * (t / τ) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
            hderiv (((continuous_const.mul ((continuous_id.div_const τ).pow n)).div_const
              _).intervalIntegrable 0 t)]
          simp [zero_div, zero_pow (Nat.succ_ne_zero n), mul_div_assoc]
        exact hle.trans_eq heval
      · rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (volterraDensityKernel_nonneg hτ.le r (t - u))]
        have ih := norm_volterraPicard_le A hτ r n hu.1
        have hker : volterraDensityKernel τ r (t - u) ≤ τ⁻¹ * Real.exp (-(t - u) / τ) := by
          rw [volterraDensityKernel_apply]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            linarith [show 0 ≤ r ^ 2 * (t - u) ^ 2 / 2 by positivity])) (by positivity)
        have hexp : Real.exp (-(t - u) / τ) * Real.exp (-u / τ) = Real.exp (-t / τ) := by
          rw [← Real.exp_add]; congr 1; field_simp [hτ.ne']; ring
        calc volterraDensityKernel τ r (t - u) * ‖volterraPicard A τ r n u‖
            ≤ (τ⁻¹ * Real.exp (-(t - u) / τ)) *
                (|A| * Real.exp (-u / τ) * (u / τ) ^ n / (Nat.factorial n : ℝ)) :=
              mul_le_mul hker ih (norm_nonneg _) (by positivity)
          _ = |A| * (Real.exp (-(t - u) / τ) * Real.exp (-u / τ)) *
                (τ⁻¹ * (u / τ) ^ n / (Nat.factorial n : ℝ)) := by ring
          _ = _ := by rw [hexp]

/-- Constructive Volterra Picard sum for the macroscopic BGK density mode $\hat{\rho}(t)$. -/
def bgkDensityMode (A τ r t : ℝ) : ℂ := ∑' n : ℕ, volterraPicard A τ r n t
theorem bgkDensityMode_def (A τ r : ℝ) :
    bgkDensityMode A τ r = fun t ↦ ∑' n : ℕ, volterraPicard A τ r n t := (rfl)
theorem bgkDensityMode_apply (A τ r t : ℝ) :
    bgkDensityMode A τ r t = ∑' n : ℕ, volterraPicard A τ r n t := (rfl)

theorem bgkDensityMode_neg_r (A τ r t : ℝ) :
    bgkDensityMode A τ (-r) t = bgkDensityMode A τ r t := by
  simp only [bgkDensityMode_apply, volterraPicard_neg_r]

@[simp] theorem bgkDensityMode_zero (A τ r : ℝ) : bgkDensityMode A τ r 0 = (A : ℂ) := by
  rw [bgkDensityMode_apply, tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

private lemma hasSum_exp_real (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (Nat.factorial n : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) x).congr_fun fun n ↦ ?_
  rw [NormedSpace.expSeries_apply_eq]; simp [div_eq_inv_mul]

private lemma summable_volterraPicard_norm (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : Summable (fun n : ℕ ↦ ‖volterraPicard A τ r n t‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_volterraPicard_le A hτ r n ht) ?_
  simpa [mul_div_assoc] using (hasSum_exp_real (t / τ)).summable.mul_left
    (|A| * Real.exp (-t / τ))

/-- Uniform $L^\infty$ bound $\|\hat{\rho}(t)\| \le |A|$ on $t \ge 0$ for $\tau > 0$. -/
theorem norm_bgkDensityMode_le (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖bgkDensityMode A τ r t‖ ≤ |A| := by
  have hs := summable_volterraPicard_norm A hτ r ht
  have hsum : HasSum (fun n : ℕ ↦ |A| * Real.exp (-t / τ) * (t / τ) ^ n / (Nat.factorial n : ℝ))
      (|A| * Real.exp (-t / τ) * Real.exp (t / τ)) := by
    simpa [mul_div_assoc] using (hasSum_exp_real (t / τ)).mul_left (|A| * Real.exp (-t / τ))
  have hexp : Real.exp (-t / τ) * Real.exp (t / τ) = 1 := by
    rw [← Real.exp_add, show -t / τ + t / τ = 0 by ring, Real.exp_zero]
  rw [bgkDensityMode_apply]
  calc ‖∑' n : ℕ, volterraPicard A τ r n t‖
      ≤ ∑' n : ℕ, ‖volterraPicard A τ r n t‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, |A| * Real.exp (-t / τ) * (t / τ) ^ n / (Nat.factorial n : ℝ) :=
        hs.tsum_le_tsum (fun n ↦ norm_volterraPicard_le A hτ r n ht) hsum.summable
    _ = |A| * Real.exp (-t / τ) * Real.exp (t / τ) := hsum.tsum_eq
    _ = |A| := by rw [mul_assoc, hexp, mul_one]

/-- Reality $(\hat{\rho}(t)).\mathrm{im} = 0$ on $t \ge 0$ for real $A, \tau > 0, r$. -/
theorem bgkDensityMode_im_eq_zero (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (bgkDensityMode A τ r t).im = 0 := by
  have hs : Summable (fun n : ℕ ↦ volterraPicard A τ r n t) :=
    (summable_volterraPicard_norm A hτ r ht).of_norm
  rw [bgkDensityMode_apply]
  simpa [Complex.imCLM_apply, volterraPicard_im_eq_zero] using
    (Complex.imCLM.map_tsum hs).trans (by simp [Complex.imCLM_apply, volterraPicard_im_eq_zero])

/-- Continuity of `bgkDensityMode A τ r` on $[0, \infty)$ for $\tau > 0$. -/
theorem continuousOn_bgkDensityMode (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) :
    ContinuousOn (bgkDensityMode A τ r) (Ici 0) := by
  intro t ht
  have hT : 0 ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
  let u : ℕ → ℝ := fun n ↦ |A| * ((t + 1) / τ) ^ n / (Nat.factorial n : ℝ)
  have hu : Summable u := by
    simpa [u, mul_div_assoc] using (hasSum_exp_real ((t + 1) / τ)).summable.mul_left |A|
  have hbound : ∀ n : ℕ, ∀ s ∈ Icc (0 : ℝ) (t + 1), ‖volterraPicard A τ r n s‖ ≤ u n := by
    intro n s hs
    have h1 : Real.exp (-s / τ) ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.1) hτ.le)
    have hs0 : 0 ≤ s / τ := div_nonneg hs.1 hτ.le
    have h2 : (s / τ) ^ n ≤ ((t + 1) / τ) ^ n := pow_le_pow_left₀ hs0
      (div_le_div_of_nonneg_right hs.2 hτ.le) n
    have hpow0 : 0 ≤ (s / τ) ^ n := pow_nonneg hs0 n
    calc ‖volterraPicard A τ r n s‖
        ≤ |A| * Real.exp (-s / τ) * (s / τ) ^ n / (Nat.factorial n : ℝ) :=
          norm_volterraPicard_le A hτ r n hs.1
      _ ≤ |A| * 1 * ((t + 1) / τ) ^ n / (Nat.factorial n : ℝ) := by gcongr
      _ = u n := by simp [u]
  have hcs : ∀ S : Finset ℕ, Continuous fun x : ℝ ↦ ∑ n ∈ S, volterraPicard A τ r n x :=
    fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_volterraPicard A τ r a).add ih
  have hcont_cc : ContinuousOn (bgkDensityMode A τ r) (Icc 0 (t + 1)) :=
    (tendstoUniformlyOn_tsum hu hbound).continuousOn
      (Filter.Frequently.of_forall fun S ↦ (hcs S).continuousOn)
  have hnhds : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩
  exact (hcont_cc t ⟨Set.mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Volterra integral equation satisfied by `bgkDensityMode A τ r` on $t \ge 0$ ($\tau > 0$). -/
theorem bgkDensityMode_volterra_eq (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    bgkDensityMode A τ r t = (A : ℂ) * (Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) : ℂ) +
      ∫ u in (0 : ℝ)..t,
        (volterraDensityKernel τ r (t - u) : ℂ) * bgkDensityMode A τ r u := by
  have hs : Summable (fun n : ℕ ↦ volterraPicard A τ r n t) :=
    (summable_volterraPicard_norm A hτ r ht).of_norm
  rw [bgkDensityMode_apply, hs.tsum_eq_zero_add, volterraPicard_zero]
  congr 1
  let F : ℕ → ℝ → ℂ := fun n u ↦
    (volterraDensityKernel τ r (t - u) : ℂ) * volterraPicard A τ r n u
  let B : ℕ → ℝ → ℝ := fun n _ ↦ τ⁻¹ * |A| * (t / τ) ^ n / (Nat.factorial n : ℝ)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ι 0 t)) := fun n ↦
    ((Complex.continuous_ofReal.comp ((continuous_volterraDensityKernel τ r).comp
      (continuous_const.sub continuous_id))).mul
      (continuous_volterraPicard A τ r n)).aestronglyMeasurable
  have hF_bd : ∀ n : ℕ, ∀ᵐ u ∂volume, u ∈ Ι 0 t → ‖F n u‖ ≤ B n u := fun n ↦
    Eventually.of_forall fun u hu ↦ by
      rw [uIoc_of_le ht] at hu
      have hker : volterraDensityKernel τ r (t - u) ≤ τ⁻¹ := by
        rw [volterraDensityKernel_apply]
        have h1 : 0 ≤ (t - u) / τ := div_nonneg (sub_nonneg.mpr hu.2) hτ.le
        have h2 : 0 ≤ r ^ 2 * (t - u) ^ 2 / 2 := by positivity
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by rw [neg_div]; linarith))
      have hp : ‖volterraPicard A τ r n u‖ ≤ |A| * (t / τ) ^ n / (Nat.factorial n : ℝ) := by
        have h1 := norm_volterraPicard_le A hτ r n hu.1.le
        have hexp : Real.exp (-u / τ) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1.le) hτ.le)
        have hu0 : 0 ≤ u / τ := div_nonneg hu.1.le hτ.le
        have hpow : (u / τ) ^ n ≤ (t / τ) ^ n := pow_le_pow_left₀ hu0
          (div_le_div_of_nonneg_right hu.2 hτ.le) n
        have hpow0 : 0 ≤ (u / τ) ^ n := pow_nonneg hu0 n
        calc ‖volterraPicard A τ r n u‖
            ≤ |A| * Real.exp (-u / τ) * (u / τ) ^ n / (Nat.factorial n : ℝ) := h1
          _ ≤ |A| * 1 * (t / τ) ^ n / (Nat.factorial n : ℝ) := by gcongr
          _ = _ := by ring
      dsimp only [F, B]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (volterraDensityKernel_nonneg hτ.le _ _)]
      calc volterraDensityKernel τ r (t - u) * ‖volterraPicard A τ r n u‖
          ≤ τ⁻¹ * (|A| * (t / τ) ^ n / (Nat.factorial n : ℝ)) :=
            mul_le_mul hker hp (norm_nonneg _) (by positivity)
        _ = _ := by ring
  have hB_sum : ∀ᵐ u ∂volume, u ∈ Ι 0 t → Summable fun n : ℕ ↦ B n u :=
    Eventually.of_forall fun _ _ ↦ by
      simpa [B, mul_div_assoc] using (hasSum_exp_real (t / τ)).summable.mul_left (τ⁻¹ * |A|)
  have hB_int : IntervalIntegrable (fun u ↦ ∑' n : ℕ, B n u) volume 0 t := by
    have heq : (fun u : ℝ ↦ ∑' n : ℕ, B n u) = fun _ ↦ τ⁻¹ * |A| * Real.exp (t / τ) := by
      ext _; simpa [B, mul_div_assoc] using
        ((hasSum_exp_real (t / τ)).mul_left (τ⁻¹ * |A|)).tsum_eq
    rw [heq]; exact intervalIntegrable_const
  have hlim : ∀ᵐ u ∂volume, u ∈ Ι 0 t →
      HasSum (fun n : ℕ ↦ F n u)
        ((volterraDensityKernel τ r (t - u) : ℂ) * bgkDensityMode A τ r u) :=
    Eventually.of_forall fun u hu ↦ by
      rw [uIoc_of_le ht] at hu
      have hsu : Summable (fun n : ℕ ↦ volterraPicard A τ r n u) :=
        (summable_volterraPicard_norm A hτ r hu.1.le).of_norm
      simpa [F, bgkDensityMode_apply] using
        hsu.hasSum.const_smul (volterraDensityKernel τ r (t - u) : ℂ)
  have hhas := intervalIntegral.hasSum_integral_of_dominated_convergence B hF_meas hF_bd hB_sum
    hB_int hlim
  simpa [F, volterraPicard_succ] using hhas.tsum_eq

end Papers.arxiv_2601_15259
end
end
