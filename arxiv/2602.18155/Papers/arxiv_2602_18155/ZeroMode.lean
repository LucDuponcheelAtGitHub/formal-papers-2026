module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masashi Aiki, Mitsuo Higaki, "Stability of
   the Shape for Circular Vortex Filaments under Non-Symmetric Perturbations", arXiv:2602.18155
   (v3), https://arxiv.org/abs/2602.18155. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18155.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Zero-Mode Drift Analysis for Circular Vortex Filament Perturbations

Analysis of the spatial mean (zero-mode) vector $\mathbf{g}(t) = \mathcal{P}_0
(\mathbf{x}(t) - \mathbf{x}^R(t))$ for perturbations of translating circular vortex filaments
governed by the periodic Localized Induction Equation on $\mathbb{T}_{2\pi R}$, proved under
standard Lean axioms.

## Main declarations

- **Zero-mode evolution equation**:
  `Papers.arxiv_2602_18155.hasDerivAt_zeroModeVec_perturbation`.
- **Fourier series identity and fluid impulse cancellation**:
  `Papers.arxiv_2602_18155.hasSum_coeff_zero_crossPeriodic_deriv_deriv2`,
  `Papers.arxiv_2602_18155.hasSum_zeroModeVec_cross_sub_inv_pi_mul_cube_fluidImpulse`.
- **Velocity residual and time-derivative bounds**:
  `Papers.arxiv_2602_18155.norm_zeroModeVec_cross_sub_fluidImpulse_le`,
  `Papers.arxiv_2602_18155.norm_deriv_zeroModeVec_perturbation_le`.
- **Linear-in-time zero-mode drift estimates**:
  `Papers.arxiv_2602_18155.norm_zeroModeVec_perturbation_sub_zero_le`,
  `Papers.arxiv_2602_18155.norm_zeroModeVec_sub_circularEvolution_sub_init_le`.

## Source correspondence

- Source manuscript: `v3_arXiv_Manuscript.tex` (`arXiv:2602.18155v3`):
  - Subsection 2.3 (lines 807--890): zero-mode evolution equation, Fourier representation of
    $\mathcal{P}_0(\mathbf{x}_s \times \mathbf{x}_{ss})$ and cancellation against
    $\frac{1}{\pi R^3}\mathbf{P}[\mathbf{x}]$, quadratic high-mode residual bound, and
    global linear-in-time drift estimates in terms of $d_1 + d_2$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_18155

open Complex Matrix Real TauCeti TauCeti.CircleSobolev VortexFilament

local notation "E₃" => EuclideanSpace ℂ (Fin 3)
local notation "R₃" => EuclideanSpace ℝ (Fin 3)

private lemma pos_radius_of_fact (R : ℝ) [hL : Fact (0 < 2 * π * R)] : 0 < R :=
  pos_of_mul_pos_right hL.out (by positivity)

/-! ### 1. Zero-Mode Evolution Equation -/

section ZeroModeEquation

private lemma crossPeriodic_circularEvolution_eq (R t : ℝ) [Fact (0 < 2 * π * R)] :
    crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
        (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
          (circularEvolution R t))
        (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (circularEvolution R t)) =
      CircleSobolev.single 0 (((1 / R : ℝ) : ℂ) • ofRealE3 (e3Basis 2)) := by
  have hder1 : CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
      (circularEvolution R t) =
      CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
        (circularProfile R 4) := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*]
  have hder2 : derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
      (circularEvolution R t) =
      derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (circularProfile R 4) := by
    refine CircleSobolev.ext (funext fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn0 <;> simp [*]
  rw [hder1, hder2]
  refine toContinuousMap_injective (2 * π * R) (by norm_num : (1 / 2 : ℝ) < 2)
    (ContinuousMap.ext fun θ ↦ ?_)
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [toContinuousMap_crossPeriodic, crossC3_deriv_deriv2_circularProfile R (by norm_num)
    (by norm_num) (by norm_num) s]
  simp [toContinuousMap_single]

/-- Zero-mode evolution equation: along any periodic binormal flow solution, the real zero-mode
vector $\mathrm{zeroModeVec}(\boldsymbol{\varphi}(t))$ is differentiable for $t > 0$ with
derivative $\mathrm{zeroModeVec}(\mathbf{x}_s \times \mathbf{x}_{ss})(t) - R^{-1} e_2$. -/
theorem hasDerivAt_zeroModeVec_perturbation (R : ℝ) [Fact (0 < 2 * π * R)]
    {x : ℝ → CircleSobolev 4 E₃} {x₀ : CircleSobolev 4 E₃}
    (hsol : IsPeriodicBinormalSolution (2 * π * R) x x₀) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ zeroModeVec (perturbation R x τ))
      (zeroModeVec
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
            (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t))
            (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t))) -
        (1 / R) • e3Basis 2)
      t := by
  have hcirc_zero :
      zeroModeVec
          (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
            (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
              (circularEvolution R t))
            (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
              (circularEvolution R t))) =
        (1 / R) • e3Basis 2 := by
    rw [crossPeriodic_circularEvolution_eq, Complex.coe_smul, ← ofRealE3.map_smul,
      zeroModeVec_single_zero_ofRealE3]
  have hx_eq : x t = circularEvolution R t + perturbation R x t := by
    rw [perturbation_def, add_sub_cancel]
  have hsum_cross :
      crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            (circularEvolution R t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (perturbation R x t)) +
        crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            (perturbation R x t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
            (circularEvolution R t)) +
        crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            (perturbation R x t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (perturbation R x t)) =
      crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t)) -
        crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
          (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4)
            (circularEvolution R t))
          (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4)
            (circularEvolution R t)) := by
    conv_rhs => rw [hx_eq]
    simp only [map_add, add_apply]
    abel
  have hd := (zeroModeVecCLM 2).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_perturbation_h2 R hsol ht)
  rw [hsum_cross, zeroModeVecCLM_apply, zeroModeVec_sub, hcirc_zero] at hd
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ by simp)

end ZeroModeEquation

/-! ### 2. Fourier Series of $\mathcal{P}_0(u_s \times u_{ss})$ and Impulse Cancellation -/

section FourierImpulseCancellation

/-- Exact Fourier series representation of the zero-mode coefficient of
$u_s \times u_{ss}$ for any real-valued periodic curve $u \in H^t(\mathbb{T}_{2\pi R})$
with $t > 5/2$. -/
theorem hasSum_coeff_zero_crossPeriodic_deriv_deriv2 (R : ℝ) [Fact (0 < 2 * π * R)]
    {s t : ℝ} (hs : 1 / 2 < s) (h1 : s + 1 ≤ t) (h2 : s + 2 ≤ t)
    {u : CircleSobolev t E₃} (hu : IsRealPeriodic u) :
    HasSum
      (fun n : ℤ ↦
        (-Complex.I * (n : ℂ) ^ 3 / (R : ℂ) ^ 3) •
          crossC3 (u.coeff n) (conjVec3 (u.coeff n)))
      ((crossPeriodic hs (CircleSobolev.derivative (2 * π * R) h1 u)
        (derivIter (2 * π * R) 2 h2 u)).coeff 0) := by
  have hR : 0 < R := pos_radius_of_fact R
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsum := hasSum_coeff_convolution hs crossC3
    (CircleSobolev.derivative (2 * π * R) h1 u)
    (derivIter (2 * π * R) 2 h2 u) 0
  refine hsum.congr_fun fun n ↦ ?_
  rw [zero_sub, coeff_derivative, coeff_derivIter]
  simp only [map_smul, smul_apply, smul_smul]
  rw [crossC3_anticomm (u.coeff (-n)) (u.coeff n), smul_neg, ← neg_smul,
    isRealPeriodic_iff_conjVec3.mp hu n]
  congr 1
  push_cast
  field_simp [hpi, hRc]
  ring_nf
  simp [Complex.I_sq]

/-- Exact cancellation of $|n| \le 1$ modes between the spatial mean of $u_s \times u_{ss}$ and
$(\pi R^3)^{-1} \mathbf{P}[u]$ for real-valued periodic curves $u \in H^t(\mathbb{T}_{2\pi R})$
with $t > 5/2$. -/
theorem hasSum_zeroModeVec_cross_sub_inv_pi_mul_cube_fluidImpulse (R : ℝ)
    [Fact (0 < 2 * π * R)] {s t : ℝ} (hs : 1 / 2 < s) (h1 : s + 1 ≤ t) (h2 : s + 2 ≤ t)
    {u : CircleSobolev t E₃} (hu : IsRealPeriodic u) :
    HasSum
      (fun n : ℤ ↦
        if 2 ≤ n.natAbs then
          reE3 ((-Complex.I * (n : ℂ) * ((n : ℂ) ^ 2 - 1) / (R : ℂ) ^ 3) •
            crossC3 (u.coeff n) (conjVec3 (u.coeff n)))
        else 0)
      (zeroModeVec
          (crossPeriodic hs (CircleSobolev.derivative (2 * π * R) h1 u)
            (derivIter (2 * π * R) 2 h2 u)) -
        (1 / (π * R ^ 3)) •
          fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ t) u)) := by
  have hR : 0 < R := pos_radius_of_fact R
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1sum := hasSum_coeff_zero_crossPeriodic_deriv_deriv2 R hs h1 h2 hu
  have h2sum_raw :=
    (hasSum_fluidImpulseC (2 * π * R)
      (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ t) u)).const_smul
      ((1 / (π * R ^ 3) : ℝ) : ℂ)
  have h2sum :
      HasSum
        (fun n : ℤ ↦
          (-Complex.I * (n : ℂ) / (R : ℂ) ^ 3) •
            crossC3 (u.coeff n) (conjVec3 (u.coeff n)))
        (((1 / (π * R ^ 3) : ℝ) : ℂ) •
          fluidImpulseC (2 * π * R)
            (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ t) u)) := by
    refine h2sum_raw.congr_fun fun n ↦ ?_
    simp only [coeff_inclusion, smul_smul]
    rw [crossC3_anticomm (u.coeff (-n)) (u.coeff n), smul_neg, ← neg_smul,
      isRealPeriodic_iff_conjVec3.mp hu n]
    congr 1
    push_cast
    field_simp [hpi, hRc]
  have hdiff := (h1sum.sub h2sum).mapL reE3
  have htarget :
      reE3
          ((crossPeriodic hs (CircleSobolev.derivative (2 * π * R) h1 u)
              (derivIter (2 * π * R) 2 h2 u)).coeff 0 -
            ((1 / (π * R ^ 3) : ℝ) : ℂ) •
              fluidImpulseC (2 * π * R)
                (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ t) u)) =
        zeroModeVec
            (crossPeriodic hs (CircleSobolev.derivative (2 * π * R) h1 u)
              (derivIter (2 * π * R) 2 h2 u)) -
          (1 / (π * R ^ 3)) •
            fluidImpulse (2 * π * R)
              (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ t) u) := by
    rw [reE3.map_sub, zeroModeVec_def, Complex.coe_smul, reE3.map_smul, fluidImpulse_def]
  rw [htarget] at hdiff
  refine hdiff.congr_fun fun n ↦ ?_
  have halg :
      (-Complex.I * (n : ℂ) ^ 3 / (R : ℂ) ^ 3) •
          crossC3 (u.coeff n) (conjVec3 (u.coeff n)) -
        (-Complex.I * (n : ℂ) / (R : ℂ) ^ 3) •
          crossC3 (u.coeff n) (conjVec3 (u.coeff n)) =
      (-Complex.I * (n : ℂ) * ((n : ℂ) ^ 2 - 1) / (R : ℂ) ^ 3) •
        crossC3 (u.coeff n) (conjVec3 (u.coeff n)) := by
    rw [← sub_smul]
    congr 1
    ring
  rw [halg]
  by_cases hn : 2 ≤ n.natAbs
  · simp [hn]
  · have hcases : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    simp only [hn, ↓reduceIte]
    rcases hcases with rfl | rfl | rfl <;> simp

end FourierImpulseCancellation

/-! ### 3. Velocity Residual and Time-Derivative Bounds -/

section VelocityResidualBound

/-- Quadratic high-mode bound on the difference between the zero mode of
$u_s \times u_{ss}$ and $(\pi R^3)^{-1} \mathbf{P}[u]$, with universal constant $(4\pi)^{-1}$
independent of $R > 0$. -/
theorem norm_zeroModeVec_cross_sub_fluidImpulse_le (R : ℝ) [Fact (0 < 2 * π * R)]
    {s t : ℝ} (hs : 1 / 2 < s) (h1 : s + 1 ≤ t) (h2 : s + 2 ≤ t)
    {u : CircleSobolev t E₃} (hu : IsRealPeriodic u) :
    ‖zeroModeVec
          (crossPeriodic hs (CircleSobolev.derivative (2 * π * R) h1 u)
            (derivIter (2 * π * R) 2 h2 u)) -
        (1 / (π * R ^ 3)) •
          fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ t) u)‖ ≤
      (1 / (4 * π)) *
        hmNorm (2 * π * R) 2
          (projHigh 2 (CircleSobolev.inclusion (by linarith : (2 : ℝ) ≤ t) u)) ^ 2 := by
  have hR : 0 < R := pos_radius_of_fact R
  let v : CircleSobolev 2 E₃ :=
    projHigh 2 (CircleSobolev.inclusion (by linarith : (2 : ℝ) ≤ t) u)
  let f : ℤ → R₃ := fun n ↦
    if 2 ≤ n.natAbs then
      reE3 ((-Complex.I * (n : ℂ) * ((n : ℂ) ^ 2 - 1) / (R : ℂ) ^ 3) •
        crossC3 (u.coeff n) (conjVec3 (u.coeff n)))
    else 0
  let g : ℤ → ℝ := fun n ↦
    (1 / (4 * π)) *
      ((2 * π * R) * (∑ j : Fin 3, (2 * π * |(n : ℝ)| / (2 * π * R)) ^ (2 * j.1)) *
        ‖v.coeff n‖ ^ 2)
  have hf := hasSum_zeroModeVec_cross_sub_inv_pi_mul_cube_fluidImpulse R hs h1 h2 hu
  have hg := (hasSum_hmNorm_sq (2 * π * R) 2 v).mul_left (1 / (4 * π))
  have hle (n : ℤ) : ‖f n‖ ≤ g n := by
    by_cases hn : 2 ≤ n.natAbs
    · have hv_coeff : v.coeff n = u.coeff n := by
        simp [v, hn]
      have hk2 : (2 : ℝ) ≤ |(n : ℝ)| := by
        rcases (by omega : n ≤ -2 ∨ 2 ≤ n) with hn2 | hp2
        · have hnr : (n : ℝ) ≤ -2 := by exact_mod_cast hn2
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp2
          rw [abs_of_nonneg (by linarith)]
          linarith
      have hsq_ge : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
      have hk_sq : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs (n : ℝ)
      have hpoly : 2 * |(n : ℝ)| * ((n : ℝ) ^ 2 - 1) ≤ (n : ℝ) ^ 4 := by
        rw [← hk_sq]
        nlinarith [sq_nonneg |(n : ℝ)|,
          mul_nonneg (sq_nonneg |(n : ℝ)|) (sub_nonneg.mpr hk2)]
      have hcoeff_norm :
          ‖(-Complex.I * (n : ℂ) * ((n : ℂ) ^ 2 - 1) / (R : ℂ) ^ 3)‖ =
            |(n : ℝ)| * ((n : ℝ) ^ 2 - 1) / R ^ 3 := by
        have hsub : ((n : ℂ) ^ 2 - 1) = (((n : ℝ) ^ 2 - 1 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hsub, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_intCast, Complex.norm_real, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hR.le]
      have hcross_norm : ‖crossC3 (u.coeff n) (conjVec3 (u.coeff n))‖ ≤ ‖u.coeff n‖ ^ 2 := by
        calc ‖crossC3 (u.coeff n) (conjVec3 (u.coeff n))‖
            ≤ ‖u.coeff n‖ * ‖conjVec3 (u.coeff n)‖ := norm_crossC3_le _ _
          _ = ‖u.coeff n‖ ^ 2 := by rw [norm_conjVec3, sq]
      have hf_le : ‖f n‖ ≤ (1 / (2 * R ^ 3)) * (n : ℝ) ^ 4 * ‖v.coeff n‖ ^ 2 := by
        calc ‖f n‖
            = ‖reE3 ((-Complex.I * (n : ℂ) * ((n : ℂ) ^ 2 - 1) / (R : ℂ) ^ 3) •
                crossC3 (u.coeff n) (conjVec3 (u.coeff n)))‖ := by simp [f, hn]
          _ ≤ ‖(-Complex.I * (n : ℂ) * ((n : ℂ) ^ 2 - 1) / (R : ℂ) ^ 3) •
                crossC3 (u.coeff n) (conjVec3 (u.coeff n))‖ := norm_reE3_le _
          _ = (|(n : ℝ)| * ((n : ℝ) ^ 2 - 1) / R ^ 3) *
                ‖crossC3 (u.coeff n) (conjVec3 (u.coeff n))‖ := by
              rw [norm_smul, hcoeff_norm]
          _ ≤ (|(n : ℝ)| * ((n : ℝ) ^ 2 - 1) / R ^ 3) * ‖u.coeff n‖ ^ 2 := by
              gcongr
              exact div_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) (by positivity)
          _ ≤ ((n : ℝ) ^ 4 / (2 * R ^ 3)) * ‖u.coeff n‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hpoly, pow_pos hR 3]
          _ = (1 / (2 * R ^ 3)) * (n : ℝ) ^ 4 * ‖v.coeff n‖ ^ 2 := by
              rw [hv_coeff]; ring
      have hterm2 :
          ((n : ℝ) ^ 4 / R ^ 4) ≤
            ∑ j : Fin 3, (2 * π * |(n : ℝ)| / (2 * π * R)) ^ (2 * j.1) := by
        have hsingle := Finset.single_le_sum
          (f := fun j : Fin 3 ↦ (2 * π * |(n : ℝ)| / (2 * π * R)) ^ (2 * j.1))
          (fun _ _ ↦ by positivity) (Finset.mem_univ (2 : Fin 3))
        have hdiv : 2 * π * |(n : ℝ)| / (2 * π * R) = |(n : ℝ)| / R := by
          field_simp [Real.pi_ne_zero, hR.ne']
        have hk4 : |(n : ℝ)| ^ 4 = (n : ℝ) ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hk_sq, ← pow_mul]
        simp only [hdiv] at hsingle ⊢
        rw [Fin.val_two, show 2 * 2 = 4 by norm_num, div_pow, hk4] at hsingle
        exact hsingle
      have hg_ge : (1 / (2 * R ^ 3)) * (n : ℝ) ^ 4 * ‖v.coeff n‖ ^ 2 ≤ g n := by
        calc (1 / (2 * R ^ 3)) * (n : ℝ) ^ 4 * ‖v.coeff n‖ ^ 2
            = (1 / (4 * π)) * ((2 * π * R) * ((n : ℝ) ^ 4 / R ^ 4) * ‖v.coeff n‖ ^ 2) := by
              field_simp [Real.pi_ne_zero, hR.ne']
              ring
          _ ≤ g n := by
              dsimp [g]
              gcongr
      exact hf_le.trans hg_ge
    · have hfn : f n = 0 := by simp [f, hn]
      rw [hfn, norm_zero]
      dsimp [g]
      positivity
  have hnorm_sum : Summable (fun n : ℤ ↦ ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hg.summable
  calc ‖zeroModeVec
          (crossPeriodic hs (CircleSobolev.derivative (2 * π * R) h1 u)
            (derivIter (2 * π * R) 2 h2 u)) -
        (1 / (π * R ^ 3)) •
          fluidImpulse (2 * π * R)
            (CircleSobolev.inclusion (by linarith : (1 : ℝ) ≤ t) u)‖
      = ‖∑' n : ℤ, f n‖ := by rw [hf.tsum_eq]
    _ ≤ ∑' n : ℤ, ‖f n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℤ, g n := hnorm_sum.tsum_le_tsum hle hg.summable
    _ = (1 / (4 * π)) * hmNorm (2 * π * R) 2 v ^ 2 := hg.tsum_eq

/-- Uniform global $O(d_1 + d_2)$ bound on the velocity of the zero-mode vector along any
unit-speed periodic binormal flow solution, without any smallness assumption, with constant
$C \ge 1$ depending only on $R$. -/
theorem norm_deriv_zeroModeVec_perturbation_le (R : ℝ) [Fact (0 < 2 * π * R)] :
    ∃ C ≥ 1, ∀ (x : ℝ → CircleSobolev 4 E₃) (x₀ : CircleSobolev 4 E₃),
      IsPeriodicBinormalSolution (2 * π * R) x x₀ →
      IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀ →
      ∀ {t : ℝ}, 0 ≤ t →
        ‖zeroModeVec
              (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
                (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t))
                (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t))) -
            (1 / R) • e3Basis 2‖ ≤
          C * (‖fluidImpulse (2 * π * R)
                  (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
                (π * R ^ 2) • e3Basis 2‖ +
              relativeEnergy R
                (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
                  (x₀ - circularProfile R 4))) := by
  have hR : 0 < R := pos_radius_of_fact R
  let c₂ : ℝ := (1 / (3 * π)) * (R ^ 4 + R ^ 2 + 1)
  let c₁ : ℝ := 1 / (π * R ^ 3)
  let C : ℝ := max (max c₁ c₂) 1
  refine ⟨C, le_max_right _ _, fun x x₀ hsol harc {t} ht ↦ ?_⟩
  let v := zeroModeVec
    (crossPeriodic (by norm_num : (1 / 2 : ℝ) < 2)
      (CircleSobolev.derivative (2 * π * R) (by norm_num : (2 : ℝ) + 1 ≤ 4) (x t))
      (derivIter (2 * π * R) 2 (by norm_num : (2 : ℝ) + 2 ≤ 4) (x t)))
  let Pt := fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) (x t))
  let P0 := fluidImpulse (2 * π * R) (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀)
  let d₁ := ‖P0 - (π * R ^ 2) • e3Basis 2‖
  let d₂ := relativeEnergy R
    (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4))
  have hd₁_nn : 0 ≤ d₁ := norm_nonneg _
  have hd₂_nn : 0 ≤ d₂ := relativeEnergy_nonneg R _
  have hPt_eq : Pt = P0 := solution_fluidImpulse_conserved R hsol harc ht
  have he3 : (1 / R) • e3Basis 2 = (1 / (π * R ^ 3)) • ((π * R ^ 2) • e3Basis 2) := by
    rw [smul_smul]
    congr 1
    field_simp [Real.pi_ne_zero, hR.ne']
  have hdecomp :
      v - (1 / R) • e3Basis 2 =
        (v - (1 / (π * R ^ 3)) • Pt) +
          (1 / (π * R ^ 3)) • (P0 - (π * R ^ 2) • e3Basis 2) := by
    rw [he3, ← hPt_eq, smul_sub]
    abel
  have hres := norm_zeroModeVec_cross_sub_fluidImpulse_le R (by norm_num : (1 / 2 : ℝ) < 2)
    (by norm_num : (2 : ℝ) + 1 ≤ 4) (by norm_num : (2 : ℝ) + 2 ≤ 4) (hsol.isRealPeriodic ht)
  have hhi_sq := highModePerturb_hmNorm_sq_le_relativeEnergy R hsol harc ht
  rw [inclusion_highModePerturb_eq_projHigh (by norm_num : (2 : ℝ) ≤ 4) R x t] at hhi_sq
  have hres_le : ‖v - (1 / (π * R ^ 3)) • Pt‖ ≤ c₂ * d₂ := by
    calc ‖v - (1 / (π * R ^ 3)) • Pt‖
        ≤ (1 / (4 * π)) *
            hmNorm (2 * π * R) 2
              (projHigh 2 (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x t))) ^ 2 :=
          hres
      _ ≤ (1 / (4 * π)) * (((4 / 3) * (R ^ 4 + R ^ 2 + 1)) * d₂) := by gcongr
      _ = c₂ * d₂ := by dsimp [c₂]; ring
  have hP_le : ‖(1 / (π * R ^ 3)) • (P0 - (π * R ^ 2) • e3Basis 2)‖ = c₁ * d₁ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hc₁_le : c₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hc₂_le : c₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  calc ‖v - (1 / R) • e3Basis 2‖
      ≤ ‖v - (1 / (π * R ^ 3)) • Pt‖ +
          ‖(1 / (π * R ^ 3)) • (P0 - (π * R ^ 2) • e3Basis 2)‖ := by
        rw [hdecomp]; exact norm_add_le _ _
    _ ≤ c₂ * d₂ + c₁ * d₁ := by rw [hP_le]; exact add_le_add hres_le le_rfl
    _ ≤ C * d₂ + C * d₁ := add_le_add (mul_le_mul_of_nonneg_right hc₂_le hd₂_nn)
        (mul_le_mul_of_nonneg_right hc₁_le hd₁_nn)
    _ = C * (d₁ + d₂) := by ring

end VelocityResidualBound

/-! ### 4. Linear-in-Time Zero-Mode Drift Estimates -/

section LinearInTimeDrift

/-- Global linear-in-time drift bound for the zero mode of the perturbation:
$\|\mathrm{zeroModeVec}(\boldsymbol{\varphi}(t)) - \mathrm{zeroModeVec}(\boldsymbol{\varphi}(0))\|
\le C (d_1 + d_2) t$ for all $t \ge 0$, with $C \ge 1$ depending only on $R$. -/
theorem norm_zeroModeVec_perturbation_sub_zero_le (R : ℝ) [Fact (0 < 2 * π * R)] :
    ∃ C ≥ 1, ∀ (x : ℝ → CircleSobolev 4 E₃) (x₀ : CircleSobolev 4 E₃),
      IsPeriodicBinormalSolution (2 * π * R) x x₀ →
      IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀ →
      ∀ {t : ℝ}, 0 ≤ t →
        ‖zeroModeVec (perturbation R x t) - zeroModeVec (perturbation R x 0)‖ ≤
          C * (‖fluidImpulse (2 * π * R)
                  (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
                (π * R ^ 2) • e3Basis 2‖ +
              relativeEnergy R
                (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
                  (x₀ - circularProfile R 4))) * t := by
  obtain ⟨C, hC_ge, hderiv_le⟩ := norm_deriv_zeroModeVec_perturbation_le R
  refine ⟨C, hC_ge, fun x x₀ hsol harc {t} ht ↦ ?_⟩
  let M : ℝ := C * (‖fluidImpulse (2 * π * R)
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
        (π * R ^ 2) • e3Basis 2‖ +
    relativeEnergy R
      (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4) (x₀ - circularProfile R 4)))
  let g : ℝ → R₃ := fun τ ↦ zeroModeVec (perturbation R x τ)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    have hcont := (zeroModeVecCLM 2).continuous.comp_continuousOn
      (continuousOn_perturbation_h2 R hsol)
    refine (hcont.mono fun τ (hτ : τ ∈ Set.Icc 0 t) ↦ hτ.1).congr fun τ _ ↦ ?_
    simp [g]
  have hg_diff : DifferentiableOn ℝ g (Set.Ioo 0 t) := fun τ hτ ↦
    (hasDerivAt_zeroModeVec_perturbation R hsol hτ.1).differentiableAt.differentiableWithinAt
  have hg_bound : ∀ᵐ τ : ℝ, τ ∈ Set.Ioo 0 t → ‖deriv g τ‖ ≤ M := by
    refine Filter.Eventually.of_forall fun τ (hτ : τ ∈ Set.Ioo 0 t) ↦ ?_
    rw [(hasDerivAt_zeroModeVec_perturbation R hsol hτ.1).deriv]
    exact hderiv_le x x₀ hsol harc hτ.1.le
  calc ‖g t - g 0‖
      ≤ ∫ _ in (0 : ℝ)..t, M :=
        norm_sub_le_integral_of_norm_deriv_le_of_le ht hg_cont hg_diff hg_bound
          intervalIntegrable_const
    _ = M * t := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        ring

/-- Global linear-in-time drift bound for the zero mode of $\mathbf{x}(t) - \mathbf{x}^R(t) -
\mathbf{x}_0$:
$\|\mathrm{zeroModeVec}(\mathbf{x}(t) - \mathbf{x}^R(t) - \mathbf{x}_0)\| \le C (d_1 + d_2) t$
for all $t \ge 0$, with $C \ge 1$ depending only on $R$. -/
theorem norm_zeroModeVec_sub_circularEvolution_sub_init_le (R : ℝ) [Fact (0 < 2 * π * R)] :
    ∃ C ≥ 1, ∀ (x : ℝ → CircleSobolev 4 E₃) (x₀ : CircleSobolev 4 E₃),
      IsPeriodicBinormalSolution (2 * π * R) x x₀ →
      IsArclengthPeriodicCurve (2 * π * R) (by norm_num : (3 / 2 : ℝ) < 4) x₀ →
      ∀ {t : ℝ}, 0 ≤ t →
        ‖zeroModeVec (x t - circularEvolution R t - x₀)‖ ≤
          C * (‖fluidImpulse (2 * π * R)
                  (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 4) x₀) -
                (π * R ^ 2) • e3Basis 2‖ +
              relativeEnergy R
                (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 4)
                  (x₀ - circularProfile R 4))) * t := by
  obtain ⟨C, hC_ge, hbound⟩ := norm_zeroModeVec_perturbation_sub_zero_le R
  refine ⟨C, hC_ge, fun x x₀ hsol harc {t} ht ↦ ?_⟩
  have hsub :
      zeroModeVec (x t - circularEvolution R t - x₀) =
        zeroModeVec (perturbation R x t) - zeroModeVec (perturbation R x 0) := by
    rw [← hsol.at_zero, ← zeroModeVec_perturbation_sub_zero R x t]
  rw [hsub]
  exact hbound x x₀ hsol harc ht

end LinearInTimeDrift

end Papers.arxiv_2602_18155

end
