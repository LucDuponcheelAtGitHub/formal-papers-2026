module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28271.Defs
public import PaperLib.Analysis.Asymptotics.GevreyBorel.Resummation
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Algebra.Polynomial.Derivative

import PaperLib.Analysis.Asymptotics.SteepestDescent2D
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Resurgence, Generalized Borel Transforms, and Conformal Stokes Residue Theory

This module formalizes the Borel-plane resummation theory, Riemann--Liouville fractional
half-derivative bridge, one-dimensional Borel coordinate Jacobian and quadratic branch-sheet jump,
resurgence large-order factorial algebra, conformal branch-unfolding map, simple-pole Stokes
residue extraction, diagonal Padé approximant uniqueness, and thimble orientation-sign invariance
of `arXiv:2606.28271v2` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2606.28271».genBorelTransform`, `Papers.«arxiv-2606.28271».borelLaplaceIntegral`,
  `Papers.«arxiv-2606.28271».sectorBorelTransform`,
  `Papers.«arxiv-2606.28271».halfShiftedBorelTransform`,
  `Papers.«arxiv-2606.28271».borelLaplaceIntegral_single_mode`,
  `Papers.«arxiv-2606.28271».summable_and_borelLaplaceIntegral_genBorelTransform`,
  `Papers.«arxiv-2606.28271».summable_sectorBorelTransform_of_gevrey_bound`,
  `Papers.«arxiv-2606.28271».summable_halfShiftedBorelTransform_of_gevrey_bound`: generalized
  $\beta$-shifted Borel transform, Borel--Laplace integral, bridges to `Asymptotics.borelTransform`
  and `Asymptotics.borelLaplaceSum`, termwise and series Borel--Laplace inversion, and Gevrey-$1$
  disk summability.
- `Papers.«arxiv-2606.28271».riemannLiouvilleIntegral_half_gamma_power`,
  `Papers.«arxiv-2606.28271».hasDerivAt_riemannLiouvilleIntegral_half_gamma_power`,
  `Papers.«arxiv-2606.28271».riemannLiouvilleIntegral_half_eq_sqrt_pi_inv_mul`,
  `Papers.«arxiv-2606.28271».riemannLiouvilleDeriv_half_halfShiftedBorelTransform`:
  power-kernel evaluation and Riemann--Liouville half-derivative bridge via
  `MeasureTheory.riemannLiouvilleIntegral` and `MeasureTheory.riemannLiouvilleDeriv` from
  `halfShiftedBorelTransform` to `sectorBorelTransform`.
- `Papers.«arxiv-2606.28271».borelJacobian1D`,
  `Papers.«arxiv-2606.28271».deriv_borelCoord_mul_borelJacobian1D`,
  `Papers.«arxiv-2606.28271».quadraticSaddleModel`,
  `Papers.«arxiv-2606.28271».quadraticBorelBranchPos`,
  `Papers.«arxiv-2606.28271».quadraticBorelBranchNeg`,
  `Papers.«arxiv-2606.28271».borelJacobian1D_quadratic_pos_eq_neg`,
  `Papers.«arxiv-2606.28271».borelPushforwardMeasure`,
  `Papers.«arxiv-2606.28271».borelPushforwardRegulatedMeasure`,
  `Papers.«arxiv-2606.28271».borelPushforwardDomainMeasure`,
  `Papers.«arxiv-2606.28271».rotatedOscillatoryIntegral_eq_integral_borelPushforward`,
  `Papers.«arxiv-2606.28271».oscillatoryIntegral_eq_integral_borelPushforward`,
  `Papers.«arxiv-2606.28271».euclideanOscillatoryIntegral_eq_integral_borelPushforward`:
  one-dimensional Borel coordinate Jacobian $(\mathrm{d}t / \mathrm{d}z)^{-1} = i (f'(z))^{-1}$,
  quadratic branch-sheet jump, and multidimensional Borel-plane pushforward measure
  representations via `MeasureTheory.Measure.map` with integrability and Gaussian-regularized
  guards.
- `Papers.«arxiv-2606.28271».resurgence_factorial_factor`,
  `Papers.«arxiv-2606.28271».mem_slitPlane_of_isStrictSouthEast`,
  `Papers.«arxiv-2606.28271».regularizedHalfBorel`,
  `Papers.«arxiv-2606.28271».darbouxHalfBorel`, `Papers.«arxiv-2606.28271».conformalPoleMap`,
  `Papers.«arxiv-2606.28271».conformalRegularizedBorel`,
  `Papers.«arxiv-2606.28271».conformalRegularizedBorel_eq_of_re_I_mul_sub_pos`,
  `Papers.«arxiv-2606.28271».tendsto_mul_sub_conformalRegularizedBorel`,
  `Papers.«arxiv-2606.28271».stokesConstant_eq_of_conformalResidue`,
  `Papers.«arxiv-2606.28271».tendsto_mul_sub_ratFunc_eval_simple_pole`,
  `Papers.«arxiv-2606.28271».conformalPade_stokesConstant_tendsto`,
  `Papers.«arxiv-2606.28271».conformalPade_stokesConstant_eq`,
  `Papers.«arxiv-2606.28271».IsDiagonalPade`,
  `Papers.«arxiv-2606.28271».isDiagonalPade_mul_eq`,
  `Papers.«arxiv-2606.28271».conformalPade_exact_rational_stokesConstant_eq`,
  `Papers.«arxiv-2606.28271».conformalPade_exact_rational_stokesConstant_witness`,
  `Papers.«arxiv-2606.28271».reorient_transseries_term_invariant`,
  `Papers.«arxiv-2606.28271».reorient_stokes_jump_equivariant`: resurgence factorial identity,
  slit-plane membership of South-East singulants, conformal unfolding pullback of the Darboux
  square-root model, Darboux--conformal and rational Padé residue formulas, diagonal Padé
  uniqueness, and thimble orientation-sign invariance.

## Source correspondence

- Eqs. (20), (21), (23), and (35) (`main.tex` lines 440--464, 532--536): `genBorelTransform`,
  `borelLaplaceIntegral`, `sectorBorelTransform`, `halfShiftedBorelTransform`,
  `borelLaplaceIntegral_single_mode`, `summable_and_borelLaplaceIntegral_genBorelTransform`,
  `riemannLiouvilleIntegral_half_gamma_power`,
  `riemannLiouvilleDeriv_half_halfShiftedBorelTransform`.
- Section III.C and Eq. (26) (`main.tex` lines 427--447, 468--508):
  `borelJacobian1D`, `deriv_borelCoord_mul_borelJacobian1D`, `quadraticSaddleModel`,
  `quadraticBorelBranchPos`, `quadraticBorelBranchNeg`, `borelJacobian1D_quadratic_pos_eq_neg`,
  `borelPushforwardMeasure`, `borelPushforwardRegulatedMeasure`, `borelPushforwardDomainMeasure`,
  `rotatedOscillatoryIntegral_eq_integral_borelPushforward`,
  `oscillatoryIntegral_eq_integral_borelPushforward`,
  `euclideanOscillatoryIntegral_eq_integral_borelPushforward`.
- Eq. (15), Section IV, and Eqs. (36) and (38) (`main.tex` lines 252--262, 538--582):
  `resurgence_factorial_factor`, `regularizedHalfBorel`, `darbouxHalfBorel`, `conformalPoleMap`,
  `conformalRegularizedBorel`, `conformalRegularizedBorel_eq_of_re_I_mul_sub_pos`,
  `tendsto_mul_sub_conformalRegularizedBorel`, `stokesConstant_eq_of_conformalResidue`,
  `tendsto_mul_sub_ratFunc_eval_simple_pole`, `conformalPade_stokesConstant_tendsto`,
  `conformalPade_stokesConstant_eq`, `IsDiagonalPade`, `isDiagonalPade_mul_eq`,
  `conformalPade_exact_rational_stokesConstant_eq`, `reorient_transseries_term_invariant`,
  `reorient_stokes_leading_mul`, `reorient_stokes_jump_equivariant`.

## Formalization notes

- Formalization note on Eq. (26) (`main.tex` line 476): for the Borel
  coordinate $t(x) = -i f(x)$, the inverse derivative $[\mathrm{d}t / \mathrm{d}x]^{-1}$ equals
  $(-i f'(x))^{-1} = i (f'(x))^{-1}$, whereas the second equality on line 476 prints
  $-i (f'(x))^{-1}$ (whose product with $\mathrm{d}t / \mathrm{d}x$ is $-1$; see
  `borelJacobian1D_eq_I_mul_inv_deriv` and `jacobian_printed_sign_mul_deriv_eq_neg_one`).
-/

public section

namespace Papers.arxiv_2606_28271

open Filter Finset MeasureTheory Set
open scoped Topology Polynomial ENNReal NNReal

noncomputable section

/-! ### Generalized Borel Transform and Borel--Laplace Resummation -/

/-- Generalized $\beta$-shifted Borel transform
$\mathcal{B}_\beta[a](t) = \sum_{m=0}^\infty \frac{a_m}{\Gamma(m + \beta)} t^{m + \beta - 1}$ for
$t > 0$, totalized to $0$ on $(-\infty, 0]$. -/
def genBorelTransform (β : ℝ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  if 0 < t then
    ∑' m : ℕ, (a m / (Real.Gamma (m + β) : ℂ)) * ((t ^ (m + β - 1) : ℝ) : ℂ)
  else 0

/-- Definitional unfolding of `genBorelTransform`. -/
theorem genBorelTransform_def (β : ℝ) (a : ℕ → ℂ) (t : ℝ) :
    genBorelTransform β a t =
      if 0 < t then
        ∑' m : ℕ, (a m / (Real.Gamma (m + β) : ℂ)) * ((t ^ (m + β - 1) : ℝ) : ℂ)
      else 0 := by rfl

/-- Evaluation of `genBorelTransform` on the positive Borel half-line $t > 0$. -/
theorem genBorelTransform_of_pos {β : ℝ} (a : ℕ → ℂ) {t : ℝ} (ht : 0 < t) :
    genBorelTransform β a t =
      ∑' m : ℕ, (a m / (Real.Gamma (m + β) : ℂ)) * ((t ^ (m + β - 1) : ℝ) : ℂ) := by
  rw [genBorelTransform_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Vanishing of `genBorelTransform` for $t \le 0$. -/
theorem genBorelTransform_of_nonpos {β : ℝ} (a : ℕ → ℂ) {t : ℝ} (ht : t ≤ 0) :
    genBorelTransform β a t = 0 := by
  rw [genBorelTransform_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]

/-- Laplace resummation integral $\int_0^\infty e^{-k t} B(t)\,\mathrm{d}t$ on the positive Borel
half-line. -/
def borelLaplaceIntegral (B : ℝ → ℂ) (k : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-k * t) : ℂ) * B t

/-- Definitional unfolding of `borelLaplaceIntegral`. -/
theorem borelLaplaceIntegral_def (B : ℝ → ℂ) (k : ℝ) :
    borelLaplaceIntegral B k = ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-k * t) : ℂ) * B t := by rfl

/-- Bridge between `borelLaplaceIntegral` at wavenumber $k \neq 0$ and
`Asymptotics.borelLaplaceSum` evaluated at $x = k^{-1}$. -/
theorem borelLaplaceIntegral_eq_inv_smul_borelLaplaceSum (B : ℝ → ℂ) {k : ℝ} (hk : k ≠ 0) :
    borelLaplaceIntegral B k = k⁻¹ • Asymptotics.borelLaplaceSum B k⁻¹ := by
  rw [borelLaplaceIntegral_def, Asymptotics.borelLaplaceSum_apply, smul_smul, inv_inv,
    inv_mul_cancel₀ hk, one_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [div_inv_eq_mul, mul_comm (-t) k, neg_mul, mul_neg, Complex.real_smul]

/-- Transseries sector Borel transform $\Delta\phi(t) = \sum_{m=0}^\infty \frac{T_{m+1}}{m!} t^m$
obtained from the shifted coefficient sequence $m \mapsto T_{m+1}$. -/
def sectorBorelTransform (T : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑' m : ℕ, (T (m + 1) / (m.factorial : ℂ)) * (t : ℂ) ^ m

/-- Definitional unfolding of `sectorBorelTransform`. -/
theorem sectorBorelTransform_def (T : ℕ → ℂ) (t : ℝ) :
    sectorBorelTransform T t = ∑' m : ℕ, (T (m + 1) / (m.factorial : ℂ)) * (t : ℂ) ^ m := by rfl

/-- Exact agreement of `sectorBorelTransform` with `Asymptotics.borelTransform` applied to the
shifted sequence $m \mapsto T_{m+1}$. -/
theorem sectorBorelTransform_eq_borelTransform (T : ℕ → ℂ) (t : ℝ) :
    sectorBorelTransform T t = Asymptotics.borelTransform (fun m ↦ T (m + 1)) t := by
  rw [sectorBorelTransform_def, Asymptotics.borelTransform_apply]
  refine tsum_congr fun m ↦ ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- For $t > 0$, `sectorBorelTransform` coincides with `genBorelTransform` at shift $\beta = 1$. -/
theorem sectorBorelTransform_eq_genBorelTransform_one (T : ℕ → ℂ) {t : ℝ} (ht : 0 < t) :
    sectorBorelTransform T t = genBorelTransform 1 (fun m ↦ T (m + 1)) t := by
  rw [sectorBorelTransform_def, genBorelTransform_of_pos _ ht]
  refine tsum_congr fun m ↦ ?_
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast]
  push_cast
  rfl

/-- Half-shifted Borel transform $\mathcal{B}_{1/2}[T](t)$, defined as
`genBorelTransform (1 / 2) T t`. -/
def halfShiftedBorelTransform (T : ℕ → ℂ) (t : ℝ) : ℂ :=
  genBorelTransform (1 / 2) T t

/-- Definitional unfolding of `halfShiftedBorelTransform`. -/
theorem halfShiftedBorelTransform_def (T : ℕ → ℂ) (t : ℝ) :
    halfShiftedBorelTransform T t = genBorelTransform (1 / 2) T t := by rfl

/-- For $t > 0$, `halfShiftedBorelTransform` factors as
$t^{-1/2} \sum_{m=0}^\infty \frac{T_m}{\Gamma(m + 1/2)} t^m$. -/
theorem halfShiftedBorelTransform_eq_of_pos (T : ℕ → ℂ) {t : ℝ} (ht : 0 < t) :
    halfShiftedBorelTransform T t =
      ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑' m : ℕ, (T m / (Real.Gamma (m + 1 / 2) : ℂ)) * (t : ℂ) ^ m := by
  rw [halfShiftedBorelTransform_def, genBorelTransform_of_pos _ ht, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hexp : (m : ℝ) + 1 / 2 - 1 = -(1 / 2 : ℝ) + (m : ℝ) := by ring
  rw [hexp, Real.rpow_add ht, Real.rpow_natCast]
  push_cast
  ring

private lemma integrableOn_borelLaplace_mode {β k : ℝ} (hβ : 0 < β) (hk : 0 < k) (a : ℂ) (m : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦
        (Real.exp (-k * t) : ℂ) *
          ((a / (Real.Gamma (m + β) : ℂ)) * ((t ^ (m + β - 1) : ℝ) : ℂ)))
      (Set.Ioi 0) := by
  have hmβ : 0 < (m : ℝ) + β := by positivity
  have hreal := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hmβ hk
  have hc : IntegrableOn
      (fun t : ℝ ↦
        (a / (Real.Gamma (m + β) : ℂ)) * ((t ^ ((m : ℝ) + β - 1) * Real.exp (-(k * t)) : ℝ) : ℂ))
      (Set.Ioi 0) :=
    (Complex.ofRealCLM.integrable_comp hreal).const_mul (a / (Real.Gamma (m + β) : ℂ))
  refine hc.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only [Complex.ofRealCLM_apply]
  rw [neg_mul]
  push_cast
  ring

/-- Termwise Borel--Laplace inversion: for $\beta > 0$, $k > 0$, and $m \in \mathbb{N}$, the
Borel--Laplace integral of $\frac{a}{\Gamma(m + \beta)} t^{m + \beta - 1}$ equals
$a / k^{m + \beta}$. -/
theorem borelLaplaceIntegral_single_mode {β k : ℝ} (hβ : 0 < β) (hk : 0 < k) (a : ℂ) (m : ℕ) :
    borelLaplaceIntegral
      (fun t ↦
        if 0 < t then
          (a / (Real.Gamma (m + β) : ℂ)) * ((t ^ (m + β - 1) : ℝ) : ℂ)
        else 0) k =
      a / ((k ^ (m + β) : ℝ) : ℂ) := by
  have hmβ : 0 < (m : ℝ) + β := by positivity
  have hΓ : Real.Gamma ((m : ℝ) + β) ≠ 0 := (Real.Gamma_pos_of_pos hmβ).ne'
  have hpow : k ^ ((m : ℝ) + β) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  rw [borelLaplaceIntegral_def]
  have hcongr : EqOn
      (fun t : ℝ ↦
        (Real.exp (-k * t) : ℂ) *
          (if 0 < t then (a / (Real.Gamma (m + β) : ℂ)) * ((t ^ (m + β - 1) : ℝ) : ℂ) else 0))
      (fun t : ℝ ↦
        (a / (Real.Gamma (m + β) : ℂ)) *
          ((t ^ ((m : ℝ) + β - 1) * Real.exp (-(k * t)) : ℝ) : ℂ))
      (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, neg_mul]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, integral_complex_ofReal,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hmβ hk, one_div, Real.inv_rpow hk.le]
  have hΓc : (Real.Gamma ((m : ℝ) + β) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΓ
  have hpowc : ((k ^ ((m : ℝ) + β) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpow
  push_cast
  field_simp

/-- Convergent-series Borel--Laplace resummation: if $\beta > 0$, $0 \le R < k$, and
$\|a_m\| \le C R^m$ for all $m \in \mathbb{N}$, then $\sum_{m=0}^\infty a_m / k^{m + \beta}$ is
summable and equals `borelLaplaceIntegral (genBorelTransform β a) k`. -/
theorem summable_and_borelLaplaceIntegral_genBorelTransform {β C R k : ℝ} {a : ℕ → ℂ}
    (hβ : 0 < β) (hR : 0 ≤ R) (hRk : R < k) (ha : ∀ m : ℕ, ‖a m‖ ≤ C * R ^ m) :
    Summable (fun m : ℕ ↦ a m / ((k ^ (m + β) : ℝ) : ℂ)) ∧
      borelLaplaceIntegral (genBorelTransform β a) k =
        ∑' m : ℕ, a m / ((k ^ (m + β) : ℝ) : ℂ) := by
  have hk : 0 < k := hR.trans_lt hRk
  have hkβ : 0 < k ^ β := Real.rpow_pos_of_pos hk β
  have hRk1 : R / k < 1 := (div_lt_one hk).mpr hRk
  have hgeom : Summable (fun m : ℕ ↦ (C / k ^ β) * (R / k) ^ m) :=
    (summable_geometric_of_lt_one (div_nonneg hR hk.le) hRk1).mul_left (C / k ^ β)
  have hterm_le : ∀ m : ℕ, ‖a m‖ / k ^ ((m : ℝ) + β) ≤ (C / k ^ β) * (R / k) ^ m := by
    intro m
    have hkm : 0 < k ^ m := pow_pos hk m
    rw [Real.rpow_add hk, Real.rpow_natCast, div_pow]
    calc
      ‖a m‖ / (k ^ m * k ^ β) ≤ (C * R ^ m) / (k ^ m * k ^ β) := by
        gcongr; exact ha m
      _ = (C / k ^ β) * (R ^ m / k ^ m) := by field_simp
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖a m‖ / k ^ ((m : ℝ) + β)) :=
    Summable.of_nonneg_of_le (fun m ↦ div_nonneg (norm_nonneg _) (Real.rpow_pos_of_pos hk _).le)
      hterm_le hgeom
  have hsum : Summable (fun m : ℕ ↦ a m / ((k ^ (m + β) : ℝ) : ℂ)) := by
    refine Summable.of_norm (hnorm_sum.congr fun m ↦ ?_)
    rw [norm_div, Complex.norm_of_nonneg (Real.rpow_pos_of_pos hk _).le]
  refine ⟨hsum, ?_⟩
  let F : ℕ → ℝ → ℂ := fun m t ↦
    (Real.exp (-k * t) : ℂ) * ((a m / (Real.Gamma (m + β) : ℂ)) * ((t ^ (m + β - 1) : ℝ) : ℂ))
  have hF_int : ∀ m : ℕ, Integrable (F m) (volume.restrict (Set.Ioi 0)) := fun m ↦
    integrableOn_borelLaplace_mode hβ hk (a m) m
  have hF_norm_int : ∀ m : ℕ,
      (∫ t in Set.Ioi (0 : ℝ), ‖F m t‖) = ‖a m‖ / k ^ ((m : ℝ) + β) := by
    intro m
    have hmβ : 0 < (m : ℝ) + β := by positivity
    have hΓpos : 0 < Real.Gamma ((m : ℝ) + β) := Real.Gamma_pos_of_pos hmβ
    have hcongr : EqOn (fun t : ℝ ↦ ‖F m t‖)
        (fun t : ℝ ↦
          (‖a m‖ / Real.Gamma ((m : ℝ) + β)) * (t ^ ((m : ℝ) + β - 1) * Real.exp (-(k * t))))
        (Set.Ioi 0) := by
      intro t (ht : 0 < t)
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_div, Complex.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_of_nonneg hΓpos.le, Complex.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le,
        neg_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hmβ hk, one_div, Real.inv_rpow hk.le]
    have hΓne : Real.Gamma ((m : ℝ) + β) ≠ 0 := hΓpos.ne'
    field_simp
  have hF_sum : Summable (fun m : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F m t‖) :=
    hnorm_sum.congr fun m ↦ (hF_norm_int m).symm
  rw [borelLaplaceIntegral_def]
  have hgen : EqOn (fun t : ℝ ↦ (Real.exp (-k * t) : ℂ) * genBorelTransform β a t)
      (fun t : ℝ ↦ ∑' m : ℕ, F m t) (Set.Ioi 0) := by
    intro t ht
    dsimp only [F]
    rw [genBorelTransform_of_pos a ht, ← tsum_mul_left]
  rw [setIntegral_congr_fun measurableSet_Ioi hgen,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  refine tsum_congr fun m ↦ ?_
  have hsingle := borelLaplaceIntegral_single_mode hβ hk (a m) m
  rw [borelLaplaceIntegral_def] at hsingle
  rw [← hsingle]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  dsimp only [F]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Gevrey-$1$ disk summability for `sectorBorelTransform`: if $R > 0$ and
$\|T_{m+1}\| \le C m! R^m$ for all $m \in \mathbb{N}$, then the series defining
`sectorBorelTransform T t` is summable whenever $|t| < R^{-1}$. -/
theorem summable_sectorBorelTransform_of_gevrey_bound {C R t : ℝ} {T : ℕ → ℂ} (hR : 0 < R)
    (hT : ∀ m : ℕ, ‖T (m + 1)‖ ≤ C * (m.factorial : ℝ) * R ^ m) (ht : |t| < R⁻¹) :
    Summable (fun m : ℕ ↦ (T (m + 1) / (m.factorial : ℂ)) * (t : ℂ) ^ m) := by
  have hb := Asymptotics.summable_borelTransform_of_bound (c := fun m ↦ T (m + 1)) hR
    (fun m ↦ (hT m).trans_eq (by ring)) ht
  refine hb.congr fun m ↦ ?_
  rw [Complex.real_smul]
  push_cast
  ring

private lemma gamma_three_halves_mul_factorial_le (m : ℕ) :
    Real.Gamma (3 / 2) * (m.factorial : ℝ) ≤ Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) := by
  induction m with
  | zero =>
    norm_num
  | succ m ih =>
    have hpos : 0 < ((m + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
    have hΓpos : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos hpos
    have hshift : (((m + 2 : ℕ) : ℝ) + 1 / 2) = (((m + 1 : ℕ) : ℝ) + 1 / 2) + 1 := by
      push_cast; ring
    rw [hshift, Real.Gamma_add_one hpos.ne', Nat.factorial_succ, Nat.cast_mul]
    have hmul := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (m + 1))
    nlinarith

/-- Gevrey-$1$ disk summability for the power series factor of `halfShiftedBorelTransform`: if
$R > 0$ and $\|T_{m+1}\| \le C m! R^m$ for all $m \in \mathbb{N}$, then
$\sum_{m=0}^\infty \frac{T_m}{\Gamma(m + 1/2)} t^m$ is summable for all $|t| < R^{-1}$, and the
summand of `halfShiftedBorelTransform T t` is summable for $0 < t < R^{-1}$. -/
theorem summable_halfShiftedBorelTransform_of_gevrey_bound {C R t : ℝ} {T : ℕ → ℂ} (hR : 0 < R)
    (hT : ∀ m : ℕ, ‖T (m + 1)‖ ≤ C * (m.factorial : ℝ) * R ^ m) (ht : |t| < R⁻¹) :
    Summable (fun m : ℕ ↦ (T m / (Real.Gamma (m + 1 / 2) : ℂ)) * (t : ℂ) ^ m) ∧
      (0 < t →
        Summable (fun m : ℕ ↦
          (T m / (Real.Gamma (m + 1 / 2) : ℂ)) * ((t ^ ((m : ℝ) + 1 / 2 - 1) : ℝ) : ℂ))) := by
  have hC : 0 ≤ C := by
    have h0 := (norm_nonneg (T 1)).trans (hT 0)
    simpa using h0
  have hΓ32 : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hRt : R * |t| < 1 := (mul_lt_mul_of_pos_left ht hR).trans_eq (mul_inv_cancel₀ hR.ne')
  have hgeom : Summable (fun m : ℕ ↦ (C * |t| / Real.Gamma (3 / 2)) * (R * |t|) ^ m) :=
    (summable_geometric_of_lt_one (mul_nonneg hR.le (abs_nonneg t)) hRt).mul_left _
  have hshift : Summable (fun m : ℕ ↦
      (T (m + 1) / (Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) : ℂ)) * (t : ℂ) ^ (m + 1)) := by
    refine Summable.of_norm_bounded hgeom fun m ↦ ?_
    have hΓm : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hle := gamma_three_halves_mul_factorial_le m
    rw [norm_mul, norm_div, norm_pow, Complex.norm_of_nonneg hΓm.le, Complex.norm_real,
      Real.norm_eq_abs, pow_succ]
    have hdiv : ‖T (m + 1)‖ / Real.Gamma (((m + 1 : ℕ) + 1 / 2 : ℝ)) ≤
        (C * (m.factorial : ℝ) * R ^ m) / (Real.Gamma (3 / 2) * (m.factorial : ℝ)) := by
      exact div_le_div₀ (by positivity) (hT m) (by positivity) hle
    calc
      (‖T (m + 1)‖ / Real.Gamma (((m + 1 : ℕ) : ℝ) + 1 / 2)) * (|t| ^ m * |t|) ≤
          ((C * (m.factorial : ℝ) * R ^ m) / (Real.Gamma (3 / 2) * (m.factorial : ℝ))) *
            (|t| ^ m * |t|) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = (C * |t| / Real.Gamma (3 / 2)) * (R * |t|) ^ m := by
        rw [mul_pow]; field_simp
  have hpow : Summable (fun m : ℕ ↦ (T m / (Real.Gamma (m + 1 / 2) : ℂ)) * (t : ℂ) ^ m) :=
    (summable_nat_add_iff 1).mp hshift
  refine ⟨hpow, fun htpos ↦ ?_⟩
  refine (hpow.mul_left ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)).congr fun m ↦ ?_
  have hexp : (m : ℝ) + 1 / 2 - 1 = -(1 / 2 : ℝ) + (m : ℝ) := by ring
  rw [hexp, Real.rpow_add htpos, Real.rpow_natCast]
  push_cast
  ring

/-! ### Riemann--Liouville Fractional Half-Integral and Half-Derivative Bridge -/

/-- Exact Riemann--Liouville order-$1/2$ integral of the shifted Gamma power kernel at $t > 0$
and $m \in \mathbb{N}$:
$(I_{0^+}^{1/2} (u \mapsto u^{m - 1/2} / \Gamma(m + 1/2)))(t) = t^m / m!$. -/
theorem riemannLiouvilleIntegral_half_gamma_power (m : ℕ) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun u : ℝ ↦ u ^ ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2)) t =
      t ^ m / (m.factorial : ℝ) := by
  have hm : 0 < (m : ℝ) + 1 / 2 := by positivity
  have hΓ : Real.Gamma ((m : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hfun : (fun u : ℝ ↦ u ^ ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2)) =
      (Real.Gamma ((m : ℝ) + 1 / 2))⁻¹ • fun u : ℝ ↦ (u - 0) ^ ((m : ℝ) - 1 / 2) := by
    ext u
    simp [smul_eq_mul, div_eq_inv_mul]
  rw [hfun, MeasureTheory.riemannLiouvilleIntegral_const_smul,
    MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) ht,
    smul_eq_mul, sub_zero, show (m : ℝ) - 1 / 2 + 1 = (m : ℝ) + 1 / 2 by ring,
    show 1 / 2 + ((m : ℝ) - 1 / 2) + 1 = (m : ℝ) + 1 by ring,
    show 1 / 2 + ((m : ℝ) - 1 / 2) = (m : ℝ) by ring,
    Real.Gamma_nat_eq_factorial, Real.rpow_natCast]
  field_simp

/-- Differentiating `MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0` on the Gamma power kernel
mode at $t > 0$ for $m \ge 1$ produces $t^{m-1} / (m - 1)!$. -/
theorem hasDerivAt_riemannLiouvilleIntegral_half_gamma_power {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt
      (MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
        (fun u : ℝ ↦ u ^ ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2)))
      (t ^ (m - 1) / ((m - 1).factorial : ℝ)) t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  have hev :
      MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0
          (fun u : ℝ ↦
            u ^ (((n + 1 : ℕ) : ℝ) - 1 / 2) / Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2)) =ᶠ[nhds t]
        (fun s : ℝ ↦ s ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact riemannLiouvilleIntegral_half_gamma_power (n + 1) hs
  rw [hev.hasDerivAt_iff]
  have hd : HasDerivAt (fun s : ℝ ↦ ((n + 1).factorial : ℝ)⁻¹ * s ^ (n + 1))
      (((n + 1).factorial : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * t ^ n)) t := by
    simpa using ((hasDerivAt_pow (n + 1) t).const_mul (((n + 1).factorial : ℝ)⁻¹))
  have hfn : (fun s : ℝ ↦ s ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      (fun s : ℝ ↦ ((n + 1).factorial : ℝ)⁻¹ * s ^ (n + 1)) := by
    ext s
    ring
  rw [hfn]
  simp only [Nat.succ_sub_one]
  refine hd.congr_deriv ?_
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [Nat.factorial_succ, Nat.cast_mul]
  field_simp

/-- Normalized half-integral formula for `MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0` on
complex-valued functions via $\Gamma(1/2) = \sqrt{\pi}$:
$(I_{0^+}^{1/2} B)(t) = \frac{1}{\sqrt{\pi}} \int_0^t (t - u)^{-1/2} B(u)\,\mathrm{d}u$. -/
theorem riemannLiouvilleIntegral_half_eq_sqrt_pi_inv_mul (B : ℝ → ℂ) (t : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 B t =
      (Real.sqrt Real.pi : ℂ)⁻¹ *
        ∫ u in Set.Ioo (0 : ℝ) t, (((t - u) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * B u := by
  rw [MeasureTheory.riemannLiouvilleIntegral_def, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    Real.Gamma_one_half_eq, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
  rw [Complex.real_smul, div_eq_inv_mul]
  push_cast
  ring

private lemma integral_halfKernel_gamma_power (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ u in Set.Ioo (0 : ℝ) t,
        (t - u) ^ (-(1 / 2 : ℝ)) * (u ^ ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2))) =
      Real.sqrt Real.pi * (t ^ m / (m.factorial : ℝ)) := by
  have h := riemannLiouvilleIntegral_half_gamma_power m ht
  rw [MeasureTheory.riemannLiouvilleIntegral_def, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
    Real.Gamma_one_half_eq] at h
  have heq :
      (∫ u in Set.Ioo (0 : ℝ) t,
          ((t - u) ^ (-(1 / 2 : ℝ)) / Real.sqrt Real.pi) •
            (u ^ ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2))) =
        (Real.sqrt Real.pi)⁻¹ *
          ∫ u in Set.Ioo (0 : ℝ) t,
            (t - u) ^ (-(1 / 2 : ℝ)) * (u ^ ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [smul_eq_mul, div_eq_inv_mul, mul_assoc]
  rw [heq] at h
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc
    ∫ u in Set.Ioo (0 : ℝ) t,
        (t - u) ^ (-(1 / 2 : ℝ)) * (u ^ ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2)) =
        Real.sqrt Real.pi * ((Real.sqrt Real.pi)⁻¹ *
          ∫ u in Set.Ioo (0 : ℝ) t,
            (t - u) ^ (-(1 / 2 : ℝ)) *
              (u ^ ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2))) := by
      rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
    _ = Real.sqrt Real.pi * (t ^ m / (m.factorial : ℝ)) := by rw [h]

private lemma riemannLiouvilleIntegral_half_halfShifted_eq_tsum {C R s : ℝ} {T : ℕ → ℂ}
    (hR : 0 < R) (hT : ∀ m : ℕ, ‖T (m + 1)‖ ≤ C * (m.factorial : ℝ) * R ^ m) (hs0 : 0 < s)
    (hsR : s < R⁻¹) :
    MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (halfShiftedBorelTransform T) s =
      ∑' m : ℕ, (T m / (m.factorial : ℂ)) * (s : ℂ) ^ m := by
  let G : ℕ → ℝ → ℂ := fun m u ↦
    (((s - u) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((T m / (Real.Gamma (m + 1 / 2) : ℂ)) * ((u ^ ((m : ℝ) + 1 / 2 - 1) : ℝ) : ℂ))
  have hkernel_int : ∀ m : ℕ, IntegrableOn
      (fun u : ℝ ↦
        (s - u) ^ (-(1 / 2 : ℝ)) * (u ^ ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2)))
      (Set.Ioo 0 s) := fun m ↦
    Integrable.of_integral_ne_zero (by rw [integral_halfKernel_gamma_power m hs0]; positivity)
  have hG_int : ∀ m : ℕ, Integrable (G m) (volume.restrict (Set.Ioo 0 s)) := fun m ↦ by
    have hc : IntegrableOn (fun u : ℝ ↦ T m * Complex.ofRealCLM ((s - u) ^ (-(1 / 2 : ℝ)) *
        (u ^ ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2)))) (Set.Ioo 0 s) :=
      (Complex.ofRealCLM.integrable_comp (hkernel_int m)).const_mul (T m)
    refine hc.congr_fun (fun u _ ↦ ?_) measurableSet_Ioo
    dsimp only [G, Complex.ofRealCLM_apply]
    rw [show (m : ℝ) + 1 / 2 - 1 = (m : ℝ) - 1 / 2 by ring]; push_cast; ring
  have hG_norm : ∀ m : ℕ,
      (∫ u in Set.Ioo (0 : ℝ) s, ‖G m u‖) =
        Real.sqrt Real.pi * ‖T m‖ * (s ^ m / (m.factorial : ℝ)) := fun m ↦ by
    have hΓpos : 0 < Real.Gamma ((m : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
    have hcongr : EqOn (fun u : ℝ ↦ ‖G m u‖) (fun u : ℝ ↦ ‖T m‖ * ((s - u) ^ (-(1 / 2 : ℝ)) *
        (u ^ ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2)))) (Set.Ioo 0 s) := by
      intro u ⟨hu0, hus⟩
      dsimp only [G]
      rw [show (m : ℝ) + 1 / 2 - 1 = (m : ℝ) - 1 / 2 by ring, norm_mul, norm_mul, norm_div,
        Complex.norm_of_nonneg (Real.rpow_pos_of_pos (sub_pos.mpr hus) _).le,
        Complex.norm_of_nonneg hΓpos.le, Complex.norm_of_nonneg (Real.rpow_pos_of_pos hu0 _).le]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
      integral_halfKernel_gamma_power m hs0]
    ring
  have hRs : R * s < 1 := (mul_lt_mul_of_pos_left hsR hR).trans_eq (mul_inv_cancel₀ hR.ne')
  have hgeom : Summable (fun m : ℕ ↦ (Real.sqrt Real.pi * C * s) * (R * s) ^ m) :=
    (summable_geometric_of_lt_one (mul_nonneg hR.le hs0.le) hRs).mul_left _
  have hshift_sum : Summable
      (fun m : ℕ ↦ Real.sqrt Real.pi * ‖T (m + 1)‖ * (s ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hgeom
    have hC : 0 ≤ C := by simpa using (norm_nonneg (T 1)).trans (hT 0)
    have hdiv : s ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ s ^ (m + 1) / (m.factorial : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast Nat.factorial_le (Nat.le_succ m))
    calc Real.sqrt Real.pi * ‖T (m + 1)‖ * (s ^ (m + 1) / ((m + 1).factorial : ℝ))
        ≤ Real.sqrt Real.pi * (C * (m.factorial : ℝ) * R ^ m) *
            (s ^ (m + 1) / (m.factorial : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hT m) (Real.sqrt_nonneg _)) hdiv
            (by positivity) (by positivity)
      _ = (Real.sqrt Real.pi * C * s) * (R * s) ^ m := by
          have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
          rw [pow_succ, mul_pow]; field_simp
  have hG_sum : Summable (fun m : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) s, ‖G m u‖) :=
    ((summable_nat_add_iff 1).mp hshift_sum).congr fun m ↦ (hG_norm m).symm
  rw [riemannLiouvilleIntegral_half_eq_sqrt_pi_inv_mul]
  have hcongr : EqOn
      (fun u : ℝ ↦ (((s - u) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * halfShiftedBorelTransform T u)
      (fun u : ℝ ↦ ∑' m : ℕ, G m u) (Set.Ioo 0 s) := by
    intro u ⟨hu0, _⟩; dsimp only [G]
    rw [halfShiftedBorelTransform_def, genBorelTransform_of_pos T hu0, ← tsum_mul_left]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hGm : (∫ u in Set.Ioo (0 : ℝ) s, G m u) =
      T m * ((Real.sqrt Real.pi * (s ^ m / (m.factorial : ℝ)) : ℝ) : ℂ) := by
    have hpt : EqOn (G m) (fun u : ℝ ↦ T m * (((s - u) ^ (-(1 / 2 : ℝ)) *
        (u ^ ((m : ℝ) - 1 / 2) / Real.Gamma ((m : ℝ) + 1 / 2)) : ℝ) : ℂ)) (Set.Ioo 0 s) := by
      intro u _; dsimp only [G]
      rw [show (m : ℝ) + 1 / 2 - 1 = (m : ℝ) - 1 / 2 by ring]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_const_mul, integral_complex_ofReal,
      integral_halfKernel_gamma_power m hs0]
  rw [hGm]
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  push_cast; field_simp

/-- Exact Riemann--Liouville fractional half-derivative bridge: if $R > 0$ and
$\|T_{m+1}\| \le C m! R^m$ for all $m \in \mathbb{N}$, then on $0 < t < R^{-1}$ we have
`MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0 (halfShiftedBorelTransform T) t =
sectorBorelTransform T t`. -/
theorem riemannLiouvilleDeriv_half_halfShiftedBorelTransform {C R t : ℝ} {T : ℕ → ℂ}
    (hR : 0 < R) (hT : ∀ m : ℕ, ‖T (m + 1)‖ ≤ C * (m.factorial : ℝ) * R ^ m) (ht0 : 0 < t)
    (htR : t < R⁻¹) :
    MeasureTheory.riemannLiouvilleDeriv (1 / 2) 0 (halfShiftedBorelTransform T) t =
      sectorBorelTransform T t := by
  rw [MeasureTheory.riemannLiouvilleDeriv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hC : 0 ≤ C := by simpa using (norm_nonneg (T 1)).trans (hT 0)
  let r : ℝ := (t + R⁻¹) / 2
  have htr : t < r := by dsimp [r]; linarith
  have hrR : r < R⁻¹ := by dsimp [r]; linarith
  have hr0 : 0 < r := ht0.trans htr
  have hRr : R * r < 1 := (mul_lt_mul_of_pos_left hrR hR).trans_eq (mul_inv_cancel₀ hR.ne')
  have hev :
      MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (halfShiftedBorelTransform T) =ᶠ[nhds t]
        (fun s : ℝ ↦ ∑' m : ℕ, (T m / (m.factorial : ℂ)) * (s : ℂ) ^ m) := by
    filter_upwards [(isOpen_Ioo.mem_nhds ⟨ht0, htR⟩)] with s ⟨hs0, hsR⟩
    exact riemannLiouvilleIntegral_half_halfShifted_eq_tsum hR hT hs0 hsR
  let g : ℕ → ℝ → ℂ := fun m s ↦
    if m = 0 then T 0 else (T m / (m.factorial : ℂ)) * (s : ℂ) ^ m
  let g' : ℕ → ℝ → ℂ := fun m s ↦
    if m = 0 then 0 else (T m / ((m - 1).factorial : ℂ)) * (s : ℂ) ^ (m - 1)
  let u : ℕ → ℝ := fun m ↦ if m = 0 then 0 else C * (R * r) ^ (m - 1)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_geometric_of_lt_one (mul_nonneg hR.le hr0.le) hRr).mul_left C
  have hg_eq : ∀ s : ℝ, (∑' m : ℕ, (T m / (m.factorial : ℂ)) * (s : ℂ) ^ m) = ∑' m : ℕ, g m s :=
    fun s ↦ tsum_congr fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [g]
      · simp [g, hm]
  have hg_deriv : ∀ m : ℕ, ∀ y ∈ Set.Ioo (-r) r, HasDerivAt (g m) (g' m y) y := by
    intro m y _
    rcases m with _ | n
    · simpa [g, g'] using hasDerivAt_const y (T 0)
    · dsimp only [g, g']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hpow : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (n + 1))
          ((((n + 1 : ℕ) : ℝ) : ℂ) * (y : ℂ) ^ n) y := by
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pow (n + 1) y)
        exact (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)).congr_deriv
          (by simp)
      refine (hpow.const_mul (T (n + 1) / ((n + 1).factorial : ℂ))).congr_deriv ?_
      have hn1 : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by norm_cast
      have hnfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; field_simp
  have hg'_bound : ∀ m : ℕ, ∀ y ∈ Set.Ioo (-r) r, ‖g' m y‖ ≤ u m := by
    intro m y hy
    rcases m with _ | n
    · simp [g', u]
    · dsimp only [g', u]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      have hyr : |y| ≤ r := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
      calc (‖T (n + 1)‖ / (n.factorial : ℝ)) * |y| ^ n
          ≤ ((C * (n.factorial : ℝ) * R ^ n) / (n.factorial : ℝ)) * r ^ n := by
            gcongr; exact hT n
        _ = C * (R * r) ^ n := by rw [mul_pow]; field_simp
  have hg0 : Summable (fun m : ℕ ↦ g m 0) := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun m hm ↦ ?_
    have hm0 : m ≠ 0 := fun h ↦ hm (by simp [h])
    dsimp only [g]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm0, Complex.ofReal_zero, zero_pow hm0, mul_zero]
  have ht_mem : t ∈ Set.Ioo (-r) r := ⟨by linarith, htr⟩
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound ⟨by linarith, hr0⟩ hg0 ht_mem
  have hev' : MeasureTheory.riemannLiouvilleIntegral (1 / 2) 0 (halfShiftedBorelTransform T)
      =ᶠ[nhds t] (fun s : ℝ ↦ ∑' m : ℕ, g m s) := hev.trans (Eventually.of_forall hg_eq)
  rw [hev'.deriv_eq, htsum_deriv.deriv, sectorBorelTransform_def,
    ← (Summable.of_norm_bounded hu fun m ↦ hg'_bound m t ht_mem).sum_add_tsum_nat_add 1]
  simp [g']


/-! ### One-Dimensional Borel Coordinate Change and Quadratic Sheet Jump -/

/-- One-dimensional Borel coordinate Jacobian
$\phi(z) = [\mathrm{d}(-i f(z)) / \mathrm{d}z]^{-1}$, defined on $\mathbb{C}$ via the inverse
derivative of $w \mapsto -i f(w)$. -/
def borelJacobian1D (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (deriv (fun w ↦ -Complex.I * f w) z)⁻¹

/-- Definitional unfolding of `borelJacobian1D`. -/
theorem borelJacobian1D_def (f : ℂ → ℂ) (z : ℂ) :
    borelJacobian1D f z = (deriv (fun w ↦ -Complex.I * f w) z)⁻¹ := by rfl

/-- Explicit formula $\phi(z) = i (f'(z))^{-1}$ for `borelJacobian1D` using $(-i)^{-1} = i$. -/
theorem borelJacobian1D_eq_I_mul_inv_deriv (f : ℂ → ℂ) (z : ℂ) :
    borelJacobian1D f z = Complex.I * (deriv f z)⁻¹ := by
  rw [borelJacobian1D_def, deriv_const_mul_field (-Complex.I), mul_inv, inv_neg, Complex.inv_I,
    neg_neg]

/-- Non-critical inverse-derivative identity: whenever $f'(z) \neq 0$, multiplying the Borel
coordinate derivative $\mathrm{d}(-i f) / \mathrm{d}z$ by `borelJacobian1D f z` yields $1$. -/
theorem deriv_borelCoord_mul_borelJacobian1D {f : ℂ → ℂ} {z : ℂ} (hderiv : deriv f z ≠ 0) :
    deriv (fun w ↦ -Complex.I * f w) z * borelJacobian1D f z = 1 := by
  have hne : deriv (fun w ↦ -Complex.I * f w) z ≠ 0 := by
    rw [deriv_const_mul_field (-Complex.I)]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hderiv
  rw [borelJacobian1D_def, mul_inv_cancel₀ hne]

/-- The reciprocal of `borelJacobian1D f z` vanishes if and only if $z$ is a critical point
$f'(z) = 0$. -/
theorem borelJacobian1D_inv_eq_zero_iff (f : ℂ → ℂ) (z : ℂ) :
    (borelJacobian1D f z)⁻¹ = 0 ↔ deriv f z = 0 := by
  rw [borelJacobian1D_def, inv_inv, deriv_const_mul_field (-Complex.I), mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr Complex.I_ne_zero)]

/-- Algebraic verification of the sign discrepancy in `-i * w⁻¹`: for any nonzero $w \in
\mathbb{C}$, $(-i w) (-i w^{-1}) = -1 \neq 1$. -/
theorem jacobian_printed_sign_mul_deriv_eq_neg_one {w : ℂ} (hw : w ≠ 0) :
    (-Complex.I * w) * (-Complex.I * w⁻¹) = -1 := by
  calc
    (-Complex.I * w) * (-Complex.I * w⁻¹) = (Complex.I * Complex.I) * (w * w⁻¹) := by ring
    _ = -1 := by rw [Complex.I_mul_I, mul_inv_cancel₀ hw, mul_one]

/-- Local quadratic saddle model $f(z) = f_0 + \frac{1}{2} \lambda (z - z_j)^2$. -/
def quadraticSaddleModel (f₀ z_j lam z : ℂ) : ℂ :=
  f₀ + (1 / 2 : ℂ) * lam * (z - z_j) ^ 2

/-- Definitional unfolding of `quadraticSaddleModel`. -/
theorem quadraticSaddleModel_def (f₀ z_j lam z : ℂ) :
    quadraticSaddleModel f₀ z_j lam z = f₀ + (1 / 2 : ℂ) * lam * (z - z_j) ^ 2 := by rfl

/-- Positive inverse Riemann-sheet branch $z_+(t) = z_j + (2 i t / \lambda)^{1/2}$ of the local
quadratic Borel coordinate $t = -i(f(z) - f_0)$. -/
@[expose] def quadraticBorelBranchPos (z_j lam t : ℂ) : ℂ :=
  z_j + (2 * Complex.I * t / lam) ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `quadraticBorelBranchPos`. -/
theorem quadraticBorelBranchPos_def (z_j lam t : ℂ) :
    quadraticBorelBranchPos z_j lam t = z_j + (2 * Complex.I * t / lam) ^ (1 / 2 : ℂ) := by rfl

/-- Negative inverse Riemann-sheet branch $z_-(t) = z_j - (2 i t / \lambda)^{1/2}$ of the local
quadratic Borel coordinate $t = -i(f(z) - f_0)$. -/
@[expose] def quadraticBorelBranchNeg (z_j lam t : ℂ) : ℂ :=
  z_j - (2 * Complex.I * t / lam) ^ (1 / 2 : ℂ)

/-- Definitional unfolding of `quadraticBorelBranchNeg`. -/
theorem quadraticBorelBranchNeg_def (z_j lam t : ℂ) :
    quadraticBorelBranchNeg z_j lam t = z_j - (2 * Complex.I * t / lam) ^ (1 / 2 : ℂ) := by rfl

private lemma cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [one_div, Complex.cpow_ofNat_inv_pow]

/-- Both quadratic inverse branches $z_+(t)$ and $z_-(t)$ invert the Borel coordinate map
$-i (f(z) - f_0) = t$ whenever $\lambda \neq 0$. -/
theorem quadraticSaddleModel_borel_coord_branches (f₀ z_j : ℂ) {lam : ℂ} (hlam : lam ≠ 0)
    (t : ℂ) :
    -Complex.I * (quadraticSaddleModel f₀ z_j lam (quadraticBorelBranchPos z_j lam t) - f₀) = t ∧
      -Complex.I *
        (quadraticSaddleModel f₀ z_j lam (quadraticBorelBranchNeg z_j lam t) - f₀) = t := by
  have hpos : (quadraticBorelBranchPos z_j lam t - z_j) ^ 2 = 2 * Complex.I * t / lam := by
    rw [quadraticBorelBranchPos, add_sub_cancel_left, cpow_half_sq]
  have hneg : (quadraticBorelBranchNeg z_j lam t - z_j) ^ 2 = 2 * Complex.I * t / lam := by
    rw [quadraticBorelBranchNeg, sub_sub_cancel_left, neg_sq, cpow_half_sq]
  refine ⟨?_, ?_⟩
  · rw [quadraticSaddleModel_def, add_sub_cancel_left, hpos]
    calc -Complex.I * ((1 / 2 : ℂ) * lam * (2 * Complex.I * t / lam))
        = (-Complex.I * Complex.I) * ((lam / lam) * t) := by ring
      _ = t := by rw [div_self hlam]; simp
  · rw [quadraticSaddleModel_def, add_sub_cancel_left, hneg]
    calc -Complex.I * ((1 / 2 : ℂ) * lam * (2 * Complex.I * t / lam))
        = (-Complex.I * Complex.I) * ((lam / lam) * t) := by ring
      _ = t := by rw [div_self hlam]; simp

private lemma deriv_quadraticSaddleModel (f₀ z_j lam z : ℂ) :
    deriv (quadraticSaddleModel f₀ z_j lam) z = lam * (z - z_j) := by
  have hsub : HasDerivAt (fun w : ℂ ↦ (w - z_j) ^ 2) (2 * (z - z_j) ^ (2 - 1) * 1) z :=
    ((hasDerivAt_id z).sub_const z_j).pow 2
  exact (((hsub.const_mul ((1 / 2 : ℂ) * lam)).const_add f₀).congr_deriv (by ring)).deriv

/-- Opposite Riemann-sheet negation and square-root singularity of `borelJacobian1D` on the
quadratic saddle model: $\phi(z_+(t)) = -\phi(z_-(t))$ and
$\phi(z_+(t))^2 = \frac{i}{2 \lambda t}$ for $\lambda \neq 0$ and $t \neq 0$. -/
theorem borelJacobian1D_quadratic_pos_eq_neg (f₀ z_j lam t : ℂ) :
    borelJacobian1D (quadraticSaddleModel f₀ z_j lam) (quadraticBorelBranchPos z_j lam t) =
      -borelJacobian1D (quadraticSaddleModel f₀ z_j lam) (quadraticBorelBranchNeg z_j lam t) := by
  rw [borelJacobian1D_eq_I_mul_inv_deriv, borelJacobian1D_eq_I_mul_inv_deriv,
    deriv_quadraticSaddleModel, deriv_quadraticSaddleModel, quadraticBorelBranchPos,
    quadraticBorelBranchNeg, add_sub_cancel_left, sub_sub_cancel_left, mul_neg, inv_neg, mul_neg,
    neg_neg]

/-- Square-root branch-point singularity of `borelJacobian1D` at $t = 0$: for $\lambda \neq 0$ and
$t \neq 0$, $(\phi(z_+(t)))^2 = i / (2 \lambda t)$ and $\|\phi(z_+(t))\| \to +\infty$ as
$t \to 0$ with $t \neq 0$. -/
theorem borelJacobian1D_quadratic_sq_and_tendsto_atTop (f₀ z_j : ℂ) {lam : ℂ} (hlam : lam ≠ 0) :
    (∀ t : ℂ, t ≠ 0 →
      borelJacobian1D (quadraticSaddleModel f₀ z_j lam) (quadraticBorelBranchPos z_j lam t) ^ 2 =
        Complex.I / (2 * lam * t)) ∧
      Tendsto
        (fun t : ℂ ↦
          ‖borelJacobian1D (quadraticSaddleModel f₀ z_j lam) (quadraticBorelBranchPos z_j lam t)‖)
        (nhdsWithin 0 {0}ᶜ) atTop := by
  have hsq : ∀ t : ℂ, t ≠ 0 →
      borelJacobian1D (quadraticSaddleModel f₀ z_j lam) (quadraticBorelBranchPos z_j lam t) ^ 2 =
        Complex.I / (2 * lam * t) := fun t ht ↦ by
    rw [borelJacobian1D_eq_I_mul_inv_deriv, deriv_quadraticSaddleModel, quadraticBorelBranchPos,
      add_sub_cancel_left, mul_pow, inv_pow, mul_pow, cpow_half_sq, Complex.I_sq]
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]
  refine ⟨hsq, Filter.tendsto_atTop.mpr fun B ↦ ?_⟩
  let M : ℝ := max B 0
  have hM0 : 0 ≤ M := le_max_right B 0
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hδ : 0 < (2 * ‖lam‖ * (M ^ 2 + 1))⁻¹ := by positivity
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ), self_mem_nhdsWithin]
    with t ht_ball ht_ne
  have ht0 : 0 < ‖t‖ := norm_pos_iff.mpr ht_ne
  have htδ : ‖t‖ < (2 * ‖lam‖ * (M ^ 2 + 1))⁻¹ := by
    simpa [Metric.mem_ball, dist_zero_right] using ht_ball
  have hnorm_sq : ‖borelJacobian1D (quadraticSaddleModel f₀ z_j lam)
      (quadraticBorelBranchPos z_j lam t)‖ ^ 2 = (2 * ‖lam‖ * ‖t‖)⁻¹ := by
    rw [← norm_pow, hsq t ht_ne, norm_div, Complex.norm_I, norm_mul, norm_mul,
      Complex.norm_ofNat, one_div]
  have hlt : 2 * ‖lam‖ * ‖t‖ < (M ^ 2 + 1)⁻¹ :=
    (mul_lt_mul_of_pos_left htδ (by positivity)).trans_eq (by field_simp)
  have hinv := inv_strictAnti₀ (by positivity) hlt; rw [inv_inv] at hinv
  exact (le_max_left B 0).trans (by
    nlinarith [norm_nonneg (borelJacobian1D (quadraticSaddleModel f₀ z_j lam)
      (quadraticBorelBranchPos z_j lam t)), hnorm_sq])

/-! ### Multidimensional Borel-Plane Pushforward Measure Representations -/

/-- Multidimensional Borel-plane pushforward measure $\mu_f = (-f)_* \mathrm{vol}_{\mathbb{R}^d}$
representing the level-set density $\Delta\phi(t)\,\mathrm{d}t$ on $\mathbb{R}$ via
`MeasureTheory.Measure.map`. -/
def borelPushforwardMeasure (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Measure ℝ :=
  Measure.map (fun x ↦ -f x) volume

/-- Definitional unfolding of `borelPushforwardMeasure`. -/
theorem borelPushforwardMeasure_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    borelPushforwardMeasure d f = Measure.map (fun x ↦ -f x) volume := by rfl

/-- Domain-restricted multidimensional Borel-plane pushforward measure
$\mu_{f, \Omega} = (-f)_* (\mathrm{vol}_{\mathbb{R}^d}|_\Omega)$ on $\mathbb{R}$, modeling the
thimble/domain Borel density $\Delta\phi^j(t)\,\mathrm{d}t$. -/
def borelPushforwardDomainMeasure (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Measure ℝ :=
  Measure.map (fun x ↦ -f x) (volume.restrict Ω)

/-- Definitional unfolding of `borelPushforwardDomainMeasure`. -/
theorem borelPushforwardDomainMeasure_def (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    borelPushforwardDomainMeasure d Ω f = Measure.map (fun x ↦ -f x) (volume.restrict Ω) := by rfl

/-- Restricting to the full space `Set.univ` recovers `borelPushforwardMeasure`. -/
@[simp]
theorem borelPushforwardDomainMeasure_univ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    borelPushforwardDomainMeasure d Set.univ f = borelPushforwardMeasure d f := by
  rw [borelPushforwardDomainMeasure_def, borelPushforwardMeasure_def, Measure.restrict_univ]

/-- Multidimensional Borel-plane pushforward representation of `rotatedOscillatoryIntegral`: for
any a.e.-measurable real phase $f : \mathbb{R}^d \to \mathbb{R}$ for which the rotated integrand is
Lebesgue integrable (e.g. coercive bounded-below phases with $k > 0$ and $\theta \in (0, \pi)$),
$\Psi_\theta(k) = (k / (2 \pi i))^{d/2} \int_{\mathbb{R}} \exp(-i k e^{i\theta} t)\,
\mathrm{d}\mu_f(t)$. -/
theorem rotatedOscillatoryIntegral_eq_integral_borelPushforward {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEMeasurable f volume) (k θ : ℝ)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (f x : ℂ)))
      volume) :
    rotatedOscillatoryIntegral d f k θ =
      oscillatoryPrefactor d k *
        ∫ t : ℝ,
          Complex.exp (-Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ))
          ∂(borelPushforwardMeasure d f) := by
  have _ := hint
  rw [rotatedOscillatoryIntegral_def, borelPushforwardMeasure_def]
  congr 1
  have hcont : Continuous fun t : ℝ ↦
      Complex.exp (-Complex.I * (k : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) * (t : ℂ)) := by
    fun_prop
  have hneg : AEMeasurable (fun x ↦ -f x) volume := hf.neg
  rw [MeasureTheory.integral_map hneg hcont.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Complex.ofReal_neg]
  congr 1
  ring

/-- Gaussian-regulated multidimensional Borel-plane pushforward measure
$\mu_{f, \varepsilon} = (-f)_* (e^{-\varepsilon \|x\|^2}\,\mathrm{d}x)$ on $\mathbb{R}$. -/
def borelPushforwardRegulatedMeasure (d : ℕ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Measure ℝ :=
  Measure.map (fun x ↦ -f x)
    (volume.withDensity fun x ↦ (Real.toNNReal (Real.exp (-ε * ‖x‖ ^ 2)) : ℝ≥0∞))

/-- Definitional unfolding of `borelPushforwardRegulatedMeasure`. -/
theorem borelPushforwardRegulatedMeasure_def (d : ℕ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    borelPushforwardRegulatedMeasure d ε f =
      Measure.map (fun x ↦ -f x)
        (volume.withDensity fun x ↦ (Real.toNNReal (Real.exp (-ε * ‖x‖ ^ 2)) : ℝ≥0∞)) := by rfl

/-- Multidimensional Borel-plane pushforward representation of `oscillatoryIntegral`: for any
a.e.-measurable real phase $f : \mathbb{R}^d \to \mathbb{R}$,
$\Psi(k) = \lim_{\varepsilon \to 0^+} (k / (2 \pi i))^{d/2} \int_{\mathbb{R}} e^{-i k t}\,
\mathrm{d}\mu_{f, \varepsilon}(t)$. -/
theorem oscillatoryIntegral_eq_integral_borelPushforward {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEMeasurable f volume) (k : ℝ) :
    oscillatoryIntegral d f k =
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
        oscillatoryPrefactor d k *
          ∫ t : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))
            ∂(borelPushforwardRegulatedMeasure d ε f) := by
  rw [oscillatoryIntegral_eq]
  refine congrArg (Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))) (funext fun ε ↦ ?_)
  congr 1
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by fun_prop
  have hneg : AEMeasurable (fun x ↦ -f x)
      (volume.withDensity fun x ↦ (Real.toNNReal (Real.exp (-ε * ‖x‖ ^ 2)) : ℝ≥0∞)) :=
    hf.neg.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [borelPushforwardRegulatedMeasure_def,
    MeasureTheory.integral_map hneg hcont.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal', max_eq_left (Real.exp_pos _).le,
    Complex.real_smul, Complex.ofReal_neg]
  congr 2; ring

/-- Multidimensional Borel-plane pushforward representation of `euclideanOscillatoryIntegral`: for
any a.e.-measurable real phase $f : \mathbb{R}^d \to \mathbb{R}$ with integrable Euclidean factor
$e^{-k f(x)}$,
$\Psi_{\pi/2}(k) = (k / (2 \pi i))^{d/2} \int_{\mathbb{R}} e^{k t}\,\mathrm{d}\mu_f(t)$. -/
theorem euclideanOscillatoryIntegral_eq_integral_borelPushforward {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : AEMeasurable f volume) (k : ℝ)
    (hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(k : ℂ) * (f x : ℂ))) volume) :
    euclideanOscillatoryIntegral d f k =
      oscillatoryPrefactor d k *
        ∫ t : ℝ, Complex.exp ((k : ℂ) * (t : ℂ)) ∂(borelPushforwardMeasure d f) := by
  have _ := hint
  have hcont : Continuous fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t : ℂ)) := by fun_prop
  have hneg : AEMeasurable (fun x ↦ -f x) volume := hf.neg
  rw [euclideanOscillatoryIntegral_def, borelPushforwardMeasure_def]; congr 1
  rw [MeasureTheory.integral_map hneg hcont.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Complex.ofReal_neg]; congr 1; ring

/-- Domain-restricted oscillatory Borel-plane pushforward identity on
$\Omega \subseteq \mathbb{R}^d$: when $e^{i k f(x)}$ is integrable on $\Omega$ (e.g.
$\mathrm{vol}(\Omega) < \infty$),
$\int_\Omega e^{i k f(x)}\,\mathrm{d}x = \int_{\mathbb{R}} e^{-i k t}\,
\mathrm{d}\mu_{f, \Omega}(t)$. -/
theorem setIntegral_oscillatory_eq_integral_borelPushforwardDomain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEMeasurable f (volume.restrict Ω)) (k : ℝ)
    (hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * (k : ℂ) * (f x : ℂ))) Ω volume) :
    (∫ x in Ω, Complex.exp (Complex.I * (k : ℂ) * (f x : ℂ))) =
      ∫ t : ℝ, Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ))
        ∂(borelPushforwardDomainMeasure d Ω f) := by
  have _ := hint
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * (k : ℂ) * (t : ℂ)) := by fun_prop
  have hneg : AEMeasurable (fun x ↦ -f x) (volume.restrict Ω) := hf.neg
  rw [borelPushforwardDomainMeasure_def,
    MeasureTheory.integral_map hneg hcont.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Complex.ofReal_neg]; congr 1; ring

/-- Domain-restricted Euclidean Borel-plane pushforward identity on $\Omega \subseteq \mathbb{R}^d$:
when $e^{-k f(x)}$ is integrable on $\Omega$,
$\int_\Omega e^{-k f(x)}\,\mathrm{d}x = \int_{\mathbb{R}} e^{k t}\,
\mathrm{d}\mu_{f, \Omega}(t)$. -/
theorem setIntegral_euclidean_eq_integral_borelPushforwardDomain {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEMeasurable f (volume.restrict Ω)) (k : ℝ)
    (hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (-(k : ℂ) * (f x : ℂ))) Ω volume) :
    (∫ x in Ω, Complex.exp (-(k : ℂ) * (f x : ℂ))) =
      ∫ t : ℝ, Complex.exp ((k : ℂ) * (t : ℂ))
        ∂(borelPushforwardDomainMeasure d Ω f) := by
  have _ := hint
  have hcont : Continuous fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t : ℂ)) := by fun_prop
  have hneg : AEMeasurable (fun x ↦ -f x) (volume.restrict Ω) := hf.neg
  rw [borelPushforwardDomainMeasure_def,
    MeasureTheory.integral_map hneg hcont.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [Complex.ofReal_neg]; congr 1; ring

/-! ### Resurgence Large-Order Algebra, Conformal Pole Map, and Stokes Residue Formula -/

/-- Exact resurgence factorial factor identity: for $m < N$ and $F \neq 0$,
$\frac{(N - m - 1)!}{F^{N - m}} = \frac{(N - 1)!}{F^N} \left(\frac{(N - m - 1)!}{(N - 1)!}
F^m\right)$. -/
theorem resurgence_factorial_factor {N m : ℕ} {F : ℂ} (hm : m < N) (hF : F ≠ 0) :
    ((N - m - 1).factorial : ℂ) / F ^ (N - m) =
      ((N - 1).factorial : ℂ) / F ^ N *
        ((((N - m - 1).factorial : ℂ) / ((N - 1).factorial : ℂ)) * F ^ m) := by
  have hfac : ((N - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (N - 1).factorial_ne_zero
  have hFN : F ^ N = F ^ (N - m) * F ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm.le]
  rw [hFN]
  field_simp

/-- Every strict South-East Borel difference $t_k - t_j$ has positive real part and therefore
belongs to `Complex.slitPlane`. -/
theorem mem_slitPlane_of_isStrictSouthEast {t_j t_k : ℂ} (h : IsStrictSouthEast t_j t_k) :
    t_k - t_j ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (isStrictSouthEast_iff.mp h).1)

/-- Every singulant $F_{jk} = t_k - t_j$ along a strict South-East saddle pair belongs to
`Complex.slitPlane`. -/
theorem singulant_mem_slitPlane_of_isStrictSouthEast {d : ℕ} {f : EuclideanSpace ℂ (Fin d) → ℂ}
    {z_j z_k : EuclideanSpace ℂ (Fin d)}
    (h : IsStrictSouthEast (borelValue f z_j) (borelValue f z_k)) :
    singulant f z_j z_k ∈ Complex.slitPlane := by
  rw [singulant_eq_borelValue_sub]
  exact mem_slitPlane_of_isStrictSouthEast h

/-- Regularized Borel function $\Phi(t) = t^{1/2} B(t)$ removing the square-root branch factor at
$t = 0$. -/
def regularizedHalfBorel (B : ℂ → ℂ) (t : ℂ) : ℂ :=
  t ^ (1 / 2 : ℂ) * B t

/-- Definitional unfolding of `regularizedHalfBorel`. -/
theorem regularizedHalfBorel_def (B : ℂ → ℂ) (t : ℂ) :
    regularizedHalfBorel B t = t ^ (1 / 2 : ℂ) * B t := by rfl

/-- On the positive Borel half-line $t > 0$, multiplying `halfShiftedBorelTransform T t` by
$t^{1/2}$ yields the regular power series $\sum_{m=0}^\infty \frac{T_m}{\Gamma(m + 1/2)} t^m$. -/
theorem mul_cpow_half_halfShiftedBorelTransform_of_pos (T : ℕ → ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (1 / 2 : ℂ) * halfShiftedBorelTransform T t =
      ∑' m : ℕ, (T m / (Real.Gamma (m + 1 / 2) : ℂ)) * (t : ℂ) ^ m := by
  rw [halfShiftedBorelTransform_eq_of_pos T ht, ← mul_assoc]
  have hcancel : (t : ℂ) ^ (1 / 2 : ℂ) * ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h12, ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul, ← Real.rpow_add ht,
      add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
  rw [hcancel, one_mul]

/-- Conformal branch-unfolding map $t(s) = F + e^{i \pi} F (s - 1)^2$ (`main.tex` Eq. (38))
converting a square-root singularity at $t = F$ into a simple pole at $s = 1$. -/
def conformalPoleMap (F s : ℂ) : ℂ :=
  F + Complex.exp (Complex.I * Real.pi) * F * (s - 1) ^ 2

/-- Definitional unfolding of `conformalPoleMap`. -/
theorem conformalPoleMap_def (F s : ℂ) :
    conformalPoleMap F s = F + Complex.exp (Complex.I * Real.pi) * F * (s - 1) ^ 2 := by rfl

/-- Explicit quadratic form $t(s) = F - F (s - 1)^2$ of `conformalPoleMap` via $e^{i\pi} = -1$. -/
theorem conformalPoleMap_eq_sub_sq (F s : ℂ) :
    conformalPoleMap F s = F - F * (s - 1) ^ 2 := by
  rw [conformalPoleMap_def, mul_comm Complex.I, Complex.exp_pi_mul_I]; ring

/-- The singular point $s = 1$ maps to the branch point $t = F$ under `conformalPoleMap F`. -/
@[simp]
theorem conformalPoleMap_one (F : ℂ) : conformalPoleMap F 1 = F := by
  simp [conformalPoleMap_eq_sub_sq]

/-- Value of `conformalPoleMap F` at the diagonal point $s = F$:
$t(F) = F - F (F - 1)^2$. -/
theorem conformalPoleMap_self (F : ℂ) : conformalPoleMap F F = F - F * (F - 1) ^ 2 :=
  conformalPoleMap_eq_sub_sq F F

/-- The expansion basepoint $s = 0$ maps to the Borel origin $t = 0$ under `conformalPoleMap F`. -/
@[simp]
theorem conformalPoleMap_basepoint (F : ℂ) : conformalPoleMap F 0 = 0 := by
  rw [conformalPoleMap_eq_sub_sq]; ring

/-- Square-root branch unfolding identity $t(s) - F = (i F^{1/2} (s - 1))^2$. -/
theorem conformalPoleMap_sub_self (F s : ℂ) :
    conformalPoleMap F s - F = (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)) ^ 2 := by
  rw [conformalPoleMap_eq_sub_sq, mul_pow, mul_pow, Complex.I_sq, cpow_half_sq]; ring

/-- Complex derivative of `conformalPoleMap F` at the basepoint $s = 0$, together with
non-vanishing derivative $2 F \neq 0$ when $F \neq 0$. -/
theorem hasDerivAt_conformalPoleMap_basepoint (F : ℂ) :
    HasDerivAt (conformalPoleMap F) (2 * F) 0 ∧ (F ≠ 0 → 2 * F ≠ 0) := by
  have hd : HasDerivAt (conformalPoleMap F) (2 * F) 0 := by
    have hfn : conformalPoleMap F = fun s : ℂ ↦ F - F * (s - 1) ^ 2 :=
      funext (conformalPoleMap_eq_sub_sq F)
    rw [hfn]
    have hsq := (((hasDerivAt_id (0 : ℂ)).sub_const 1).pow 2).const_mul F
    exact (hsq.const_sub F).congr_deriv (by dsimp only [id]; ring)
  exact ⟨hd, fun hF ↦ mul_ne_zero (by norm_num) hF⟩

/-- $t$-plane Darboux half-shifted Borel model near the branch point $t = F$:
$\frac{K}{2} \frac{T_0}{\Gamma(1/2) (t - F)^{1/2}} + R(t)$. -/
def darbouxHalfBorel (F : ℂ) (K : ℤ) (T₀ : ℂ) (R : ℂ → ℂ) (t : ℂ) : ℂ :=
  (K : ℂ) / 2 * (T₀ / ((Real.Gamma (1 / 2 : ℝ) : ℂ) * (t - F) ^ (1 / 2 : ℂ))) + R t

/-- Definitional unfolding of `darbouxHalfBorel`. -/
theorem darbouxHalfBorel_def (F : ℂ) (K : ℤ) (T₀ : ℂ) (R : ℂ → ℂ) (t : ℂ) :
    darbouxHalfBorel F K T₀ R t =
      (K : ℂ) / 2 * (T₀ / ((Real.Gamma (1 / 2 : ℝ) : ℂ) * (t - F) ^ (1 / 2 : ℂ))) + R t := by rfl

/-- Conformally pulled-back Darboux singular model of the regularized Borel function near $s = 1$,
defined directly as `regularizedHalfBorel (darbouxHalfBorel F K T₀ R) (conformalPoleMap F s)`. -/
def conformalRegularizedBorel (F : ℂ) (K : ℤ) (T₀ : ℂ) (R : ℂ → ℂ) (s : ℂ) : ℂ :=
  regularizedHalfBorel (darbouxHalfBorel F K T₀ R) (conformalPoleMap F s)

/-- Definitional unfolding of `conformalRegularizedBorel`. -/
theorem conformalRegularizedBorel_def (F : ℂ) (K : ℤ) (T₀ : ℂ) (R : ℂ → ℂ) (s : ℂ) :
    conformalRegularizedBorel F K T₀ R s =
      regularizedHalfBorel (darbouxHalfBorel F K T₀ R) (conformalPoleMap F s) := by rfl

/-- On the selected sheet $\mathrm{Re}(i F^{1/2} (s - 1)) > 0$, pulling back `darbouxHalfBorel`
along `conformalPoleMap F` via `conformalPoleMap_sub_self` unfolds
$(t(s) - F)^{1/2} = i F^{1/2} (s - 1)$, producing a meromorphic simple-pole singularity at
$s = 1$. -/
theorem conformalRegularizedBorel_eq_of_re_I_mul_sub_pos {F T₀ : ℂ} {K : ℤ} {R : ℂ → ℂ}
    {s : ℂ} (hs : 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re) :
    conformalRegularizedBorel F K T₀ R s =
      (conformalPoleMap F s) ^ (1 / 2 : ℂ) *
        ((K : ℂ) / 2 *
            (T₀ / ((Real.sqrt Real.pi : ℂ) * (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)))) +
          R (conformalPoleMap F s)) := by
  rw [conformalRegularizedBorel_def, regularizedHalfBorel_def, darbouxHalfBorel_def,
    Real.Gamma_one_half_eq, ← Asymptotics.eq_cpow_half_of_sq_eq_of_re_pos
      (conformalPoleMap_sub_self F s).symm hs]

private lemma neBot_nhdsWithin_re_I_mul_sub_pos {F : ℂ} (hF : F ≠ 0) :
    (nhdsWithin (1 : ℂ) {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re}).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  let w : ℂ := Complex.I * F ^ (1 / 2 : ℂ)
  have hw : w ≠ 0 := mul_ne_zero Complex.I_ne_zero fun h0 ↦
    hF (by rw [Complex.cpow_eq_zero_iff] at h0; exact h0.1)
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨1 + ((ε / 2 : ℝ) : ℂ) * (‖w‖ : ℂ) * w⁻¹, ?_, ?_⟩
  · change 0 < (w * ((1 + ((ε / 2 : ℝ) : ℂ) * (‖w‖ : ℂ) * w⁻¹) - 1)).re
    have hmul : w * ((1 + ((ε / 2 : ℝ) : ℂ) * (‖w‖ : ℂ) * w⁻¹) - 1) =
        ((ε / 2 * ‖w‖ : ℝ) : ℂ) := by
      rw [add_sub_cancel_left]
      calc w * (((ε / 2 : ℝ) : ℂ) * (‖w‖ : ℂ) * w⁻¹)
          = ((ε / 2 : ℝ) : ℂ) * (‖w‖ : ℂ) * (w * w⁻¹) := by ring
        _ = ((ε / 2 * ‖w‖ : ℝ) : ℂ) := by rw [mul_inv_cancel₀ hw, mul_one]; push_cast; ring
    rw [hmul, Complex.ofReal_re]; positivity
  · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, norm_inv, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (norm_nonneg w), mul_assoc, mul_inv_cancel₀ hwnorm.ne', mul_one]
    linarith

/-- Darboux--conformal simple-pole residue theorem: if $F \in \mathrm{slitPlane}$ and $R$ is
continuous at $F$, then on the selected unfolded branch $\mathrm{Re}(i F^{1/2} (s - 1)) > 0$ we
have $(s - 1) \Phi(s) \to \frac{K T_0}{2 i \sqrt{\pi}}$ as $s \to 1$. -/
theorem tendsto_mul_sub_conformalRegularizedBorel {F T₀ : ℂ} {K : ℤ} {R : ℂ → ℂ}
    (hF : F ∈ Complex.slitPlane) (hR : ContinuousAt R F) :
    Tendsto (fun s : ℂ ↦ (s - 1) * conformalRegularizedBorel F K T₀ R s)
      (nhdsWithin (1 : ℂ) {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re})
      (nhds ((K : ℂ) * T₀ / (2 * Complex.I * (Real.sqrt Real.pi : ℂ)))) := by
  have hF0 : F ≠ 0 := Complex.slitPlane_ne_zero hF
  have hFsqrt : F ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h0; rw [Complex.cpow_eq_zero_iff] at h0; exact hF0 h0.1
  have hconf_cont : ContinuousAt (conformalPoleMap F) 1 := by
    have hfn : conformalPoleMap F = fun s : ℂ ↦ F - F * (s - 1) ^ 2 :=
      funext (conformalPoleMap_eq_sub_sq F)
    rw [hfn]
    fun_prop
  have hconf_one : conformalPoleMap F 1 = F := conformalPoleMap_one F
  have hsqrt : ContinuousAt (fun s : ℂ ↦ (conformalPoleMap F s) ^ (1 / 2 : ℂ)) 1 :=
    (continuousAt_cpow_const (b := (1 / 2 : ℂ)) (hconf_one.symm ▸ hF)).comp hconf_cont
  have hRcomp : ContinuousAt (fun s : ℂ ↦ R (conformalPoleMap F s)) 1 :=
    (hconf_one.symm ▸ hR).comp hconf_cont
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  let S : Set ℂ := {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re}
  let c : ℂ := (K : ℂ) * T₀ / (2 * Complex.I * (Real.sqrt Real.pi : ℂ))
  have hcongr :
      (fun s : ℂ ↦ (s - 1) * conformalRegularizedBorel F K T₀ R s) =ᶠ[nhdsWithin 1 S]
        (fun s : ℂ ↦
          (conformalPoleMap F s) ^ (1 / 2 : ℂ) * (F ^ (1 / 2 : ℂ))⁻¹ * c +
            (s - 1) * ((conformalPoleMap F s) ^ (1 / 2 : ℂ) * R (conformalPoleMap F s))) := by
    filter_upwards [self_mem_nhdsWithin] with s
      (hs : 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re)
    have hsub : s - 1 ≠ 0 := fun h0 ↦ by simp [h0] at hs
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    rw [conformalRegularizedBorel_eq_of_re_I_mul_sub_pos hs]
    dsimp only [c]
    field_simp
  rw [tendsto_congr' hcongr]
  have hlim1 : Tendsto (fun s : ℂ ↦ (conformalPoleMap F s) ^ (1 / 2 : ℂ) * (F ^ (1 / 2 : ℂ))⁻¹ * c)
      (nhdsWithin 1 S) (nhds (F ^ (1 / 2 : ℂ) * (F ^ (1 / 2 : ℂ))⁻¹ * c)) := by
    simpa [hconf_one] using tendsto_nhdsWithin_of_tendsto_nhds
      ((hsqrt.tendsto.mul tendsto_const_nhds).mul tendsto_const_nhds)
  have hlim2 : Tendsto
      (fun s : ℂ ↦ (s - 1) * ((conformalPoleMap F s) ^ (1 / 2 : ℂ) * R (conformalPoleMap F s)))
      (nhdsWithin 1 S) (nhds 0) := by
    have hcont : ContinuousAt
        (fun s : ℂ ↦ (s - 1) * ((conformalPoleMap F s) ^ (1 / 2 : ℂ) * R (conformalPoleMap F s)))
        1 := (continuousAt_id.sub continuousAt_const).mul (hsqrt.mul hRcomp)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have htarget : F ^ (1 / 2 : ℂ) * (F ^ (1 / 2 : ℂ))⁻¹ * c + 0 =
      (K : ℂ) * T₀ / (2 * Complex.I * (Real.sqrt Real.pi : ℂ)) := by
    rw [mul_inv_cancel₀ hFsqrt, one_mul, add_zero]
  simpa only [htarget] using hlim1.add hlim2

/-- Inverted Stokes-constant residue formula (`main.tex` Eq. (41)): if $F \in \mathrm{slitPlane}$,
$T_0 \neq 0$, $R$ is continuous at $F$, and $(s - 1) \Phi(s) \to \mathrm{res}$ as $s \to 1$ along
the selected unfolded branch $\mathrm{Re}(i F^{1/2} (s - 1)) > 0$, then
$\frac{2 i \sqrt{\pi}}{T_0} \mathrm{res} = K$. -/
theorem stokesConstant_eq_of_conformalResidue {F T₀ res : ℂ} {K : ℤ} {R : ℂ → ℂ}
    (hF : F ∈ Complex.slitPlane) (hT₀ : T₀ ≠ 0) (hR : ContinuousAt R F)
    (hres : Tendsto (fun s : ℂ ↦ (s - 1) * conformalRegularizedBorel F K T₀ R s)
      (nhdsWithin (1 : ℂ) {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re}) (nhds res)) :
    (2 * Complex.I * (Real.sqrt Real.pi : ℂ)) / T₀ * res = (K : ℂ) := by
  have : (nhdsWithin (1 : ℂ) {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re}).NeBot :=
    neBot_nhdsWithin_re_I_mul_sub_pos (Complex.slitPlane_ne_zero hF)
  have heq := tendsto_nhds_unique hres (tendsto_mul_sub_conformalRegularizedBorel hF hR)
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [heq]; field_simp [Complex.I_ne_zero]

/-- Rational Padé simple-pole residue identity: for polynomials $P, Q \in \mathbb{C}[X]$ such that
$Q(s_0) = 0$ and $Q'(s_0) \neq 0$, $(s - s_0) \frac{P(s)}{Q(s)} \to \frac{P(s_0)}{Q'(s_0)}$ as
$s \to s_0$ ($s \neq s_0$). -/
theorem tendsto_mul_sub_ratFunc_eval_simple_pole (P Q : Polynomial ℂ) {s₀ : ℂ}
    (hQ0 : Q.eval s₀ = 0) (hQ' : Q.derivative.eval s₀ ≠ 0) :
    Tendsto (fun s : ℂ ↦ (s - s₀) * (P.eval s / Q.eval s)) (nhdsWithin s₀ {s₀}ᶜ)
      (nhds (P.eval s₀ / Q.derivative.eval s₀)) := by
  have hslope : Tendsto (fun s : ℂ ↦ Q.eval s / (s - s₀)) (nhdsWithin s₀ {s₀}ᶜ)
      (nhds (Q.derivative.eval s₀)) :=
    (Q.hasDerivAt s₀).tendsto_slope.congr fun s ↦ by rw [slope_def_field, hQ0, sub_zero]
  have hinv : Tendsto (fun s : ℂ ↦ (s - s₀) / Q.eval s) (nhdsWithin s₀ {s₀}ᶜ)
      (nhds (Q.derivative.eval s₀)⁻¹) := by simpa [inv_div] using hslope.inv₀ hQ'
  have hP : Tendsto (fun s : ℂ ↦ P.eval s) (nhdsWithin s₀ {s₀}ᶜ) (nhds (P.eval s₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (P.hasDerivAt s₀).continuousAt.tendsto
  simpa only [div_eq_mul_inv] using (hP.mul hinv).congr fun s ↦ by ring

/-- Conformal Padé basepoint-to-pole correspondence and Stokes-constant residue limit
(`main.tex` lines 554--578): under `conformalPoleMap F`, the Padé expansion basepoint $s = 0$
maps biholomorphically to the Borel origin $t = 0$ with nonzero derivative $2 F$ (when $F \neq 0$),
the branch point $t = F$ lies at $s = 1$, and for any rational Padé approximant $P / Q$ with a
simple pole at $s = 1$ ($Q(1) = 0$, $Q'(1) \neq 0$), the scaled residue limit extracts
$\frac{2 i \sqrt{\pi}}{T_0} \frac{P(1)}{Q'(1)}$. -/
theorem conformalPade_stokesConstant_tendsto (P Q : Polynomial ℂ) {F T₀ : ℂ}
    (hF : F ≠ 0) (hT₀ : T₀ ≠ 0) (hQ0 : Q.eval 1 = 0) (hQ' : Q.derivative.eval 1 ≠ 0) :
    conformalPoleMap F 0 = 0 ∧
      HasDerivAt (conformalPoleMap F) (2 * F) 0 ∧
      2 * F ≠ 0 ∧
      conformalPoleMap F 1 = F ∧
      Tendsto
        (fun s : ℂ ↦
          (2 * Complex.I * (Real.sqrt Real.pi : ℂ)) / T₀ *
            ((s - 1) * (P.eval s / Q.eval s)))
        (nhdsWithin 1 {1}ᶜ)
        (nhds ((2 * Complex.I * (Real.sqrt Real.pi : ℂ)) / T₀ *
          (P.eval 1 / Q.derivative.eval 1))) := by
  have _ := hT₀
  have hderiv := hasDerivAt_conformalPoleMap_basepoint F
  exact ⟨conformalPoleMap_basepoint F, hderiv.1, hderiv.2 hF, conformalPoleMap_one F,
    (tendsto_mul_sub_ratFunc_eval_simple_pole P Q hQ0 hQ').const_mul _⟩

/-- Exact Stokes-constant extraction from a conformal Padé approximant `P / Q` (`main.tex`
Eq. (41)): if $F \in \mathrm{slitPlane}$, $T_0 \neq 0$, $R$ is continuous at $F$, $P / Q$ has a
simple pole at $s = 1$ ($Q(1) = 0$, $Q'(1) \neq 0$), and $P / Q$ matches
`conformalRegularizedBorel` up to a remainder $o((s - 1)^{-1})$ on the unfolded sheet
$\mathrm{Re}(i F^{1/2} (s - 1)) > 0$, then
$\frac{2 i \sqrt{\pi}}{T_0} \frac{P(1)}{Q'(1)} = K$. -/
theorem conformalPade_stokesConstant_eq (P Q : Polynomial ℂ) {F T₀ : ℂ} {K : ℤ} {R : ℂ → ℂ}
    (hF : F ∈ Complex.slitPlane) (hT₀ : T₀ ≠ 0) (hR : ContinuousAt R F)
    (hQ0 : Q.eval 1 = 0) (hQ' : Q.derivative.eval 1 ≠ 0)
    (happrox : Tendsto
      (fun s : ℂ ↦ (s - 1) * (P.eval s / Q.eval s - conformalRegularizedBorel F K T₀ R s))
      (nhdsWithin (1 : ℂ) {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re}) (nhds 0)) :
    (2 * Complex.I * (Real.sqrt Real.pi : ℂ)) / T₀ *
      (P.eval 1 / Q.derivative.eval 1) = (K : ℂ) := by
  have hsub : {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re} ⊆ {(1 : ℂ)}ᶜ :=
    fun s hs hEq ↦ by rw [Set.mem_singleton_iff] at hEq; simp [hEq] at hs
  have hpade := (tendsto_mul_sub_ratFunc_eval_simple_pole P Q hQ0 hQ').mono_left
    (nhdsWithin_mono 1 hsub)
  exact stokesConstant_eq_of_conformalResidue hF hT₀ hR
    (by simpa only [sub_zero] using (hpade.sub happrox).congr fun s ↦ by ring)

/-- Diagonal $[M/M]$ Padé approximant predicate at $s = 0$ for a power series $a : \mathbb{N} \to
\mathbb{C}$ (`main.tex` lines 567--571): $\deg P \le M$, $\deg Q \le M$, $Q(0) \neq 0$, and the
linearized remainder $P(X) - Q(X) \sum_{k=0}^{2M} a_k X^k$ vanishes to order $> 2M$ at $s = 0$. -/
def IsDiagonalPade (M : ℕ) (a : ℕ → ℂ) (P Q : Polynomial ℂ) : Prop :=
  P.natDegree ≤ M ∧ Q.natDegree ≤ M ∧ Q.eval 0 ≠ 0 ∧
    ∀ n ≤ 2 * M,
      (P - Q * ∑ k ∈ Finset.range (2 * M + 1), Polynomial.C (a k) * Polynomial.X ^ k).coeff n = 0

/-- Definitional unfolding of `IsDiagonalPade`. -/
theorem isDiagonalPade_def (M : ℕ) (a : ℕ → ℂ) (P Q : Polynomial ℂ) :
    IsDiagonalPade M a P Q ↔
      P.natDegree ≤ M ∧ Q.natDegree ≤ M ∧ Q.eval 0 ≠ 0 ∧
        ∀ n ≤ 2 * M,
          (P - Q * ∑ k ∈ Finset.range (2 * M + 1),
            Polynomial.C (a k) * Polynomial.X ^ k).coeff n = 0 :=
  Iff.rfl

/-- Uniqueness of the diagonal $[M/M]$ Padé rational function: any two diagonal Padé pairs
$(P_1, Q_1)$ and $(P_2, Q_2)$ of the same series $a$ satisfy $P_1 Q_2 = P_2 Q_1$ in
$\mathbb{C}[X]$. -/
theorem isDiagonalPade_mul_eq {M : ℕ} {a : ℕ → ℂ} {P₁ Q₁ P₂ Q₂ : Polynomial ℂ}
    (h₁ : IsDiagonalPade M a P₁ Q₁) (h₂ : IsDiagonalPade M a P₂ Q₂) :
    P₁ * Q₂ = P₂ * Q₁ := by
  let S : Polynomial ℂ := ∑ k ∈ Finset.range (2 * M + 1), Polynomial.C (a k) * Polynomial.X ^ k
  have hdeg : (P₁ * Q₂ - P₂ * Q₁).natDegree ≤ 2 * M := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (Polynomial.natDegree_mul_le.trans (by have := h₁.1; have := h₂.2.1; omega))
      (Polynomial.natDegree_mul_le.trans (by have := h₂.1; have := h₁.2.1; omega)))
  refine sub_eq_zero.mp ?_
  ext n
  by_cases hn : n ≤ 2 * M
  · have hid : P₁ * Q₂ - P₂ * Q₁ = (P₁ - Q₁ * S) * Q₂ - (P₂ - Q₂ * S) * Q₁ := by ring
    rw [hid, Polynomial.coeff_sub, Polynomial.coeff_mul, Polynomial.coeff_mul,
      Finset.sum_eq_zero fun x hx ↦ by
        rw [h₁.2.2.2 x.1 (by linarith [Finset.mem_antidiagonal.mp hx]), zero_mul],
      Finset.sum_eq_zero fun x hx ↦ by
        rw [h₂.2.2.2 x.1 (by linarith [Finset.mem_antidiagonal.mp hx]), zero_mul],
      sub_zero, Polynomial.coeff_zero]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_of_not_le hn)),
      Polynomial.coeff_zero]

/-- Exact rational-model Stokes constant extraction from a diagonal $[M/M]$ Padé approximant: if
`conformalRegularizedBorel` coincides near $s = 1$ (on the unfolded sheet) with a rational Darboux
model $A / B$ of degree $\le M$ that itself satisfies `IsDiagonalPade M a A B`, then any diagonal
Padé approximant $(P, Q)$ of $a$ with a simple pole at $s = 1$ ($Q(1) = 0$, $Q'(1) \neq 0$)
satisfies $\frac{2 i \sqrt{\pi}}{T_0} \frac{P(1)}{Q'(1)} = K$. -/
theorem conformalPade_exact_rational_stokesConstant_eq {M : ℕ} {a : ℕ → ℂ}
    {A B P Q : Polynomial ℂ} {F T₀ : ℂ} {K : ℤ} {R : ℂ → ℂ}
    (hF : F ∈ Complex.slitPlane) (hT₀ : T₀ ≠ 0) (hR : ContinuousAt R F)
    (hAB : IsDiagonalPade M a A B) (hPQ : IsDiagonalPade M a P Q)
    (hQ0 : Q.eval 1 = 0) (hQ' : Q.derivative.eval 1 ≠ 0)
    (hB_ne : ∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, B.eval s ≠ 0)
    (hmodel : Tendsto
      (fun s : ℂ ↦ (s - 1) * (A.eval s / B.eval s - conformalRegularizedBorel F K T₀ R s))
      (nhdsWithin (1 : ℂ) {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re}) (nhds 0)) :
    (2 * Complex.I * (Real.sqrt Real.pi : ℂ)) / T₀ *
      (P.eval 1 / Q.derivative.eval 1) = (K : ℂ) := by
  have hmul := isDiagonalPade_mul_eq hPQ hAB
  have hQ_ne : ∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, Q.eval s ≠ 0 :=
    ((((Q.hasDerivAt 1).tendsto_slope.congr fun s ↦ by
      rw [slope_def_field, hQ0, sub_zero]).eventually_ne hQ').mono fun s hs h0 ↦ by simp [h0] at hs)
  have hsub : {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re} ⊆ {(1 : ℂ)}ᶜ :=
    fun s hs hEq ↦ by rw [Set.mem_singleton_iff] at hEq; simp [hEq] at hs
  have heq_ev :
      (fun s : ℂ ↦ (s - 1) * (P.eval s / Q.eval s - conformalRegularizedBorel F K T₀ R s))
        =ᶠ[nhdsWithin (1 : ℂ) {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re}]
      (fun s : ℂ ↦ (s - 1) * (A.eval s / B.eval s - conformalRegularizedBorel F K T₀ R s)) := by
    filter_upwards [(hB_ne.and hQ_ne).filter_mono (nhdsWithin_mono 1 hsub)] with s ⟨hsB, hsQ⟩
    have hpoly : P.eval s * B.eval s = A.eval s * Q.eval s := by
      simpa only [Polynomial.eval_mul] using congrArg (Polynomial.eval s) hmul
    rw [(div_eq_div_iff hsQ hsB).mpr hpoly]
  exact conformalPade_stokesConstant_eq P Q hF hT₀ hR hQ0 hQ' (hmodel.congr' heq_ev.symm)

/-- Unconditional joint-hypothesis witness for `IsDiagonalPade`,
`conformalPade_stokesConstant_eq`, and `conformalPade_exact_rational_stokesConstant_eq` at
$M = 1$, $F = 1$, $K = 1$, $T_0 = 2 i \sqrt{\pi}$, $A / B = -1 / (1 - X)$,
$P / Q = -2 / (2 (1 - X))$. -/
theorem conformalPade_exact_rational_stokesConstant_witness :
    ∃ (M : ℕ) (a : ℕ → ℂ) (A B P Q : Polynomial ℂ) (F T₀ : ℂ) (K : ℤ) (R : ℂ → ℂ),
      F ∈ Complex.slitPlane ∧ T₀ ≠ 0 ∧ ContinuousAt R F ∧
        IsDiagonalPade M a A B ∧ IsDiagonalPade M a P Q ∧
        Q.eval 1 = 0 ∧ Q.derivative.eval 1 ≠ 0 ∧
        (∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, B.eval s ≠ 0) ∧
        Tendsto
          (fun s : ℂ ↦ (s - 1) * (A.eval s / B.eval s - conformalRegularizedBorel F K T₀ R s))
          (nhdsWithin (1 : ℂ) {s : ℂ | 0 < (Complex.I * F ^ (1 / 2 : ℂ) * (s - 1)).re})
          (nhds 0) ∧
        (2 * Complex.I * (Real.sqrt Real.pi : ℂ)) / T₀ *
          (P.eval 1 / Q.derivative.eval 1) = (K : ℂ) := by
  let a : ℕ → ℂ := fun _ ↦ -1
  let A : Polynomial ℂ := -1; let B : Polynomial ℂ := 1 - Polynomial.X
  let P : Polynomial ℂ := -2; let Q : Polynomial ℂ := 2 * (1 - Polynomial.X)
  let T₀ : ℂ := 2 * Complex.I * (Real.sqrt Real.pi : ℂ); let R : ℂ → ℂ := fun _ ↦ 0
  have hS : ∑ k ∈ Finset.range (2 * 1 + 1), Polynomial.C (a k) * Polynomial.X ^ k =
      -(1 + Polynomial.X + Polynomial.X ^ 2) := by
    simp only [a, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, map_neg, map_one]
    ring
  have hAB : IsDiagonalPade 1 a A B := by
    refine ⟨by simp [A], (Polynomial.natDegree_sub_le _ _).trans (by simp), by simp [B],
      fun n hn ↦ ?_⟩
    rw [hS, show A - B * -(1 + Polynomial.X + Polynomial.X ^ 2) = -(Polynomial.X ^ 3) by
      dsimp [A, B]; ring]
    rcases n with _ | _ | _ | n <;> simp at hn ⊢
  have hPQ : IsDiagonalPade 1 a P Q := by
    have hQd : Q.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans
      (by simpa using (Polynomial.natDegree_sub_le (1 : Polynomial ℂ) Polynomial.X).trans (by simp))
    refine ⟨by simp [P], hQd, by norm_num [Q], fun n hn ↦ ?_⟩
    rw [hS, show P - Q * -(1 + Polynomial.X + Polynomial.X ^ 2) = -(2 * Polynomial.X ^ 3) by
      dsimp [P, Q]; ring]
    rcases n with _ | _ | _ | n <;> simp at hn ⊢
  have hF : (1 : ℂ) ∈ Complex.slitPlane := by simp
  have hT₀ : T₀ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
  have hQ0 : Q.eval 1 = 0 := by simp [Q]
  have hQ' : Q.derivative.eval 1 ≠ 0 := by
    rw [show Q.derivative = -2 by simp [Q, Polynomial.derivative_sub]]; norm_num
  have hB_ne : ∀ᶠ s in nhdsWithin (1 : ℂ) {1}ᶜ, B.eval s ≠ 0 :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun s hs h0 ↦ hs (by
      simp only [B, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_eq_zero] at h0
      exact h0.symm)
  have hmodel : Tendsto
      (fun s : ℂ ↦ (s - 1) * (A.eval s / B.eval s - conformalRegularizedBorel 1 1 T₀ R s))
      (nhdsWithin (1 : ℂ) {s : ℂ | 0 < (Complex.I * (1 : ℂ) ^ (1 / 2 : ℂ) * (s - 1)).re})
      (nhds 0) := by
    have hcongr :
        (fun s : ℂ ↦ (s - 1) * (A.eval s / B.eval s - conformalRegularizedBorel 1 1 T₀ R s)) =ᶠ[
          nhdsWithin (1 : ℂ) {s : ℂ | 0 < (Complex.I * (1 : ℂ) ^ (1 / 2 : ℂ) * (s - 1)).re}]
        (fun s : ℂ ↦ 1 - (conformalPoleMap 1 s) ^ (1 / 2 : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with s
        (hs : 0 < (Complex.I * (1 : ℂ) ^ (1 / 2 : ℂ) * (s - 1)).re)
      have hs1 : s - 1 ≠ 0 := fun h0 ↦ by simp [h0] at hs
      have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
      rw [conformalRegularizedBorel_eq_of_re_I_mul_sub_pos hs]
      dsimp [A, B, T₀, R]; simp only [Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_sub,
        Polynomial.eval_X, Int.cast_one, Complex.one_cpow, mul_one, add_zero]
      rw [show 1 - s = -(s - 1) by ring]; field_simp [hs1, Complex.I_ne_zero, hpi]
    rw [tendsto_congr' hcongr]
    have hconf : ContinuousAt (conformalPoleMap 1) 1 := by
      rw [show conformalPoleMap 1 = fun s : ℂ ↦ 1 - 1 * (s - 1) ^ 2 from
        funext (conformalPoleMap_eq_sub_sq 1)]; fun_prop
    have hsqrt : ContinuousAt (fun s : ℂ ↦ 1 - (conformalPoleMap 1 s) ^ (1 / 2 : ℂ)) 1 :=
      continuousAt_const.sub ((continuousAt_cpow_const (b := (1 / 2 : ℂ))
        (by rw [conformalPoleMap_one]; exact hF)).comp hconf)
    simpa [conformalPoleMap_one] using tendsto_nhdsWithin_of_tendsto_nhds hsqrt.tendsto
  exact ⟨1, a, A, B, P, Q, 1, T₀, 1, R, hF, hT₀, continuousAt_const, hAB, hPQ, hQ0, hQ', hB_ne,
    hmodel, conformalPade_exact_rational_stokesConstant_eq hF hT₀ continuousAt_const
      hAB hPQ hQ0 hQ' hB_ne hmodel⟩

/-! ### Thimble Orientation-Sign Invariance -/

/-- Reoriented Picard--Lefschetz intersection number $n'_k = \sigma_k n_k$ under thimble
orientation signs $\sigma : I \to \mathbb{Z}$. -/
@[expose] def reorientIntersection {I : Type*} (σ n : I → ℤ) (k : I) : ℤ := σ k * n k

/-- Definitional unfolding of `reorientIntersection`. -/
theorem reorientIntersection_def {I : Type*} (σ n : I → ℤ) (k : I) :
    reorientIntersection σ n k = σ k * n k := by rfl

/-- Reoriented transseries sector coefficients $T'_m^{(k)} = \sigma_k T_m^{(k)}$ under thimble
orientation signs $\sigma : I \to \mathbb{Z}$. -/
@[expose] def reorientTransseries {I : Type*} (σ : I → ℤ) (T : I → ℕ → ℂ) (k : I) (m : ℕ) : ℂ :=
  (σ k : ℂ) * T k m

/-- Definitional unfolding of `reorientTransseries`. -/
theorem reorientTransseries_def {I : Type*} (σ : I → ℤ) (T : I → ℕ → ℂ) (k : I) (m : ℕ) :
    reorientTransseries σ T k m = (σ k : ℂ) * T k m := by rfl

/-- Reoriented Stokes matrix $K'_{jk} = \sigma_j \sigma_k K_{jk}$ under thimble orientation signs
$\sigma : I \to \mathbb{Z}$. -/
@[expose] def reorientStokesMatrix {I : Type*} (σ : I → ℤ) (K : I → I → ℤ) (j k : I) : ℤ :=
  σ j * σ k * K j k

/-- Definitional unfolding of `reorientStokesMatrix`. -/
theorem reorientStokesMatrix_def {I : Type*} (σ : I → ℤ) (K : I → I → ℤ) (j k : I) :
    reorientStokesMatrix σ K j k = σ j * σ k * K j k := by rfl

/-- Transseries sector terms $n_k T_m^{(k)}$ are strictly invariant under arbitrary thimble
orientation reversals $\sigma_k \in \{\pm 1\}$ ($\sigma_k^2 = 1$). -/
theorem reorient_transseries_term_invariant {I : Type*} {σ n : I → ℤ}
    (hσ : ∀ i : I, σ i ^ 2 = 1) (T : I → ℕ → ℂ) (k : I) (m : ℕ) :
    (reorientIntersection σ n k : ℂ) * reorientTransseries σ T k m = (n k : ℂ) * T k m := by
  dsimp only [reorientIntersection, reorientTransseries]; push_cast
  calc (σ k : ℂ) * (n k : ℂ) * ((σ k : ℂ) * T k m)
      = ((σ k : ℂ) ^ 2) * ((n k : ℂ) * T k m) := by ring
    _ = (n k : ℂ) * T k m := by rw [show ((σ k : ℂ)) ^ 2 = 1 from mod_cast hσ k, one_mul]

/-- Under thimble orientation signs $\sigma_i^2 = 1$, the combination $K'_{jk} T_0^{\prime(k)}$ is
independent of the target orientation $\sigma_k$ and transforms purely by $\sigma_j$ (in particular,
it is strictly invariant when $\sigma_j = 1$), while preserving `IsAdjacentStokes`. -/
theorem reorient_stokes_leading_mul {I : Type*} {σ : I → ℤ} (hσ : ∀ i : I, σ i ^ 2 = 1)
    (K : I → I → ℤ) (T : I → ℕ → ℂ) (j k : I) :
    ((reorientStokesMatrix σ K j k : ℂ) * reorientTransseries σ T k 0 =
        (σ j : ℂ) * ((K j k : ℂ) * T k 0)) ∧
      (σ j = 1 →
        (reorientStokesMatrix σ K j k : ℂ) * reorientTransseries σ T k 0 =
          (K j k : ℂ) * T k 0) ∧
      (IsAdjacentStokes (reorientStokesMatrix σ K) j k ↔ IsAdjacentStokes K j k) := by
  have hmul : (reorientStokesMatrix σ K j k : ℂ) * reorientTransseries σ T k 0 =
      (σ j : ℂ) * ((K j k : ℂ) * T k 0) := by
    dsimp only [reorientStokesMatrix, reorientTransseries]; push_cast
    calc (σ j : ℂ) * (σ k : ℂ) * (K j k : ℂ) * ((σ k : ℂ) * T k 0)
        = ((σ k : ℂ) ^ 2) * ((σ j : ℂ) * ((K j k : ℂ) * T k 0)) := by ring
      _ = (σ j : ℂ) * ((K j k : ℂ) * T k 0) := by
          rw [show ((σ k : ℂ)) ^ 2 = 1 from mod_cast hσ k, one_mul]
  refine ⟨hmul, fun h1 ↦ by rw [hmul, h1, Int.cast_one, one_mul], ?_⟩
  rw [isAdjacentStokes_iff, isAdjacentStokes_iff, reorientStokesMatrix]
  exact mul_ne_zero_iff.trans ⟨fun h ↦ h.2, fun h ↦ ⟨mul_ne_zero
    (fun h0 ↦ by have := hσ j; simp [h0] at this)
    (fun h0 ↦ by have := hσ k; simp [h0] at this), h⟩⟩

/-- Equivariance of the Picard--Lefschetz Stokes jump $n_k \mapsto n_k + n_j K_{jk}$ under thimble
orientation reversals $\sigma_i^2 = 1$:
$n'_k + n'_j K'_{jk} = \sigma_k (n_k + n_j K_{jk})$. -/
theorem reorient_stokes_jump_equivariant {I : Type*} {σ n : I → ℤ}
    (hσ : ∀ i : I, σ i ^ 2 = 1) (K : I → I → ℤ) (j k : I) :
    reorientIntersection σ n k + reorientIntersection σ n j * reorientStokesMatrix σ K j k =
      σ k * (n k + n j * K j k) := by
  dsimp only [reorientIntersection, reorientStokesMatrix]
  calc σ k * n k + σ j * n j * (σ j * σ k * K j k)
      = σ k * n k + σ j ^ 2 * (σ k * (n j * K j k)) := by ring
    _ = σ k * (n k + n j * K j k) := by rw [hσ j, one_mul]; ring

end

end Papers.arxiv_2606_28271
