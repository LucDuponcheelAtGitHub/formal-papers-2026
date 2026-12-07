module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_03685.FisherInfo

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Statistics.Asymptotic.MEstimator
import PaperLib.Statistics.Asymptotic.UniformSLLN
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson Score CLT, Limit Log-Likelihood, and Estimator Consistency

Asymptotic building blocks for Poisson Makeham boundary testing under `AssumptionsA1toA4`:

1. Chebyshev weak law for standardized death counts `D_{i,n} / n ->_P e_bar_i h_i` and the
   multivariate score central limit theorem `S_n ->_d N_{p+1}(0, I)` via
   characteristic functions and Cramér--Wold projections, plus `W_n ->_d N(0, j_eff)`.
2. Kullback--Leibler limit log-likelihood `limitLogLik`, nonpositivity, continuity, strict global
   identifiability (`IsWellSeparatedMaximizer`), uniform convergence in probability of
   `n^{-1} (ell_n(κ, θ) - ell_n(0, θ_0))`, and consistency in probability of both `theta0_hat n`
   and `(kappa_hat n, theta_hat n)`.

## Main declarations

* `Papers.arxiv_2610_03685.stdPoissonResid`: standardized Poisson count residual.
* `Papers.arxiv_2610_03685.efficientScore`: normalized efficient score `W_n`.
* `Papers.arxiv_2610_03685.poissonCount_div_sub_rate_tendstoInMeasure`: Chebyshev WLLN for
  Poisson counts.
* `Papers.arxiv_2610_03685.normScore_tendstoInDistribution`: multivariate score CLT `S_n ->_d S`.
* `Papers.arxiv_2610_03685.efficientScore_tendstoInDistribution`: `W_n ->_d N(0, j_eff)`.
* `Papers.arxiv_2610_03685.limitLogLik`: asymptotic Kullback--Leibler criterion `ℓ_∞(κ, θ)`.
* `Papers.arxiv_2610_03685.theta0_hat_consistent`,
  `Papers.arxiv_2610_03685.full_hat_consistent`: consistency in probability of the restricted
  and unrestricted approximate MLEs.

## Source correspondence

* Appendix B.1 and Appendix B.2 in `main.tex` (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

/-! ### 1. Standardized Poisson Score CLT and Weak Law of Large Numbers -/

section PoissonScoreAndLLN

variable {m p : ℕ}

/-- Standardized scalar Poisson residual `(D_i - n e_bar_i h_i) / √(n e_bar_i h_i)` at age `i`. -/
def stdPoissonResid (M : MakehamModel m p) (n : ℕ) (i : Fin m) (d : Fin m → ℕ) : ℝ :=
  ((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) /
    Real.sqrt ((n : ℝ) * M.eBar i * M.h i M.theta0)

theorem stdPoissonResid_def (M : MakehamModel m p) (n : ℕ) (i : Fin m) (d : Fin m → ℕ) :
    stdPoissonResid M n i d =
      ((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) /
        Real.sqrt ((n : ℝ) * M.eBar i * M.h i M.theta0) := by
  unfold stdPoissonResid; rfl

/-- Normalized efficient score `W_n = S_{κ,n} - i_{θκ}^⊤ I_{θθ}^{-1} S_{θ,n}`. -/
def efficientScore (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) : ℝ :=
  normScore M n d 0 -
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M),
      tailVec (normScore M n d)⟫

theorem efficientScore_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) :
    efficientScore M n d = normScore M n d 0 -
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M),
        tailVec (normScore M n d)⟫ := by
  unfold efficientScore; rfl

/-- Weight vector `c_eff = (1, - I_{θθ}^{-1} i_{θκ})` representing `W_n = ⟪c_eff, S_n⟫`. -/
def efficientScoreDir (M : MakehamModel m p) : EuclideanSpace ℝ (Fin (p + 1)) :=
  consVec 1 (-Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M))

theorem efficientScoreDir_def (M : MakehamModel m p) :
    efficientScoreDir M =
      consVec 1 (-Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M)) := by
  unfold efficientScoreDir; rfl

lemma efficientScore_eq_inner (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) :
    efficientScore M n d = ⟪efficientScoreDir M, normScore M n d⟫ := by
  rw [efficientScore_def, efficientScoreDir_def]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    consVec_zero, consVec_succ, mul_one, tailVec_apply]
  have htail :
      (∑ x : Fin p,
          (normScore M n d) x.succ *
            (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹) (infoThetaKappa M)) x) =
        -∑ x : Fin p,
          (normScore M n d) x.succ *
            ((Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹) (infoThetaKappa M)) x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_neg]
  linarith [htail]

lemma measurable_normScore (M : MakehamModel m p) (n : ℕ) :
    Measurable (normScore M n) := by
  rw [show normScore M n = fun d ↦ ∑ i : Fin m,
      (((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) /
        (Real.sqrt (n : ℝ) * M.h i M.theta0)) • scoreBasis M i from
    funext fun d ↦ normScore_def M n d]
  fun_prop

lemma measurable_efficientScore (M : MakehamModel m p) (n : ℕ) :
    Measurable (efficientScore M n) := by
  have h1 : Measurable (normScore M n) := measurable_normScore M n
  have h2 : Measurable (fun d ↦ ⟪efficientScoreDir M, normScore M n d⟫) :=
    (continuous_const.inner continuous_id).measurable.comp h1
  simpa only [← efficientScore_eq_inner] using h2

/-- Chebyshev weak law for Poisson count residuals under `poissonExperiment M n κ θ`. -/
lemma poissonCount_div_sub_rate_tendstoInMeasure (M : MakehamModel m p) {κ : ℝ}
    {θ : EuclideanSpace ℝ (Fin p)} (hκθ : ∀ i : Fin m, 0 ≤ totalHazard M κ θ i)
    (i : Fin m) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n κ θ).real
      {d : Fin m → ℕ | ε ≤ |(d i : ℝ) / (n : ℝ) - M.eBar i * totalHazard M κ θ i|})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (show Tendsto (fun n : ℕ ↦
        M.eBar i * totalHazard M κ θ i / ((n : ℝ) * ε ^ 2)) atTop (𝓝 0) by
      have h1 : (fun n : ℕ ↦ M.eBar i * totalHazard M κ θ i / ((n : ℝ) * ε ^ 2)) =
          fun n : ℕ ↦ (M.eBar i * totalHazard M κ θ i / ε ^ 2) * ((n : ℝ)⁻¹) := by
        ext n; ring
      rw [h1]
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (M.eBar i * totalHazard M κ θ i / ε ^ 2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let r : ℝ≥0 := poissonRate M n κ θ i
  have hr_coe : (r : ℝ) = (n : ℝ) * M.eBar i * totalHazard M κ θ i :=
    poissonRate_coe_of_nonneg M n κ θ i (hκθ i)
  have hmp : MeasurePreserving (fun d : Fin m → ℕ ↦ d i)
      (poissonExperiment M n κ θ) (poissonMeasure r) := by
    rw [poissonExperiment_def]
    exact measurePreserving_eval (fun j ↦ poissonMeasure (poissonRate M n κ θ j)) i
  let X : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have hX_mem : MemLp X 2 (poissonMeasure r) := by
    have hm1 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (poissonMeasure r) := by
      have hcast := TauCeti.Probability.memLp_id_map_cast_poissonMeasure r 2
      exact (memLp_map_measure_iff hcast.aestronglyMeasurable
        (by fun_prop : AEMeasurable (Nat.cast : ℕ → ℝ) (poissonMeasure r))).mp hcast
    have hmul : MemLp (fun k : ℕ ↦ (n : ℝ)⁻¹ * (k : ℝ)) 2 (poissonMeasure r) :=
      hm1.const_mul ((n : ℝ)⁻¹)
    simpa [X, div_eq_mul_inv, mul_comm] using hmul
  have hX_mean : (poissonMeasure r)[X] = M.eBar i * totalHazard M κ θ i := by
    change ∫ k : ℕ, (k : ℝ) / (n : ℝ) ∂poissonMeasure r = _
    rw [integral_div, integral_natCast_poissonMeasure, hr_coe]
    field_simp [hn_pos.ne']
  have hX_var : variance X (poissonMeasure r) = M.eBar i * totalHazard M κ θ i / (n : ℝ) := by
    change variance (fun k : ℕ ↦ (k : ℝ) * (n : ℝ)⁻¹) (poissonMeasure r) = _
    rw [variance_mul_const, variance_natCast_poissonMeasure, hr_coe]
    field_simp [hn_pos.ne']
  have hcheb := meas_ge_le_variance_div_sq hX_mem hε
  rw [hX_mean, hX_var] at hcheb
  have hpre : {d : Fin m → ℕ | ε ≤ |(d i : ℝ) / (n : ℝ) - M.eBar i * totalHazard M κ θ i|} =
      (fun d : Fin m → ℕ ↦ d i) ⁻¹'
        {k : ℕ | ε ≤ |(k : ℝ) / (n : ℝ) - M.eBar i * totalHazard M κ θ i|} := rfl
  rw [Measure.real, hpre, hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  have hnn : 0 ≤ M.eBar i * totalHazard M κ θ i / (n : ℝ) / ε ^ 2 :=
    div_nonneg (div_nonneg (mul_nonneg (M.eBar_pos i).le (hκθ i)) hn_pos.le) (sq_nonneg ε)
  rw [ENNReal.toReal_ofReal hnn] at htoReal
  exact htoReal.trans_eq (by ring)

/-- Cubic remainder bound `‖cexp (u * I) - (1 + u * I - u ^ 2 / 2)‖ ≤ |u| ^ 3 / 6` for `u : ℝ`. -/
private lemma norm_exp_mul_I_sub_quadratic_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2)‖ ≤
      |u| ^ 3 / 6 := by
  have hlin : ∀ v : ℝ,
      ‖Complex.exp ((v : ℂ) * Complex.I) - (1 + (v : ℂ) * Complex.I)‖ ≤ v ^ 2 / 2 := by
    intro v
    wlog hv : 0 ≤ v generalizing v
    · have hconj : starRingEnd ℂ (Complex.exp (((-v : ℝ) : ℂ) * Complex.I) -
            (1 + ((-v : ℝ) : ℂ) * Complex.I)) =
          Complex.exp ((v : ℂ) * Complex.I) - (1 + (v : ℂ) * Complex.I) := by
        simp [← Complex.exp_conj]
      rw [← hconj, RCLike.norm_conj, ← neg_sq v]
      exact this (-v) (by linarith)
    let f : ℝ → ℂ := fun x ↦ Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I)
    let f' : ℝ → ℂ := fun x ↦ (Complex.exp ((x : ℂ) * Complex.I) - 1) * Complex.I
    have hf : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x ↦ by
      have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I))
          (Complex.exp ((x : ℂ) * Complex.I) * (1 * Complex.I)) x :=
        (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I).cexp
      have hp : HasDerivAt (fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I) (0 + 1 * Complex.I) x :=
        (hasDerivAt_const x (1 : ℂ)).add (Complex.ofRealCLM.hasDerivAt.mul_const Complex.I)
      exact (hexp.sub hp).congr_deriv (by dsimp only [f']; ring)
    have hB (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt)
      (by simp [f]) hB (fun x hx ↦ ?_) ⟨hv, le_rfl⟩
    simp only [f', norm_mul, Complex.norm_I, mul_one]
    simpa [mul_comm, Real.norm_eq_abs, abs_of_nonneg hx.1] using
      Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
  wlog hu : 0 ≤ u generalizing u
  · have hconj : starRingEnd ℂ (Complex.exp (((-u : ℝ) : ℂ) * Complex.I) -
          (1 + ((-u : ℝ) : ℂ) * Complex.I - ((-u : ℝ) : ℂ) ^ 2 / 2)) =
        Complex.exp ((u : ℂ) * Complex.I) - (1 + (u : ℂ) * Complex.I - (u : ℂ) ^ 2 / 2) := by
      simp [← Complex.exp_conj, map_ofNat]
    rw [← hconj, RCLike.norm_conj, ← abs_neg u]
    exact this (-u) (by linarith)
  let g : ℝ → ℂ := fun x ↦
    Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2)
  let g' : ℝ → ℂ := fun x ↦
    (Complex.exp ((x : ℂ) * Complex.I) - (1 + (x : ℂ) * Complex.I)) * Complex.I
  have hg : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have hc : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hsq : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2 / 2) (x : ℂ) x :=
      ((hc.pow 2).div_const 2).congr_deriv (by push_cast; ring)
    have hpoly : HasDerivAt (fun y : ℝ ↦ (1 : ℂ) + (y : ℂ) * Complex.I - (y : ℂ) ^ 2 / 2)
        (0 + 1 * Complex.I - (x : ℂ)) x :=
      ((hasDerivAt_const x (1 : ℂ)).add (hc.mul_const Complex.I)).sub hsq
    have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp ((y : ℂ) * Complex.I))
        (Complex.exp ((x : ℂ) * Complex.I) * ((1 : ℂ) * Complex.I)) x :=
      (hc.mul_const Complex.I).cexp
    refine (hexp.sub hpoly).congr_deriv ?_
    dsimp only [g']; linear_combination (x : ℂ) * Complex.I_mul_I
  have hB (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x := by
    convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
  rw [abs_of_nonneg hu]
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ ↦ (hg x).continuousAt.continuousWithinAt) (fun x _ ↦ (hg x).hasDerivWithinAt)
    (by simp [g]) hB (fun x _ ↦ ?_) ⟨hu, le_rfl⟩
  simp only [g', norm_mul, Complex.norm_I, mul_one]
  exact hlin x

/-- Characteristic-function limit of `(d - n * a) / √(n * a)` under `poissonMeasure (n * a)`. -/
private lemma tendsto_charFun_stdPoisson (a : ℝ) (ha : 0 < a) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun ((poissonMeasure ⟨(n : ℝ) * a,
        mul_nonneg (Nat.cast_nonneg n) ha.le⟩).map
      (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) * a) / Real.sqrt ((n : ℝ) * a))) t)
      atTop (𝓝 (Complex.exp (-(((t : ℂ) ^ 2) / 2)))) := by
  let r : ℕ → ℝ≥0 := fun n ↦ ⟨(n : ℝ) * a, mul_nonneg (Nat.cast_nonneg n) ha.le⟩
  have hchar : ∀ᶠ n : ℕ in atTop,
      charFun ((poissonMeasure (r n)).map
          (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) * a) / Real.sqrt ((n : ℝ) * a))) t =
        Complex.exp (-((t : ℂ) * (Real.sqrt ((n : ℝ) * a) : ℂ) * Complex.I) +
          ((n : ℝ) * a : ℂ) *
            (Complex.exp ((t / Real.sqrt ((n : ℝ) * a) : ℝ) * Complex.I) - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hna_pos : 0 < (n : ℝ) * a := mul_pos (Nat.cast_pos.mpr hn) ha
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * a) := Real.sqrt_pos.mpr hna_pos
    have haff : ((poissonMeasure (r n)).map
          (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) * a) / Real.sqrt ((n : ℝ) * a))) =
        (Po(ℝ, r n)).map (fun x : ℝ ↦
          (-Real.sqrt ((n : ℝ) * a)) + (Real.sqrt ((n : ℝ) * a))⁻¹ * x) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1; ext k
      rw [Function.comp_apply]
      have hsq : Real.sqrt ((n : ℝ) * a) ^ 2 = (n : ℝ) * a := Real.sq_sqrt hna_pos.le
      field_simp [hsqrt_pos.ne']
      linarith [hsq]
    rw [haff, TauCeti.Probability.charFun_map_affine, charFun_map_cast_poissonMeasure,
      ← Complex.exp_add]
    congr 1
    have hr_eq : ((r n : ℝ≥0) : ℂ) = ((n : ℝ) * a : ℂ) := by
      have h1 : ((r n : ℝ≥0) : ℝ) = (n : ℝ) * a := rfl
      exact_mod_cast h1
    rw [hr_eq]
    push_cast
    field_simp
  have hexp_arg : Tendsto (fun n : ℕ ↦
      -((t : ℂ) * (Real.sqrt ((n : ℝ) * a) : ℂ) * Complex.I) +
        ((n : ℝ) * a : ℂ) * (Complex.exp ((t / Real.sqrt ((n : ℝ) * a) : ℝ) * Complex.I) - 1))
      atTop (𝓝 (-(((t : ℂ) ^ 2) / 2))) := by
    have hrem : Tendsto (fun n : ℕ ↦
        ((n : ℝ) * a : ℂ) *
          (Complex.exp ((t / Real.sqrt ((n : ℝ) * a) : ℝ) * Complex.I) -
            (1 + ((t / Real.sqrt ((n : ℝ) * a) : ℝ) : ℂ) * Complex.I -
              ((t / Real.sqrt ((n : ℝ) * a) : ℝ) : ℂ) ^ 2 / 2))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (g := fun n : ℕ ↦ |t| ^ 3 / (6 * Real.sqrt ((n : ℝ) * a)))
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hna_pos : 0 < (n : ℝ) * a := mul_pos (Nat.cast_pos.mpr hn) ha
        have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * a) := Real.sqrt_pos.mpr hna_pos
        rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg hna_pos.le]
        have hb := norm_exp_mul_I_sub_quadratic_le (t / Real.sqrt ((n : ℝ) * a))
        calc (n : ℝ) * a *
              ‖Complex.exp (((t / Real.sqrt ((n : ℝ) * a) : ℝ) : ℂ) * Complex.I) -
                (1 + ((t / Real.sqrt ((n : ℝ) * a) : ℝ) : ℂ) * Complex.I -
                  ((t / Real.sqrt ((n : ℝ) * a) : ℝ) : ℂ) ^ 2 / 2)‖
            ≤ (n : ℝ) * a * (|t / Real.sqrt ((n : ℝ) * a)| ^ 3 / 6) :=
              mul_le_mul_of_nonneg_left hb hna_pos.le
          _ = |t| ^ 3 / (6 * Real.sqrt ((n : ℝ) * a)) := by
              rw [abs_div, abs_of_pos hsqrt_pos, div_pow]
              have hsq : Real.sqrt ((n : ℝ) * a) ^ 2 = (n : ℝ) * a := Real.sq_sqrt hna_pos.le
              field_simp [hsqrt_pos.ne']
              rw [hsq]
              ring
      · have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * a)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
        have hinv : Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) * a))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hsq
        have hmul : Tendsto (fun n : ℕ ↦ (|t| ^ 3 / 6) * (Real.sqrt ((n : ℝ) * a))⁻¹)
            atTop (𝓝 0) := by
          simpa using hinv.const_mul (|t| ^ 3 / 6)
        refine hmul.congr fun n ↦ by ring
    have hrem_add : Tendsto (fun n : ℕ ↦
        (-(((t : ℂ) ^ 2) / 2)) +
          ((n : ℝ) * a : ℂ) *
            (Complex.exp (((t / Real.sqrt ((n : ℝ) * a) : ℝ) : ℂ) * Complex.I) -
              (1 + ((t / Real.sqrt ((n : ℝ) * a) : ℝ) : ℂ) * Complex.I -
                ((t / Real.sqrt ((n : ℝ) * a) : ℝ) : ℂ) ^ 2 / 2)))
        atTop (𝓝 (-(((t : ℂ) ^ 2) / 2))) := by
      simpa using (tendsto_const_nhds (x := (-(((t : ℂ) ^ 2) / 2)))).add hrem
    refine hrem_add.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hna_pos : 0 < (n : ℝ) * a := mul_pos (Nat.cast_pos.mpr hn) ha
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) * a) := Real.sqrt_pos.mpr hna_pos
    have hsq : (Real.sqrt ((n : ℝ) * a) : ℂ) ^ 2 = (n : ℂ) * (a : ℂ) := by
      have h1 : Real.sqrt ((n : ℝ) * a) ^ 2 = (n : ℝ) * a := Real.sq_sqrt hna_pos.le
      exact_mod_cast h1
    have hne : (Real.sqrt ((n : ℝ) * a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    push_cast
    rw [← hsq]
    field_simp [hne]
    ring
  have hexp_lim : Tendsto (fun n : ℕ ↦
      Complex.exp (-((t : ℂ) * (Real.sqrt ((n : ℝ) * a) : ℂ) * Complex.I) +
        ((n : ℝ) * a : ℂ) * (Complex.exp ((t / Real.sqrt ((n : ℝ) * a) : ℝ) * Complex.I) - 1)))
      atTop (𝓝 (Complex.exp (-(((t : ℂ) ^ 2) / 2)))) :=
    (Complex.continuous_exp.tendsto _).comp hexp_arg
  exact hexp_lim.congr' (hchar.mono fun _ h ↦ h.symm)

private lemma charFun_normScore_inner (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0) (n : ℕ) (hn : 1 ≤ n)
    (u : EuclideanSpace ℝ (Fin (p + 1))) :
    charFun ((poissonExperiment M n 0 M.theta0).map fun d ↦ ⟪normScore M n d, u⟫) 1 =
      ∏ i : Fin m,
        charFun ((poissonMeasure (poissonRate M n 0 M.theta0 i)).map
          (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) /
            Real.sqrt ((n : ℝ) * M.eBar i * M.h i M.theta0)))
          (Real.sqrt (M.eBar i / M.h i M.theta0) * ⟪scoreBasis M i, u⟫) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let X : Fin m → (Fin m → ℕ) → ℝ := fun i d ↦
    Real.sqrt (M.eBar i / M.h i M.theta0) * ⟪scoreBasis M i, u⟫ * stdPoissonResid M n i d
  have hsum : (fun d : Fin m → ℕ ↦ ⟪normScore M n d, u⟫) =
      fun d ↦ ∑ i ∈ (Finset.univ : Finset (Fin m)), X i d := by
    ext d
    rw [normScore_def, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
    have hepos := M.eBar_pos i
    have hhpos := hh_pos i
    have hsq1 : Real.sqrt (M.eBar i / M.h i M.theta0) *
        (1 / Real.sqrt ((n : ℝ) * M.eBar i * M.h i M.theta0)) =
        1 / (Real.sqrt (n : ℝ) * M.h i M.theta0) := by
      have h1 : Real.sqrt ((n : ℝ) * M.eBar i * M.h i M.theta0) =
          Real.sqrt (n : ℝ) * Real.sqrt (M.eBar i) * Real.sqrt (M.h i M.theta0) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      rw [h1, Real.sqrt_div hepos.le]
      have hsr : Real.sqrt (M.h i M.theta0) ^ 2 = M.h i M.theta0 := Real.sq_sqrt hhpos.le
      have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hse : Real.sqrt (M.eBar i) ≠ 0 := (Real.sqrt_pos.mpr hepos).ne'
      have hsh : Real.sqrt (M.h i M.theta0) ≠ 0 := (Real.sqrt_pos.mpr hhpos).ne'
      field_simp [hsn, hse, hsh]
      nlinarith [hsr]
    dsimp only [X]
    rw [stdPoissonResid_def]
    calc (((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) /
          (Real.sqrt (n : ℝ) * M.h i M.theta0)) * ⟪scoreBasis M i, u⟫
        = ((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) *
            (1 / (Real.sqrt (n : ℝ) * M.h i M.theta0)) * ⟪scoreBasis M i, u⟫ := by ring
      _ = ((d i : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) *
            (Real.sqrt (M.eBar i / M.h i M.theta0) *
              (1 / Real.sqrt ((n : ℝ) * M.eBar i * M.h i M.theta0))) * ⟪scoreBasis M i, u⟫ := by
            rw [hsq1]
      _ = _ := by ring
  have hindep_coord : iIndepFun (fun i (d : Fin m → ℕ) ↦ d i)
      (poissonExperiment M n 0 M.theta0) := by
    rw [poissonExperiment_def]
    exact ProbabilityTheory.iIndepFun_pi
      (μ := fun i ↦ poissonMeasure (poissonRate M n 0 M.theta0 i))
      (X := fun _ k ↦ k) (fun _ ↦ measurable_id.aemeasurable)
  let g : Fin m → ℕ → ℝ := fun i k ↦
    Real.sqrt (M.eBar i / M.h i M.theta0) * ⟪scoreBasis M i, u⟫ *
      (((k : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) /
        Real.sqrt ((n : ℝ) * M.eBar i * M.h i M.theta0))
  have hindep_X : iIndepFun (Finset.univ.restrict X) (poissonExperiment M n 0 M.theta0) := by
    have hcomp := hindep_coord.comp g (fun _ ↦ measurable_from_top)
    have hr : (Finset.univ.restrict X) =
        fun (i : (Finset.univ : Finset (Fin m))) d ↦ g i.1 (d i.1) := by
      ext i d
      simp [X, g, stdPoissonResid_def]
    rw [hr]
    exact hcomp.precomp Subtype.val_injective
  have hmX : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      AEMeasurable (X i) (poissonExperiment M n 0 M.theta0) :=
    fun i _ ↦ (by fun_prop : Measurable (X i)).aemeasurable
  have hprod := iIndepFun.charFun_map_fun_finsetSum_eq_prod
    (P := poissonExperiment M n 0 M.theta0) (s := Finset.univ) (X := X) hmX hindep_X
  rw [hsum]
  have h1 := congrFun hprod 1
  rw [h1]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    refine congrArg₂ (· * ·) ?_ ih
    have hmp : MeasurePreserving (fun d : Fin m → ℕ ↦ d i)
        (poissonExperiment M n 0 M.theta0) (poissonMeasure (poissonRate M n 0 M.theta0 i)) := by
      rw [poissonExperiment_def]
      exact measurePreserving_eval (fun j ↦ poissonMeasure (poissonRate M n 0 M.theta0 j)) i
    have hmap_X : (poissonExperiment M n 0 M.theta0).map (X i) =
        ((poissonMeasure (poissonRate M n 0 M.theta0 i)).map
          (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) /
            Real.sqrt ((n : ℝ) * M.eBar i * M.h i M.theta0))).map
          (fun y : ℝ ↦ 0 + (Real.sqrt (M.eBar i / M.h i M.theta0) * ⟪scoreBasis M i, u⟫) * y) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop), ← hmp.map_eq,
        Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1; ext k
      simp [X, stdPoissonResid_def]
    rw [hmap_X, TauCeti.Probability.charFun_map_affine, Complex.ofReal_zero, zero_mul, zero_mul,
      Complex.exp_zero, one_mul, mul_one]

/-- **Multivariate score central limit theorem**: under `H_0`, the normalized
score vector `S_n` converges in distribution to `N_{p+1}(0, I)`. -/
theorem normScore_tendstoInDistribution (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0) :
    TendstoInDistribution (normScore M) atTop (id : EuclideanSpace ℝ (Fin (p + 1)) → _)
      (fun n ↦ poissonExperiment M n 0 M.theta0)
      (multivariateGaussian 0 (fisherInfoMatrix M)) := by
  have hI_psd : (fisherInfoMatrix M).PosSemidef := fisherInfoMatrix_posSemidef M hh_pos
  have hmeas : ∀ n : ℕ, AEMeasurable (normScore M n) (poissonExperiment M n 0 M.theta0) :=
    fun n ↦ (measurable_normScore M n).aemeasurable
  rw [tendstoInDistribution_multivariateGaussian_iff hI_psd hmeas HasLaw.id]
  intro u
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (continuous_id.inner continuous_const).measurable.comp_aemeasurable (hmeas n))
    aemeasurable_id fun t ↦ ?_
  have hvar : u.ofLp ⬝ᵥ (fisherInfoMatrix M).mulVec u.ofLp =
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M) u⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hqf : u.ofLp ⬝ᵥ (fisherInfoMatrix M).mulVec u.ofLp =
      ∑ i : Fin m, (M.eBar i / M.h i M.theta0) * ⟪scoreBasis M i, u⟫ ^ 2 := by
    rw [hvar, fisherInfoMatrix_quadraticForm_sum M u]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_scoreBasis_eq]
  have hgauss : charFun (gaussianReal 0
      (NNReal.mk (u.ofLp ⬝ᵥ (fisherInfoMatrix M).mulVec u.ofLp)
        (hI_psd.dotProduct_mulVec_nonneg u.ofLp))) t =
      Complex.exp (-∑ i : Fin m,
        (((Real.sqrt (M.eBar i / M.h i M.theta0) * ⟪scoreBasis M i, u⟫ * t) ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mk]
    congr 1
    rw [hqf]
    push_cast
    rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib,
      ← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsq : Real.sqrt (M.eBar i / M.h i M.theta0) ^ 2 = M.eBar i / M.h i M.theta0 :=
      Real.sq_sqrt (div_nonneg (M.eBar_pos i).le (hh_pos i).le)
    have hsqC : (M.eBar i / M.h i M.theta0 : ℂ) =
        (Real.sqrt (M.eBar i / M.h i M.theta0) : ℂ) ^ 2 := by
      exact_mod_cast hsq.symm
    rw [hsqC]
    ring
  have hchar_scale (n : ℕ) :
      charFun ((poissonExperiment M n 0 M.theta0).map fun d ↦ ⟪normScore M n d, u⟫) t =
        charFun ((poissonExperiment M n 0 M.theta0).map fun d ↦ ⟪normScore M n d, t • u⟫) 1 := by
    have h1 : charFun ((poissonExperiment M n 0 M.theta0).map fun d ↦ ⟪normScore M n d, u⟫) t =
        charFun (((poissonExperiment M n 0 M.theta0).map fun d ↦ ⟪normScore M n d, u⟫).map
          (fun y : ℝ ↦ 0 + t * y)) 1 := by
      rw [TauCeti.Probability.charFun_map_affine, Complex.ofReal_zero, zero_mul, zero_mul,
        Complex.exp_zero, one_mul, mul_one]
    rw [h1, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 2
    ext d
    simp only [Function.comp_apply, zero_add, inner_smul_right]
  rw [Measure.map_id, inner_zero_left]
  rw [hgauss]
  have hlim_each : ∀ i : Fin m, Tendsto (fun n : ℕ ↦
      charFun ((poissonMeasure (poissonRate M n 0 M.theta0 i)).map
        (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) /
          Real.sqrt ((n : ℝ) * M.eBar i * M.h i M.theta0)))
        (Real.sqrt (M.eBar i / M.h i M.theta0) * ⟪scoreBasis M i, t • u⟫))
      atTop (𝓝 (Complex.exp
        (-((((Real.sqrt (M.eBar i / M.h i M.theta0) *
          ⟪scoreBasis M i, u⟫ * t : ℝ) : ℂ) ^ 2) / 2)))) := by
    intro i
    have hrate_eq : ∀ n : ℕ, poissonRate M n 0 M.theta0 i =
        ⟨(n : ℝ) * (M.eBar i * M.h i M.theta0),
          mul_nonneg (Nat.cast_nonneg n) (mul_pos (M.eBar_pos i) (hh_pos i)).le⟩ := by
      intro n
      apply NNReal.coe_injective
      change (poissonRate M n 0 M.theta0 i : ℝ) = (n : ℝ) * (M.eBar i * M.h i M.theta0)
      rw [poissonRate_coe_of_nonneg M n 0 M.theta0 i
        (by rw [totalHazard_zero]; exact (hh_pos i).le), totalHazard_zero]
      ring
    have ha_pos : 0 < M.eBar i * M.h i M.theta0 := mul_pos (M.eBar_pos i) (hh_pos i)
    have ht_eq : Real.sqrt (M.eBar i / M.h i M.theta0) * ⟪scoreBasis M i, t • u⟫ =
        Real.sqrt (M.eBar i / M.h i M.theta0) * ⟪scoreBasis M i, u⟫ * t := by
      rw [inner_smul_right]; ring
    have hsub := tendsto_charFun_stdPoisson (M.eBar i * M.h i M.theta0) ha_pos
      (Real.sqrt (M.eBar i / M.h i M.theta0) * ⟪scoreBasis M i, u⟫ * t)
    refine hsub.congr fun n ↦ ?_
    rw [hrate_eq n, ht_eq]
    congr 3; ext k; simp only [← mul_assoc]
  have hlim_prod : Tendsto (fun n : ℕ ↦ ∏ i : Fin m,
      charFun ((poissonMeasure (poissonRate M n 0 M.theta0 i)).map
        (fun k : ℕ ↦ ((k : ℝ) - (n : ℝ) * M.eBar i * M.h i M.theta0) /
          Real.sqrt ((n : ℝ) * M.eBar i * M.h i M.theta0)))
        (Real.sqrt (M.eBar i / M.h i M.theta0) * ⟪scoreBasis M i, t • u⟫))
      atTop (𝓝 (∏ i : Fin m, Complex.exp
        (-((((Real.sqrt (M.eBar i / M.h i M.theta0) *
          ⟪scoreBasis M i, u⟫ * t : ℝ) : ℂ) ^ 2) / 2)))) := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hlim_each a).mul ih
  rw [← Complex.exp_sum] at hlim_prod
  have hsum_eq :
      (-∑ i : Fin m,
        (((Real.sqrt (M.eBar i / M.h i M.theta0) * ⟪scoreBasis M i, u⟫ * t) ^ 2 / 2 : ℝ) : ℂ)) =
      ∑ i : Fin m,
        (-((((Real.sqrt (M.eBar i / M.h i M.theta0) *
          ⟪scoreBasis M i, u⟫ * t : ℝ) : ℂ) ^ 2) / 2)) := by
    rw [← Finset.sum_neg_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [sub_eq_zero]
    push_cast; ring
  rw [hsum_eq]
  refine hlim_prod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← charFun_normScore_inner M hh_pos n hn (t • u), hchar_scale n]

/-- Weak convergence of the normalized efficient score `W_n ->_d N(0, j_eff)` under `H_0`. -/
theorem efficientScore_tendstoInDistribution (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0) (hI : (fisherInfoMatrix M).PosDef) :
    have _ : IsProbabilityMeasure
        (gaussianReal 0 ⟨efficientInfo M, (efficientInfo_pos M hI).le⟩) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
    TendstoInDistribution (efficientScore M) atTop (id : ℝ → ℝ)
      (fun n ↦ poissonExperiment M n 0 M.theta0)
      (gaussianReal 0 ⟨efficientInfo M, (efficientInfo_pos M hI).le⟩) := by
  have _ : IsProbabilityMeasure
      (gaussianReal 0 ⟨efficientInfo M, (efficientInfo_pos M hI).le⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  have _ : IsProbabilityMeasure
      ((gaussianReal 0 ⟨efficientInfo M, (efficientInfo_pos M hI).le⟩).map id) := by
    rw [Measure.map_id]; exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _
  have hS := normScore_tendstoInDistribution M hh_pos
  have hI_psd := fisherInfoMatrix_posSemidef M hh_pos
  have hinner := hS.continuous_comp (g := fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦
      ⟪v, efficientScoreDir M⟫) (continuous_id.inner continuous_const)
  have heff_var : (efficientScoreDir M).ofLp ⬝ᵥ
      (fisherInfoMatrix M).mulVec (efficientScoreDir M).ofLp = efficientInfo M := by
    have hvar : (efficientScoreDir M).ofLp ⬝ᵥ
        (fisherInfoMatrix M).mulVec (efficientScoreDir M).ofLp =
        ⟪efficientScoreDir M, Matrix.toEuclideanCLM (𝕜 := ℝ) (fisherInfoMatrix M)
          (efficientScoreDir M)⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hvar, efficientScoreDir_def, fisherInfoMatrix_quadraticForm_block]
    have hIθ := infoThetaTheta_posDef M hI
    have hwls := wlsProjectionObj_eq_quadratic M
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M))
    have hmin := wlsProjectionObj_eq_efficientInfo_add M hIθ
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ (infoThetaKappa M))
    simp only [sub_self, map_zero, inner_zero_left, add_zero] at hmin
    rw [inner_neg_right, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    linarith [hwls, hmin]
  have hmap : (multivariateGaussian 0 (fisherInfoMatrix M)).map
      ((fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪v, efficientScoreDir M⟫) ∘ id) =
      (gaussianReal 0 ⟨efficientInfo M, (efficientInfo_pos M hI).le⟩).map id := by
    rw [Function.comp_id, Measure.map_id,
      map_inner_right_multivariateGaussian 0 (efficientScoreDir M) hI_psd, inner_zero_left]
    congr 1
    apply NNReal.coe_injective
    exact heff_var
  have hfun (n : ℕ) : (poissonExperiment M n 0 M.theta0).map (efficientScore M n) =
      (poissonExperiment M n 0 M.theta0).map
        ((fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪v, efficientScoreDir M⟫) ∘ normScore M n) := by
    congr 1; ext d
    simp only [Function.comp_apply]
    rw [efficientScore_eq_inner, real_inner_comm]
  have hpm_lhs : (fun n ↦ (⟨(poissonExperiment M n 0 M.theta0).map (efficientScore M n),
        inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n ↦ ⟨(poissonExperiment M n 0 M.theta0).map
        ((fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪v, efficientScoreDir M⟫) ∘ normScore M n),
        inferInstance⟩ := by
    ext n s
    exact congrFun (congrArg (fun μ : Measure ℝ ↦ (μ : Set ℝ → ℝ≥0∞)) (hfun n)) s
  have hpm_rhs : (⟨(multivariateGaussian 0 (fisherInfoMatrix M)).map
        ((fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪v, efficientScoreDir M⟫) ∘ id),
        inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 ⟨efficientInfo M, (efficientInfo_pos M hI).le⟩).map id,
        inferInstance⟩ := by
    ext s
    exact congrFun (congrArg (fun μ : Measure ℝ ↦ (μ : Set ℝ → ℝ≥0∞)) hmap) s
  have htend : Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨(poissonExperiment M n 0 M.theta0).map
        ((fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪v, efficientScoreDir M⟫) ∘ normScore M n),
        inferInstance⟩)
      atTop (𝓝 ⟨(multivariateGaussian 0 (fisherInfoMatrix M)).map
        ((fun v : EuclideanSpace ℝ (Fin (p + 1)) ↦ ⟪v, efficientScoreDir M⟫) ∘ id),
        inferInstance⟩) := hinner.tendsto
  rw [← hpm_lhs, hpm_rhs] at htend
  exact ⟨fun n ↦ (measurable_efficientScore M n).aemeasurable, aemeasurable_id, htend⟩

end PoissonScoreAndLLN

end Papers.arxiv_2610_03685

end
