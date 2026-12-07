module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Luo, Pedro Henrique Silva Coutinho,
   Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, Miroslav Krstic, "Towards Co-Designed
   Event-Triggered Extremum Seeking", arXiv:2608.10246v1, https://arxiv.org/abs/2608.10246v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Problem Formulation for Event-Triggered Multivariable Extremum Seeking

Formalizes Section II (`\label{sec:prblFrm_siso}`) of Luo, Coutinho, Rodrigues, Oliveira, and
Krstic, *"Towards Co-Designed Event-Triggered Extremum Seeking"* (`arXiv:2608.10246`):

1. **Quadratic static map & dither/demodulation signals**
   (`\label{eq:y_v2}`–`\label{eq:omegai_event}`): `quadraticMap`, `probingSignal`,
   `demodulationSignal`, non-resonant rational frequency ratios `NonResonantFrequencyRatio`
   (Assumption 1, `\label{hipotese_1}`), and common period `commonPerturbationPeriod`
   (`\label{eq:omega_event_1_siso}`).
2. **Polytopic Hessian uncertainty** (Assumption 2, `\label{hipotese_2}`, `\label{eq:conv_h}`):
   `polytopicHessian`, `InHessianPolytope` over `Convexity.StdSimplex ℝ (Fin N)`, and the
   interval-uncertainty two-vertex specialization `inHessianPolytope_of_interval_uncertainty`.
3. **Estimation error, gradient estimate & exact harmonic expansion**
   (`\label{eq:theta_event_siso}`–`\label{eq:hatG_20240302_3}`):
   `estimationError`, `ditheredInput`, `ditheredOutput`, `gradientEstimate`, time-varying
   oscillatory perturbation matrices `deltaScriptH` and `deltaOsc`, exact algebraic harmonic
   expansion `gradientEstimate_eq_harmonic`, and zero-mean period-averaging lemmas under
   `NonResonantFrequencyRatio`.
4. **Event-triggered control law, trigger function & closed-loop trajectories**
   (`\label{eq:s_k_event_siso}`–`\label{eq:U_MD3}`):
   `triggerFunction`, `IsTriggerSchedule`, `IsAverageClosedLoopTrajectory`, and
   `IsActualClosedLoopTrajectory`.

## Main declarations

- `quadraticMap`, `probingSignal`, `demodulationSignal`, `perturbationFreq`,
  `NonResonantFrequencyRatio`, `commonPerturbationPeriod`
- `polytopicHessian`, `InHessianPolytope`, `inHessianPolytope_of_interval_uncertainty`
- `estimationError`, `ditheredInput`, `ditheredOutput`, `gradientEstimate`,
  `deltaScriptH`, `deltaOsc`, `gradientEstimate_eq_harmonic`,
  `intervalIntegral_deltaScriptH_eq_zero`, `intervalIntegral_deltaOsc_eq_zero`,
  `probingSignal_mul_commonPerturbationPeriod`, `demodulationSignal_zero`,
  `demodulationSignal_mul_commonPerturbationPeriod`, `deltaScriptH_zero`,
  `deltaScriptH_mul_commonPerturbationPeriod`, `deltaOsc_zero`,
  `deltaOsc_mul_commonPerturbationPeriod`, `gradientEstimate_zero`,
  `gradientEstimate_mul_commonPerturbationPeriod`, `linearizedGHat_ofLp_apply`,
  `gradientEstimate_ofLp_apply`
- `triggerFunction`, `IsTriggerSchedule`, `IsAverageClosedLoopTrajectory`,
  `IsActualClosedLoopTrajectory`

## Source correspondence

Corresponds to `L_CSS2026.tex`, Section II
(`\label{sec:prblFrm_siso}`), equations `\label{eq:y_v2}`–`\label{eq:U_MD3}` and
Assumptions `\label{hipotese_1}`–`\label{hipotese_2}`.

## Formalization notes

See `README.md#formalization-notes` (index distinctness in `Eq. (5)`,
coefficient order in `Eq. (31)`, and immediate Zeno collapse
of `Eq. (23)` under the Section III-A co-design LMI).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2608_10246

noncomputable section

/-! ### 1. Quadratic Static Map, Probing and Demodulation Signals -/

section StaticMapAndSignals

variable {n : ℕ}

/-- Multivariable quadratic static map
`Q(θ) = Q* + (1/2) (θ - θ*)ᵀ H* (θ - θ*)` (`\label{eq:y_v2}`). -/
def quadraticMap (QStar : ℝ) (θStar : EuclideanSpace ℝ (Fin n)) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  QStar + (1 / 2 : ℝ) * ⟪θ - θStar, HStar.toEuclideanLin (θ - θStar)⟫_ℝ

/-- Definitional expansion of `quadraticMap`. -/
theorem quadraticMap_def (QStar : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    (HStar : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    quadraticMap QStar θStar HStar θ =
      QStar + (1 / 2 : ℝ) * ⟪θ - θStar, HStar.toEuclideanLin (θ - θStar)⟫_ℝ :=
  rfl

/-- At the optimizer `θ*`, `quadraticMap` attains the optimal value `Q*`. -/
@[simp, grind =]
theorem quadraticMap_self (QStar : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    (HStar : Matrix (Fin n) (Fin n) ℝ) :
    quadraticMap QStar θStar HStar θStar = QStar := by
  simp [quadraticMap_def]

/-- Upper bound on the objective error `|Q(θ) - Q*| ≤ (1/2) ‖H*‖ ‖θ - θ*‖²`. -/
theorem abs_quadraticMap_sub_le (QStar : ℝ) (θStar : EuclideanSpace ℝ (Fin n))
    (HStar : Matrix (Fin n) (Fin n) ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    |quadraticMap QStar θStar HStar θ - QStar| ≤
      (1 / 2 : ℝ) * ‖HStar‖ * ‖θ - θStar‖ ^ 2 := by
  rw [quadraticMap_def, add_sub_cancel_left, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc |⟪θ - θStar, HStar.toEuclideanLin (θ - θStar)⟫_ℝ|
      ≤ ‖θ - θStar‖ * ‖HStar.toEuclideanLin (θ - θStar)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖θ - θStar‖ * (‖HStar‖ * ‖θ - θStar‖) :=
        mul_le_mul_of_nonneg_left (HStar.l2_opNorm_mulVec (θ - θStar)) (norm_nonneg _)
    _ = ‖HStar‖ * ‖θ - θStar‖ ^ 2 := by ring

/-- Angular perturbation frequency `ω_i = ω'_i * ω` (`\label{eq:omegai_event}`). -/
def perturbationFreq (ω' : Fin n → ℚ) (ω : ℝ) (i : Fin n) : ℝ :=
  (ω' i : ℝ) * ω

/-- Definitional equation for `perturbationFreq`. -/
theorem perturbationFreq_def (ω' : Fin n → ℚ) (ω : ℝ) (i : Fin n) :
    perturbationFreq ω' ω i = (ω' i : ℝ) * ω :=
  rfl

/-- Probing perturbation signal `S(t) = [a_1 sin(ω_1 t), ..., a_n sin(ω_n t)]ᵀ`
(`\label{eq:S_v1}`). -/
def probingSignal (a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) (ω t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ a.ofLp i * Real.sin (perturbationFreq ω' ω i * t)

/-- Componentwise formula for `probingSignal`. -/
@[simp, grind =]
theorem probingSignal_ofLp_apply (a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) (ω t : ℝ)
    (i : Fin n) :
    (probingSignal a ω' ω t).ofLp i = a.ofLp i * Real.sin (perturbationFreq ω' ω i * t) :=
  rfl

/-- At `t = 0`, the probing signal vanishes identically: `S(0) = 0`. -/
@[simp, grind =]
theorem probingSignal_zero (a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) (ω : ℝ) :
    probingSignal a ω' ω 0 = 0 := by
  ext i; simp

/-- Euclidean norm bound `‖S(t)‖ ≤ ‖a‖` uniform in `t` and `ω`. -/
theorem norm_probingSignal_le (a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) (ω t : ℝ) :
    ‖probingSignal a ω' ω t‖ ≤ ‖a‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg a)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [probingSignal_ofLp_apply, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _))

/-- Multiplicative demodulation signal `M(t) = 2 [sin(ω_1 t)/a_1, ..., sin(ω_n t)/a_n]ᵀ`
(`\label{eq:M_v1}`). -/
def demodulationSignal (a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) (ω t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (2 / a.ofLp i) * Real.sin (perturbationFreq ω' ω i * t)

/-- Componentwise formula for `demodulationSignal`. -/
@[simp, grind =]
theorem demodulationSignal_ofLp_apply (a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) (ω t : ℝ)
    (i : Fin n) :
    (demodulationSignal a ω' ω t).ofLp i =
      (2 / a.ofLp i) * Real.sin (perturbationFreq ω' ω i * t) :=
  rfl

/-- At `t = 0`, the demodulation signal vanishes identically: `M(0) = 0`. -/
@[simp, grind =]
theorem demodulationSignal_zero (a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) (ω : ℝ) :
    demodulationSignal a ω' ω 0 = 0 := by
  ext i; simp

/-- Non-resonance condition on the rational perturbation frequency ratios `ω'_i`
(Assumption 1, `\label{hipotese_1}`, `\label{eq:omega_iNotIn}`). -/
def NonResonantFrequencyRatio (ω' : Fin n → ℚ) : Prop :=
  (∀ i, ω' i ≠ 0) ∧
  (∀ i j, i ≠ j → ω' i ≠ ω' j) ∧
  (∀ i j k, (j ≠ i ∨ k ≠ i) → 2 * ω' i ≠ ω' j + ω' k) ∧
  (∀ i j k, ω' i ≠ ω' j + 2 * ω' k) ∧
  (∀ i k l, ω' i ≠ ω' k + ω' l) ∧
  (∀ i k l, k ≠ l → ω' i ≠ ω' k - ω' l)

/-- Definitional unfolding of `NonResonantFrequencyRatio`. -/
theorem nonResonantFrequencyRatio_def (ω' : Fin n → ℚ) :
    NonResonantFrequencyRatio ω' =
      ((∀ i, ω' i ≠ 0) ∧
       (∀ i j, i ≠ j → ω' i ≠ ω' j) ∧
       (∀ i j k, (j ≠ i ∨ k ≠ i) → 2 * ω' i ≠ ω' j + ω' k) ∧
       (∀ i j k, ω' i ≠ ω' j + 2 * ω' k) ∧
       (∀ i k l, ω' i ≠ ω' k + ω' l) ∧
       (∀ i k l, k ≠ l → ω' i ≠ ω' k - ω' l)) :=
  rfl

/-- Common integer multiplier `L` clearing the denominators of `ω'_1, ..., ω'_n`
so that every `L * ω'_i` is an integer, giving a common period `T = 2π L / ω`
(`\label{eq:omega_event_1_siso}`). -/
def commonPeriodMultiplier (ω' : Fin n → ℚ) : ℕ :=
  ∏ i : Fin n, (ω' i).den

/-- Common excitation period `T = (2π / ω) * ∏_i den(ω'_i)` (`\label{eq:omega_event_1_siso}`). -/
def commonPerturbationPeriod (ω' : Fin n → ℚ) (ω : ℝ) : ℝ :=
  (2 * Real.pi / ω) * (commonPeriodMultiplier ω' : ℝ)

/-- Definitional equation for `commonPerturbationPeriod`. -/
theorem commonPerturbationPeriod_def (ω' : Fin n → ℚ) (ω : ℝ) :
    commonPerturbationPeriod ω' ω = (2 * Real.pi / ω) * (commonPeriodMultiplier ω' : ℝ) :=
  rfl

/-- `commonPeriodMultiplier ω'` is strictly positive. -/
theorem commonPeriodMultiplier_pos (ω' : Fin n → ℚ) : 0 < commonPeriodMultiplier ω' :=
  Finset.prod_pos fun i _ ↦ (ω' i).pos

/-- For `ω > 0`, the common perturbation period `T` is strictly positive. -/
theorem commonPerturbationPeriod_pos (ω' : Fin n → ℚ) {ω : ℝ} (hω : 0 < ω) :
    0 < commonPerturbationPeriod ω' ω :=
  mul_pos (div_pos Real.two_pi_pos hω) (Nat.cast_pos.mpr (commonPeriodMultiplier_pos ω'))

/-- For every index `i`, `commonPeriodMultiplier ω' * ω'_i` is an integer. -/
theorem exists_int_commonPeriodMultiplier_mul (ω' : Fin n → ℚ) (i : Fin n) :
    ∃ m : ℤ, (commonPeriodMultiplier ω' : ℚ) * ω' i = m := by
  have hdvd : (ω' i).den ∣ commonPeriodMultiplier ω' :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨(ω' i).num * (c : ℤ), ?_⟩
  have hq : ((ω' i).den : ℚ) * ω' i = (ω' i).num := Rat.den_mul_eq_num (ω' i)
  rw [hc, Nat.cast_mul, Int.cast_mul]
  linear_combination (c : ℚ) * hq

private lemma freq_mul_commonPerturbationPeriod_eq {ω' : Fin n → ℚ} {ω : ℝ} (hω : ω ≠ 0)
    {q : ℚ} {m : ℤ} (hm : (commonPeriodMultiplier ω' : ℚ) * q = m) :
    (q : ℝ) * ω * commonPerturbationPeriod ω' ω = (m : ℝ) * (2 * Real.pi) := by
  have hm' : (commonPeriodMultiplier ω' : ℝ) * (q : ℝ) = (m : ℝ) := by exact_mod_cast hm
  rw [commonPerturbationPeriod]
  calc (q : ℝ) * ω * ((2 * Real.pi / ω) * (commonPeriodMultiplier ω' : ℝ))
      = ((commonPeriodMultiplier ω' : ℝ) * (q : ℝ)) * (2 * Real.pi) * (ω / ω) := by ring
    _ = (m : ℝ) * (2 * Real.pi) := by rw [hm', div_self hω, mul_one]

/-- Periodicity of `t ↦ sin((q : ℝ) * ω * t)` with period `commonPerturbationPeriod ω' ω`
whenever `commonPeriodMultiplier ω' * q` is an integer. -/
theorem periodic_sin_of_int_mul {ω' : Fin n → ℚ} {ω : ℝ} (hω : ω ≠ 0) {q : ℚ}
    (hm : ∃ m : ℤ, (commonPeriodMultiplier ω' : ℚ) * q = m) :
    Function.Periodic (fun t ↦ Real.sin ((q : ℝ) * ω * t)) (commonPerturbationPeriod ω' ω) := by
  obtain ⟨m, hm⟩ := hm
  intro t
  dsimp only
  rw [mul_add, freq_mul_commonPerturbationPeriod_eq hω hm, Real.sin_add_int_mul_two_pi]

/-- Periodicity of `t ↦ cos((q : ℝ) * ω * t)` with period `commonPerturbationPeriod ω' ω`
whenever `commonPeriodMultiplier ω' * q` is an integer. -/
theorem periodic_cos_of_int_mul {ω' : Fin n → ℚ} {ω : ℝ} (hω : ω ≠ 0) {q : ℚ}
    (hm : ∃ m : ℤ, (commonPeriodMultiplier ω' : ℚ) * q = m) :
    Function.Periodic (fun t ↦ Real.cos ((q : ℝ) * ω * t)) (commonPerturbationPeriod ω' ω) := by
  obtain ⟨m, hm⟩ := hm
  intro t
  dsimp only
  rw [mul_add, freq_mul_commonPerturbationPeriod_eq hω hm, Real.cos_add_int_mul_two_pi]

/-- Zero period integral over `[0, commonPerturbationPeriod ω' ω]` for `sin((q : ℝ) * ω * t)`
when `q ≠ 0` and `commonPeriodMultiplier ω' * q` is an integer. -/
theorem intervalIntegral_sin_eq_zero {ω' : Fin n → ℚ} {ω : ℝ} (hω : ω ≠ 0) {q : ℚ} (hq : q ≠ 0)
    (hm : ∃ m : ℤ, (commonPeriodMultiplier ω' : ℚ) * q = m) :
    ∫ t in (0 : ℝ)..(commonPerturbationPeriod ω' ω), Real.sin ((q : ℝ) * ω * t) = 0 := by
  obtain ⟨m, hm⟩ := hm
  have hqω : (q : ℝ) * ω ≠ 0 := mul_ne_zero (Rat.cast_ne_zero.mpr hq) hω
  rw [show (fun t ↦ Real.sin ((q : ℝ) * ω * t)) = fun t ↦ Real.sin (((q : ℝ) * ω) * t) from rfl,
    intervalIntegral.integral_comp_mul_left Real.sin hqω, mul_zero, integral_sin,
    Real.cos_zero, freq_mul_commonPerturbationPeriod_eq hω hm,
    show (m : ℝ) * (2 * Real.pi) = 0 + (m : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_zero, sub_self, smul_zero]

/-- Zero period integral over `[0, commonPerturbationPeriod ω' ω]` for `cos((q : ℝ) * ω * t)`
when `q ≠ 0` and `commonPeriodMultiplier ω' * q` is an integer. -/
theorem intervalIntegral_cos_eq_zero {ω' : Fin n → ℚ} {ω : ℝ} (hω : ω ≠ 0) {q : ℚ} (hq : q ≠ 0)
    (hm : ∃ m : ℤ, (commonPeriodMultiplier ω' : ℚ) * q = m) :
    ∫ t in (0 : ℝ)..(commonPerturbationPeriod ω' ω), Real.cos ((q : ℝ) * ω * t) = 0 := by
  obtain ⟨m, hm⟩ := hm
  have hqω : (q : ℝ) * ω ≠ 0 := mul_ne_zero (Rat.cast_ne_zero.mpr hq) hω
  rw [show (fun t ↦ Real.cos ((q : ℝ) * ω * t)) = fun t ↦ Real.cos (((q : ℝ) * ω) * t) from rfl,
    intervalIntegral.integral_comp_mul_left Real.cos hqω, mul_zero, integral_cos,
    Real.sin_zero, freq_mul_commonPerturbationPeriod_eq hω hm,
    show (m : ℝ) * (2 * Real.pi) = 0 + (m : ℤ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_zero, sub_self, smul_zero]

/-- At every integer multiple `m * T` of `commonPerturbationPeriod ω' ω` (`ω ≠ 0`),
the probing signal vanishes: `S(m T) = 0`. -/
theorem probingSignal_mul_commonPerturbationPeriod (a : EuclideanSpace ℝ (Fin n))
    (ω' : Fin n → ℚ) {ω : ℝ} (hω : ω ≠ 0) (m : ℤ) :
    probingSignal a ω' ω ((m : ℝ) * commonPerturbationPeriod ω' ω) = 0 := by
  ext i
  simp only [probingSignal_ofLp_apply, perturbationFreq_def, PiLp.zero_apply]
  obtain ⟨mi, hmi⟩ := exists_int_commonPeriodMultiplier_mul ω' i
  have hi := freq_mul_commonPerturbationPeriod_eq hω hmi
  rw [show (ω' i : ℝ) * ω * ((m : ℝ) * commonPerturbationPeriod ω' ω) =
      (m : ℝ) * ((ω' i : ℝ) * ω * commonPerturbationPeriod ω' ω) by ring, hi,
    show (m : ℝ) * ((mi : ℝ) * (2 * Real.pi)) = 0 + ((m * mi : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring,
    Real.sin_add_int_mul_two_pi, Real.sin_zero, mul_zero]

/-- At every integer multiple `m * T` of `commonPerturbationPeriod ω' ω` (`ω ≠ 0`),
the demodulation signal vanishes: `M(m T) = 0`. -/
theorem demodulationSignal_mul_commonPerturbationPeriod (a : EuclideanSpace ℝ (Fin n))
    (ω' : Fin n → ℚ) {ω : ℝ} (hω : ω ≠ 0) (m : ℤ) :
    demodulationSignal a ω' ω ((m : ℝ) * commonPerturbationPeriod ω' ω) = 0 := by
  ext i
  simp only [demodulationSignal_ofLp_apply, perturbationFreq_def, PiLp.zero_apply]
  obtain ⟨mi, hmi⟩ := exists_int_commonPeriodMultiplier_mul ω' i
  have hi := freq_mul_commonPerturbationPeriod_eq hω hmi
  rw [show (ω' i : ℝ) * ω * ((m : ℝ) * commonPerturbationPeriod ω' ω) =
      (m : ℝ) * ((ω' i : ℝ) * ω * commonPerturbationPeriod ω' ω) by ring, hi,
    show (m : ℝ) * ((mi : ℝ) * (2 * Real.pi)) = 0 + ((m * mi : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring,
    Real.sin_add_int_mul_two_pi, Real.sin_zero, mul_zero]

end StaticMapAndSignals

/-! ### 2. Polytopic Hessian Uncertainty -/

section PolytopicHessian

variable {n N : ℕ}

/-- Convex combination `H(α) = ∑_{i=1}^N α_i H_i` of polytope vertices (`\label{eq:conv_h}`). -/
def polytopicHessian (HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : Fin N → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin N, α i • HVerts i

/-- Definitional equation for `polytopicHessian`. -/
theorem polytopicHessian_def (HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ) (α : Fin N → ℝ) :
    polytopicHessian HVerts α = ∑ i : Fin N, α i • HVerts i :=
  rfl

/-- Membership of the unknown Hessian `H*` in the convex polytope `co{H_1, ..., H_N}`
parameterized by the unit simplex `Ξ = Convexity.StdSimplex ℝ (Fin N)`
(Assumption 2, `\label{hipotese_2}`). -/
def InHessianPolytope (HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (HStar : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ α : Convexity.StdSimplex ℝ (Fin N), polytopicHessian HVerts α.weights = HStar

/-- Definitional unfolding of `InHessianPolytope`. -/
theorem inHessianPolytope_def (HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (HStar : Matrix (Fin n) (Fin n) ℝ) :
    InHessianPolytope HVerts HStar =
      ∃ α : Convexity.StdSimplex ℝ (Fin N), polytopicHessian HVerts α.weights = HStar :=
  rfl

/-- Every vertex `HVerts i` belongs to `InHessianPolytope HVerts`. -/
theorem inHessianPolytope_vertex (HVerts : Fin N → Matrix (Fin n) (Fin n) ℝ) (i : Fin N) :
    InHessianPolytope HVerts (HVerts i) := by
  classical
  refine ⟨Convexity.StdSimplex.single i, ?_⟩
  simp [polytopicHessian_def, Convexity.StdSimplex.single, Finsupp.single_apply]

/-- Interval-uncertainty two-vertex polytope specialization (`lines 184–188`):
if `H₁ = (1 - σ̄) • H₀` and `H₂ = (1 + σ̄) • H₀` with `0 < σ̄` and `|σ| ≤ σ̄`, then
`(1 + σ) • H₀` lies in `InHessianPolytope ![H₁, H₂]`. -/
theorem inHessianPolytope_of_interval_uncertainty {H₀ : Matrix (Fin n) (Fin n) ℝ}
    {σBar σ : ℝ} (hσBar : 0 < σBar) (hσ : |σ| ≤ σBar) :
    InHessianPolytope ![((1 - σBar) • H₀), ((1 + σBar) • H₀)] ((1 + σ) • H₀) := by
  have hbounds := abs_le.mp hσ
  have h0 : 0 ≤ (σBar - σ) / (2 * σBar) :=
    div_nonneg (by linarith [hbounds.1]) (by positivity)
  have h1 : 0 ≤ (σBar + σ) / (2 * σBar) :=
    div_nonneg (by linarith [hbounds.2]) (by positivity)
  let f : Fin 2 → ℝ := fun j ↦
    if j = 0 then (σBar - σ) / (2 * σBar) else (σBar + σ) / (2 * σBar)
  have hf_sum : ∑ j : Fin 2, f j = 1 := by
    simp only [Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte, one_ne_zero]
    field_simp [hσBar.ne']
    ring
  have hw : ∀ j, (Finsupp.equivFunOnFinite.symm f) j = f j := fun _ ↦ rfl
  let α : Convexity.StdSimplex ℝ (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm f
      nonneg := fun j ↦ by
        rw [hw]
        dsimp [f]
        split_ifs <;> assumption
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp only [hw]
        exact hf_sum }
  refine ⟨α, ?_⟩
  simp only [polytopicHessian_def, Fin.sum_univ_two, α, hw,
    f, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_smul, ← add_smul]
  congr 1
  field_simp [hσBar.ne']
  ring

end PolytopicHessian

/-! ### 3. Estimation Error, Gradient Estimate & Exact Harmonic Decomposition -/

section GradientEstimateHarmonic

variable {n : ℕ}

/-- Parameter estimation error `θ̃(t) := θ̂(t) - θ*` (`\label{eq:thetaTilde}`). -/
def estimationError (θHat θStar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  θHat - θStar

/-- Definitional equation for `estimationError`. -/
theorem estimationError_def (θHat θStar : EuclideanSpace ℝ (Fin n)) :
    estimationError θHat θStar = θHat - θStar :=
  rfl

/-- Dithered plant input `θ(t) = θ̂(t) + S(t)` (`\label{eq:theta_event_siso}`). -/
def ditheredInput (θHat a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) (ω t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  θHat + probingSignal a ω' ω t

/-- Definitional equation for `ditheredInput`. -/
theorem ditheredInput_def (θHat a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) (ω t : ℝ) :
    ditheredInput θHat a ω' ω t = θHat + probingSignal a ω' ω t :=
  rfl

/-- Measured static-map output `y(t) = Q(θ(t))` (`\label{eq:y_v4}`). -/
def ditheredOutput (QStar : ℝ) (θStar θHat a : EuclideanSpace ℝ (Fin n))
    (HStar : Matrix (Fin n) (Fin n) ℝ) (ω' : Fin n → ℚ) (ω t : ℝ) : ℝ :=
  quadraticMap QStar θStar HStar (ditheredInput θHat a ω' ω t)

/-- Demodulated gradient estimate `Ĝ(t) = M(t) y(t)` (`\label{eq:grad_est}`). -/
def gradientEstimate (QStar : ℝ) (θStar θHat a : EuclideanSpace ℝ (Fin n))
    (HStar : Matrix (Fin n) (Fin n) ℝ) (ω' : Fin n → ℚ) (ω t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (ditheredOutput QStar θStar θHat a HStar ω' ω t) • demodulationSignal a ω' ω t

/-- Time-varying zero-mean oscillatory Hessian matrix `Δℋ*(t)` (`\label{eq:hatG_20240302_2}`). -/
def deltaScriptH (HStar : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (ω' : Fin n → ℚ) (ω t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    -HStar i j * Real.cos (2 * perturbationFreq ω' ω i * t) +
      ∑ k ∈ Finset.univ.erase i, HStar k j * (a.ofLp k / a.ofLp i) *
        (Real.cos ((perturbationFreq ω' ω i - perturbationFreq ω' ω k) * t) -
         Real.cos ((perturbationFreq ω' ω i + perturbationFreq ω' ω k) * t))

/-- Definitional equation for `deltaScriptH`. -/
theorem deltaScriptH_def (HStar : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (ω' : Fin n → ℚ) (ω t : ℝ) :
    deltaScriptH HStar a ω' ω t =
      Matrix.of fun i j ↦
        -HStar i j * Real.cos (2 * perturbationFreq ω' ω i * t) +
          ∑ k ∈ Finset.univ.erase i, HStar k j * (a.ofLp k / a.ofLp i) *
            (Real.cos ((perturbationFreq ω' ω i - perturbationFreq ω' ω k) * t) -
             Real.cos ((perturbationFreq ω' ω i + perturbationFreq ω' ω k) * t)) :=
  rfl

/-- Time-varying zero-mean oscillatory offset vector `Δ(t)` (`\label{eq:hatG_20240302_2}`). -/
def deltaOsc (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (ω' : Fin n → ℚ) (ω t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (QStar + (1 / 2 : ℝ) * ⟪probingSignal a ω' ω t,
    HStar.toEuclideanLin (probingSignal a ω' ω t)⟫_ℝ) • demodulationSignal a ω' ω t

private lemma two_mul_sin_mul_sin (x y : ℝ) :
    2 * Real.sin x * Real.sin y = Real.cos (x - y) - Real.cos (x + y) := by
  linarith [Real.cos_sub x y, Real.cos_add x y]

private lemma harmonic_linear_part_ofLp_apply
    {a : EuclideanSpace ℝ (Fin n)} (ha : ∀ i, a.ofLp i ≠ 0)
    {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.IsSymm)
    (ω' : Fin n → ℚ) (ω t : ℝ) (c : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ((HStar + deltaScriptH HStar a ω' ω t) *ᵥ c.ofLp) i =
      (2 / a.ofLp i) * Real.sin (perturbationFreq ω' ω i * t) *
        ⟪c, HStar.toEuclideanLin (probingSignal a ω' ω t)⟫_ℝ := by
  set S := probingSignal a ω' ω t
  have hinner_eq : ⟪c, HStar.toEuclideanLin S⟫_ℝ =
      ∑ j : Fin n, (∑ k : Fin n, HStar j k * S.ofLp k) * c.ofLp j := by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [RCLike.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hinner_eq, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, deltaScriptH, Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsplit_k : ∑ k : Fin n, HStar j k * S.ofLp k =
      HStar j i * S.ofLp i + ∑ k ∈ Finset.univ.erase i, HStar j k * S.ofLp k :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [hsplit_k]
  simp only [add_mul, mul_add]
  have hai := ha i
  have h2sin : 2 * Real.sin (perturbationFreq ω' ω i * t) *
      Real.sin (perturbationFreq ω' ω i * t) =
      1 - Real.cos (2 * perturbationFreq ω' ω i * t) := by
    have := two_mul_sin_mul_sin (perturbationFreq ω' ω i * t) (perturbationFreq ω' ω i * t)
    rw [sub_self, Real.cos_zero, ← two_mul, ← mul_assoc] at this
    linarith
  have hself_term : (2 / a.ofLp i) * Real.sin (perturbationFreq ω' ω i * t) *
      (HStar j i * S.ofLp i * c.ofLp j) =
      (HStar i j - HStar i j * Real.cos (2 * perturbationFreq ω' ω i * t)) * c.ofLp j := by
    rw [hH.apply i j]
    simp only [S, probingSignal_ofLp_apply]
    calc (2 / a.ofLp i) * Real.sin (perturbationFreq ω' ω i * t) *
          (HStar i j * (a.ofLp i * Real.sin (perturbationFreq ω' ω i * t)) * c.ofLp j)
        = (a.ofLp i / a.ofLp i) * HStar i j * c.ofLp j *
            (2 * Real.sin (perturbationFreq ω' ω i * t) *
              Real.sin (perturbationFreq ω' ω i * t)) := by ring
      _ = HStar i j * c.ofLp j * (1 - Real.cos (2 * perturbationFreq ω' ω i * t)) := by
            rw [div_self hai, one_mul, h2sin]
      _ = (HStar i j - HStar i j * Real.cos (2 * perturbationFreq ω' ω i * t)) * c.ofLp j := by
            ring
  have hoff_term : (2 / a.ofLp i) * Real.sin (perturbationFreq ω' ω i * t) *
      ((∑ k ∈ Finset.univ.erase i, HStar j k * S.ofLp k) * c.ofLp j) =
      (∑ k ∈ Finset.univ.erase i, HStar k j * (a.ofLp k / a.ofLp i) *
        (Real.cos ((perturbationFreq ω' ω i - perturbationFreq ω' ω k) * t) -
         Real.cos ((perturbationFreq ω' ω i + perturbationFreq ω' ω k) * t))) *
          c.ofLp j := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htrig := two_mul_sin_mul_sin (perturbationFreq ω' ω i * t)
      (perturbationFreq ω' ω k * t)
    rw [← sub_mul, ← add_mul] at htrig
    rw [hH.apply j k]
    simp only [S, probingSignal_ofLp_apply]
    calc (2 / a.ofLp i) * Real.sin (perturbationFreq ω' ω i * t) *
          (HStar j k * (a.ofLp k * Real.sin (perturbationFreq ω' ω k * t)) * c.ofLp j)
        = HStar j k * (a.ofLp k / a.ofLp i) *
            (2 * Real.sin (perturbationFreq ω' ω i * t) *
              Real.sin (perturbationFreq ω' ω k * t)) * c.ofLp j := by ring
      _ = _ := by rw [htrig]
  rw [hself_term, hoff_term]
  simp only [add_mul, sub_eq_add_neg, add_assoc, neg_mul]

/-- Exact algebraic harmonic decomposition of the gradient estimate (`\label{eq:hatG_20240302_2}`):
`Ĝ(t) = (1/2) (θ̃ᵀ H* θ̃) M(t) + (H* + Δℋ*(t)) θ̃ + Δ(t)`
for symmetric `H*` and nonzero perturbation amplitudes `a_i ≠ 0`. -/
theorem gradientEstimate_eq_harmonic {QStar : ℝ} {θStar θHat a : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, a.ofLp i ≠ 0) {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.IsSymm)
    (ω' : Fin n → ℚ) (ω t : ℝ) :
    gradientEstimate QStar θStar θHat a HStar ω' ω t =
      ((1 / 2 : ℝ) * ⟪estimationError θHat θStar,
        HStar.toEuclideanLin (estimationError θHat θStar)⟫_ℝ) •
          demodulationSignal a ω' ω t +
      WithLp.toLp 2 ((HStar + deltaScriptH HStar a ω' ω t) *ᵥ
        (estimationError θHat θStar).ofLp) +
      deltaOsc QStar HStar a ω' ω t := by
  set θTilde := estimationError θHat θStar
  set S := probingSignal a ω' ω t
  have hdiff : ditheredInput θHat a ω' ω t - θStar = θTilde + S := by
    dsimp [ditheredInput, θTilde, estimationError]; abel
  have hsymm : ⟪S, HStar.toEuclideanLin θTilde⟫_ℝ = ⟪θTilde, HStar.toEuclideanLin S⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hH.apply k j]
    ring
  have hquad : ⟪θTilde + S, HStar.toEuclideanLin (θTilde + S)⟫_ℝ =
      ⟪θTilde, HStar.toEuclideanLin θTilde⟫_ℝ + 2 * ⟪θTilde, HStar.toEuclideanLin S⟫_ℝ +
        ⟪S, HStar.toEuclideanLin S⟫_ℝ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsymm]
    ring
  ext i
  simp only [gradientEstimate, ditheredOutput, quadraticMap_def, hdiff, hquad, deltaOsc,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, demodulationSignal_ofLp_apply]
  rw [harmonic_linear_part_ofLp_apply ha hH ω' ω t θTilde i]
  ring

/-- Factored `i`-th coordinate of the linearized gradient estimate
`(H* + Δℋ*(t)) c + Δ(t)` (`\label{eq:hatG_20240302_3}`). -/
theorem linearizedGHat_ofLp_apply {QStar : ℝ} {a c : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ i, a.ofLp i ≠ 0) {HStar : Matrix (Fin n) (Fin n) ℝ} (hH : HStar.IsSymm)
    (ω' : Fin n → ℚ) (ω t : ℝ) (i : Fin n) :
    (WithLp.toLp 2 ((HStar + deltaScriptH HStar a ω' ω t) *ᵥ c.ofLp) +
      deltaOsc QStar HStar a ω' ω t).ofLp i =
      (2 / a.ofLp i) * Real.sin (perturbationFreq ω' ω i * t) *
        (QStar + ⟪c, HStar.toEuclideanLin (probingSignal a ω' ω t)⟫_ℝ +
          (1 / 2 : ℝ) * ⟪probingSignal a ω' ω t,
            HStar.toEuclideanLin (probingSignal a ω' ω t)⟫_ℝ) := by
  simp only [PiLp.add_apply, deltaOsc, PiLp.smul_apply, smul_eq_mul,
    demodulationSignal_ofLp_apply]
  rw [harmonic_linear_part_ofLp_apply ha hH ω' ω t c i]
  ring

/-- Factored `i`-th coordinate of the exact gradient estimate `Ĝ(t) = M(t) y(t)`
(`\label{eq:grad_est}`). -/
theorem gradientEstimate_ofLp_apply {QStar : ℝ} {θStar θHat a : EuclideanSpace ℝ (Fin n)}
    {HStar : Matrix (Fin n) (Fin n) ℝ} (ω' : Fin n → ℚ) (ω t : ℝ) (i : Fin n) :
    (gradientEstimate QStar θStar θHat a HStar ω' ω t).ofLp i =
      (2 / a.ofLp i) * Real.sin (perturbationFreq ω' ω i * t) *
        (QStar + (1 / 2 : ℝ) *
          ⟪estimationError θHat θStar + probingSignal a ω' ω t,
            HStar.toEuclideanLin (estimationError θHat θStar + probingSignal a ω' ω t)⟫_ℝ) := by
  have hdiff : ditheredInput θHat a ω' ω t - θStar =
      estimationError θHat θStar + probingSignal a ω' ω t := by
    dsimp [ditheredInput, estimationError]; abel
  simp only [gradientEstimate, ditheredOutput, quadraticMap_def, hdiff, PiLp.smul_apply,
    smul_eq_mul, demodulationSignal_ofLp_apply]
  ring

/-- At `t = 0`, `H* + Δℋ*(0) = 0`. -/
@[simp, grind =]
theorem deltaScriptH_zero (HStar : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n))
    (ω' : Fin n → ℚ) (ω : ℝ) :
    HStar + deltaScriptH HStar a ω' ω 0 = 0 := by
  ext i j
  simp [deltaScriptH]

/-- At `t = 0`, `Δ(0) = 0`. -/
@[simp, grind =]
theorem deltaOsc_zero (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) (ω : ℝ) :
    deltaOsc QStar HStar a ω' ω 0 = 0 := by
  simp [deltaOsc]

/-- At `t = 0`, the exact demodulated gradient estimate vanishes: `Ĝ(0) = 0`. -/
@[simp, grind =]
theorem gradientEstimate_zero (QStar : ℝ) (θStar θHat a : EuclideanSpace ℝ (Fin n))
    (HStar : Matrix (Fin n) (Fin n) ℝ) (ω' : Fin n → ℚ) (ω : ℝ) :
    gradientEstimate QStar θStar θHat a HStar ω' ω 0 = 0 := by
  simp [gradientEstimate]

/-- At every integer multiple `m * T` of `commonPerturbationPeriod ω' ω` (`ω ≠ 0`),
`H* + Δℋ*(m T) = 0`. -/
theorem deltaScriptH_mul_commonPerturbationPeriod (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) {ω : ℝ} (hω : ω ≠ 0) (m : ℤ) :
    HStar + deltaScriptH HStar a ω' ω ((m : ℝ) * commonPerturbationPeriod ω' ω) = 0 := by
  ext i j
  simp only [Matrix.add_apply, deltaScriptH_def, Matrix.of_apply, Matrix.zero_apply,
    perturbationFreq_def]
  obtain ⟨mi, hmi⟩ := exists_int_commonPeriodMultiplier_mul ω' i
  have hi := freq_mul_commonPerturbationPeriod_eq hω hmi
  have hc2 : Real.cos (2 * ((ω' i : ℝ) * ω) * ((m : ℝ) * commonPerturbationPeriod ω' ω)) = 1 := by
    rw [show 2 * ((ω' i : ℝ) * ω) * ((m : ℝ) * commonPerturbationPeriod ω' ω) =
        2 * (m : ℝ) * ((ω' i : ℝ) * ω * commonPerturbationPeriod ω' ω) by ring, hi,
      show 2 * (m : ℝ) * ((mi : ℝ) * (2 * Real.pi)) = ((2 * m * mi : ℤ) : ℝ) * (2 * Real.pi) by
        push_cast; ring,
      show ((2 * m * mi : ℤ) : ℝ) * (2 * Real.pi) = 0 + ((2 * m * mi : ℤ) : ℝ) * (2 * Real.pi) by
        ring,
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hsum : ∑ k ∈ Finset.univ.erase i, HStar k j * (a.ofLp k / a.ofLp i) *
      (Real.cos (((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) *
          ((m : ℝ) * commonPerturbationPeriod ω' ω)) -
        Real.cos (((ω' i : ℝ) * ω + (ω' k : ℝ) * ω) *
          ((m : ℝ) * commonPerturbationPeriod ω' ω))) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    obtain ⟨mk, hmk⟩ := exists_int_commonPeriodMultiplier_mul ω' k
    have hk := freq_mul_commonPerturbationPeriod_eq hω hmk
    have hc_sub : Real.cos (((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) *
        ((m : ℝ) * commonPerturbationPeriod ω' ω)) = 1 := by
      rw [show ((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) *
          ((m : ℝ) * commonPerturbationPeriod ω' ω) =
          (m : ℝ) * ((ω' i : ℝ) * ω * commonPerturbationPeriod ω' ω -
            (ω' k : ℝ) * ω * commonPerturbationPeriod ω' ω) by ring, hi, hk,
        show (m : ℝ) * ((mi : ℝ) * (2 * Real.pi) - (mk : ℝ) * (2 * Real.pi)) =
            0 + ((m * (mi - mk) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_zero]
    have hc_add : Real.cos (((ω' i : ℝ) * ω + (ω' k : ℝ) * ω) *
        ((m : ℝ) * commonPerturbationPeriod ω' ω)) = 1 := by
      rw [show ((ω' i : ℝ) * ω + (ω' k : ℝ) * ω) *
          ((m : ℝ) * commonPerturbationPeriod ω' ω) =
          (m : ℝ) * ((ω' i : ℝ) * ω * commonPerturbationPeriod ω' ω +
            (ω' k : ℝ) * ω * commonPerturbationPeriod ω' ω) by ring, hi, hk,
        show (m : ℝ) * ((mi : ℝ) * (2 * Real.pi) + (mk : ℝ) * (2 * Real.pi)) =
            0 + ((m * (mi + mk) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_zero]
    rw [hc_sub, hc_add, sub_self, mul_zero]
  rw [hc2, hsum]
  ring

/-- At every integer multiple `m * T` of `commonPerturbationPeriod ω' ω` (`ω ≠ 0`),
`Δ(m T) = 0`. -/
theorem deltaOsc_mul_commonPerturbationPeriod (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) {ω : ℝ} (hω : ω ≠ 0) (m : ℤ) :
    deltaOsc QStar HStar a ω' ω ((m : ℝ) * commonPerturbationPeriod ω' ω) = 0 := by
  simp [deltaOsc, demodulationSignal_mul_commonPerturbationPeriod a ω' hω m]

/-- At every integer multiple `m * T` of `commonPerturbationPeriod ω' ω` (`ω ≠ 0`),
the exact demodulated gradient estimate vanishes: `Ĝ(m T) = 0`. -/
theorem gradientEstimate_mul_commonPerturbationPeriod (QStar : ℝ)
    (θStar θHat a : EuclideanSpace ℝ (Fin n)) (HStar : Matrix (Fin n) (Fin n) ℝ)
    (ω' : Fin n → ℚ) {ω : ℝ} (hω : ω ≠ 0) (m : ℤ) :
    gradientEstimate QStar θStar θHat a HStar ω' ω ((m : ℝ) * commonPerturbationPeriod ω' ω) =
      0 := by
  simp [gradientEstimate, demodulationSignal_mul_commonPerturbationPeriod a ω' hω m]

private lemma intervalIntegral_finset_sum_cont {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s' hx ih =>
      simp only [Finset.sum_insert hx]
      have hx_cont : Continuous (f x) := hf x (Finset.mem_insert_self x s')
      have hs'_cont : Continuous (fun t ↦ ∑ i ∈ s', f i t) := by
        convert Finset.sum_induction (fun i t ↦ f i t) (fun g ↦ Continuous g)
          (fun _ _ ha hb ↦ ha.add hb) continuous_zero
          fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) using 1
        ext t; simp
      rw [intervalIntegral.integral_add (hx_cont.intervalIntegrable _ _)
        (hs'_cont.intervalIntegrable _ _),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma intervalIntegral_sub_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) :
    ∫ t in a..b, (f t - g t) = (∫ t in a..b, f t) - (∫ t in a..b, g t) :=
  intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private lemma intervalIntegral_add_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (a b : ℝ) :
    ∫ t in a..b, (f t + g t) = (∫ t in a..b, f t) + (∫ t in a..b, g t) :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

/-- Zero-mean period integral of every entry of `Δℋ*(t)` over `[0, commonPerturbationPeriod ω' ω]`
under Assumption 1 (`NonResonantFrequencyRatio ω'`). -/
theorem intervalIntegral_deltaScriptH_eq_zero {ω' : Fin n → ℚ}
    (hω' : NonResonantFrequencyRatio ω') {ω : ℝ} (hω : ω ≠ 0)
    (HStar : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    ∫ t in (0 : ℝ)..(commonPerturbationPeriod ω' ω), deltaScriptH HStar a ω' ω t i j = 0 := by
  simp only [deltaScriptH, Matrix.of_apply, perturbationFreq_def]
  rw [intervalIntegral_add_cont (by fun_prop) (by fun_prop),
    intervalIntegral.integral_const_mul,
    show (fun t ↦ Real.cos (2 * ((ω' i : ℝ) * ω) * t)) =
      fun t ↦ Real.cos (((2 * ω' i : ℚ) : ℝ) * ω * t) from
        funext fun t ↦ by congr 1; simp only [Rat.cast_mul, Rat.cast_ofNat]; ring,
    intervalIntegral_cos_eq_zero hω (mul_ne_zero two_ne_zero (hω'.1 i))
      (by obtain ⟨m, hm⟩ := exists_int_commonPeriodMultiplier_mul ω' i
          exact ⟨2 * m, by push_cast; linarith⟩),
    mul_zero, zero_add,
    intervalIntegral_finset_sum_cont _ _ (fun _ _ ↦ by fun_prop)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_sub_cont (by fun_prop) (by fun_prop)]
  obtain ⟨mi, hmi⟩ := exists_int_commonPeriodMultiplier_mul ω' i
  obtain ⟨mk, hmk⟩ := exists_int_commonPeriodMultiplier_mul ω' k
  have hsub_ne : ω' i - ω' k ≠ 0 := sub_ne_zero.mpr (hω'.2.1 i k hki.symm)
  have hadd_ne : ω' i + ω' k ≠ 0 := fun h ↦
    hω'.2.2.2.1 k i k (by linear_combination -h)
  have h1 : ∫ t in (0 : ℝ)..(commonPerturbationPeriod ω' ω),
      Real.cos (((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) * t) = 0 := by
    rw [show (fun t ↦ Real.cos (((ω' i : ℝ) * ω - (ω' k : ℝ) * ω) * t)) =
      fun t ↦ Real.cos (((ω' i - ω' k : ℚ) : ℝ) * ω * t) from
        funext fun t ↦ by congr 1; simp only [Rat.cast_sub]; ring]
    exact intervalIntegral_cos_eq_zero hω hsub_ne ⟨mi - mk, by push_cast; linarith⟩
  have h2 : ∫ t in (0 : ℝ)..(commonPerturbationPeriod ω' ω),
      Real.cos (((ω' i : ℝ) * ω + (ω' k : ℝ) * ω) * t) = 0 := by
    rw [show (fun t ↦ Real.cos (((ω' i : ℝ) * ω + (ω' k : ℝ) * ω) * t)) =
      fun t ↦ Real.cos (((ω' i + ω' k : ℚ) : ℝ) * ω * t) from
        funext fun t ↦ by congr 1; simp only [Rat.cast_add]; ring]
    exact intervalIntegral_cos_eq_zero hω hadd_ne ⟨mi + mk, by push_cast; linarith⟩
  rw [h1, h2, sub_self, mul_zero]

private lemma four_mul_sin_mul_sin_mul_sin (x y z : ℝ) :
    4 * Real.sin x * Real.sin y * Real.sin z =
      Real.sin (x + y - z) + Real.sin (x - y + z) -
        Real.sin (x + y + z) - Real.sin (x - y - z) := by
  have h1 := two_mul_sin_mul_sin x y
  have h2 : Real.sin (x - y + z) - Real.sin (x - y - z) = 2 * Real.cos (x - y) * Real.sin z := by
    rw [Real.sin_add (x - y) z, Real.sin_sub (x - y) z]; ring
  have h3 : Real.sin (x + y + z) - Real.sin (x + y - z) = 2 * Real.cos (x + y) * Real.sin z := by
    rw [Real.sin_add (x + y) z, Real.sin_sub (x + y) z]; ring
  calc 4 * Real.sin x * Real.sin y * Real.sin z
      = (2 * Real.sin x * Real.sin y) * (2 * Real.sin z) := by ring
    _ = (Real.cos (x - y) - Real.cos (x + y)) * (2 * Real.sin z) := by rw [h1]
    _ = (2 * Real.cos (x - y) * Real.sin z) - (2 * Real.cos (x + y) * Real.sin z) := by ring
    _ = (Real.sin (x - y + z) - Real.sin (x - y - z)) -
          (Real.sin (x + y + z) - Real.sin (x + y - z)) := by rw [← h2, ← h3]
    _ = Real.sin (x + y - z) + Real.sin (x - y + z) -
          Real.sin (x + y + z) - Real.sin (x - y - z) := by ring

/-- Zero-mean period integral of every component of `Δ(t)` over `[0, commonPerturbationPeriod ω' ω]`
under Assumption 1 (`NonResonantFrequencyRatio ω'`) and positive frequency ratios `0 < ω' i`. -/
theorem intervalIntegral_deltaOsc_eq_zero {ω' : Fin n → ℚ}
    (hω' : NonResonantFrequencyRatio ω') (hω'_pos : ∀ i, 0 < ω' i) {ω : ℝ} (hω : ω ≠ 0)
    (QStar : ℝ) (HStar : Matrix (Fin n) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∫ t in (0 : ℝ)..(commonPerturbationPeriod ω' ω),
      (deltaOsc QStar HStar a ω' ω t).ofLp i = 0 := by
  simp only [deltaOsc, PiLp.smul_apply, smul_eq_mul, demodulationSignal_ofLp_apply,
    perturbationFreq_def, add_mul]
  have hf2 : Continuous (fun t ↦ (1 / 2 : ℝ) * ⟪probingSignal a ω' ω t,
      HStar.toEuclideanLin (probingSignal a ω' ω t)⟫_ℝ *
        ((2 / a.ofLp i) * Real.sin ((ω' i : ℝ) * ω * t))) := by
    unfold probingSignal perturbationFreq
    fun_prop
  rw [intervalIntegral_add_cont (by fun_prop) hf2]
  obtain ⟨mi, hmi⟩ := exists_int_commonPeriodMultiplier_mul ω' i
  have hfirst : ∫ t in (0 : ℝ)..(commonPerturbationPeriod ω' ω),
      QStar * ((2 / a.ofLp i) * Real.sin ((ω' i : ℝ) * ω * t)) = 0 := by
    rw [show (fun t ↦ QStar * ((2 / a.ofLp i) * Real.sin ((ω' i : ℝ) * ω * t))) =
      fun t ↦ (QStar * (2 / a.ofLp i)) * Real.sin ((ω' i : ℝ) * ω * t) from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul,
      intervalIntegral_sin_eq_zero hω (hω'.1 i) ⟨mi, hmi⟩, mul_zero]
  rw [hfirst, zero_add]
  have hexpand : (fun t ↦ (1 / 2 : ℝ) * ⟪probingSignal a ω' ω t,
      HStar.toEuclideanLin (probingSignal a ω' ω t)⟫_ℝ *
        ((2 / a.ofLp i) * Real.sin ((ω' i : ℝ) * ω * t))) =
      fun t ↦ ∑ j : Fin n, ∑ k : Fin n,
        ((1 / 4 : ℝ) * HStar j k * (a.ofLp j * a.ofLp k / a.ofLp i)) *
          (Real.sin (((ω' i + ω' j - ω' k : ℚ) : ℝ) * ω * t) +
           Real.sin (((ω' i - ω' j + ω' k : ℚ) : ℝ) * ω * t) -
           Real.sin (((ω' i + ω' j + ω' k : ℚ) : ℝ) * ω * t) -
           Real.sin (((ω' i - ω' j - ω' k : ℚ) : ℝ) * ω * t)) := by
    ext t
    simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, probingSignal_ofLp_apply,
      perturbationFreq_def]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h4 := four_mul_sin_mul_sin_mul_sin ((ω' i : ℝ) * ω * t) ((ω' j : ℝ) * ω * t)
      ((ω' k : ℝ) * ω * t)
    simp only [Rat.cast_add, Rat.cast_sub]
    have ha1 : ((ω' i : ℝ) + (ω' j : ℝ) - (ω' k : ℝ)) * ω * t =
        (ω' i : ℝ) * ω * t + (ω' j : ℝ) * ω * t - (ω' k : ℝ) * ω * t := by ring
    have ha2 : ((ω' i : ℝ) - (ω' j : ℝ) + (ω' k : ℝ)) * ω * t =
        (ω' i : ℝ) * ω * t - (ω' j : ℝ) * ω * t + (ω' k : ℝ) * ω * t := by ring
    have ha3 : ((ω' i : ℝ) + (ω' j : ℝ) + (ω' k : ℝ)) * ω * t =
        (ω' i : ℝ) * ω * t + (ω' j : ℝ) * ω * t + (ω' k : ℝ) * ω * t := by ring
    have ha4 : ((ω' i : ℝ) - (ω' j : ℝ) - (ω' k : ℝ)) * ω * t =
        (ω' i : ℝ) * ω * t - (ω' j : ℝ) * ω * t - (ω' k : ℝ) * ω * t := by ring
    rw [ha1, ha2, ha3, ha4, ← h4]
    ring
  rw [hexpand, intervalIntegral_finset_sum_cont _ _ (fun _ _ ↦ by fun_prop)]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [intervalIntegral_finset_sum_cont _ _ (fun _ _ ↦ by fun_prop)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  obtain ⟨mj, hmj⟩ := exists_int_commonPeriodMultiplier_mul ω' j
  obtain ⟨mk, hmk⟩ := exists_int_commonPeriodMultiplier_mul ω' k
  have hq1 : ω' i + ω' j - ω' k ≠ 0 := by
    by_cases hjk : k = j
    · subst hjk; simpa using hω'.1 i
    · exact fun h ↦ hω'.2.2.2.2.2 i k j hjk (by linear_combination h)
  have hq2 : ω' i - ω' j + ω' k ≠ 0 := by
    by_cases hjk : j = k
    · subst hjk; simpa using hω'.1 i
    · exact fun h ↦ hω'.2.2.2.2.2 i j k hjk (by linear_combination h)
  have hq3 : ω' i + ω' j + ω' k ≠ 0 := by
    have := hω'_pos i; have := hω'_pos j; have := hω'_pos k; linarith
  have hq4 : ω' i - ω' j - ω' k ≠ 0 := fun h ↦
    hω'.2.2.2.2.1 i j k (by linear_combination h)
  have hs1 := intervalIntegral_sin_eq_zero hω hq1 ⟨mi + mj - mk, by push_cast; linarith⟩
  have hs2 := intervalIntegral_sin_eq_zero hω hq2 ⟨mi - mj + mk, by push_cast; linarith⟩
  have hs3 := intervalIntegral_sin_eq_zero hω hq3 ⟨mi + mj + mk, by push_cast; linarith⟩
  have hs4 := intervalIntegral_sin_eq_zero hω hq4 ⟨mi - mj - mk, by push_cast; linarith⟩
  rw [intervalIntegral_sub_cont (by fun_prop) (by fun_prop),
    intervalIntegral_sub_cont (by fun_prop) (by fun_prop),
    intervalIntegral_add_cont (by fun_prop) (by fun_prop),
    hs1, hs2, hs3, hs4]
  ring

end GradientEstimateHarmonic

/-! ### 4. Event-Triggered Control Law, Trigger Function & Closed-Loop Trajectories -/

section EventTriggeredDynamics

variable {n : ℕ}

/-- Event-triggering quadratic function
`Γ(Ĝ, e) = Ĝᵀ Q_G Ĝ - eᵀ Q_e e` (`\label{eq:gamma}`, `\label{eq:gamma_event_1_siso}`). -/
def triggerFunction (QG Qe : Matrix (Fin n) (Fin n) ℝ)
    (GHat e : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪GHat, QG.toEuclideanLin GHat⟫_ℝ - ⟪e, Qe.toEuclideanLin e⟫_ℝ

/-- Definitional equation for `triggerFunction`. -/
theorem triggerFunction_def (QG Qe : Matrix (Fin n) (Fin n) ℝ)
    (GHat e : EuclideanSpace ℝ (Fin n)) :
    triggerFunction QG Qe GHat e =
      ⟪GHat, QG.toEuclideanLin GHat⟫_ℝ - ⟪e, Qe.toEuclideanLin e⟫_ℝ :=
  rfl

/-- Characterization of nonnegativity of `triggerFunction`. -/
@[simp, grind =]
theorem triggerFunction_nonneg_iff (QG Qe : Matrix (Fin n) (Fin n) ℝ)
    (GHat e : EuclideanSpace ℝ (Fin n)) :
    0 ≤ triggerFunction QG Qe GHat e ↔
      ⟪e, Qe.toEuclideanLin e⟫_ℝ ≤ ⟪GHat, QG.toEuclideanLin GHat⟫_ℝ :=
  sub_nonneg

/-- When `e = 0` and `QG.PosSemidef`, `triggerFunction QG Qe GHat 0 ≥ 0`. -/
theorem triggerFunction_zero_right_nonneg {QG : Matrix (Fin n) (Fin n) ℝ} (hQG : QG.PosSemidef)
    (Qe : Matrix (Fin n) (Fin n) ℝ) (GHat : EuclideanSpace ℝ (Fin n)) :
    0 ≤ triggerFunction QG Qe GHat 0 := by
  simp only [triggerFunction_def, map_zero, inner_zero_right, sub_zero]
  have h := hQG.dotProduct_mulVec_nonneg GHat.ofLp
  simpa [PiLp.inner_apply, RCLike.inner_apply, RCLike.re_to_real, star_trivial,
    Matrix.toLpLin_apply, dotProduct, mul_comm] using h

/-- A strictly increasing, unbounded sequence of event-triggering instants
`0 = t_0 < t_1 < t_2 < ...` (`\label{eq:s_k_event_siso}`). -/
def IsTriggerSchedule (t : ℕ → ℝ) : Prop :=
  t 0 = 0 ∧ StrictMono t ∧ Tendsto t atTop atTop

/-- Between consecutive event instants, `t k < t (k + 1)`. -/
theorem IsTriggerSchedule.lt_succ {t : ℕ → ℝ} (ht : IsTriggerSchedule t) (k : ℕ) :
    t k < t (k + 1) :=
  ht.2.1 (Nat.lt_succ_self k)

/-- Every event instant `t k` is nonnegative. -/
theorem IsTriggerSchedule.nonneg {t : ℕ → ℝ} (ht : IsTriggerSchedule t) (k : ℕ) :
    0 ≤ t k :=
  ht.1 ▸ ht.2.1.monotone (Nat.zero_le k)

/-- Predicate characterizing an average event-triggered closed-loop trajectory
`(Ĝ_av, θ̃_av, e_av)` over a trigger schedule `t : ℕ → ℝ`
(`\label{eq:dotHatGav_event_1_siso}`–`\label{eq:gamma_event_1_siso}`):
- `Ĝ_av` is continuous on `[0, ∞)` and on each inter-event interval `[t_k, t_{k+1})` satisfies
  `dĜ_av/dt = H* K Ĝ_av + H* K e_av`,
- `e_av(t) = Ĝ_av(t_k) - Ĝ_av(t)` for `t ∈ [t_k, t_{k+1})`,
- `Ĝ_av(t) = H* θ̃_av(t)` (`\label{eq:hatGav_event_1_siso}`),
- the average ETM maintains `Γ(Ĝ_av(t), e_av(t)) ≥ 0` on `[t_k, t_{k+1})`
  (`\label{eq:tk+1_event_av_siso}`). -/
def IsAverageClosedLoopTrajectory (HStar K QG Qe : Matrix (Fin n) (Fin n) ℝ)
    (t : ℕ → ℝ) (GHatAv θTildeAv eAv : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsTriggerSchedule t ∧
  ContinuousOn GHatAv (Ici 0) ∧
  (∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)),
    HasDerivWithinAt GHatAv
      ((HStar * K).toEuclideanLin (GHatAv s) + (HStar * K).toEuclideanLin (eAv s))
      (Ici s) s) ∧
  (∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)), eAv s = GHatAv (t k) - GHatAv s) ∧
  (∀ s ∈ Ici 0, GHatAv s = HStar.toEuclideanLin (θTildeAv s)) ∧
  (∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)), 0 ≤ triggerFunction QG Qe (GHatAv s) (eAv s))

/-- Predicate characterizing an actual event-triggered closed-loop trajectory
`(Ĝ, θ̃, e)` over a trigger schedule `t : ℕ → ℝ`
(`\label{eq:dotHatGav_event_3_siso}`–`\label{eq:tk+1_event}`, `\label{eq:hatG_20240302_3}`). -/
def IsActualClosedLoopTrajectory (QStar : ℝ) (HStar K QG Qe : Matrix (Fin n) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (ω' : Fin n → ℚ) (ω : ℝ)
    (t : ℕ → ℝ) (GHat θTilde e : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsTriggerSchedule t ∧
  ContinuousOn θTilde (Ici 0) ∧
  ContinuousOn GHat (Ici 0) ∧
  (∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)),
    HasDerivWithinAt θTilde
      (K.toEuclideanLin (GHat s) + K.toEuclideanLin (e s)) (Ici s) s) ∧
  (∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)), e s = GHat (t k) - GHat s) ∧
  (∀ s ∈ Ici 0,
    GHat s = WithLp.toLp 2 ((HStar + deltaScriptH HStar a ω' ω s) *ᵥ (θTilde s).ofLp) +
      deltaOsc QStar HStar a ω' ω s) ∧
  (∀ k : ℕ, ∀ s ∈ Ico (t k) (t (k + 1)), 0 ≤ triggerFunction QG Qe (GHat s) (e s))

end EventTriggeredDynamics

end

end Papers.arxiv_2608_10246
