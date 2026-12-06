module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Roy D. Yates, Marian
   Codreanu, Hamid R. Sadjadpour, "Age Dispersion and Higher-Order AoI in Status Update
   Systems", arXiv:2608.01006 (v1), https://arxiv.org/abs/2608.01006. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Exponential.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# M/G/1/1 Queue with Probabilistic Preemption: Closed-Form Formulas and Laplace API

This module formalizes the measure-theoretic service-time Laplace transform and its general
positivity and integrability properties on nonnegative service-time laws, the M/G/1/1
probabilistic-preemption renewal formulas, the preemptive and non-preemptive limiting age
dispersions, the average AoI and $k$-th order AoI formulas, and the weighted objective from
*Age Dispersion and Higher-Order AoI in Status Update Systems* (arXiv:2608.01006v1), under
standard Lean axioms. The Gamma service-time specialization, hazard-rate comparison, and
arrival-rate monotonicity theorems live in `Papers.arxiv_2608_01006.GammaAnalysis`.

## Main declarations

* `Papers.arxiv_2608_01006.serviceLaplace`,
  `Papers.arxiv_2608_01006.serviceWeightedLaplace`: the service-time Laplace transform
  $L_S(s) = \int e^{-s x}\,\mathrm{d}\nu(x)$ and weighted Laplace transform
  $L'_S(s) = \int x e^{-s x}\,\mathrm{d}\nu(x)$ of a service-time law $\nu$.
* `Papers.arxiv_2608_01006.ae_nonneg_of_measure_Iio_zero`,
  `Papers.arxiv_2608_01006.integrable_exp_neg_mul_of_ae_nonneg`,
  `Papers.arxiv_2608_01006.serviceLaplace_pos`,
  `Papers.arxiv_2608_01006.integrable_mul_exp_neg_mul_of_ae_nonneg`,
  `Papers.arxiv_2608_01006.integrable_sq_mul_exp_neg_mul_of_ae_nonneg`,
  `Papers.arxiv_2608_01006.hasDerivWithinAt_serviceLaplace_Ici_zero`: general positivity,
  Laplace integrability, and right-hand differentiability at $0$ on $[0, \infty)$ for
  arbitrary nonnegative service-time measures $\nu$.
* `Papers.arxiv_2608_01006.mg11MeanInterdeparture`,
  `Papers.arxiv_2608_01006.mg11MeanInterdeparture_eq_idle_add_busy`: the M/G/1/1 average
  interdeparture time (stationary first-order age dispersion $\overline{D}$) under arrival rate
  $\lambda$ and preemption probability $\theta$, and its first-principles renewal decomposition.
* `Papers.arxiv_2608_01006.mg11PreemptiveDispersion`,
  `Papers.arxiv_2608_01006.mg11NonPreemptiveDispersion`,
  `Papers.arxiv_2608_01006.mg11MeanInterdeparture_one`,
  `Papers.arxiv_2608_01006.tendsto_mg11MeanInterdeparture_nhdsNE_zero`,
  `Papers.arxiv_2608_01006.tendsto_mg11MeanInterdeparture_nhdsGT_zero_of_hasDerivWithinAt`,
  `Papers.arxiv_2608_01006.tendsto_mg11MeanInterdeparture_nhdsGT_zero`: the preemptive
  ($\theta = 1$) and non-preemptive ($\theta \to 0^+$) limiting age dispersions
  $\overline{D}_{\mathrm{P}}$ and $\overline{D}_{\mathrm{NP}}$.
* `Papers.arxiv_2608_01006.mg11MeanAoi`, `Papers.arxiv_2608_01006.mg11MeanKthAoi`,
  `Papers.arxiv_2608_01006.mg11MeanAoi_eq_renewal_moments`,
  `Papers.arxiv_2608_01006.mg11WeightedObjective`: the stationary average AoI $\Delta$,
  average $k$-th order AoI $\Delta^{(k)}$, renewal-moment derivation, and weighted objective
  $\Delta + \alpha \overline{D}$.

## Source correspondence

* Section II-B (`Age_Dispersion.tex:253-293`), Eq. (9) ->
  `serviceLaplace`, `serviceLaplace_pos`, `mg11MeanInterdeparture`,
  `mg11MeanInterdeparture_eq_add_inv`, `mg11MeanInterdeparture_eq_idle_add_busy`,
  `integral_measureReal_Ioi_expMeasure_eq_serviceLaplace`
* Section II-B, Remark 1 (`Age_Dispersion.tex:295-303`), Eq. (10) ->
  `mg11PreemptiveDispersion`, `mg11NonPreemptiveDispersion`, `mg11MeanInterdeparture_one`,
  `hasDerivWithinAt_serviceLaplace_Ici_zero`, `tendsto_mg11MeanInterdeparture_nhdsNE_zero`,
  `tendsto_mg11MeanInterdeparture_nhdsGT_zero_of_hasDerivWithinAt`,
  `tendsto_mg11MeanInterdeparture_nhdsGT_zero`
* Section III, Theorem 1 (`Age_Dispersion.tex:462-473`), Eqs. (21)–(22) ->
  `serviceWeightedLaplace`, `mg11MeanAoi`, `mg11MeanKthAoi`,
  `mg11MeanKthAoi_eq_add_mul_mg11MeanInterdeparture`, `mg11MeanAoi_eq_renewal_moments`
* Section IV (`Age_Dispersion.tex:498-760`), Figs. 4–5 ->
  `mg11WeightedObjective`, `mg11WeightedObjective_natCast_sub_one`,
  `mg11WeightedObjective_sub_one_of_one_le` (with Gamma-specific results in `GammaAnalysis`)

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

namespace Papers.arxiv_2608_01006

/-! ### Section 1: Service-Time Laplace Transform and M/G/1/1 Renewal Cycle -/

/-- The Laplace transform $L_S(s) = \mathbb{E}[e^{-s S}] = \int e^{-s x}\,\mathrm{d}\nu(x)$
of a service-time measure $\nu$ on $\mathbb{R}$ evaluated at $s \in \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def serviceLaplace (ν : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ x, Real.exp (-s * x) ∂ν

/-- Definitional expansion of `serviceLaplace`. -/
theorem serviceLaplace_def (ν : Measure ℝ) (s : ℝ) :
    serviceLaplace ν s = ∫ x, Real.exp (-s * x) ∂ν := by rfl

/-- The service-time Laplace transform at $s$ equals the moment-generating function of the
identity random variable under $\nu$ evaluated at $-s$. -/
theorem serviceLaplace_eq_mgf (ν : Measure ℝ) (s : ℝ) :
    serviceLaplace ν s = mgf id ν (-s) := by rfl

/-- At $s = 0$, the Laplace transform of any probability measure $\nu$ equals $1$. -/
@[simp]
theorem serviceLaplace_zero (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    serviceLaplace ν 0 = 1 := by simp [serviceLaplace]

/-- The service-time Laplace transform is always nonnegative. -/
theorem serviceLaplace_nonneg (ν : Measure ℝ) (s : ℝ) :
    0 ≤ serviceLaplace ν s := integral_nonneg fun _ ↦ Real.exp_nonneg _

/-- If a measure $\nu$ on $\mathbb{R}$ assigns zero mass to $(-\infty, 0)$, then the identity
variable is $\nu$-almost everywhere nonnegative. -/
theorem ae_nonneg_of_measure_Iio_zero (ν : Measure ℝ) (hν : ν (Iio 0) = 0) :
    ∀ᵐ x ∂ν, 0 ≤ x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬0 ≤ x} = Iio 0 := by
    ext x
    simp [not_le]
  rw [hset, hν]

/-- For a finite measure $\nu$ supported on $[0, \infty)$ and $s \ge 0$, the exponential kernel
$x \mapsto e^{-s x}$ is $\nu$-integrable. -/
theorem integrable_exp_neg_mul_of_ae_nonneg (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (fun x : ℝ ↦ Real.exp (-s * x)) ν := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
  filter_upwards [hν] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  linarith [mul_nonneg hs hx]

/-- For a probability measure $\nu$ supported on $[0, \infty)$ and $s \ge 0$, the Laplace
transform satisfies $0 < L_S(s)$. -/
theorem serviceLaplace_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {s : ℝ} (hs : 0 ≤ s) :
    0 < serviceLaplace ν s := by
  rw [serviceLaplace_def,
    integral_pos_iff_support_of_nonneg (fun _ ↦ Real.exp_nonneg _)
      (integrable_exp_neg_mul_of_ae_nonneg ν hν hs)]
  have hsupp : Function.support (fun x : ℝ ↦ Real.exp (-s * x)) = univ := by
    ext x
    simp [Real.exp_ne_zero]
  rw [hsupp, measure_univ]
  exact one_pos

/-- For a finite measure $\nu$ supported on $[0, \infty)$ and $s > 0$, the linearly weighted
exponential kernel $x \mapsto x e^{-s x}$ is $\nu$-integrable. -/
theorem integrable_mul_exp_neg_mul_of_ae_nonneg (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ x * Real.exp (-s * x)) ν := by
  refine Integrable.mono' (integrable_const (1 / s))
    (continuous_id.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
  filter_upwards [hν] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg hx (Real.exp_nonneg _))]
  have h1 : s * x ≤ Real.exp (s * x) := by linarith [Real.add_one_le_exp (s * x)]
  have h2 : s * (x * Real.exp (-s * x)) ≤ 1 := by
    calc s * (x * Real.exp (-s * x))
        = (s * x) * Real.exp (-s * x) := by ring
      _ ≤ Real.exp (s * x) * Real.exp (-s * x) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  exact (le_div_iff₀' hs).mpr h2

/-- For a finite measure $\nu$ supported on $[0, \infty)$ and $s > 0$, the quadratically weighted
exponential kernel $x \mapsto x^2 e^{-s x}$ is $\nu$-integrable. -/
theorem integrable_sq_mul_exp_neg_mul_of_ae_nonneg (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-s * x)) ν := by
  refine Integrable.mono' (integrable_const (4 / s ^ 2))
    ((continuous_id.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
  filter_upwards [hν] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_nonneg _))]
  have hu_nonneg : 0 ≤ s * x / 2 := by positivity
  have hu : s * x / 2 ≤ Real.exp (s * x / 2) := by
    linarith [Real.add_one_le_exp (s * x / 2)]
  have hu2 : (s * x / 2) ^ 2 ≤ Real.exp (s * x) := by
    calc (s * x / 2) ^ 2
        ≤ Real.exp (s * x / 2) ^ 2 := pow_le_pow_left₀ hu_nonneg hu 2
      _ = Real.exp (s * x / 2) * Real.exp (s * x / 2) := sq _
      _ = Real.exp (s * x) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : s ^ 2 * (x ^ 2 * Real.exp (-s * x)) ≤ 4 := by
    calc s ^ 2 * (x ^ 2 * Real.exp (-s * x))
        = 4 * ((s * x / 2) ^ 2 * Real.exp (-s * x)) := by ring
      _ ≤ 4 * (Real.exp (s * x) * Real.exp (-s * x)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hu2 (Real.exp_nonneg _)) (by norm_num)
      _ = 4 := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]
  exact (le_div_iff₀' (sq_pos_of_pos hs)).mpr h2

/-- For a probability measure $\nu$ supported on $[0, \infty)$ and $s \ge 0$, the Laplace
transform satisfies $L_S(s) \le 1$. -/
theorem serviceLaplace_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {s : ℝ} (hs : 0 ≤ s) :
    serviceLaplace ν s ≤ 1 := by
  have h1 : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂ν := by simp
  rw [serviceLaplace_def, h1]
  refine integral_mono_ae (integrable_exp_neg_mul_of_ae_nonneg ν hν hs) (integrable_const 1) ?_
  filter_upwards [hν] with x hx
  rw [Real.exp_le_one_iff]
  linarith [mul_nonneg hs hx]

/-- The weighted service-time Laplace transform
$L'_S(s) = \mathbb{E}[S e^{-s S}] = \int x e^{-s x}\,\mathrm{d}\nu(x)$. -/
@[nolint defsWithUnderscore]
noncomputable def serviceWeightedLaplace (ν : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ x, x * Real.exp (-s * x) ∂ν

/-- Definitional expansion of `serviceWeightedLaplace`. -/
theorem serviceWeightedLaplace_def (ν : Measure ℝ) (s : ℝ) :
    serviceWeightedLaplace ν s = ∫ x, x * Real.exp (-s * x) ∂ν := by rfl

/-- At $s = 0$, the weighted Laplace transform equals the mean service time
$\int x\,\mathrm{d}\nu(x)$. -/
@[simp]
theorem serviceWeightedLaplace_zero (ν : Measure ℝ) :
    serviceWeightedLaplace ν 0 = ∫ x, x ∂ν := by simp [serviceWeightedLaplace]

/-- For a measure $\nu$ supported on $[0, \infty)$, the weighted Laplace transform is
nonnegative. -/
theorem serviceWeightedLaplace_nonneg (ν : Measure ℝ) (hν : ∀ᵐ x ∂ν, 0 ≤ x) (s : ℝ) :
    0 ≤ serviceWeightedLaplace ν s := by
  rw [serviceWeightedLaplace_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hν] with x hx
  exact mul_nonneg hx (Real.exp_nonneg _)

/-- For a service-time measure $\nu$ supported on $[0, \infty)$ and an exponential preemption
clock of rate $s > 0$, integrating the preemption survival probability
$(\mathrm{expMeasure}\,s).\mathrm{real}\,(x, \infty) = e^{-s x}$ against $\nu$ yields the
service-time Laplace transform $L_S(s)$. -/
theorem integral_measureReal_Ioi_expMeasure_eq_serviceLaplace (ν : Measure ℝ)
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {s : ℝ} (hs : 0 < s) :
    ∫ x, (expMeasure s).real (Ioi x) ∂ν = serviceLaplace ν s := by
  rw [serviceLaplace_def]
  refine integral_congr_ae ?_
  filter_upwards [hν] with x hx
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure hs x, ite_eq_left hx, neg_mul]

/-- Variant of `integral_measureReal_Ioi_expMeasure_eq_serviceLaplace` for a service-time law
almost surely concentrated on $(0, \infty)$. -/
theorem integral_measureReal_Ioi_expMeasure_eq_serviceLaplace_of_ae_pos (ν : Measure ℝ)
    (hν : ∀ᵐ x ∂ν, 0 < x) {s : ℝ} (hs : 0 < s) :
    ∫ x, (expMeasure s).real (Ioi x) ∂ν = serviceLaplace ν s :=
  integral_measureReal_Ioi_expMeasure_eq_serviceLaplace ν (hν.mono fun _ hx ↦ hx.le) hs

/-- The average interdeparture time $\mathbb{E}[Y]$ (which equals the stationary first-order
age dispersion $\overline{D}$) of an M/G/1/1 queue with Poisson arrival rate $\lambda$,
service-time law $\nu$, and preemption probability $\theta$:
$$\mathbb{E}[Y] = \frac{L_S(\lambda\theta)(\theta - 1) + 1}{\lambda\theta L_S(\lambda\theta)}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def mg11MeanInterdeparture (ν : Measure ℝ) (lam theta : ℝ) : ℝ :=
  (serviceLaplace ν (lam * theta) * (theta - 1) + 1) /
    (lam * theta * serviceLaplace ν (lam * theta))

/-- Definitional expansion of `mg11MeanInterdeparture`. -/
theorem mg11MeanInterdeparture_def (ν : Measure ℝ) (lam theta : ℝ) :
    mg11MeanInterdeparture ν lam theta =
      (serviceLaplace ν (lam * theta) * (theta - 1) + 1) /
        (lam * theta * serviceLaplace ν (lam * theta)) := by rfl

/-- Partial-fraction decomposition of the M/G/1/1 mean interdeparture time:
$$\mathbb{E}[Y] = \frac{\theta - 1}{\lambda\theta} +
  \frac{1}{\lambda\theta L_S(\lambda\theta)}.$$ -/
theorem mg11MeanInterdeparture_eq_add_inv (ν : Measure ℝ) {lam theta : ℝ}
    (hlam : lam ≠ 0) (htheta : theta ≠ 0) (hL : serviceLaplace ν (lam * theta) ≠ 0) :
    mg11MeanInterdeparture ν lam theta =
      (theta - 1) / (lam * theta) + 1 / (lam * theta * serviceLaplace ν (lam * theta)) := by
  rw [mg11MeanInterdeparture_def]; field_simp

/-- First-principles renewal decomposition of the M/G/1/1 mean interdeparture time:
an interdeparture cycle $Y = I + B$ consists of an exponential idle period
$I \sim \mathrm{Exp}(\lambda)$ with mean
$\int x\,\mathrm{d}(\mathrm{expMeasure}\,\lambda) = 1/\lambda$
followed by a busy period $B$ of mean
$\mathbb{E}[B] = \frac{(1 - L_S(\lambda\theta))/(\lambda\theta)}{L_S(\lambda\theta)}$. -/
theorem mg11MeanInterdeparture_eq_idle_add_busy (ν : Measure ℝ) {lam theta : ℝ}
    (hlam : 0 < lam) (htheta : theta ≠ 0) (hL : serviceLaplace ν (lam * theta) ≠ 0) :
    (∫ x, x ∂expMeasure lam) +
        ((1 - serviceLaplace ν (lam * theta)) / (lam * theta)) /
          serviceLaplace ν (lam * theta) =
      mg11MeanInterdeparture ν lam theta := by
  rw [TauCeti.Probability.integral_id_expMeasure hlam, mg11MeanInterdeparture_def]
  have hlam0 : lam ≠ 0 := hlam.ne'
  field_simp; ring

/-- Positivity of the M/G/1/1 mean interdeparture time when $\lambda > 0$, $\theta > 0$, and
$0 < L_S(\lambda\theta) \le 1$. -/
theorem mg11MeanInterdeparture_pos (ν : Measure ℝ) {lam theta : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta)
    (hL_pos : 0 < serviceLaplace ν (lam * theta))
    (hL_le : serviceLaplace ν (lam * theta) ≤ 1) :
    0 < mg11MeanInterdeparture ν lam theta := by
  rw [mg11MeanInterdeparture_def]
  have hnum : 0 < serviceLaplace ν (lam * theta) * (theta - 1) + 1 := by nlinarith
  exact div_pos hnum (mul_pos (mul_pos hlam htheta) hL_pos)

/-! ### Section 2: Preemptive ($\theta = 1$) and Non-Preemptive ($\theta \to 0$) Age Dispersions -/

/-- The age dispersion $\overline{D}_{\mathrm{P}} = \frac{1}{\lambda L_S(\lambda)}$ of an
M/G/1/1 queue under the full-preemption policy ($\theta = 1$). -/
@[nolint defsWithUnderscore]
noncomputable def mg11PreemptiveDispersion (ν : Measure ℝ) (lam : ℝ) : ℝ :=
  1 / (lam * serviceLaplace ν lam)

/-- Definitional expansion of `mg11PreemptiveDispersion`. -/
theorem mg11PreemptiveDispersion_def (ν : Measure ℝ) (lam : ℝ) :
    mg11PreemptiveDispersion ν lam = 1 / (lam * serviceLaplace ν lam) := by rfl

/-- The age dispersion $\overline{D}_{\mathrm{NP}} = \mathbb{E}[S] + \frac{1}{\lambda}$ of an
M/G/1/1 queue under the non-preemptive policy ($\theta \to 0$). -/
@[nolint defsWithUnderscore]
noncomputable def mg11NonPreemptiveDispersion (ν : Measure ℝ) (lam : ℝ) : ℝ :=
  (∫ x, x ∂ν) + 1 / lam

/-- Definitional expansion of `mg11NonPreemptiveDispersion`. -/
theorem mg11NonPreemptiveDispersion_def (ν : Measure ℝ) (lam : ℝ) :
    mg11NonPreemptiveDispersion ν lam = (∫ x, x ∂ν) + 1 / lam := by rfl

/-- In the non-preemptive regime, the age dispersion equals the sum of the mean service time
and the mean exponential idle period $\int x\,\mathrm{d}(\mathrm{expMeasure}\,\lambda)$. -/
theorem mg11NonPreemptiveDispersion_eq_service_add_idle (ν : Measure ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    mg11NonPreemptiveDispersion ν lam = (∫ x, x ∂ν) + ∫ x, x ∂expMeasure lam := by
  rw [mg11NonPreemptiveDispersion_def, TauCeti.Probability.integral_id_expMeasure hlam, one_div]

/-- At $\theta = 1$ (full preemption), the M/G/1/1 mean interdeparture time reduces to
$\overline{D}_{\mathrm{P}} = \frac{1}{\lambda L_S(\lambda)}$. -/
@[simp]
theorem mg11MeanInterdeparture_one (ν : Measure ℝ) (lam : ℝ) :
    mg11MeanInterdeparture ν lam 1 = mg11PreemptiveDispersion ν lam := by
  simp [mg11MeanInterdeparture, mg11PreemptiveDispersion]

/-- Difference-quotient decomposition of `mg11MeanInterdeparture` for $\theta \ne 0$:
$$\frac{L_S(\lambda\theta)(\theta - 1) + 1}{\lambda\theta L_S(\lambda\theta)} =
\frac{L_S(\lambda\theta) - \theta^{-1}(L_S(\lambda\theta) - 1)}{\lambda L_S(\lambda\theta)}.$$ -/
private lemma mg11MeanInterdeparture_eq_slope_form (ν : Measure ℝ) (lam : ℝ) {theta : ℝ}
    (htheta : theta ≠ 0) :
    mg11MeanInterdeparture ν lam theta =
      (serviceLaplace ν (lam * theta) -
          theta⁻¹ * (serviceLaplace ν (lam * theta) - 1)) /
        (lam * serviceLaplace ν (lam * theta)) := by
  rw [mg11MeanInterdeparture_def]
  have hnum : theta * (serviceLaplace ν (lam * theta) -
      theta⁻¹ * (serviceLaplace ν (lam * theta) - 1)) =
      serviceLaplace ν (lam * theta) * (theta - 1) + 1 := by
    linear_combination -(serviceLaplace ν (lam * theta) - 1) * mul_inv_cancel₀ htheta
  have hden : theta * (lam * serviceLaplace ν (lam * theta)) =
      lam * theta * serviceLaplace ν (lam * theta) := by ring
  rw [← hnum, ← hden, mul_div_mul_left _ _ htheta]

/-- As the preemption probability $\theta \to 0$ ($\theta \ne 0$), the M/G/1/1 mean
interdeparture time converges to the non-preemptive age dispersion
$\overline{D}_{\mathrm{NP}} = \mathbb{E}[S] + \frac{1}{\lambda}$, whenever $L_S$ has
derivative $-\mathbb{E}[S]$ at $0$. -/
theorem tendsto_mg11MeanInterdeparture_nhdsNE_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam : ℝ} (hlam : lam ≠ 0)
    (hderiv : HasDerivAt (serviceLaplace ν) (-(∫ x, x ∂ν)) 0) :
    Tendsto (fun theta ↦ mg11MeanInterdeparture ν lam theta)
      (𝓝[≠] 0) (𝓝 (mg11NonPreemptiveDispersion ν lam)) := by
  let g : ℝ → ℝ := fun theta ↦ serviceLaplace ν (lam * theta)
  have hg0 : g 0 = 1 := by simp [g]
  have hinner : HasDerivAt (fun theta : ℝ ↦ lam * theta) lam 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul lam
  have hg_deriv : HasDerivAt g (-(∫ x, x ∂ν) * lam) 0 := by
    have hcomp := HasDerivAt.comp (0 : ℝ) (by simpa using hderiv) hinner
    exact hcomp
  have hg_cont : Tendsto g (𝓝[≠] 0) (𝓝 1) := by
    rw [← hg0]; exact hg_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg_slope : Tendsto (fun theta : ℝ ↦ theta⁻¹ * (g theta - 1))
      (𝓝[≠] 0) (𝓝 (-(∫ x, x ∂ν) * lam)) := by
    simpa [g, hg0, smul_eq_mul] using hg_deriv.tendsto_slope_zero
  have hlim : Tendsto
      (fun theta : ℝ ↦ (g theta - theta⁻¹ * (g theta - 1)) / (lam * g theta))
      (𝓝[≠] 0) (𝓝 ((1 - -(∫ x, x ∂ν) * lam) / (lam * 1))) :=
    (hg_cont.sub hg_slope).div (tendsto_const_nhds.mul hg_cont) (by simpa using hlam)
  have hval : (1 - -(∫ x, x ∂ν) * lam) / (lam * 1) = mg11NonPreemptiveDispersion ν lam := by
    rw [mg11NonPreemptiveDispersion_def]; field_simp; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with theta htheta
  exact (mg11MeanInterdeparture_eq_slope_form ν lam htheta).symm

/-- For any probability measure $\nu$ supported on $[0, \infty)$ with finite mean
$\int x\,\mathrm{d}\nu(x)$, the service-time Laplace transform
$L_S(s) = \int e^{-s x}\,\mathrm{d}\nu(x)$ has right-hand derivative $-\mathbb{E}[S]$ at $0$ on
$[0, \infty)$, without requiring a finite left-hand moment-generating function. -/
theorem hasDerivWithinAt_serviceLaplace_Ici_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hν_int : Integrable id ν) :
    HasDerivWithinAt (serviceLaplace ν) (-(∫ x, x ∂ν)) (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Ici (0 : ℝ) \ {0} = Ioi (0 : ℝ) := by
    ext s; simp [lt_iff_le_and_ne, eq_comm]
  rw [hdiff]
  have hslope_eq : ∀ s : ℝ, 0 < s →
      slope (serviceLaplace ν) 0 s = ∫ x, (Real.exp (-s * x) - 1) / s ∂ν := by
    intro s hs
    rw [slope_def_field, sub_zero, serviceLaplace_def, serviceLaplace_zero]
    have h1 : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂ν := by simp
    rw [h1, ← integral_sub (integrable_exp_neg_mul_of_ae_nonneg ν hν hs.le) (integrable_const 1),
      div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [div_eq_inv_mul, mul_comm]
  have hlim : Tendsto (fun s : ℝ ↦ ∫ x, (Real.exp (-s * x) - 1) / s ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (-(∫ x, x ∂ν))) := by
    rw [← integral_neg]
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ ‖x‖) ?_ ?_
      hν_int.norm ?_
    · refine eventually_mem_nhdsWithin.mono fun s _ ↦ ?_
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).div_const s).aestronglyMeasurable
    · refine eventually_mem_nhdsWithin.mono fun s hs ↦ ?_
      have hs0 : 0 < s := hs
      filter_upwards [hν] with x hx
      have hexp_le : Real.exp (-s * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      have h1_sub : 1 - s * x ≤ Real.exp (-s * x) := by
        linarith [Real.add_one_le_exp (-s * x)]
      have hnonpos : Real.exp (-s * x) - 1 ≤ 0 := sub_nonpos.mpr hexp_le
      rw [Real.norm_eq_abs, abs_div, abs_of_nonpos hnonpos, abs_of_pos hs0, Real.norm_of_nonneg hx,
        div_le_iff₀ hs0]
      linarith
    · filter_upwards [hν] with x _
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s * x)) (-x) 0 := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -s * x) (-x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).neg.mul_const x)
        simpa using hlin.exp
      have hts := (hd.tendsto_slope_zero).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun _ hy ↦ ne_of_gt hy))
      refine hts.congr' (eventually_mem_nhdsWithin.mono fun s _ ↦ ?_)
      simp [div_eq_inv_mul, mul_comm]
  exact hlim.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ (hslope_eq s hs).symm)

/-- Right-hand limit as $\theta \to 0^+$ of the M/G/1/1 mean interdeparture time, assuming only
right-hand differentiability of $L_S$ at $0$ on $[0, \infty)$ and $\lambda > 0$. -/
theorem tendsto_mg11MeanInterdeparture_nhdsGT_zero_of_hasDerivWithinAt
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {lam : ℝ} (hlam : 0 < lam)
    (hderiv : HasDerivWithinAt (serviceLaplace ν) (-(∫ x, x ∂ν)) (Ici 0) 0) :
    Tendsto (fun theta ↦ mg11MeanInterdeparture ν lam theta)
      (𝓝[>] 0) (𝓝 (mg11NonPreemptiveDispersion ν lam)) := by
  let g : ℝ → ℝ := fun theta ↦ serviceLaplace ν (lam * theta)
  have hg0 : g 0 = 1 := by simp [g]
  have hinner : HasDerivWithinAt (fun theta : ℝ ↦ lam * theta) lam (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul lam).hasDerivWithinAt
  have hmaps : MapsTo (fun theta : ℝ ↦ lam * theta) (Ici 0) (Ici 0) :=
    fun _ htheta ↦ mul_nonneg hlam.le htheta
  have hderiv' : HasDerivWithinAt (serviceLaplace ν) (-(∫ x, x ∂ν)) (Ici 0) (lam * 0) := by
    simpa using hderiv
  have hg_deriv : HasDerivWithinAt g (-(∫ x, x ∂ν) * lam) (Ici 0) 0 :=
    hderiv'.comp 0 hinner hmaps
  have hsub_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ici 0] 0 :=
    nhdsWithin_mono 0 fun _ hx ↦ le_of_lt hx
  have hg_cont : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    rw [← hg0]
    exact hg_deriv.continuousWithinAt.tendsto.mono_left hsub_nhds
  have hdiff_gt : Ioi (0 : ℝ) ⊆ Ici (0 : ℝ) \ {0} := fun _ hx ↦ ⟨le_of_lt hx, ne_of_gt hx⟩
  have hg_slope : Tendsto (fun theta : ℝ ↦ theta⁻¹ * (g theta - 1))
      (𝓝[>] 0) (𝓝 (-(∫ x, x ∂ν) * lam)) := by
    have hts := (hasDerivWithinAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) hdiff_gt)
    refine hts.congr' (eventually_mem_nhdsWithin.mono fun theta _ ↦ ?_)
    simp [slope_def_field, hg0, div_eq_inv_mul]
  have hlim : Tendsto
      (fun theta : ℝ ↦ (g theta - theta⁻¹ * (g theta - 1)) / (lam * g theta))
      (𝓝[>] 0) (𝓝 ((1 - -(∫ x, x ∂ν) * lam) / (lam * 1))) :=
    (hg_cont.sub hg_slope).div (tendsto_const_nhds.mul hg_cont) (by simpa using hlam.ne')
  have hval : (1 - -(∫ x, x ∂ν) * lam) / (lam * 1) = mg11NonPreemptiveDispersion ν lam := by
    rw [mg11NonPreemptiveDispersion_def]; field_simp; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with theta htheta
  exact (mg11MeanInterdeparture_eq_slope_form ν lam (ne_of_gt htheta)).symm

/-- Right-hand limit as $\theta \to 0^+$ of the M/G/1/1 mean interdeparture time, converging
to the non-preemptive age dispersion
$\overline{D}_{\mathrm{NP}} = \mathbb{E}[S] + \frac{1}{\lambda}$ for every nonnegative
integrable service-time probability law $\nu$ and arrival rate $\lambda > 0$. -/
theorem tendsto_mg11MeanInterdeparture_nhdsGT_zero (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hν_int : Integrable id ν) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun theta ↦ mg11MeanInterdeparture ν lam theta)
      (𝓝[>] 0) (𝓝 (mg11NonPreemptiveDispersion ν lam)) :=
  tendsto_mg11MeanInterdeparture_nhdsGT_zero_of_hasDerivWithinAt ν hlam
    (hasDerivWithinAt_serviceLaplace_Ici_zero ν hν hν_int)

/-! ### Section 3: Average AoI and $k$-th Order AoI in M/G/1/1 with Probabilistic Preemption -/

/-- The stationary average AoI $\Delta$ of an M/G/1/1 queue with Poisson arrival rate $\lambda$,
service-time law $\nu$, and preemption probability $\theta$:
$$\Delta = \frac{L_S(\lambda\theta)\bigl((\theta^2 - \theta)
  (L_S(\lambda\theta) + \lambda L'_S(\lambda\theta)) + \theta - 1\bigr) + 1}
  {\lambda(\theta^2 - \theta)L_S(\lambda\theta)^2 + \lambda\theta L_S(\lambda\theta)}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def mg11MeanAoi (ν : Measure ℝ) (lam theta : ℝ) : ℝ :=
  (serviceLaplace ν (lam * theta) *
      ((theta ^ 2 - theta) *
        (serviceLaplace ν (lam * theta) + lam * serviceWeightedLaplace ν (lam * theta)) +
        theta - 1) + 1) /
    (lam * (theta ^ 2 - theta) * serviceLaplace ν (lam * theta) ^ 2 +
      lam * theta * serviceLaplace ν (lam * theta))

/-- Definitional expansion of `mg11MeanAoi`. -/
theorem mg11MeanAoi_def (ν : Measure ℝ) (lam theta : ℝ) :
    mg11MeanAoi ν lam theta =
      (serviceLaplace ν (lam * theta) *
          ((theta ^ 2 - theta) *
            (serviceLaplace ν (lam * theta) + lam * serviceWeightedLaplace ν (lam * theta)) +
            theta - 1) + 1) /
        (lam * (theta ^ 2 - theta) * serviceLaplace ν (lam * theta) ^ 2 +
          lam * theta * serviceLaplace ν (lam * theta)) := by rfl

/-- The stationary average $k$-th order AoI $\Delta^{(k)}$ of an M/G/1/1 queue with Poisson
arrival rate $\lambda$, service-time law $\nu$, and preemption probability $\theta$:
$$\Delta^{(k)} = \Delta +
  (k - 1)\frac{L_S(\lambda\theta)(\theta - 1) + 1}{\lambda\theta L_S(\lambda\theta)}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def mg11MeanKthAoi (ν : Measure ℝ) (lam theta : ℝ) (k : ℕ) : ℝ :=
  mg11MeanAoi ν lam theta +
    ((k - 1 : ℕ) : ℝ) *
      ((serviceLaplace ν (lam * theta) * (theta - 1) + 1) /
        (lam * theta * serviceLaplace ν (lam * theta)))

/-- Definitional expansion of `mg11MeanKthAoi`. -/
theorem mg11MeanKthAoi_def (ν : Measure ℝ) (lam theta : ℝ) (k : ℕ) :
    mg11MeanKthAoi ν lam theta k =
      mg11MeanAoi ν lam theta +
        ((k - 1 : ℕ) : ℝ) *
          ((serviceLaplace ν (lam * theta) * (theta - 1) + 1) /
            (lam * theta * serviceLaplace ν (lam * theta))) := by rfl

/-- The average $k$-th order AoI of the M/G/1/1 queue decomposes as the average AoI plus
$(k - 1)$ times the mean interdeparture time (first-order age dispersion). -/
theorem mg11MeanKthAoi_eq_add_mul_mg11MeanInterdeparture
    (ν : Measure ℝ) (lam theta : ℝ) (k : ℕ) :
    mg11MeanKthAoi ν lam theta k =
      mg11MeanAoi ν lam theta + ((k - 1 : ℕ) : ℝ) * mg11MeanInterdeparture ν lam theta := by rfl

/-- For $k \ge 1$, the average $k$-th order AoI satisfies
$\Delta^{(k)} = \Delta + (k - 1)\overline{D}$ with real subtraction $(k : \mathbb{R}) - 1$. -/
theorem mg11MeanKthAoi_eq_of_one_le (ν : Measure ℝ) (lam theta : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    mg11MeanKthAoi ν lam theta k =
      mg11MeanAoi ν lam theta + ((k : ℝ) - 1) * mg11MeanInterdeparture ν lam theta := by
  rw [mg11MeanKthAoi_eq_add_mul_mg11MeanInterdeparture, Nat.cast_sub hk, Nat.cast_one]

/-- The first-order average AoI ($k = 1$) coincides with the ordinary average AoI $\Delta$. -/
@[simp]
theorem mg11MeanKthAoi_one (ν : Measure ℝ) (lam theta : ℝ) :
    mg11MeanKthAoi ν lam theta 1 = mg11MeanAoi ν lam theta := by simp [mg11MeanKthAoi]

/-- At $\theta = 1$ (full preemption), the M/G/1/1 average AoI $\Delta$ simplifies to the
preemptive age dispersion $\overline{D}_{\mathrm{P}} = \frac{1}{\lambda L_S(\lambda)}$. -/
@[simp]
theorem mg11MeanAoi_one (ν : Measure ℝ) (lam : ℝ) :
    mg11MeanAoi ν lam 1 = mg11PreemptiveDispersion ν lam := by
  simp [mg11MeanAoi, mg11PreemptiveDispersion]

/-- At $\theta = 1$ (full preemption) and $k \ge 1$, the average $k$-th order AoI equals
$k \overline{D}_{\mathrm{P}} = \frac{k}{\lambda L_S(\lambda)}$. -/
theorem mg11MeanKthAoi_theta_one (ν : Measure ℝ) (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    mg11MeanKthAoi ν lam 1 k = (k : ℝ) * mg11PreemptiveDispersion ν lam := by
  rw [mg11MeanKthAoi_eq_of_one_le ν lam 1 hk, mg11MeanAoi_one, mg11MeanInterdeparture_one]; ring

/-- First-principles M/G/1/1 AoI renewal-moment theorem:
Given an exponential idle period $I \sim \mathrm{Exp}(\lambda)$ with moments
$\mathbb{E}[I] = \int x\,\mathrm{d}(\mathrm{expMeasure}\,\lambda) = 1/\lambda$ and
$\mathbb{E}[I^2] = \int x^2\,\mathrm{d}(\mathrm{expMeasure}\,\lambda) = 2/\lambda^2$, a single
service attempt $A = \min(S, E)$ with moments
$\mathbb{E}[A] = \frac{1 - L_S(\lambda\theta)}{\lambda\theta}$ and
$\mathbb{E}[A^2] = \frac{2(1 - L_S(\lambda\theta) -
  \lambda\theta L'_S(\lambda\theta))}{(\lambda\theta)^2}$,
a geometric busy period $B$ with moments $\mathbb{E}[B] = \mathbb{E}[A]/L_S(\lambda\theta)$ and
$\mathbb{E}[B^2] = \frac{\mathbb{E}[A^2] +
  2(\mathbb{E}[A] - L'_S(\lambda\theta))\mathbb{E}[B]}{L_S(\lambda\theta)}$,
and a delivered packet system time $T$ with conditional mean
$\mathbb{E}[T] = L'_S(\lambda\theta)/L_S(\lambda\theta)$, the independent cycle moments
$\mathbb{E}[Y] = \mathbb{E}[I] + \mathbb{E}[B]$ and
$\mathbb{E}[Y^2] = \mathbb{E}[I^2] + 2\mathbb{E}[I]\mathbb{E}[B] + \mathbb{E}[B^2]$ satisfy
$$\mathbb{E}[Y] = \mathrm{mg11MeanInterdeparture}\,\nu\,\lambda\,\theta, \qquad
\mathbb{E}[T] + \frac{\mathbb{E}[Y^2]}{2\mathbb{E}[Y]} =
  \mathrm{mg11MeanAoi}\,\nu\,\lambda\,\theta.$$ -/
theorem mg11MeanAoi_eq_renewal_moments (ν : Measure ℝ) {lam theta : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta)
    (hL : serviceLaplace ν (lam * theta) ≠ 0)
    (hden : serviceLaplace ν (lam * theta) * (theta - 1) + 1 ≠ 0) :
    let L := serviceLaplace ν (lam * theta)
    let Lp := serviceWeightedLaplace ν (lam * theta)
    let ET := Lp / L
    let EA := (1 - L) / (lam * theta)
    let EA2 := 2 * (1 - L - lam * theta * Lp) / (lam * theta) ^ 2
    let EB := EA / L
    let EB2 := (EA2 + 2 * (EA - Lp) * EB) / L
    let EI := ∫ x, x ∂expMeasure lam
    let EI2 := ∫ x, x ^ 2 ∂expMeasure lam
    let EY := EI + EB
    let EY2 := EI2 + 2 * EI * EB + EB2
    EY = mg11MeanInterdeparture ν lam theta ∧
      ET + EY2 / (2 * EY) = mg11MeanAoi ν lam theta := by
  intro L Lp ET EA EA2 EB EB2 EI EI2 EY EY2
  have hEI : EI = lam⁻¹ := TauCeti.Probability.integral_id_expMeasure hlam
  have hEI2 : EI2 = 2 / lam ^ 2 := TauCeti.Probability.integral_sq_expMeasure hlam
  have hlam0 : lam ≠ 0 := hlam.ne'
  have htheta0 : theta ≠ 0 := htheta.ne'
  have hL0 : L ≠ 0 := hL
  have hden0 : L * (theta - 1) + 1 ≠ 0 := hden
  have hEY : EY = (L * (theta - 1) + 1) / (lam * theta * L) := by
    dsimp [EY, EB, EA]; rw [hEI]; field_simp; ring
  refine ⟨hEY, ?_⟩
  rw [hEY]
  dsimp [ET, EY2, EB2, EB, EA2, EA]
  rw [hEI, hEI2, mg11MeanAoi_def]
  change Lp / L +
      (2 / lam ^ 2 + 2 * lam⁻¹ * ((1 - L) / (lam * theta) / L) +
        (2 * (1 - L - lam * theta * Lp) / (lam * theta) ^ 2 +
          2 * ((1 - L) / (lam * theta) - Lp) * ((1 - L) / (lam * theta) / L)) / L) /
      (2 * ((L * (theta - 1) + 1) / (lam * theta * L))) =
    (L * ((theta ^ 2 - theta) * (L + lam * Lp) + theta - 1) + 1) /
      (lam * (theta ^ 2 - theta) * L ^ 2 + lam * theta * L)
  have hden' : lam * (theta ^ 2 - theta) * L ^ 2 + lam * theta * L ≠ 0 := by
    have hfac : lam * (theta ^ 2 - theta) * L ^ 2 + lam * theta * L =
        lam * theta * L * (L * (theta - 1) + 1) := by ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlam0 htheta0) hL0) hden0
  field_simp
  ring

/-! ### Section 4: Weighted Objective -/

/-- The weighted sum objective $\Delta + \alpha \overline{D}$ balancing average AoI $\Delta$ and
first-order age dispersion $\overline{D}$ in the M/G/1/1 queue with probabilistic preemption. -/
@[nolint defsWithUnderscore]
noncomputable def mg11WeightedObjective (ν : Measure ℝ) (lam theta alpha : ℝ) : ℝ :=
  mg11MeanAoi ν lam theta + alpha * mg11MeanInterdeparture ν lam theta

/-- Definitional expansion of `mg11WeightedObjective`. -/
theorem mg11WeightedObjective_def (ν : Measure ℝ) (lam theta alpha : ℝ) :
    mg11WeightedObjective ν lam theta alpha =
      mg11MeanAoi ν lam theta + alpha * mg11MeanInterdeparture ν lam theta := by rfl

/-- At $\alpha = 0$, the weighted sum objective reduces to the average AoI $\Delta$. -/
@[simp]
theorem mg11WeightedObjective_zero (ν : Measure ℝ) (lam theta : ℝ) :
    mg11WeightedObjective ν lam theta 0 = mg11MeanAoi ν lam theta := by
  simp [mg11WeightedObjective]

/-- When $\alpha = k - 1$, the weighted sum objective $\Delta + \alpha \overline{D}$ equals the
average $k$-th order AoI $\Delta^{(k)}$ of the M/G/1/1 queue. -/
theorem mg11WeightedObjective_natCast_sub_one (ν : Measure ℝ) (lam theta : ℝ) (k : ℕ) :
    mg11WeightedObjective ν lam theta ((k - 1 : ℕ) : ℝ) = mg11MeanKthAoi ν lam theta k := by rfl

/-- For $k \ge 1$, the weighted sum objective at $\alpha = (k : \mathbb{R}) - 1$ equals the
average $k$-th order AoI $\Delta^{(k)}$. -/
theorem mg11WeightedObjective_sub_one_of_one_le (ν : Measure ℝ) (lam theta : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    mg11WeightedObjective ν lam theta ((k : ℝ) - 1) = mg11MeanKthAoi ν lam theta k := by
  rw [mg11MeanKthAoi_eq_of_one_le ν lam theta hk, mg11WeightedObjective_def]

end Papers.arxiv_2608_01006
