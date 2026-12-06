module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Li-Chang Hung, "A Variance Representation Formula for Hölder's Inequality", arXiv:2607.23255v1,
https://arxiv.org/abs/2607.23255v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Exponential Interpolation, Partition Function, and Logarithmic Hölder Deficit

This module defines the exponential interpolation density, partition function, tilted
interpolation probability measure, logarithmic density ratio, and logarithmic Hölder deficit used
in Li-Chang Hung, *A Variance Representation Formula for Hölder's Inequality*
(`arXiv:2607.23255`), and establishes their algebraic, measure-theoretic, positivity, and
boundary-regularity properties on general measure spaces.

Given measurable functions $f, g : \alpha \to \mathbb{R}$ and exponents $p, q \in \mathbb{R}$, we
set $F(x) = f(x)^p$ and $G(x) = g(x)^q$, and study:
- the interpolation density $\rho_\theta(x) = F(x)^{1-\theta} G(x)^\theta$,
- the partition function $Z(\theta) = \int \rho_\theta(x)\,d\mu(x)$,
- the normalized measure $d\mu_\theta(x) = (\rho_\theta(x) / Z(\theta))\,d\mu(x)$,
- the logarithmic ratio $\log G(x) - \log F(x)$, and
- the logarithmic Hölder deficit
  $\log \bigl((\int f^p\,d\mu)^{1/p} (\int g^q\,d\mu)^{1/q} / \int f g\,d\mu\bigr)$.

## Main declarations

- `Papers.«arxiv-2607.23255».holderInterpDensity`: pointwise interpolation density
  $(f(x)^p)^{1-\theta} (g(x)^q)^\theta$, with endpoint evaluations at $\theta = 0, 1, 1/q$,
  reflection symmetry $\theta \mapsto 1 - \theta$, upper bound $f(x)^p + g(x)^q$ on $[0, 1]$, and
  exponential-family factorization $f(x)^p \exp(\theta (\log(g(x)^q) - \log(f(x)^p)))$.
- `Papers.«arxiv-2607.23255».holderPartitionZ`: partition function
  $Z(\theta) = \int (f(x)^p)^{1-\theta} (g(x)^q)^\theta\,d\mu(x)$, with endpoint values, positivity
  criteria, interior continuity on $(0, 1)$, boundary limits as $\theta \to 0^+$ and
  $\theta \to 1^-$, and continuity on $[0, 1]$ under a.e. common positivity.
- `Papers.«arxiv-2607.23255».holderInterpMeasure`: normalized interpolation measure $\mu_\theta$,
  together with its `IsProbabilityMeasure` criterion, Bochner integration and `Integrable`
  characterizations, absolute continuity $\mu_\theta \ll \mu$, and a.e. support
  $\{0 < f\} \cap \{0 < g\}$ for $\theta \in (0, 1)$.
- `Papers.«arxiv-2607.23255».holderLogRatio`: logarithmic density ratio
  $\log(g(x)^q) - \log(f(x)^p)$.
- `Papers.«arxiv-2607.23255».holderDeficit`: logarithmic Hölder deficit and its logarithmic
  expansion $(1/p)\log\int f^p + (1/q)\log\int g^q - \log\int f g$.

## Source correspondence

- `A_Variance_Representation_Formula_for_Ho__lder_s_Inequality.tex`,
  Section 2 (`lines 387–485`, `529–545`, `819–860`):
  - Interpolation density $F^{1-\theta} G^\theta$ and exponential form $e^{\Phi(x,\theta)}$
    (`lines 393–412`, `529–545`): `holderInterpDensity`, `holderInterpDensity_eq_mul_exp`,
    `holderLogRatio`, `holderLogRatio_eq_sub_mul_log`.
  - Partition function $Z(\theta)$ and endpoint values $Z(0)$, $Z(1)$, $Z(1/q)$
    (`lines 407–413`, `466–471`, `819–860`): `holderPartitionZ`, `holderPartitionZ_zero`,
    `holderPartitionZ_one`, `holderPartitionZ_one_div`, `continuousOn_holderPartitionZ_Ioo`,
    `tendsto_holderPartitionZ_nhdsWithin_zero`, `tendsto_holderPartitionZ_nhdsWithin_one`,
    `continuousOn_holderPartitionZ_Icc`.
  - Interpolating probability measure $d\mu_\theta = Z(\theta)^{-1} F^{1-\theta} G^\theta\,d\mu$
    (`lines 414–426`, `473–484`): `holderInterpMeasure`,
    `isProbabilityMeasure_holderInterpMeasure`, `integral_holderInterpMeasure`,
    `integrable_holderInterpMeasure_iff`, `holderInterpMeasure_absolutelyContinuous`,
    `holderInterpMeasure_support_ae`.
  - Logarithmic Hölder deficit (`lines 488–496`, `862–894`):
    `holderDeficit`, `holderDeficit_eq_log_sub`.
-/

public section

namespace Papers.arxiv_2607_23255

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Pointwise interpolation density and logarithmic ratio -/

section Pointwise

variable {α : Type*}

/-- Pointwise exponential interpolation density $(f(x)^p)^{1-\theta} (g(x)^q)^\theta$ between
$F = f^p$ and $G = g^q$ at parameter $\theta \in \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def holderInterpDensity (f g : α → ℝ) (p q θ : ℝ) (x : α) : ℝ :=
  (f x ^ p) ^ (1 - θ) * (g x ^ q) ^ θ

theorem holderInterpDensity_def (f g : α → ℝ) (p q θ : ℝ) :
    holderInterpDensity f g p q θ = fun x ↦ (f x ^ p) ^ (1 - θ) * (g x ^ q) ^ θ :=
  rfl

@[simp, grind =]
theorem holderInterpDensity_apply (f g : α → ℝ) (p q θ : ℝ) (x : α) :
    holderInterpDensity f g p q θ x = (f x ^ p) ^ (1 - θ) * (g x ^ q) ^ θ :=
  rfl

/-- Pointwise logarithmic density ratio $\log(g(x)^q) - \log(f(x)^p)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def holderLogRatio (f g : α → ℝ) (p q : ℝ) (x : α) : ℝ :=
  Real.log (g x ^ q) - Real.log (f x ^ p)

theorem holderLogRatio_def (f g : α → ℝ) (p q : ℝ) :
    holderLogRatio f g p q = fun x ↦ Real.log (g x ^ q) - Real.log (f x ^ p) :=
  rfl

@[simp, grind =]
theorem holderLogRatio_apply (f g : α → ℝ) (p q : ℝ) (x : α) :
    holderLogRatio f g p q x = Real.log (g x ^ q) - Real.log (f x ^ p) :=
  rfl

/-- When $0 < f(x)$ and $0 < g(x)$, the logarithmic density ratio simplifies to
$q \log g(x) - p \log f(x)$. -/
theorem holderLogRatio_eq_sub_mul_log {f g : α → ℝ} {p q : ℝ} {x : α}
    (hf : 0 < f x) (hg : 0 < g x) :
    holderLogRatio f g p q x = q * Real.log (g x) - p * Real.log (f x) := by
  rw [holderLogRatio_apply, Real.log_rpow hg, Real.log_rpow hf]

/-- For $0 \le f(x)$ and $0 \le g(x)$, the interpolation density is nonnegative for all exponents
$p, q, \theta \in \mathbb{R}$. -/
theorem holderInterpDensity_nonneg {f g : α → ℝ} {p q θ : ℝ} {x : α}
    (hf : 0 ≤ f x) (hg : 0 ≤ g x) :
    0 ≤ holderInterpDensity f g p q θ x := by
  rw [holderInterpDensity_apply]
  exact mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hf p) (1 - θ))
    (Real.rpow_nonneg (Real.rpow_nonneg hg q) θ)

/-- At $\theta = 0$, `holderInterpDensity f g p q 0 x` equals $f(x)^p$. -/
theorem holderInterpDensity_zero (f g : α → ℝ) (p q : ℝ) (x : α) :
    holderInterpDensity f g p q 0 x = f x ^ p := by
  simp [holderInterpDensity_apply]

/-- At $\theta = 1$, `holderInterpDensity f g p q 1 x` equals $g(x)^q$. -/
theorem holderInterpDensity_one (f g : α → ℝ) (p q : ℝ) (x : α) :
    holderInterpDensity f g p q 1 x = g x ^ q := by
  simp [holderInterpDensity_apply]

/-- Reflection symmetry $\theta \mapsto 1 - \theta$ swaps $(f, p)$ and $(g, q)$ in
`holderInterpDensity`. -/
theorem holderInterpDensity_one_sub (f g : α → ℝ) (p q θ : ℝ) (x : α) :
    holderInterpDensity f g p q (1 - θ) x = holderInterpDensity g f q p θ x := by
  simp only [holderInterpDensity_apply, sub_sub_cancel, mul_comm]

/-- For Hölder conjugate exponents $p, q$ and $0 \le f(x), g(x)$, evaluating
`holderInterpDensity` at $\theta = 1 / q$ recovers the product $f(x) g(x)$. -/
theorem holderInterpDensity_one_div {f g : α → ℝ} {p q : ℝ} (hpq : p.HolderConjugate q) {x : α}
    (hf : 0 ≤ f x) (hg : 0 ≤ g x) :
    holderInterpDensity f g p q (1 / q) x = f x * g x := by
  have hsub : 1 - 1 / q = 1 / p := by
    have h1 := hpq.one_div_add_one_div
    rw [div_one] at h1
    linarith
  rw [holderInterpDensity_apply, hsub, ← Real.rpow_mul hf, ← Real.rpow_mul hg,
    mul_one_div_cancel hpq.ne_zero, mul_one_div_cancel hpq.symm.ne_zero,
    Real.rpow_one, Real.rpow_one]

/-- For $0 \le f(x)$, $0 \le g(x)$, and $\theta \in [0, 1]$, the interpolation density is bounded
above by $f(x)^p + g(x)^q$. -/
theorem holderInterpDensity_le_add {f g : α → ℝ} {p q θ : ℝ} {x : α}
    (hf : 0 ≤ f x) (hg : 0 ≤ g x) (hθ : θ ∈ Set.Icc 0 1) :
    holderInterpDensity f g p q θ x ≤ f x ^ p + g x ^ q := by
  have hfp : 0 ≤ f x ^ p := Real.rpow_nonneg hf p
  have hgq : 0 ≤ g x ^ q := Real.rpow_nonneg hg q
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
  calc
    holderInterpDensity f g p q θ x
        = (f x ^ p) ^ (1 - θ) * (g x ^ q) ^ θ := rfl
    _ ≤ (1 - θ) * f x ^ p + θ * g x ^ q :=
        Real.geom_mean_le_arith_mean2_weighted h1θ hθ.1 hfp hgq (sub_add_cancel 1 θ)
    _ ≤ 1 * f x ^ p + 1 * g x ^ q := by
        gcongr
        · linarith [hθ.1]
        · exact hθ.2
    _ = f x ^ p + g x ^ q := by ring

/-- When $0 < f(x)$ and $0 < g(x)$, the interpolation density admits the exponential-family
representation $f(x)^p \exp(\theta (\log(g(x)^q) - \log(f(x)^p)))$. -/
theorem holderInterpDensity_eq_mul_exp {f g : α → ℝ} {p q θ : ℝ} {x : α}
    (hf : 0 < f x) (hg : 0 < g x) :
    holderInterpDensity f g p q θ x = f x ^ p * Real.exp (θ * holderLogRatio f g p q x) := by
  have hfp : 0 < f x ^ p := Real.rpow_pos_of_pos hf p
  have hgq : 0 < g x ^ q := Real.rpow_pos_of_pos hg q
  rw [holderInterpDensity_apply, holderLogRatio_apply, Real.rpow_def_of_pos hfp,
    Real.rpow_def_of_pos hgq, ← Real.exp_add]
  nth_rw 2 [← Real.exp_log hfp]
  rw [← Real.exp_add]
  congr 1
  ring

/-- Private helper identifying $\{x \mid 0 < h(x)\}$ with $\{x \mid 0 < h(x)^r\}$ for $r > 0$ and
$h \ge 0$. -/
private lemma setOf_pos_eq_setOf_rpow_pos {h : α → ℝ} {r : ℝ} (hr : 0 < r)
    (hh_nn : ∀ x, 0 ≤ h x) :
    {x | 0 < h x} = {x | 0 < h x ^ r} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hx ↦ Real.rpow_pos_of_pos hx r, fun hx ↦ ?_⟩
  rcases (hh_nn x).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hr.ne'] at hx
    exact (lt_irrefl 0 hx).elim
  · exact hpos

end Pointwise

/-! ### Partition function, interpolating measure, and Hölder deficit -/

section MeasureDefs

variable {α : Type*} [MeasurableSpace α]

/-- Partition function $Z(\theta) = \int (f(x)^p)^{1-\theta} (g(x)^q)^\theta\,d\mu(x)$ along the
exponential interpolation path. -/
@[expose, nolint defsWithUnderscore]
noncomputable def holderPartitionZ (μ : Measure α) (f g : α → ℝ) (p q θ : ℝ) : ℝ :=
  ∫ x, holderInterpDensity f g p q θ x ∂μ

theorem holderPartitionZ_def (μ : Measure α) (f g : α → ℝ) (p q : ℝ) :
    holderPartitionZ μ f g p q = fun θ ↦ ∫ x, holderInterpDensity f g p q θ x ∂μ :=
  rfl

@[grind =]
theorem holderPartitionZ_apply (μ : Measure α) (f g : α → ℝ) (p q θ : ℝ) :
    holderPartitionZ μ f g p q θ = ∫ x, holderInterpDensity f g p q θ x ∂μ :=
  rfl

/-- Normalized exponential-interpolation measure
$d\mu_\theta(x) = Z(\theta)^{-1} (f(x)^p)^{1-\theta} (g(x)^q)^\theta\,d\mu(x)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def holderInterpMeasure (μ : Measure α) (f g : α → ℝ) (p q θ : ℝ) :
    Measure α :=
  μ.withDensity (fun x ↦
    ENNReal.ofReal (holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ))

theorem holderInterpMeasure_def (μ : Measure α) (f g : α → ℝ) (p q θ : ℝ) :
    holderInterpMeasure μ f g p q θ =
      μ.withDensity (fun x ↦
        ENNReal.ofReal (holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ)) :=
  rfl

@[grind =]
theorem holderInterpMeasure_apply (μ : Measure α) (f g : α → ℝ) (p q θ : ℝ) {s : Set α}
    (hs : MeasurableSet s) :
    holderInterpMeasure μ f g p q θ s =
      ∫⁻ x in s,
        ENNReal.ofReal (holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ) ∂μ :=
  withDensity_apply _ hs

/-- Logarithmic Hölder deficit
$\log\bigl(((\int f^p\,d\mu)^{1/p} (\int g^q\,d\mu)^{1/q}) / \int f g\,d\mu\bigr)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def holderDeficit (μ : Measure α) (f g : α → ℝ) (p q : ℝ) : ℝ :=
  Real.log (((∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q)) / ∫ x, f x * g x ∂μ)

theorem holderDeficit_def (μ : Measure α) (f g : α → ℝ) (p q : ℝ) :
    holderDeficit μ f g p q =
      Real.log (((∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q)) /
        ∫ x, f x * g x ∂μ) :=
  rfl

@[simp, grind =]
theorem holderPartitionZ_zero (μ : Measure α) (f g : α → ℝ) (p q : ℝ) :
    holderPartitionZ μ f g p q 0 = ∫ x, f x ^ p ∂μ := by
  simp_rw [holderPartitionZ_apply, holderInterpDensity_zero]

@[simp, grind =]
theorem holderPartitionZ_one (μ : Measure α) (f g : α → ℝ) (p q : ℝ) :
    holderPartitionZ μ f g p q 1 = ∫ x, g x ^ q ∂μ := by
  simp_rw [holderPartitionZ_apply, holderInterpDensity_one]

/-- Reflection symmetry $\theta \mapsto 1 - \theta$ swaps $(f, p)$ and $(g, q)$ in
`holderPartitionZ`. -/
theorem holderPartitionZ_one_sub (μ : Measure α) (f g : α → ℝ) (p q θ : ℝ) :
    holderPartitionZ μ f g p q (1 - θ) = holderPartitionZ μ g f q p θ := by
  simp_rw [holderPartitionZ_apply, holderInterpDensity_one_sub]

/-- For Hölder conjugate exponents $p, q$ and nonnegative functions $f, g$, evaluating the
partition function at $\theta = 1 / q$ yields $\int f(x) g(x)\,d\mu(x)$. -/
theorem holderPartitionZ_one_div (μ : Measure α) {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) :
    holderPartitionZ μ f g p q (1 / q) = ∫ x, f x * g x ∂μ := by
  simp_rw [holderPartitionZ_apply, holderInterpDensity_one_div hpq (hf_nn _) (hg_nn _)]

/-- When $\int f^p\,d\mu > 0$, $\int g^q\,d\mu > 0$, and $\int f g\,d\mu > 0$, the logarithmic
Hölder deficit expands into a linear combination of logarithms of the three integrals. -/
theorem holderDeficit_eq_log_sub {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hfp_pos : 0 < ∫ x, f x ^ p ∂μ) (hgq_pos : 0 < ∫ x, g x ^ q ∂μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    holderDeficit μ f g p q =
      (1 / p) * Real.log (∫ x, f x ^ p ∂μ) + (1 / q) * Real.log (∫ x, g x ^ q ∂μ) -
        Real.log (∫ x, f x * g x ∂μ) := by
  have hfp_rpow : 0 < (∫ x, f x ^ p ∂μ) ^ (1 / p) := Real.rpow_pos_of_pos hfp_pos (1 / p)
  have hgq_rpow : 0 < (∫ x, g x ^ q ∂μ) ^ (1 / q) := Real.rpow_pos_of_pos hgq_pos (1 / q)
  rw [holderDeficit_def, Real.log_div (mul_pos hfp_rpow hgq_rpow).ne' hfg_pos.ne',
    Real.log_mul hfp_rpow.ne' hgq_rpow.ne', Real.log_rpow hfp_pos, Real.log_rpow hgq_pos]

end MeasureDefs

/-! ### Measurability, integrability, positivity, and probability measure properties -/

section MeasureAPI

variable {α : Type*} [MeasurableSpace α]

/-- If $f$ and $g$ are $\mu$-a.e. strongly measurable, then `holderInterpDensity f g p q θ` is
$\mu$-a.e. strongly measurable for all $p, q, \theta \in \mathbb{R}$. -/
theorem aestronglyMeasurable_holderInterpDensity {μ : Measure α} {f g : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ) (p q θ : ℝ) :
    AEStronglyMeasurable (holderInterpDensity f g p q θ) μ :=
  ((hf_meas.aemeasurable.pow_const p).pow_const (1 - θ)).aestronglyMeasurable.mul
    ((hg_meas.aemeasurable.pow_const q).pow_const θ).aestronglyMeasurable

/-- If $f$ and $g$ are $\mu$-a.e. strongly measurable, then `holderLogRatio f g p q` is $\mu$-a.e.
strongly measurable for all $p, q \in \mathbb{R}$. -/
theorem aestronglyMeasurable_holderLogRatio {μ : Measure α} {f g : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ) (p q : ℝ) :
    AEStronglyMeasurable (holderLogRatio f g p q) μ :=
  (Real.measurable_log.comp_aemeasurable
    (hg_meas.aemeasurable.pow_const q)).aestronglyMeasurable.sub
    (Real.measurable_log.comp_aemeasurable
      (hf_meas.aemeasurable.pow_const p)).aestronglyMeasurable

/-- Private helper deriving $\mu$-a.e. strong measurability of `holderInterpDensity` directly from
integrability of $f^p$ and $g^q$. -/
private lemma aestronglyMeasurable_holderInterpDensity_of_integrable {μ : Measure α} {f g : α → ℝ}
    {p q : ℝ} (hfp_int : Integrable (fun x ↦ f x ^ p) μ)
    (hgq_int : Integrable (fun x ↦ g x ^ q) μ) (θ : ℝ) :
    AEStronglyMeasurable (holderInterpDensity f g p q θ) μ :=
  (hfp_int.aestronglyMeasurable.aemeasurable.pow_const (1 - θ)).aestronglyMeasurable.mul
    (hgq_int.aestronglyMeasurable.aemeasurable.pow_const θ).aestronglyMeasurable

/-- For nonnegative $f, g$ with $f^p, g^q \in L^1(\mu)$ and $\theta \in [0, 1]$, the interpolation
density `holderInterpDensity f g p q θ` is $\mu$-integrable. -/
theorem integrable_holderInterpDensity {μ : Measure α} {f g : α → ℝ} {p q θ : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hθ : θ ∈ Set.Icc 0 1) :
    Integrable (holderInterpDensity f g p q θ) μ := by
  refine (hfp_int.add hgq_int).mono'
    (aestronglyMeasurable_holderInterpDensity_of_integrable hfp_int hgq_int θ) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (holderInterpDensity_nonneg (hf_nn x) (hg_nn x))]
  exact holderInterpDensity_le_add (hf_nn x) (hg_nn x) hθ

/-- For Hölder conjugate exponents $p, q$ and nonnegative $f, g$ with $f^p, g^q \in L^1(\mu)$, the
product $f \cdot g$ is $\mu$-integrable. -/
theorem integrable_mul_of_integrable_rpow_nonneg {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  have hθ : 1 / q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hpq.symm.one_div_nonneg, (div_le_one hpq.symm.pos).mpr hpq.symm.lt.le⟩
  refine (integrable_holderInterpDensity hf_nn hg_nn hfp_int hgq_int hθ).congr ?_
  exact Filter.Eventually.of_forall fun x ↦ holderInterpDensity_one_div hpq (hf_nn x) (hg_nn x)

/-- For nonnegative $f, g$, the partition function $Z(\theta)$ is nonnegative for all
$p, q, \theta \in \mathbb{R}$. -/
theorem holderPartitionZ_nonneg (μ : Measure α) {f g : α → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (p q θ : ℝ) :
    0 ≤ holderPartitionZ μ f g p q θ :=
  integral_nonneg fun x ↦ holderInterpDensity_nonneg (hf_nn x) (hg_nn x)

/-- If $f, g \ge 0$, $f^p, g^q \in L^1(\mu)$, and $\int f g\,d\mu > 0$, then $Z(\theta) > 0$ for
every $\theta \in [0, 1]$. -/
theorem holderPartitionZ_pos_of_integral_mul_pos {μ : Measure α} {f g : α → ℝ} {p q θ : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) (hθ : θ ∈ Set.Icc 0 1) :
    0 < holderPartitionZ μ f g p q θ := by
  have hZ_nn : 0 ≤ holderPartitionZ μ f g p q θ := holderPartitionZ_nonneg μ hf_nn hg_nn p q θ
  refine lt_of_le_of_ne hZ_nn fun hZ_zero ↦ ?_
  have hint := integrable_holderInterpDensity hf_nn hg_nn hfp_int hgq_int hθ
  have hae : ∀ᵐ x ∂μ, holderInterpDensity f g p q θ x = 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun x ↦ holderInterpDensity_nonneg (hf_nn x) (hg_nn x)) hint).mp hZ_zero.symm
  have hfg_ae : ∀ᵐ x ∂μ, f x * g x = 0 := by
    filter_upwards [hae] with x hx
    rcases (hf_nn x).eq_or_lt with hf0 | hf_pos
    · simp [← hf0]
    rcases (hg_nn x).eq_or_lt with hg0 | hg_pos
    · simp [← hg0]
    have hpos : 0 < holderInterpDensity f g p q θ x := by
      rw [holderInterpDensity_apply]
      exact mul_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hf_pos p) (1 - θ))
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hg_pos q) θ)
    exact (hpos.ne' hx).elim
  exact hfg_pos.ne' (integral_eq_zero_of_ae hfg_ae)

/-- For Hölder conjugate exponents $p, q$ and nonnegative $f, g$ with $f^p, g^q \in L^1(\mu)$, if
$\int f^p\,d\mu > 0$ and $\{0 < f\} = \{0 < g\}$ holds $\mu$-a.e., then $\int f g\,d\mu > 0$. -/
theorem integral_mul_pos_of_ae_pos_iff {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfp_pos : 0 < ∫ x, f x ^ p ∂μ) (hsupp : ∀ᵐ x ∂μ, 0 < f x ↔ 0 < g x) :
    0 < ∫ x, f x * g x ∂μ := by
  have hfg_int := integrable_mul_of_integrable_rpow_nonneg hpq hf_nn hg_nn hfp_int hgq_int
  have hfg_nn : 0 ≤ ∫ x, f x * g x ∂μ := integral_nonneg fun x ↦ mul_nonneg (hf_nn x) (hg_nn x)
  refine lt_of_le_of_ne hfg_nn fun hfg_zero ↦ ?_
  have hae : ∀ᵐ x ∂μ, f x * g x = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (hf_nn x) (hg_nn x)) hfg_int).mp
      hfg_zero.symm
  have hfp_ae : ∀ᵐ x ∂μ, f x ^ p = 0 := by
    filter_upwards [hae, hsupp] with x hx hx_iff
    rcases (hf_nn x).eq_or_lt with hf0 | hf_pos
    · rw [← hf0, Real.zero_rpow hpq.ne_zero]
    · exact ((mul_pos hf_pos (hx_iff.mp hf_pos)).ne' hx).elim
  exact hfp_pos.ne' (integral_eq_zero_of_ae hfp_ae)

/-- When $f, g \ge 0$, $Z(\theta) > 0$, and `holderInterpDensity f g p q θ` is $\mu$-integrable,
the normalized measure `holderInterpMeasure μ f g p q θ` is a probability measure. -/
theorem isProbabilityMeasure_holderInterpMeasure {μ : Measure α} {f g : α → ℝ} {p q θ : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hZ : 0 < holderPartitionZ μ f g p q θ)
    (hint : Integrable (holderInterpDensity f g p q θ) μ) :
    IsProbabilityMeasure (holderInterpMeasure μ f g p q θ) where
  measure_univ := by
    rw [holderInterpMeasure_apply _ _ _ _ _ _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
        (Filter.Eventually.of_forall fun x ↦
          div_nonneg (holderInterpDensity_nonneg (hf_nn x) (hg_nn x)) hZ.le),
      integral_div, ← holderPartitionZ_apply, div_self hZ.ne', ENNReal.ofReal_one]

/-- Bochner expectation with respect to `holderInterpMeasure μ f g p q θ` rewrites as a
density-weighted integral against $\mu$. -/
theorem integral_holderInterpMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {f g : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (p q θ : ℝ) (φ : α → E) :
    ∫ x, φ x ∂(holderInterpMeasure μ f g p q θ) =
      ∫ x, (holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ) • φ x ∂μ := by
  have hd_meas : AEMeasurable
      (fun x ↦ ENNReal.ofReal (holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ))
      μ :=
    ((aestronglyMeasurable_holderInterpDensity hf_meas hg_meas p q θ).aemeasurable.div_const
      _).ennreal_ofReal
  have hZ_nn : 0 ≤ holderPartitionZ μ f g p q θ := holderPartitionZ_nonneg μ hf_nn hg_nn p q θ
  rw [holderInterpMeasure_def,
    integral_withDensity_eq_integral_toReal_smul₀ hd_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (holderInterpDensity_nonneg (hf_nn x) (hg_nn x)) hZ_nn)]

/-- Characterization of Bochner integrability with respect to `holderInterpMeasure μ f g p q θ` in
terms of the normalized density against $\mu$. -/
theorem integrable_holderInterpMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {f g : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) (p q θ : ℝ) (φ : α → E) :
    Integrable φ (holderInterpMeasure μ f g p q θ) ↔
      Integrable (fun x ↦ (holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ) • φ x)
        μ := by
  have hd_meas : AEMeasurable
      (fun x ↦ ENNReal.ofReal (holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ))
      μ :=
    ((aestronglyMeasurable_holderInterpDensity hf_meas hg_meas p q θ).aemeasurable.div_const
      _).ennreal_ofReal
  have hZ_nn : 0 ≤ holderPartitionZ μ f g p q θ := holderPartitionZ_nonneg μ hf_nn hg_nn p q θ
  rw [holderInterpMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' hd_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (holderInterpDensity_nonneg (hf_nn x) (hg_nn x)) hZ_nn)]

/-- The normalized interpolation measure is absolutely continuous with respect to the base measure
$\mu$. -/
theorem holderInterpMeasure_absolutelyContinuous (μ : Measure α) (f g : α → ℝ) (p q θ : ℝ) :
    holderInterpMeasure μ f g p q θ ≪ μ :=
  withDensity_absolutelyContinuous μ _

/-- For Hölder conjugate exponents $p, q$, interior parameter $\theta \in (0, 1)$, and
$Z(\theta) > 0$, almost every point under `holderInterpMeasure μ f g p q θ` satisfies both
$0 < f(x)$ and $0 < g(x)$. -/
theorem holderInterpMeasure_support_ae {μ : Measure α} {f g : α → ℝ} {p q θ : ℝ}
    (hpq : p.HolderConjugate q)
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hθ : θ ∈ Set.Ioo 0 1) (hZ : 0 < holderPartitionZ μ f g p q θ) :
    ∀ᵐ x ∂(holderInterpMeasure μ f g p q θ), 0 < f x ∧ 0 < g x := by
  have hd_meas : AEMeasurable
      (fun x ↦ ENNReal.ofReal (holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ))
      μ :=
    ((aestronglyMeasurable_holderInterpDensity hf_meas hg_meas p q θ).aemeasurable.div_const
      _).ennreal_ofReal
  rw [holderInterpMeasure_def, ae_withDensity_iff' hd_meas]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  have hdiv_pos : 0 < holderInterpDensity f g p q θ x / holderPartitionZ μ f g p q θ :=
    ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)
  have hd_pos : 0 < holderInterpDensity f g p q θ x :=
    (div_pos_iff_of_pos_right hZ).mp hdiv_pos
  have h1θ_ne : 1 - θ ≠ 0 := sub_ne_zero.mpr hθ.2.ne'
  refine ⟨?_, ?_⟩
  · rcases (hf_nn x).eq_or_lt with hf0 | hf_pos
    · exfalso
      rw [holderInterpDensity_apply, ← hf0, Real.zero_rpow hpq.ne_zero, Real.zero_rpow h1θ_ne,
        zero_mul] at hd_pos
      exact lt_irrefl 0 hd_pos
    · exact hf_pos
  · rcases (hg_nn x).eq_or_lt with hg0 | hg_pos
    · exfalso
      rw [holderInterpDensity_apply, ← hg0, Real.zero_rpow hpq.symm.ne_zero,
        Real.zero_rpow hθ.1.ne', mul_zero] at hd_pos
      exact lt_irrefl 0 hd_pos
    · exact hg_pos

end MeasureAPI

/-! ### Continuity and boundary limits of the partition function -/

section ContinuityAndLimits

variable {α : Type*} [MeasurableSpace α]

/-- Private helper giving null-measurability of $\{x \mid 0 < h(x)\}$ from integrability of $h^r$
for $r > 0$ and $h \ge 0$. -/
private lemma nullMeasurableSet_pos_of_integrable_rpow {μ : Measure α} {h : α → ℝ} {r : ℝ}
    (hr : 0 < r) (hh_nn : ∀ x, 0 ≤ h x) (hhr_int : Integrable (fun x ↦ h x ^ r) μ) :
    NullMeasurableSet {x | 0 < h x} μ := by
  rw [setOf_pos_eq_setOf_rpow_pos hr hh_nn]
  exact hhr_int.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Ioi

/-- For $p > 0$ and nonnegative $f$ with $f^p \in L^1(\mu)$, restricting the integral of $f^p$ to
its strict positivity set $\{x \mid 0 < f(x)\}$ leaves the integral unchanged. -/
theorem setIntegral_pos_self_rpow_eq_integral {μ : Measure α} {f : α → ℝ} {p : ℝ}
    (hp : 0 < p) (hf_nn : ∀ x, 0 ≤ f x) (hfp_int : Integrable (fun x ↦ f x ^ p) μ) :
    ∫ x in {x | 0 < f x}, f x ^ p ∂μ = ∫ x, f x ^ p ∂μ := by
  have hnm := nullMeasurableSet_pos_of_integrable_rpow hp hf_nn hfp_int
  rw [← integral_indicator₀ hnm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : 0 < f x
  · exact Set.indicator_of_mem hx _
  · rw [Set.indicator_of_notMem hx]
    dsimp only
    have hf0 : f x = 0 := le_antisymm (not_lt.mp hx) (hf_nn x)
    rw [hf0, Real.zero_rpow hp.ne']

/-- On the open interval $(0, 1)$, the partition function $\theta \mapsto Z(\theta)$ is continuous
whenever $f, g \ge 0$ and $f^p, g^q \in L^1(\mu)$. -/
theorem continuousOn_holderPartitionZ_Ioo {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    ContinuousOn (holderPartitionZ μ f g p q) (Set.Ioo 0 1) := by
  rw [holderPartitionZ_def]
  refine continuousOn_of_dominated
    (fun θ _ ↦ aestronglyMeasurable_holderInterpDensity_of_integrable hfp_int hgq_int θ)
    (fun θ hθ ↦ Filter.Eventually.of_forall fun x ↦ ?_) (hfp_int.add hgq_int)
    (Filter.Eventually.of_forall fun x θ hθ ↦ ?_)
  · rw [Real.norm_of_nonneg (holderInterpDensity_nonneg (hf_nn x) (hg_nn x))]
    exact holderInterpDensity_le_add (hf_nn x) (hg_nn x) (Set.Ioo_subset_Icc_self hθ)
  · have h1 : ContinuousAt (fun t : ℝ ↦ (f x ^ p) ^ (1 - t)) θ :=
      (Real.continuousAt_const_rpow' (sub_ne_zero.mpr hθ.2.ne')).comp
        (continuous_const.sub continuous_id).continuousAt
    have h2 : ContinuousAt (fun t : ℝ ↦ (g x ^ q) ^ t) θ :=
      Real.continuousAt_const_rpow' hθ.1.ne'
    exact (h1.mul h2).continuousWithinAt

/-- Right-hand boundary limit of the partition function: for Hölder conjugate exponents $p, q$ and
nonnegative $f, g$ with $f^p, g^q \in L^1(\mu)$, $\lim_{\theta \to 0^+} Z(\theta) =
\int_{\{0 < g\}} f^p\,d\mu$. -/
theorem tendsto_holderPartitionZ_nhdsWithin_zero {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    Filter.Tendsto (holderPartitionZ μ f g p q) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x in {x | 0 < g x}, f x ^ p ∂μ)) := by
  have hnm := nullMeasurableSet_pos_of_integrable_rpow hpq.symm.pos hg_nn hgq_int
  rw [← integral_indicator₀ hnm, holderPartitionZ_def]
  have hev_Ioo : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0), θ ∈ Set.Ioo (0 : ℝ) 1 :=
    Filter.eventually_inf_principal.mpr
      (Filter.mem_of_superset (Iio_mem_nhds zero_lt_one) fun θ hθ1 hθ0 ↦ ⟨hθ0, hθ1⟩)
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ f x ^ p + g x ^ q)
    (Filter.Eventually.of_forall fun θ ↦
      aestronglyMeasurable_holderInterpDensity_of_integrable hfp_int hgq_int θ)
    (hev_Ioo.mono fun θ hθ ↦ Filter.Eventually.of_forall fun x ↦ ?_)
    (hfp_int.add hgq_int) (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (holderInterpDensity_nonneg (hf_nn x) (hg_nn x))]
    exact holderInterpDensity_le_add (hf_nn x) (hg_nn x) (Set.Ioo_subset_Icc_self hθ)
  · by_cases hg_pos : 0 < g x
    · rw [Set.indicator_of_mem hg_pos]
      have hgq_pos : 0 < g x ^ q := Real.rpow_pos_of_pos hg_pos q
      have h1 : Tendsto (fun θ : ℝ ↦ (f x ^ p) ^ (1 - θ)) (𝓝 0) (𝓝 ((f x ^ p) ^ (1 - (0 : ℝ)))) :=
        (Real.continuousAt_const_rpow' (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp
          (continuous_const.sub continuous_id).continuousAt
      have h2 : Tendsto (fun θ : ℝ ↦ (g x ^ q) ^ θ) (𝓝 0) (𝓝 ((g x ^ q) ^ (0 : ℝ))) :=
        Real.continuousAt_const_rpow hgq_pos.ne'
      have hmul := (h1.mul h2).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa [holderInterpDensity_apply] using hmul
    · rw [Set.indicator_of_notMem hg_pos]
      have hg0 : g x = 0 := le_antisymm (not_lt.mp hg_pos) (hg_nn x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with θ hθ
      have hθ_pos : 0 < θ := hθ
      rw [holderInterpDensity_apply, hg0, Real.zero_rpow hpq.symm.ne_zero,
        Real.zero_rpow hθ_pos.ne', mul_zero]

/-- Left-hand boundary limit of the partition function: for Hölder conjugate exponents $p, q$ and
nonnegative $f, g$ with $f^p, g^q \in L^1(\mu)$, $\lim_{\theta \to 1^-} Z(\theta) =
\int_{\{0 < f\}} g^q\,d\mu$. -/
theorem tendsto_holderPartitionZ_nhdsWithin_one {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ) :
    Filter.Tendsto (holderPartitionZ μ f g p q) (nhdsWithin 1 (Set.Iio 1))
      (nhds (∫ x in {x | 0 < f x}, g x ^ q ∂μ)) := by
  have hmap : Tendsto (fun θ : ℝ ↦ 1 - θ) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun θ : ℝ ↦ 1 - θ) := continuous_const.sub continuous_id
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with θ hθ
      exact sub_pos.mpr hθ
  have h0 := (tendsto_holderPartitionZ_nhdsWithin_zero hpq.symm hg_nn hf_nn hgq_int hfp_int).comp
    hmap
  refine h0.congr fun θ ↦ ?_
  dsimp only [Function.comp_apply]
  exact holderPartitionZ_one_sub μ g f q p θ

/-- When $\{0 < f\} = \{0 < g\}$ holds $\mu$-a.e., the partition function $\theta \mapsto Z(\theta)$
is continuous on the full closed interval $[0, 1]$. -/
theorem continuousOn_holderPartitionZ_Icc {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hsupp : ∀ᵐ x ∂μ, 0 < f x ↔ 0 < g x) :
    ContinuousOn (holderPartitionZ μ f g p q) (Set.Icc 0 1) := by
  intro θ hθ
  rcases hθ.1.eq_or_lt with rfl | h0
  · have hset : ({x | 0 < g x} : Set α) =ᵐ[μ] {x | 0 < f x} := by
      filter_upwards [hsupp] with x hx
      exact hx.symm
    have hlim := tendsto_holderPartitionZ_nhdsWithin_zero hpq hf_nn hg_nn hfp_int hgq_int
    rw [setIntegral_congr_set hset,
      setIntegral_pos_self_rpow_eq_integral hpq.pos hf_nn hfp_int,
      ← holderPartitionZ_zero μ f g p q] at hlim
    have hIci : ContinuousWithinAt (holderPartitionZ μ f g p q) (Set.Ici 0) 0 := by
      have hins : insert (0 : ℝ) (Set.Ioi 0) = Set.Ici 0 := by
        ext t
        simp only [Set.mem_insert_iff, Set.mem_Ioi, Set.mem_Ici]
        exact ⟨fun h ↦ h.elim (fun ht ↦ ht.ge) le_of_lt, fun h ↦ h.eq_or_lt.imp Eq.symm id⟩
      rw [← hins, continuousWithinAt_insert_self]
      exact hlim
    exact hIci.mono Set.Icc_subset_Ici_self
  rcases hθ.2.eq_or_lt with rfl | h1
  · have hset : ({x | 0 < f x} : Set α) =ᵐ[μ] {x | 0 < g x} := by
      filter_upwards [hsupp] with x hx
      exact hx
    have hlim := tendsto_holderPartitionZ_nhdsWithin_one hpq hf_nn hg_nn hfp_int hgq_int
    rw [setIntegral_congr_set hset,
      setIntegral_pos_self_rpow_eq_integral hpq.symm.pos hg_nn hgq_int,
      ← holderPartitionZ_one μ f g p q] at hlim
    have hIic : ContinuousWithinAt (holderPartitionZ μ f g p q) (Set.Iic 1) 1 := by
      have hins : insert (1 : ℝ) (Set.Iio 1) = Set.Iic 1 := by
        ext t
        simp only [Set.mem_insert_iff, Set.mem_Iio, Set.mem_Iic]
        exact ⟨fun h ↦ h.elim le_of_eq le_of_lt, fun h ↦ h.lt_or_eq.symm⟩
      rw [← hins, continuousWithinAt_insert_self]
      exact hlim
    exact hIic.mono Set.Icc_subset_Iic_self
  · exact ((continuousOn_holderPartitionZ_Ioo hf_nn hg_nn hfp_int hgq_int θ ⟨h0, h1⟩).continuousAt
      (Ioo_mem_nhds h0 h1)).continuousWithinAt

/-- Private helper proving positivity of $\int_{\{0 < g\}} f^p\,d\mu$ from $\int f g\,d\mu > 0$. -/
private lemma setIntegral_pos_right_rpow_pos_of_integral_mul_pos {μ : Measure α} {f g : α → ℝ}
    {p q : ℝ} (hq : 0 < q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    0 < ∫ x in {x | 0 < g x}, f x ^ p ∂μ := by
  have hnm := nullMeasurableSet_pos_of_integrable_rpow hq hg_nn hgq_int
  have hnn : 0 ≤ ∫ x in {x | 0 < g x}, f x ^ p ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn x) p
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hae_rest : ∀ᵐ x ∂(μ.restrict {x | 0 < g x}), f x ^ p = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (hf_nn x) p)
      hfp_int.integrableOn).mp hzero.symm
  have hae : ∀ᵐ x ∂μ, x ∈ {x | 0 < g x} → f x ^ p = 0 :=
    (ae_restrict_iff'₀ hnm).mp hae_rest
  have hfg_ae : ∀ᵐ x ∂μ, f x * g x = 0 := by
    filter_upwards [hae] with x hx
    rcases (hg_nn x).eq_or_lt with hg0 | hg_pos
    · simp [← hg0]
    rcases (hf_nn x).eq_or_lt with hf0 | hf_pos
    · simp [← hf0]
    exact ((Real.rpow_pos_of_pos hf_pos p).ne' (hx hg_pos)).elim
  exact hfg_pos.ne' (integral_eq_zero_of_ae hfg_ae)

/-- For Hölder conjugate exponents $p, q$ and nonnegative $f, g$ with $f^p, g^q \in L^1(\mu)$,
if $\int f g\,d\mu > 0$, then both cross-support endpoint integrals
$\int_{\{0 < g\}} f^p\,d\mu$ and $\int_{\{0 < f\}} g^q\,d\mu$ are strictly positive. -/
theorem integral_pos_set_pos_of_integral_mul_pos {μ : Measure α} {f g : α → ℝ} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hfp_int : Integrable (fun x ↦ f x ^ p) μ) (hgq_int : Integrable (fun x ↦ g x ^ q) μ)
    (hfg_pos : 0 < ∫ x, f x * g x ∂μ) :
    0 < ∫ x in {x | 0 < g x}, f x ^ p ∂μ ∧ 0 < ∫ x in {x | 0 < f x}, g x ^ q ∂μ := by
  refine ⟨setIntegral_pos_right_rpow_pos_of_integral_mul_pos hpq.symm.pos hf_nn hg_nn hfp_int
    hgq_int hfg_pos, ?_⟩
  have hgf_pos : 0 < ∫ x, g x * f x ∂μ := by
    simpa only [mul_comm] using hfg_pos
  exact setIntegral_pos_right_rpow_pos_of_integral_mul_pos hpq.pos hg_nn hf_nn hgq_int hfp_int
    hgf_pos

end ContinuityAndLimits

end Papers.arxiv_2607_23255
