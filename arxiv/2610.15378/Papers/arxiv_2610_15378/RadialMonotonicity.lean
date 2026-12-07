module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank and Paata Ivanisvili,
   "The sharp constant in the Chang--Marshall inequality", arXiv:2610.15378 (v2),
   https://arxiv.org/abs/2610.15378v2. Original paper copyright (c) 2026 Rupert L. Frank and
   Paata Ivanisvili, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Papers.arxiv_2610_15378.AuxiliaryCurve
public import Papers.arxiv_2610_15378.RadialCalculus

import Papers.arxiv_2610_15378.LogarithmicRigidity

/-!
# Normalized Radial Monotonicity and Monomial Equality Rigidity (`arXiv:2610.15378`)

Establishes the monotonicity of the Chang--Marshall boundary exponential functional
$r \mapsto J(g_r)$ along normalized radial dilations $g_r(z) = f(rz) / \sqrt{D(f(r\,\cdot))}$ for
$r \in (0, 1)$, deduces the uniform bound $J(g_r) \le \exp(1 / m)$ in terms of the vanishing order
$m \ge 1$ of $f$ at the origin, and proves the rigidity characterization showing that equality
$J(g_{r_0}) = \exp(1 / m)$ at some $r_0 \in (0, 1)$ forces $f(z) = c z^m$ on the unit disk,
formalizing Rupert L. Frank and Paata Ivanisvili, *The sharp constant in the Chang--Marshall
inequality* (`arXiv:2610.15378v2`).

## Main declarations

* **Unit-circle Cauchy--Schwarz and geometric chain for normalized radial dilations**:
  - `Complex.sq_integral_exp_half_mul_deriv_mul_norm_normalizedRadialDilation_le`:
    $\bigl(\int_{\mathbb{T}} e^{\|g_r\|^2/2}\|g_r'\|\|g_r\|\,\mathrm{d}\mu\bigr)^2 \le
    A_r \int_{\mathbb{T}} e^{\|g_r\|^2}\|g_r\|^2\,\mathrm{d}\mu$.
  - `Complex.integral_exp_norm_sq_mul_re_normalizedRadialDilation_le`:
    $\int_{\mathbb{T}} e^{\|g_r\|^2}\mathrm{Re}(z g_r' \overline{g_r})\,\mathrm{d}\mu \le
    A_r \int_{\mathbb{T}} e^{\|g_r\|^2}\|g_r\|^2\,\mathrm{d}\mu$.
* **Normalized radial monotonicity and small-radius upper bound**:
  - `Complex.antitoneOn_changMarshallFunctional_normalizedRadialDilation`:
    $r \mapsto J(g_r)$ is nonincreasing on $(0, 1)$.
  - `Complex.changMarshallFunctional_normalizedRadialDilation_le`:
    $J(g_r) \le \exp(1 / m)$ for all $r \in (0, 1)$, where $m = \mathrm{analyticOrderNatAt}(f, 0)$.
* **Sharpness and monomial rigidity**:
  - `Complex.eq_const_mul_pow_of_changMarshallFunctional_normalizedRadialDilation_eq`:
    if $J(g_{r_0}) = \exp(1 / m)$ for some $r_0 \in (0, 1)$, then $f(z) = c z^m$ on
    `Metric.ball (0 : ℂ) 1` for some $c \ne 0$.
  - `Complex.changMarshallFunctional_normalizedRadialDilation_const_mul_pow`:
    every nonzero monomial $z \mapsto c z^m$ ($m \ge 1$) satisfies $J(g_r) = \exp(1 / m)$ for all
    $r \in (0, 1)$.

## Source correspondence

* `main__CM_.tex` (`arXiv:2610.15378v2`), Section 3
  (`\label{sec:radial}`, lines 215--359):
  - `\eqref{eq:monotonicitycs}` (lines 264--269):
    `Complex.sq_integral_exp_half_mul_deriv_mul_norm_normalizedRadialDilation_le`,
    `Complex.integral_exp_norm_sq_mul_re_normalizedRadialDilation_le`.
  - `\label{prop:monotonicity}` and `\eqref{eq:radial-bound}` (lines 219--232):
    `Complex.antitoneOn_changMarshallFunctional_normalizedRadialDilation`,
    `Complex.changMarshallFunctional_normalizedRadialDilation_le` (paired with
    `Complex.tendsto_changMarshallFunctional_normalizedRadialDilation_nhdsGT_zero` in
    `Papers/arxiv_2610_15378/RadialCalculus.lean`).
  - `\label{prop:monotonicitysharp}` and `\eqref{eq:CS-equality}` (lines 282--358):
    `Complex.eq_const_mul_pow_of_changMarshallFunctional_normalizedRadialDilation_eq`,
    `Complex.changMarshallFunctional_normalizedRadialDilation_const_mul_pow`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Real

namespace Complex

/-! ### 1. Cauchy--Schwarz and Geometric Chain on Normalized Radial Dilations -/

section CauchySchwarzChain

private lemma continuousOn_norm_deriv_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun z : ℂ ↦ ‖deriv (normalizedRadialDilation f r) z‖) (sphere (0 : ℂ) 1) :=
  ((analyticOnNhd_normalizedRadialDilation hf hr).deriv.continuousOn.mono
    sphere_subset_closedBall).norm

private lemma continuousOn_exp_half_mul_norm_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn
      (fun z : ℂ ↦ Real.exp (‖normalizedRadialDilation f r z‖ ^ 2 / 2) *
        ‖normalizedRadialDilation f r z‖)
      (sphere (0 : ℂ) 1) := by
  have hg : ContinuousOn (normalizedRadialDilation f r) (sphere (0 : ℂ) 1) :=
    (analyticOnNhd_normalizedRadialDilation hf hr).continuousOn.mono sphere_subset_closedBall
  exact (Real.continuous_exp.comp_continuousOn ((hg.norm.pow 2).div_const 2)).mul hg.norm

private lemma exp_half_mul_norm_sq_eq (w : ℂ) :
    (Real.exp (‖w‖ ^ 2 / 2) * ‖w‖) ^ 2 = Real.exp (‖w‖ ^ 2) * ‖w‖ ^ 2 := by
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- Unit-circle Cauchy--Schwarz inequality for the normalized radial dilation $g_r$: for $f$
analytic on `Metric.ball (0 : ℂ) 1` and $r \in (0, 1)$,
$$\left(\int_{\mathbb{T}} e^{\|g_r(z)\|^2/2}\,\|g_r'(z)\|\,\|g_r(z)\|\,\mathrm{d}\mu(z)\right)^2
\le A_r \int_{\mathbb{T}} e^{\|g_r(z)\|^2}\,\|g_r(z)\|^2\,\mathrm{d}\mu(z).$$ -/
theorem sq_integral_exp_half_mul_deriv_mul_norm_normalizedRadialDilation_le {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ z, Real.exp (‖normalizedRadialDilation f r z‖ ^ 2 / 2) *
        ‖deriv (normalizedRadialDilation f r) z‖ *
        ‖normalizedRadialDilation f r z‖ ∂unitCircleMeasure) ^ 2 ≤
      radialBoundaryDerivEnergy f r *
        ∫ z, Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) *
          ‖normalizedRadialDilation f r z‖ ^ 2 ∂unitCircleMeasure := by
  have hcs := sq_integral_mul_le_unitCircleMeasure
    (continuousOn_norm_deriv_normalizedRadialDilation hf hr)
    (continuousOn_exp_half_mul_norm_normalizedRadialDilation hf hr)
  have hlhs : (fun z : ℂ ↦ ‖deriv (normalizedRadialDilation f r) z‖ *
      (Real.exp (‖normalizedRadialDilation f r z‖ ^ 2 / 2) * ‖normalizedRadialDilation f r z‖)) =
      fun z : ℂ ↦ Real.exp (‖normalizedRadialDilation f r z‖ ^ 2 / 2) *
        ‖deriv (normalizedRadialDilation f r) z‖ * ‖normalizedRadialDilation f r z‖ := by
    ext z; ring
  have hrhs : (fun z : ℂ ↦ (Real.exp (‖normalizedRadialDilation f r z‖ ^ 2 / 2) *
      ‖normalizedRadialDilation f r z‖) ^ 2) =
      fun z : ℂ ↦ Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) *
        ‖normalizedRadialDilation f r z‖ ^ 2 :=
    funext fun z ↦ exp_half_mul_norm_sq_eq (normalizedRadialDilation f r z)
  rwa [hlhs, ← radialBoundaryDerivEnergy_def, hrhs] at hcs

/-- Combined geometric and Cauchy--Schwarz upper bound for the normalized radial dilation $g_r$:
for $f$ analytic and not identically zero on `Metric.ball (0 : ℂ) 1` with $f(0) = 0$, and
$r \in (0, 1)$,
$$\int_{\mathbb{T}} e^{\|g_r(z)\|^2}\,\mathrm{Re}\bigl(z g_r'(z) \overline{g_r(z)}\bigr)\,
\mathrm{d}\mu(z) \le A_r \int_{\mathbb{T}} e^{\|g_r(z)\|^2}\,\|g_r(z)\|^2\,\mathrm{d}\mu(z).$$ -/
theorem integral_exp_norm_sq_mul_re_normalizedRadialDilation_le {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ z, Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) *
        (z * deriv (normalizedRadialDilation f r) z *
          star (normalizedRadialDilation f r z)).re ∂unitCircleMeasure ≤
      radialBoundaryDerivEnergy f r *
        ∫ z, Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) *
          ‖normalizedRadialDilation f r z‖ ^ 2 ∂unitCircleMeasure :=
  (integral_exp_norm_sq_mul_re_le_sq_integral
    (analyticOnNhd_normalizedRadialDilation hf hr)
    (dirichletIntegral_normalizedRadialDilation hf hne hf0 hr)).trans
    (sq_integral_exp_half_mul_deriv_mul_norm_normalizedRadialDilation_le hf hr)

end CauchySchwarzChain

/-! ### 2. Normalized Radial Monotonicity and Small-Radius Bound -/

section RadialMonotonicity

/-- **Normalized radial monotonicity**: for $f$ analytic and not identically zero on
`Metric.ball (0 : ℂ) 1` with $f(0) = 0$, the functional
$r \mapsto J(g_r) = \mathrm{changMarshallFunctional}(\mathrm{normalizedRadialDilation}\ f\ r)$ is
nonincreasing on $(0, 1)$. -/
theorem antitoneOn_changMarshallFunctional_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0) :
    AntitoneOn (fun r : ℝ ↦ changMarshallFunctional (normalizedRadialDilation f r))
      (Set.Ioo (0 : ℝ) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo (0 : ℝ) 1) ?_ ?_ ?_
  · intro r hr
    exact (hasDerivAt_changMarshallFunctional_normalizedRadialDilation
      hf hne hf0 hr).continuousAt.continuousWithinAt
  · intro r hr
    exact (hasDerivAt_changMarshallFunctional_normalizedRadialDilation
      hf hne hf0 (interior_subset hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hr' : r ∈ Ioo (0 : ℝ) 1 := interior_subset hr
    rw [(hasDerivAt_changMarshallFunctional_normalizedRadialDilation hf hne hf0 hr').deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_two hr'.1.le)
      (sub_nonpos.mpr (integral_exp_norm_sq_mul_re_normalizedRadialDilation_le hf hne hf0 hr'))

/-- **Normalized radial bound**: for $f$ analytic and not identically zero on
`Metric.ball (0 : ℂ) 1` with $f(0) = 0$, and every $r \in (0, 1)$,
$$J(g_r) \le \exp\!\left(\frac{1}{m}\right),$$
where $m = \mathrm{analyticOrderNatAt}(f, 0)$ is the order of vanishing of $f$ at the origin. -/
theorem changMarshallFunctional_normalizedRadialDilation_le {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    changMarshallFunctional (normalizedRadialDilation f r) ≤
      Real.exp (1 / (analyticOrderNatAt f 0 : ℝ)) := by
  have hant := antitoneOn_changMarshallFunctional_normalizedRadialDilation hf hne hf0
  have hlim := tendsto_changMarshallFunctional_normalizedRadialDilation_nhdsGT_zero hf hne hf0
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs
  exact hant ⟨hs.1, hs.2.trans hr.2⟩ hr hs.2.le

end RadialMonotonicity

/-! ### 3. Sharpness and Monomial Equality Rigidity -/

section MonomialRigidity

/-- **Monomial rigidity for equality in normalized radial monotonicity**: if $f$ is analytic and
not identically zero on `Metric.ball (0 : ℂ) 1` with $f(0) = 0$, and equality
$J(g_{r_0}) = \exp(1 / m)$ holds at some radius $r_0 \in (0, 1)$ where
$m = \mathrm{analyticOrderNatAt}(f, 0)$, then $f(z) = c z^m$ on `Metric.ball (0 : ℂ) 1` for some
nonzero $c \in \mathbb{C}$. -/
theorem eq_const_mul_pow_of_changMarshallFunctional_normalizedRadialDilation_eq {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (heq : changMarshallFunctional (normalizedRadialDilation f r₀) =
      Real.exp (1 / (analyticOrderNatAt f 0 : ℝ))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * z ^ analyticOrderNatAt f 0 := by
  have hant := antitoneOn_changMarshallFunctional_normalizedRadialDilation hf hne hf0
  have hconst_on : ∀ s ∈ Ioo (0 : ℝ) r₀,
      changMarshallFunctional (normalizedRadialDilation f s) =
        Real.exp (1 / (analyticOrderNatAt f 0 : ℝ)) := fun s hs ↦ by
    have hs1 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hr₀.2⟩
    refine le_antisymm (changMarshallFunctional_normalizedRadialDilation_le hf hne hf0 hs1) ?_
    rw [← heq]
    exact hant hs1 hr₀ hs.2.le
  refine eq_const_mul_pow_of_forall_circle_deriv_sq_eq hf hne hf0 hr₀ fun r hr ↦ ?_
  have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hr₀.2⟩
  have hev : (fun s : ℝ ↦ changMarshallFunctional (normalizedRadialDilation f s)) =ᶠ[𝓝 r]
      fun _ : ℝ ↦ Real.exp (1 / (analyticOrderNatAt f 0 : ℝ)) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact hconst_on s hs
  have hderiv0 : HasDerivAt
      (fun s : ℝ ↦ changMarshallFunctional (normalizedRadialDilation f s)) 0 r :=
    (hasDerivAt_const r (Real.exp (1 / (analyticOrderNatAt f 0 : ℝ)))).congr_of_eventuallyEq hev
  have hderiv_eq :=
    (hasDerivAt_changMarshallFunctional_normalizedRadialDilation hf hne hf0 hr1).unique hderiv0
  have h2r_ne : 2 / r ≠ 0 := div_ne_zero two_ne_zero hr.1.ne'
  have hsub_eq :
      (∫ z, Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) *
          (z * deriv (normalizedRadialDilation f r) z *
            star (normalizedRadialDilation f r z)).re ∂unitCircleMeasure) =
        radialBoundaryDerivEnergy f r *
          ∫ z, Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) *
            ‖normalizedRadialDilation f r z‖ ^ 2 ∂unitCircleMeasure :=
    sub_eq_zero.mp ((mul_eq_zero.mp hderiv_eq).resolve_left h2r_ne)
  have hgeom := integral_exp_norm_sq_mul_re_le_sq_integral
    (analyticOnNhd_normalizedRadialDilation hf hr1)
    (dirichletIntegral_normalizedRadialDilation hf hne hf0 hr1)
  have hcs_le := sq_integral_exp_half_mul_deriv_mul_norm_normalizedRadialDilation_le hf hr1
  have hcs_eq :
      (∫ z, Real.exp (‖normalizedRadialDilation f r z‖ ^ 2 / 2) *
          ‖deriv (normalizedRadialDilation f r) z‖ *
          ‖normalizedRadialDilation f r z‖ ∂unitCircleMeasure) ^ 2 =
        radialBoundaryDerivEnergy f r *
          ∫ z, Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) *
            ‖normalizedRadialDilation f r z‖ ^ 2 ∂unitCircleMeasure :=
    le_antisymm hcs_le (hsub_eq ▸ hgeom)
  let u : ℂ → ℝ := fun z ↦ ‖deriv (normalizedRadialDilation f r) z‖
  let v : ℂ → ℝ := fun z ↦
    Real.exp (‖normalizedRadialDilation f r z‖ ^ 2 / 2) * ‖normalizedRadialDilation f r z‖
  have hu_sq : ∫ z, u z ^ 2 ∂unitCircleMeasure = radialBoundaryDerivEnergy f r :=
    (radialBoundaryDerivEnergy_def f r).symm
  have hv_sq : (fun z : ℂ ↦ v z ^ 2) =
      fun z : ℂ ↦ Real.exp (‖normalizedRadialDilation f r z‖ ^ 2) *
        ‖normalizedRadialDilation f r z‖ ^ 2 :=
    funext fun z ↦ exp_half_mul_norm_sq_eq (normalizedRadialDilation f r z)
  have huv : (fun z : ℂ ↦ u z * v z) =
      fun z : ℂ ↦ Real.exp (‖normalizedRadialDilation f r z‖ ^ 2 / 2) *
        ‖deriv (normalizedRadialDilation f r) z‖ * ‖normalizedRadialDilation f r z‖ := by
    ext z; dsimp only [u, v]; ring
  obtain ⟨C, hC_pos, hC⟩ := exists_pos_sq_eq_of_sq_integral_mul_eq_unitCircleMeasure
    (continuousOn_norm_deriv_normalizedRadialDilation hf hr1)
    (continuousOn_exp_half_mul_norm_normalizedRadialDilation hf hr1)
    (hu_sq.symm ▸ radialBoundaryDerivEnergy_pos hf hne hf0 hr1)
    (hv_sq.symm ▸ integral_exp_mul_norm_sq_normalizedRadialDilation_pos hf hne hf0 hr1)
    (by rw [huv, hu_sq, hv_sq]; exact hcs_eq)
  refine ⟨C, hC_pos, fun z hz ↦ ?_⟩
  have hCz := hC z hz
  rw [hCz, exp_half_mul_norm_sq_eq]
  ring

/-- Nonzero monomials $z \mapsto c z^m$ ($c \ne 0$, $1 \le m$) have constant normalized radial
Chang--Marshall functional $J(g_r) = \exp(1 / m)$ for every $r \in (0, 1)$. -/
theorem changMarshallFunctional_normalizedRadialDilation_const_mul_pow {c : ℂ} (hc : c ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    changMarshallFunctional (normalizedRadialDilation (fun z ↦ c * z ^ m) r) =
      Real.exp (1 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hrm_pos : 0 < r ^ m := pow_pos hr.1 m
  have hdil : (fun w : ℂ ↦ c * ((r : ℂ) * w) ^ m) =
      fun w : ℂ ↦ (c * (r : ℂ) ^ m) * w ^ m := by
    ext w; rw [mul_pow]; ring
  have hD : dirichletIntegral (fun w : ℂ ↦ c * ((r : ℂ) * w) ^ m) =
      (m : ℝ) * (‖c‖ * r ^ m) ^ 2 := by
    rw [hdil, dirichletIntegral_const_mul_pow, norm_mul, norm_pow,
      Complex.norm_of_nonneg hr.1.le]
  have hD_pos : 0 < dirichletIntegral (fun w : ℂ ↦ c * ((r : ℂ) * w) ^ m) := by
    rw [hD]; positivity
  have hfun : normalizedRadialDilation (fun z ↦ c * z ^ m) r =
      fun z : ℂ ↦
        ((c * (r : ℂ) ^ m) /
          ((Real.sqrt (dirichletIntegral (fun w : ℂ ↦ c * ((r : ℂ) * w) ^ m)) : ℝ) : ℂ)) *
          z ^ m := by
    ext z
    rw [normalizedRadialDilation_def, mul_pow]
    ring
  rw [hfun, changMarshallFunctional_const_mul_pow, norm_div, norm_mul, norm_pow,
    Complex.norm_of_nonneg hr.1.le, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hD_pos.le, hD]
  congr 1
  have hprod_ne : (‖c‖ * r ^ m) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos hc_pos hrm_pos).ne'
  field_simp [hm_pos.ne', hprod_ne]

end MonomialRigidity

end Complex
