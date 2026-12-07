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

public import Papers.arxiv_2610_15378.Defs
public import Papers.arxiv_2610_15378.PlanarIsoperimetric

/-!
# Auxiliary Closed Planar Curve and Key Geometric Inequality (`arXiv:2610.15378`)

Constructs the auxiliary angular phase `Complex.changMarshallPhase` and closed planar curve
`Complex.changMarshallCurve` associated with an analytic function $f$ on a neighborhood of the
closed unit disk $\overline{\mathbb{D}} = \mathrm{closedBall}(0, 1)$, computes its period via
Parseval's identity, computes its parametric derivative, arc length, and algebraic signed area, and
deduces the geometric unit-circle inequality via the planar isoperimetric inequality for closed
$C^1$ curves, formalizing Rupert L. Frank and Paata Ivanisvili, *The sharp constant in the
Chang--Marshall inequality* (`arXiv:2610.15378v2`).

## Main declarations

* **Auxiliary angular phase**:
  - `Complex.changMarshallPhase`, `Complex.changMarshallPhase_def`:
    $\phi(\theta) = \int_0^\theta \mathrm{Re}\bigl(e^{it} f'(e^{it})
    \overline{f(e^{it})}\bigr)\,\mathrm{d}t$.
  - `Complex.changMarshallPhase_zero`: $\phi(0) = 0$.
  - `Complex.changMarshallPhase_eq_integral_im`: for $f$ analytic on a neighborhood of
    $\overline{\mathbb{D}}$ and $w(t) = f(e^{it})$,
    $\phi(\theta) = \int_0^\theta \mathrm{Im}\bigl(\overline{w(t)}\,w'(t)\bigr)\,\mathrm{d}t$.
  - `Complex.hasDerivAt_changMarshallPhase`: pointwise derivative of $\phi$.
  - `Complex.changMarshallPhase_two_pi`: Parseval identity $\phi(2\pi) = 2\pi\,D(f)$ for $f$
    analytic on a neighborhood of $\overline{\mathbb{D}}$.
* **Auxiliary planar curve**:
  - `Complex.changMarshallCurve`, `Complex.changMarshallCurve_def`:
    $\gamma(\theta) = \exp\bigl(\frac{1}{2}|f(e^{i\theta})|^2 + i\phi(\theta)\bigr)$.
  - `Complex.norm_changMarshallCurve`:
    $\|\gamma(\theta)\| = \exp\bigl(\frac{1}{2}\|f(e^{i\theta})\|^2\bigr)$.
  - `Complex.changMarshallCurve_closed`: $\gamma(0) = \gamma(2\pi)$ when $D(f) = 1$.
  - `Complex.hasDerivAt_changMarshallCurve`, `Complex.contDiffOn_changMarshallCurve`:
    pointwise derivative $\gamma'(\theta) = \gamma(\theta)\,\overline{w(\theta)}\,w'(\theta)$ and
    $C^1$ regularity on $[0, 2\pi]$.
  - `Complex.curveLength_changMarshallCurve`, `Complex.curveSignedArea_changMarshallCurve`:
    exact formulas for $L_\gamma$ and $\mathcal{A}_\gamma$ as integrals over the normalized
    unit-circle measure `Complex.unitCircleMeasure`.
* **Key geometric inequality and monomial equality benchmark**:
  - `Complex.integral_exp_norm_sq_mul_re_le_sq_integral`: for $f$ analytic on a neighborhood of
    $\overline{\mathbb{D}}$ with $D(f) = 1$,
    $\int_{\mathbb{T}} e^{|f|^2}\,\mathrm{Re}(z f'(z) \overline{f(z)})\,\mathrm{d}\mu \le
    \bigl(\int_{\mathbb{T}} e^{|f|^2/2}\,|f'(z)|\,|f(z)|\,\mathrm{d}\mu\bigr)^2$.
  - `Complex.dirichletIntegral_inv_sqrt_natCast_mul_pow`,
    `Complex.integral_exp_norm_sq_mul_re_inv_sqrt_mul_pow`: normalized monomials
    $z \mapsto m^{-1/2} z^m$ ($m \ge 1$) have $D(f) = 1$ and achieve equality in the geometric
    unit-circle inequality.

## Source correspondence

* `main__CM_.tex` (`arXiv:2610.15378v2`), Section 2
  (`\label{sec:geometry}`, lines 161--210):
  - `\eqref{eq:phase}` and the Parseval identity $\phi(2\pi) = 2\pi D(f)$:
    `Complex.changMarshallPhase`, `Complex.changMarshallPhase_eq_integral_im`,
    `Complex.hasDerivAt_changMarshallPhase`, `Complex.changMarshallPhase_two_pi`.
  - `\eqref{eq:curve}` and `\eqref{eq:curve-derivative}`: `Complex.changMarshallCurve`,
    `Complex.norm_changMarshallCurve`, `Complex.changMarshallCurve_closed`,
    `Complex.hasDerivAt_changMarshallCurve`, `Complex.contDiffOn_changMarshallCurve`.
  - `\eqref{eq:length}` and `\eqref{eq:area}`: `Complex.curveLength_changMarshallCurve`,
    `Complex.curveSignedArea_changMarshallCurve`.
  - `\label{lem:geometric}` (`\eqref{eq:geometric}`):
    `Complex.integral_exp_norm_sq_mul_re_le_sq_integral` (proved without requiring $f(0) = 0$ since
    the $n = 0$ term in $\sum_{n \ge 0} n |a_n|^2$ vanishes identically).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology intervalIntegral
open scoped Real ENNReal Interval

namespace Complex

/-! ### 1. Auxiliary Angular Phase -/

section ChangMarshallPhase

/-- Auxiliary angular phase
$\phi(\theta) = \int_0^\theta \mathrm{Re}\bigl(e^{it} f'(e^{it}) \overline{f(e^{it})}\bigr)\,
\mathrm{d}t$ associated with $f : \mathbb{C} \to \mathbb{C}$ along the unit circle. -/
def changMarshallPhase (f : ℂ → ℂ) (θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..θ, (unitCircleParam t * deriv f (unitCircleParam t) *
    star (f (unitCircleParam t))).re

/-- Definitional expansion of `Complex.changMarshallPhase`. -/
theorem changMarshallPhase_def (f : ℂ → ℂ) (θ : ℝ) :
    changMarshallPhase f θ =
      ∫ t in (0 : ℝ)..θ, (unitCircleParam t * deriv f (unitCircleParam t) *
        star (f (unitCircleParam t))).re := by
  rfl

@[simp, grind =]
theorem changMarshallPhase_zero (f : ℂ → ℂ) : changMarshallPhase f 0 = 0 := by
  simp [changMarshallPhase_def]

private lemma unitCircleParam_mem_closedBall (θ : ℝ) :
    unitCircleParam θ ∈ closedBall (0 : ℂ) 1 :=
  mem_closedBall_zero_iff.mpr (norm_unitCircleParam θ).le

private lemma hasDerivAt_unitCircleParam (θ : ℝ) :
    HasDerivAt unitCircleParam (Complex.I * unitCircleParam θ) θ := by
  have hfn : unitCircleParam = circleMap 0 1 := funext unitCircleParam_eq_circleMap
  rw [hfn]
  simpa only [← unitCircleParam_eq_circleMap, mul_comm _ Complex.I] using
    hasDerivAt_circleMap 0 1 θ

private lemma hasDerivAt_comp_unitCircleParam {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) (θ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (unitCircleParam s))
      (Complex.I * unitCircleParam θ * deriv f (unitCircleParam θ)) θ := by
  have hf_at : HasDerivAt f (deriv f (unitCircleParam θ)) (unitCircleParam θ) :=
    (hf (unitCircleParam θ) (unitCircleParam_mem_closedBall θ)).differentiableAt.hasDerivAt
  exact (hf_at.scomp θ (hasDerivAt_unitCircleParam θ)).congr_deriv (smul_eq_mul _ _)

private lemma continuous_comp_unitCircleParam_of_analyticOnNhd {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) :
    Continuous (fun t : ℝ ↦ f (unitCircleParam t)) :=
  hf.continuousOn.comp_continuous continuous_unitCircleParam unitCircleParam_mem_closedBall

private lemma continuous_phaseIntegrand_complex {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) :
    Continuous (fun t : ℝ ↦
      unitCircleParam t * deriv f (unitCircleParam t) * star (f (unitCircleParam t))) :=
  (continuous_unitCircleParam.mul
    (continuous_comp_unitCircleParam_of_analyticOnNhd hf.deriv)).mul
    (continuous_comp_unitCircleParam_of_analyticOnNhd hf).star

/-- For $f$ analytic on a neighborhood of $\overline{\mathbb{D}}$ and $w(s) = f(e^{is})$, the
auxiliary phase `Complex.changMarshallPhase` agrees with
$\int_0^\theta \mathrm{Im}\bigl(\overline{w(t)}\,w'(t)\bigr)\,\mathrm{d}t$. -/
theorem changMarshallPhase_eq_integral_im {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) (θ : ℝ) :
    changMarshallPhase f θ =
      ∫ t in (0 : ℝ)..θ,
        (star (f (unitCircleParam t)) * deriv (fun s ↦ f (unitCircleParam s)) t).im := by
  rw [changMarshallPhase_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [(hasDerivAt_comp_unitCircleParam hf t).deriv,
    show star (f (unitCircleParam t)) *
        (Complex.I * unitCircleParam t * deriv f (unitCircleParam t)) =
      Complex.I * (unitCircleParam t * deriv f (unitCircleParam t) *
        star (f (unitCircleParam t))) by ring,
    Complex.I_mul_im]

/-- Pointwise derivative of `Complex.changMarshallPhase` when $f$ is analytic on a neighborhood of
$\overline{\mathbb{D}}$. -/
theorem hasDerivAt_changMarshallPhase {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) (θ : ℝ) :
    HasDerivAt (changMarshallPhase f)
      ((unitCircleParam θ * deriv f (unitCircleParam θ) * star (f (unitCircleParam θ))).re) θ := by
  have hcont : Continuous (fun t : ℝ ↦
      (unitCircleParam t * deriv f (unitCircleParam t) * star (f (unitCircleParam t))).re) :=
    Complex.continuous_re.comp (continuous_phaseIntegrand_complex hf)
  rw [funext (changMarshallPhase_def f)]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 θ)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 θ)) hcont.continuousAt

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (((m : ℂ) * Complex.I) * (θ : ℂ)) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hm_c : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero hm_c Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have hper : Complex.exp ((m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

private lemma unitCircleParam_pow_mul_star_pow (m n : ℕ) (θ : ℝ) :
    unitCircleParam θ ^ m * star (unitCircleParam θ ^ n) =
      Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
  rw [unitCircleParam_def, star_pow, ← Complex.exp_nat_mul, star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma integral_unitCircleParam_mul_deriv_mul_star_pow {f : ℂ → ℂ} {R : ℝ}
    (hR : 1 < R) (hfR : AnalyticOnNhd ℂ f (ball (0 : ℂ) R)) (n : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        (unitCircleParam t * deriv f (unitCircleParam t)) * star (unitCircleParam t ^ n) =
      ((2 * Real.pi : ℝ) : ℂ) * (n : ℂ) * diskTaylorCoeff f n := by
  let F : ℕ → ℝ → ℂ := fun m t ↦
    (unitCircleParam t * (((m + 1 : ℂ) * diskTaylorCoeff f (m + 1)) * unitCircleParam t ^ m)) *
      star (unitCircleParam t ^ n)
  have hmem : ∀ t : ℝ, unitCircleParam t ∈ ball (0 : ℂ) R := fun t ↦ by
    rw [mem_ball_zero_iff, norm_unitCircleParam]
    exact hR
  have hsumm_bound : Summable (fun m : ℕ ↦ (m + 1 : ℝ) * ‖diskTaylorCoeff f (m + 1)‖) := by
    have h0 := summable_natCast_mul_norm_diskTaylorCoeff_mul_pow hfR zero_le_one hR
    have h1 := (summable_nat_add_iff 1).mpr h0
    refine h1.congr fun m ↦ ?_
    push_cast
    ring
  have hsum : HasSum (fun m : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), F m t)
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        (unitCircleParam t * deriv f (unitCircleParam t)) * star (unitCircleParam t ^ n)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ ↦ (m + 1 : ℝ) * ‖diskTaylorCoeff f (m + 1)‖) ?_ ?_ ?_ ?_ ?_
    · intro m
      have hcont : Continuous (F m) := by
        dsimp only [F]
        have huc := continuous_unitCircleParam
        fun_prop
      exact hcont.aestronglyMeasurable
    · intro m
      refine ae_of_all _ fun t _ ↦ ?_
      dsimp only [F]
      have hm1 : ‖(m + 1 : ℂ)‖ = (m + 1 : ℝ) := by
        rw [show (m + 1 : ℂ) = (((m + 1 : ℝ) : ℂ)) by push_cast; rfl,
          Complex.norm_of_nonneg (by positivity)]
      simp only [norm_mul, norm_pow, norm_star, norm_unitCircleParam, hm1, one_pow, one_mul,
        mul_one, le_refl]
    · exact ae_of_all _ fun _ _ ↦ hsumm_bound
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun t _ ↦ ?_
      exact ((hasSum_deriv_diskTaylorCoeff_mul_pow hfR (hmem t)).mul_left
        (unitCircleParam t)).mul_right (star (unitCircleParam t ^ n))
  have hterm : ∀ m : ℕ, ∫ t in (0 : ℝ)..(2 * Real.pi), F m t =
      if m + 1 = n then ((2 * Real.pi : ℝ) : ℂ) * (n : ℂ) * diskTaylorCoeff f n else 0 := by
    intro m
    have hFm : F m = fun t : ℝ ↦ ((m + 1 : ℂ) * diskTaylorCoeff f (m + 1)) *
        (unitCircleParam t ^ (m + 1) * star (unitCircleParam t ^ n)) := by
      ext t
      dsimp only [F]
      rw [pow_succ']
      ring
    rw [hFm, intervalIntegral.integral_const_mul]
    simp_rw [unitCircleParam_pow_mul_star_pow (m + 1) n]
    rw [integral_exp_int_mul_I (((m + 1 : ℕ) : ℤ) - (n : ℤ))]
    split_ifs with hmn hmn_z
    · subst hmn_z
      push_cast
      ring
    · exfalso; omega
    · exfalso; omega
    · rw [mul_zero]
  simp_rw [hterm] at hsum
  cases n with
  | zero =>
    have hzero : (fun m : ℕ ↦ if m + 1 = 0 then
        ((2 * Real.pi : ℝ) : ℂ) * ((0 : ℕ) : ℂ) * diskTaylorCoeff f 0 else 0) = fun _ ↦ 0 := by
      ext m; simp
    rw [hzero] at hsum
    simpa using hsum.unique hasSum_zero
  | succ k =>
    have hite : (fun m : ℕ ↦ if m + 1 = k + 1 then
        ((2 * Real.pi : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) * diskTaylorCoeff f (k + 1) else 0) =
        fun m : ℕ ↦ if m = k then
          ((2 * Real.pi : ℝ) : ℂ) * ((k + 1 : ℕ) : ℂ) * diskTaylorCoeff f (k + 1) else 0 := by
      ext m
      simp
    rw [hite] at hsum
    exact hsum.unique (hasSum_ite_eq k _)

/-- **Parseval identity for `Complex.changMarshallPhase`**: for $f$ analytic on a neighborhood of
$\overline{\mathbb{D}}$, one has $\phi(2\pi) = 2\pi\,D(f)$. -/
theorem changMarshallPhase_two_pi {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) :
    changMarshallPhase f (2 * Real.pi) = 2 * Real.pi * dirichletIntegral f := by
  obtain ⟨R, hR1, hfR⟩ := exists_gt_one_analyticOnNhd_ball hf
  have hmem : ∀ t : ℝ, unitCircleParam t ∈ ball (0 : ℂ) R := fun t ↦ by
    rw [mem_ball_zero_iff, norm_unitCircleParam]
    exact hR1
  let g : ℝ → ℂ := fun t ↦ unitCircleParam t * deriv f (unitCircleParam t)
  have hg_cont : Continuous g :=
    continuous_unitCircleParam.mul (continuous_comp_unitCircleParam_of_analyticOnNhd hf.deriv)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.continuousOn (s := Icc 0 (2 * Real.pi)))
  set M : ℝ := max B 0
  have hM : ∀ t ∈ Ι (0 : ℝ) (2 * Real.pi), ‖g t‖ ≤ M := fun t ht ↦
    (hB t (uIcc_of_le Real.two_pi_pos.le ▸ uIoc_subset_uIcc ht)).trans (le_max_left _ _)
  let F : ℕ → ℝ → ℂ := fun n t ↦ g t * star (diskTaylorCoeff f n * unitCircleParam t ^ n)
  have hsumm_a : Summable (fun n : ℕ ↦ ‖diskTaylorCoeff f n‖) := by
    simpa only [one_pow, mul_one] using summable_norm_diskTaylorCoeff_mul_pow hfR zero_le_one hR1
  have hsum_c : HasSum (fun n : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), F n t)
      (∫ t in (0 : ℝ)..(2 * Real.pi), g t * star (f (unitCircleParam t))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ ↦ M * ‖diskTaylorCoeff f n‖) ?_ ?_ ?_ ?_ ?_
    · intro n
      have hcont : Continuous (F n) :=
        hg_cont.mul (continuous_const.mul (continuous_unitCircleParam.pow n)).star
      exact hcont.aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun t ht ↦ ?_
      dsimp only [F]
      simp only [norm_mul, norm_pow, norm_star, norm_unitCircleParam, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _)
    · exact ae_of_all _ fun _ _ ↦ hsumm_a.mul_left M
    · exact intervalIntegrable_const
    · refine ae_of_all _ fun t _ ↦ ?_
      have hstar := Complex.conjCLE.toContinuousLinearMap.hasSum
        (hasSum_diskTaylorCoeff_mul_pow hfR (hmem t))
      exact (hstar.mul_left (g t)).congr_fun fun n ↦ rfl
  have hterm_c : ∀ n : ℕ, ∫ t in (0 : ℝ)..(2 * Real.pi), F n t =
      (((2 * Real.pi) * ((n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2) : ℝ) : ℂ) := fun n ↦ by
    have hFn : F n = fun t : ℝ ↦ star (diskTaylorCoeff f n) *
        (g t * star (unitCircleParam t ^ n)) := by
      ext t
      dsimp only [F]
      rw [star_mul']
      ring
    rw [hFn, intervalIntegral.integral_const_mul,
      integral_unitCircleParam_mul_deriv_mul_star_pow hR1 hfR n]
    have hconj : star (diskTaylorCoeff f n) * diskTaylorCoeff f n =
        ((‖diskTaylorCoeff f n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    calc
      star (diskTaylorCoeff f n) * (((2 * Real.pi : ℝ) : ℂ) * (n : ℂ) * diskTaylorCoeff f n)
          = ((2 * Real.pi : ℝ) : ℂ) * (n : ℂ) *
              (star (diskTaylorCoeff f n) * diskTaylorCoeff f n) := by ring
      _ = (((2 * Real.pi) * ((n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2) : ℝ) : ℂ) := by
            rw [hconj]; push_cast; ring
  simp_rw [hterm_c] at hsum_c
  have hsum_re := Complex.reCLM.hasSum hsum_c
  have hint_re : (∫ t in (0 : ℝ)..(2 * Real.pi), g t * star (f (unitCircleParam t))).re =
      changMarshallPhase f (2 * Real.pi) := by
    have hg_int : IntervalIntegrable (fun t ↦ g t * star (f (unitCircleParam t)))
        volume 0 (2 * Real.pi) :=
      (continuous_phaseIntegrand_complex hf).intervalIntegrable 0 (2 * Real.pi)
    simpa only [changMarshallPhase_def, g, Complex.reCLM_apply] using
      (Complex.reCLM.intervalIntegral_comp_comm hg_int).symm
  have hsum_dir := (hasSum_dirichletIntegral_of_analyticOnNhd_closedBall hf).mul_left (2 * Real.pi)
  have hsum_re' : HasSum (fun n : ℕ ↦ (2 * Real.pi) * ((n : ℝ) * ‖diskTaylorCoeff f n‖ ^ 2))
      (changMarshallPhase f (2 * Real.pi)) := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re, Function.comp_def, hint_re] using hsum_re
  exact hsum_re'.unique hsum_dir

end ChangMarshallPhase

/-! ### 2. Auxiliary Planar Curve, Derivative, Length, and Signed Area -/

section ChangMarshallCurve

/-- Auxiliary planar curve
$\gamma(\theta) = \exp\bigl(\frac{1}{2}\|f(e^{i\theta})\|^2 + i\phi(\theta)\bigr)$ associated with
$f : \mathbb{C} \to \mathbb{C}$, where $\phi$ is `Complex.changMarshallPhase f`. -/
def changMarshallCurve (f : ℂ → ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (((‖f (unitCircleParam θ)‖ ^ 2 / 2 : ℝ) : ℂ) +
    Complex.I * (changMarshallPhase f θ : ℂ))

/-- Definitional expansion of `Complex.changMarshallCurve`. -/
theorem changMarshallCurve_def (f : ℂ → ℂ) (θ : ℝ) :
    changMarshallCurve f θ =
      Complex.exp (((‖f (unitCircleParam θ)‖ ^ 2 / 2 : ℝ) : ℂ) +
        Complex.I * (changMarshallPhase f θ : ℂ)) := by
  rfl

@[simp]
theorem norm_changMarshallCurve (f : ℂ → ℂ) (θ : ℝ) :
    ‖changMarshallCurve f θ‖ = Real.exp (‖f (unitCircleParam θ)‖ ^ 2 / 2) := by
  rw [changMarshallCurve_def, Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_im, sub_zero,
    add_zero]

/-- When $f$ is analytic on a neighborhood of $\overline{\mathbb{D}}$ and has normalized Dirichlet
integral $D(f) = 1$, the auxiliary curve `Complex.changMarshallCurve f` is closed on $[0, 2\pi]$. -/
theorem changMarshallCurve_closed {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) (hD : dirichletIntegral f = 1) :
    changMarshallCurve f 0 = changMarshallCurve f (2 * Real.pi) := by
  have huc : unitCircleParam (2 * Real.pi) = unitCircleParam 0 := by
    rw [unitCircleParam_def, unitCircleParam_def,
      show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [changMarshallCurve_def, changMarshallCurve_def, changMarshallPhase_zero,
    changMarshallPhase_two_pi hf, hD, mul_one, huc, Complex.ofReal_zero, mul_zero, add_zero,
    Complex.exp_add,
    show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * Real.pi * Complex.I by push_cast; ring,
    Complex.exp_two_pi_mul_I, mul_one]

private lemma hasDerivAt_norm_sq_div_two {w : ℝ → ℂ} {w' : ℂ} {θ : ℝ}
    (hw : HasDerivAt w w' θ) :
    HasDerivAt (fun t : ℝ ↦ ‖w t‖ ^ 2 / 2) ((star (w θ) * w').re) θ := by
  have hre : HasDerivAt (fun t : ℝ ↦ (w t).re) w'.re θ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hw
  have him : HasDerivAt (fun t : ℝ ↦ (w t).im) w'.im θ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hw
  have hsq : (fun t : ℝ ↦ ‖w t‖ ^ 2 / 2) =
      fun t : ℝ ↦ ((w t).re * (w t).re + (w t).im * (w t).im) / 2 := by
    ext t
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [hsq]
  refine (((hre.mul hre).add (him.mul him)).div_const 2).congr_deriv ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Pointwise derivative of `Complex.changMarshallCurve` when $f$ is analytic on a neighborhood of
$\overline{\mathbb{D}}$: writing $w(\theta) = f(e^{i\theta})$, one has
$\gamma'(\theta) = \gamma(\theta)\,\overline{w(\theta)}\,w'(\theta)$. -/
theorem hasDerivAt_changMarshallCurve {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) (θ : ℝ) :
    HasDerivAt (changMarshallCurve f)
      (changMarshallCurve f θ * star (f (unitCircleParam θ)) *
        (Complex.I * unitCircleParam θ * deriv f (unitCircleParam θ))) θ := by
  set w' : ℂ := Complex.I * unitCircleParam θ * deriv f (unitCircleParam θ)
  have hw : HasDerivAt (fun t : ℝ ↦ f (unitCircleParam t)) w' θ :=
    hasDerivAt_comp_unitCircleParam hf θ
  have hre := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_norm_sq_div_two hw)
  have him_val : (unitCircleParam θ * deriv f (unitCircleParam θ) *
      star (f (unitCircleParam θ))).re = (star (f (unitCircleParam θ)) * w').im := by
    rw [show star (f (unitCircleParam θ)) * w' =
        Complex.I * (unitCircleParam θ * deriv f (unitCircleParam θ) *
          star (f (unitCircleParam θ))) by dsimp only [w']; ring,
      Complex.I_mul_im]
  have him := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ
    ((hasDerivAt_changMarshallPhase hf θ).congr_deriv him_val)).const_mul Complex.I
  have harg : HasDerivAt
      (fun t : ℝ ↦ ((‖f (unitCircleParam t)‖ ^ 2 / 2 : ℝ) : ℂ) +
        Complex.I * (changMarshallPhase f t : ℂ))
      (star (f (unitCircleParam θ)) * w') θ := by
    refine (hre.add him).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply]
    rw [mul_comm Complex.I, Complex.re_add_im]
  have hexp := (Complex.hasDerivAt_exp
    (((‖f (unitCircleParam θ)‖ ^ 2 / 2 : ℝ) : ℂ) +
      Complex.I * (changMarshallPhase f θ : ℂ))).scomp θ harg
  refine (hexp.congr_deriv ?_)
  simp only [smul_eq_mul, ← changMarshallCurve_def]
  ring

/-- For $f$ analytic on a neighborhood of $\overline{\mathbb{D}}$, `Complex.changMarshallCurve f`
is continuously differentiable on $[0, 2\pi]$. -/
theorem contDiffOn_changMarshallCurve {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) :
    ContDiffOn ℝ 1 (changMarshallCurve f) (Icc 0 (2 * Real.pi)) := by
  have hdiff : Differentiable ℝ (changMarshallCurve f) :=
    fun θ ↦ (hasDerivAt_changMarshallCurve hf θ).differentiableAt
  have hderiv_eq : deriv (changMarshallCurve f) = fun θ : ℝ ↦
      changMarshallCurve f θ * star (f (unitCircleParam θ)) *
        (Complex.I * unitCircleParam θ * deriv f (unitCircleParam θ)) :=
    funext fun θ ↦ (hasDerivAt_changMarshallCurve hf θ).deriv
  have hcont_deriv : Continuous (deriv (changMarshallCurve f)) := by
    rw [hderiv_eq]
    exact (hdiff.continuous.mul (continuous_comp_unitCircleParam_of_analyticOnNhd hf).star).mul
      ((continuous_const.mul continuous_unitCircleParam).mul
        (continuous_comp_unitCircleParam_of_analyticOnNhd hf.deriv))
  exact (contDiff_one_iff_deriv.mpr ⟨hdiff, hcont_deriv⟩).contDiffOn

/-- Parametric length of `Complex.changMarshallCurve f` over $[0, 2\pi]$ for $f$ analytic on a
neighborhood of $\overline{\mathbb{D}}$:
$L_\gamma = 2\pi \int_{\mathbb{T}} e^{\|f(z)\|^2/2}\,\|f'(z)\|\,\|f(z)\|\,\mathrm{d}\mu(z)$. -/
theorem curveLength_changMarshallCurve {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) :
    curveLength (changMarshallCurve f) (2 * Real.pi) =
      2 * Real.pi *
        ∫ z, Real.exp (‖f z‖ ^ 2 / 2) * ‖deriv f z‖ * ‖f z‖ ∂unitCircleMeasure := by
  rw [curveLength_eq_of_hasDerivAt fun θ _ ↦ hasDerivAt_changMarshallCurve hf θ,
    integral_unitCircleMeasure_eq, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp only [norm_mul, norm_changMarshallCurve, norm_star, norm_I, norm_unitCircleParam, one_mul]
  ring

/-- Algebraic signed area of `Complex.changMarshallCurve f` over $[0, 2\pi]$ for $f$ analytic on a
neighborhood of $\overline{\mathbb{D}}$:
$\mathcal{A}_\gamma = \pi \int_{\mathbb{T}} e^{\|f(z)\|^2}\,
\mathrm{Re}\bigl(z f'(z) \overline{f(z)}\bigr)\,\mathrm{d}\mu(z)$. -/
theorem curveSignedArea_changMarshallCurve {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)) :
    curveSignedArea (changMarshallCurve f) (2 * Real.pi) =
      Real.pi *
        ∫ z, Real.exp (‖f z‖ ^ 2) * (z * deriv f z * star (f z)).re ∂unitCircleMeasure := by
  rw [curveSignedArea_eq_of_hasDerivAt fun θ _ ↦ hasDerivAt_changMarshallCurve hf θ,
    integral_unitCircleMeasure_eq, smul_eq_mul, ← mul_assoc]
  have hpi : Real.pi * (2 * Real.pi)⁻¹ = 1 / 2 := by
    field_simp [Real.pi_ne_zero]
  rw [hpi]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hprod : star (changMarshallCurve f θ) *
      (changMarshallCurve f θ * star (f (unitCircleParam θ)) *
        (Complex.I * unitCircleParam θ * deriv f (unitCircleParam θ))) =
      ((Real.exp (‖f (unitCircleParam θ)‖ ^ 2) : ℝ) : ℂ) *
        (Complex.I * (unitCircleParam θ * deriv f (unitCircleParam θ) *
          star (f (unitCircleParam θ)))) := by
    have hnorm_sq : star (changMarshallCurve f θ) * changMarshallCurve f θ =
        ((Real.exp (‖f (unitCircleParam θ)‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, norm_changMarshallCurve,
        ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    calc
      star (changMarshallCurve f θ) *
          (changMarshallCurve f θ * star (f (unitCircleParam θ)) *
            (Complex.I * unitCircleParam θ * deriv f (unitCircleParam θ)))
          = (star (changMarshallCurve f θ) * changMarshallCurve f θ) *
              (Complex.I * (unitCircleParam θ * deriv f (unitCircleParam θ) *
                star (f (unitCircleParam θ)))) := by ring
      _ = _ := by rw [hnorm_sq]
  rw [hprod, Complex.im_ofReal_mul, Complex.I_mul_im]

end ChangMarshallCurve

/-! ### 3. Geometric Unit-Circle Inequality and Monomial Benchmark -/

section GeometricInequality

/-- **Geometric unit-circle inequality via the auxiliary curve**: for every function $f$ analytic on
a neighborhood of $\overline{\mathbb{D}}$ with normalized Dirichlet integral $D(f) = 1$,
$$\int_{\mathbb{T}} e^{\|f(z)\|^2}\,\mathrm{Re}\bigl(z f'(z) \overline{f(z)}\bigr)\,\mathrm{d}\mu(z)
\le \left(\int_{\mathbb{T}} e^{\|f(z)\|^2/2}\,\|f'(z)\|\,\|f(z)\|\,\mathrm{d}\mu(z)\right)^2.$$ -/
theorem integral_exp_norm_sq_mul_re_le_sq_integral {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hD : dirichletIntegral f = 1) :
    ∫ z, Real.exp (‖f z‖ ^ 2) * (z * deriv f z * star (f z)).re ∂unitCircleMeasure ≤
      (∫ z, Real.exp (‖f z‖ ^ 2 / 2) * ‖deriv f z‖ * ‖f z‖ ∂unitCircleMeasure) ^ 2 := by
  have hiso := four_pi_mul_curveSignedArea_le_curveLength_sq Real.two_pi_pos.le
    (contDiffOn_changMarshallCurve hf) (changMarshallCurve_closed hf hD)
  rw [curveSignedArea_changMarshallCurve hf, curveLength_changMarshallCurve hf] at hiso
  have hpi_sq : 0 < 4 * Real.pi ^ 2 := by positivity
  nlinarith [hiso, hpi_sq]

/-- Normalized monomials $z \mapsto m^{-1/2} z^m$ ($m \ge 1$) have unit Dirichlet integral
$D(f) = 1$. -/
theorem dirichletIntegral_inv_sqrt_natCast_mul_pow {m : ℕ} (hm : 1 ≤ m) :
    dirichletIntegral (fun z : ℂ ↦ (1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m) = 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  rw [dirichletIntegral_const_mul_pow, norm_div, norm_one,
    Complex.norm_of_nonneg hsqrt_pos.le, div_pow, one_pow, Real.sq_sqrt hm_pos.le,
    mul_one_div_cancel hm_pos.ne']

/-- **Monomial equality benchmark**: every normalized monomial $z \mapsto m^{-1/2} z^m$ with
$1 \le m$ attains equality in `Complex.integral_exp_norm_sq_mul_re_le_sq_integral` (with both sides
equal to $\exp(1 / m)$). -/
theorem integral_exp_norm_sq_mul_re_inv_sqrt_mul_pow {m : ℕ} (hm : 1 ≤ m) :
    ∫ z, Real.exp (‖(1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m‖ ^ 2) *
        (z * deriv (fun w : ℂ ↦ (1 / Real.sqrt (m : ℝ) : ℂ) * w ^ m) z *
          star ((1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m)).re ∂unitCircleMeasure =
      (∫ z, Real.exp (‖(1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m‖ ^ 2 / 2) *
          ‖deriv (fun w : ℂ ↦ (1 / Real.sqrt (m : ℝ) : ℂ) * w ^ m) z‖ *
          ‖(1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m‖ ∂unitCircleMeasure) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hc_norm : ‖(1 / Real.sqrt (m : ℝ) : ℂ)‖ = 1 / Real.sqrt (m : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_of_nonneg hsqrt_pos.le]
  have hc_sq : ‖(1 / Real.sqrt (m : ℝ) : ℂ)‖ ^ 2 = 1 / (m : ℝ) := by
    rw [hc_norm, div_pow, one_pow, Real.sq_sqrt hm_pos.le]
  have hderiv : ∀ z : ℂ, deriv (fun w : ℂ ↦ (1 / Real.sqrt (m : ℝ) : ℂ) * w ^ m) z =
      (1 / Real.sqrt (m : ℝ) : ℂ) * ((m : ℂ) * z ^ (m - 1)) := fun z ↦ by
    rw [deriv_const_mul_field, deriv_fun_pow differentiableAt_id m, deriv_id'', mul_one]
  have hprob : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hlhs : ∫ z, Real.exp (‖(1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m‖ ^ 2) *
      (z * deriv (fun w : ℂ ↦ (1 / Real.sqrt (m : ℝ) : ℂ) * w ^ m) z *
        star ((1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m)).re ∂unitCircleMeasure =
      Real.exp (1 / (m : ℝ)) := by
    have hae : ∀ᵐ z ∂unitCircleMeasure,
        Real.exp (‖(1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m‖ ^ 2) *
          (z * deriv (fun w : ℂ ↦ (1 / Real.sqrt (m : ℝ) : ℂ) * w ^ m) z *
            star ((1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m)).re =
        Real.exp (1 / (m : ℝ)) := by
      refine ae_norm_eq_one_unitCircleMeasure.mono fun z hz ↦ ?_
      have hpow_m : z * z ^ (m - 1) = z ^ m := by
        conv_rhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      have hzm_conj : z ^ m * star (z ^ m) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', norm_pow, hz, one_pow, Complex.ofReal_one,
          one_pow]
      have hc_conj : (1 / Real.sqrt (m : ℝ) : ℂ) * star (1 / Real.sqrt (m : ℝ) : ℂ) =
          ((1 / (m : ℝ) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hc_sq]
      have hprod : z * deriv (fun w : ℂ ↦ (1 / Real.sqrt (m : ℝ) : ℂ) * w ^ m) z *
          star ((1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m) = 1 := by
        rw [hderiv z, star_mul']
        calc
          z * ((1 / Real.sqrt (m : ℝ) : ℂ) * ((m : ℂ) * z ^ (m - 1))) *
              (star (1 / Real.sqrt (m : ℝ) : ℂ) * star (z ^ m))
              = (m : ℂ) * ((1 / Real.sqrt (m : ℝ) : ℂ) * star (1 / Real.sqrt (m : ℝ) : ℂ)) *
                  ((z * z ^ (m - 1)) * star (z ^ m)) := by ring
          _ = (m : ℂ) * ((1 / (m : ℝ) : ℝ) : ℂ) * 1 := by rw [hc_conj, hpow_m, hzm_conj]
          _ = (((m : ℝ) * (1 / (m : ℝ)) : ℝ) : ℂ) := by push_cast; ring
          _ = 1 := by rw [mul_one_div_cancel hm_pos.ne', Complex.ofReal_one]
      rw [hprod, Complex.one_re, mul_one, norm_mul, norm_pow, hz, one_pow, mul_one, hc_sq]
    rw [integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul, Measure.real,
      hprob.measure_univ, ENNReal.toReal_one, one_mul]
  have hrhs : ∫ z, Real.exp (‖(1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m‖ ^ 2 / 2) *
      ‖deriv (fun w : ℂ ↦ (1 / Real.sqrt (m : ℝ) : ℂ) * w ^ m) z‖ *
      ‖(1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m‖ ∂unitCircleMeasure =
      Real.exp ((1 / (m : ℝ)) / 2) := by
    have hae : ∀ᵐ z ∂unitCircleMeasure,
        Real.exp (‖(1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m‖ ^ 2 / 2) *
          ‖deriv (fun w : ℂ ↦ (1 / Real.sqrt (m : ℝ) : ℂ) * w ^ m) z‖ *
          ‖(1 / Real.sqrt (m : ℝ) : ℂ) * z ^ m‖ =
        Real.exp ((1 / (m : ℝ)) / 2) := by
      refine ae_norm_eq_one_unitCircleMeasure.mono fun z hz ↦ ?_
      rw [hderiv z, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow, hz,
        one_pow, one_pow, mul_one, mul_one, hc_norm]
      have hm_cancel : 1 / Real.sqrt (m : ℝ) * (m : ℝ) * (1 / Real.sqrt (m : ℝ)) = 1 := by
        calc
          1 / Real.sqrt (m : ℝ) * (m : ℝ) * (1 / Real.sqrt (m : ℝ))
              = (m : ℝ) / (Real.sqrt (m : ℝ) ^ 2) := by ring
          _ = 1 := by rw [Real.sq_sqrt hm_pos.le, div_self hm_pos.ne']
      rw [mul_assoc, hm_cancel, mul_one, div_pow, one_pow, Real.sq_sqrt hm_pos.le]
    rw [integral_congr_ae hae, MeasureTheory.integral_const, smul_eq_mul, Measure.real,
      hprob.measure_univ, ENNReal.toReal_one, one_mul]
  rw [hlhs, hrhs, ← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

end GeometricInequality

end Complex
