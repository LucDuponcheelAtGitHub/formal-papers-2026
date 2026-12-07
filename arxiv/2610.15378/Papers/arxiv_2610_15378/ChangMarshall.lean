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

public import Papers.arxiv_2610_15378.RadialMonotonicity

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The Sharp Chang--Marshall Inequality and Andreev--Matheson Extremizers (`arXiv:2610.15378v2`)

Establishes the sharp Chang--Marshall inequality with vanishing-order refinement, its complete
monomial equality characterization, the sharp constant $e$ in the classical Chang--Marshall
inequality, and the resolution of the Andreev--Matheson global maximization problem on the unit
disk `Metric.ball (0 : ℂ) 1`, formalizing Rupert L. Frank and Paata Ivanisvili, *The sharp
constant in the Chang--Marshall inequality* (`arXiv:2610.15378v2`).

## Main declarations

* **Unit-Dirichlet-energy Fatou pass**:
  `Complex.ae_tendsto_normalizedRadialDilation_nhdsLT_one`,
  `Complex.changMarshallLIntegral_le_normalizedRadialDilation_of_dirichletEnergy_eq_one`,
  `Complex.changMarshallLIntegral_le_exp_of_dirichletEnergy_eq_one`,
  `Complex.changMarshallFunctional_le_normalizedRadialDilation_of_dirichletEnergy_eq_one`,
  `Complex.isBoundedUnder_le_changMarshallFunctional_normalizedRadialDilation`,
  `Complex.isBoundedUnder_ge_changMarshallFunctional_normalizedRadialDilation`,
  `Complex.isCoboundedUnder_le_changMarshallFunctional_normalizedRadialDilation`,
  `Complex.isCoboundedUnder_ge_changMarshallFunctional_normalizedRadialDilation`,
  `Complex.changMarshallFunctional_le_liminf_of_dirichletEnergy_eq_one`,
  `Complex.liminf_changMarshallFunctional_normalizedRadialDilation_le`,
  `Complex.changMarshallFunctional_le_exp_of_dirichletEnergy_eq_one`.
* **Scaling, concave-power bound, and vanishing-order Chang--Marshall inequality**:
  `Complex.changMarshallFunctional_le_rpow_div_sqrt_dirichletIntegral`,
  `Complex.integrable_exp_norm_radialBoundaryValue_sq_of_analyticOrderAt`,
  `Complex.changMarshallLIntegral_le_exp_dirichletIntegral_div`,
  `Complex.changMarshallFunctional_le_exp_dirichletIntegral_div`,
  `Complex.changMarshallFunctional_le_exp_div_analyticOrderNatAt`,
  `Complex.changMarshallFunctional_eq_exp_dirichletIntegral_div_iff`.
* **Sharp Chang--Marshall inequality and Andreev--Matheson problem**:
  `Complex.integrable_exp_norm_radialBoundaryValue_sq`,
  `Complex.changMarshallLIntegral_le_exp_one`,
  `Complex.changMarshallFunctional_le_exp_one`,
  `Complex.changMarshallFunctional_eq_exp_one_iff`,
  `Complex.changMarshallAdmissibleSet`, `Complex.isGreatest_changMarshallFunctional`,
  `Complex.sSup_changMarshallFunctional_eq_exp_one`,
  `Complex.mem_changMarshallAdmissibleSet_and_eq_sSup_iff`,
  `Complex.integrable_exp_mul_norm_radialBoundaryValue_sq`,
  `Complex.bddAbove_image_exp_mul_norm_radialBoundaryValue_sq`.
* **Concrete intended-domain non-vacuity witnesses**:
  `Complex.monomial_witness_changMarshall_eq`,
  `Complex.analyticOnNhd_sq_div_ten_mul_one_sub_half`,
  `Complex.analyticOrderAt_sq_div_ten_mul_one_sub_half`,
  `Complex.dirichletEnergy_sq_div_ten_mul_one_sub_half_le_one`,
  `Complex.infinite_diskTaylorCoeff_sq_div_ten_mul_one_sub_half`,
  `Complex.changMarshallFunctional_sq_div_ten_mul_one_sub_half_lt`.

## Source correspondence

* `main__CM_.tex` (`arXiv:2610.15378v2`):
  - Section 4 (`\label{sec:bound}`, `\eqref{eq:fatou}`, lines 366--370):
    `Complex.ae_tendsto_normalizedRadialDilation_nhdsLT_one`,
    `Complex.changMarshallLIntegral_le_normalizedRadialDilation_of_dirichletEnergy_eq_one`,
    `Complex.changMarshallFunctional_le_liminf_of_dirichletEnergy_eq_one`,
    `Complex.liminf_changMarshallFunctional_normalizedRadialDilation_le`,
    `Complex.changMarshallFunctional_le_exp_of_dirichletEnergy_eq_one`.
  - Section 4 (`\eqref{eq:jensen}`, lines 372--377):
    `Complex.changMarshallFunctional_le_rpow_div_sqrt_dirichletIntegral`.
  - Section 1 & Section 4 (`\label{thm:main}`, `\eqref{eq:main}`, lines 65--71 and 378--383):
    `Complex.integrable_exp_norm_radialBoundaryValue_sq_of_analyticOrderAt`,
    `Complex.changMarshallLIntegral_le_exp_dirichletIntegral_div`,
    `Complex.changMarshallFunctional_le_exp_dirichletIntegral_div`,
    `Complex.changMarshallFunctional_eq_exp_dirichletIntegral_div_iff`.
  - Section 1 (`\label{cor:sharp}`, `\eqref{eq:sharp}`, lines 75--84):
    `Complex.integrable_exp_norm_radialBoundaryValue_sq`,
    `Complex.changMarshallLIntegral_le_exp_one`,
    `Complex.changMarshallFunctional_le_exp_one`,
    `Complex.changMarshallFunctional_eq_exp_one_iff`.
  - Section 1 (`\eqref{eq:supremum}` and Andreev--Matheson problem, lines 89--101):
    `Complex.changMarshallAdmissibleSet`, `Complex.isGreatest_changMarshallFunctional`,
    `Complex.sSup_changMarshallFunctional_eq_exp_one`,
    `Complex.mem_changMarshallAdmissibleSet_and_eq_sSup_iff`,
    `Complex.bddAbove_image_exp_mul_norm_radialBoundaryValue_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

/-! ### 1. Unit-Dirichlet-Energy Case via Fatou's Lemma -/

section UnitDirichletEnergy

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_mem_Ioo (n : ℕ) : radialSeq n ∈ Ioo (0 : ℝ) 1 := by
  dsimp [radialSeq]
  have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor <;> linarith [one_div_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ) + 2),
    one_div_le_one_div_of_le zero_lt_two h2]

private lemma tendsto_radialSeq_nhdsLT_one : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (radialSeq_mem_Ioo n).2⟩
  have hdiv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
  rw [sub_zero] at hsub
  exact hsub.congr fun _ ↦ rfl

private lemma changMarshallFunctional_nonneg (f : ℂ → ℂ) : 0 ≤ changMarshallFunctional f := by
  rw [changMarshallFunctional_eq_integral_unitCircleMeasure]
  exact integral_nonneg fun _ ↦ (Real.exp_pos _).le

private lemma changMarshallLIntegral_eq_ofReal_of_integrable {f : ℂ → ℂ}
    (hint : Integrable (fun z ↦ Real.exp (‖radialBoundaryValue f z‖ ^ 2)) unitCircleMeasure) :
    changMarshallLIntegral f = ENNReal.ofReal (changMarshallFunctional f) := by
  rw [changMarshallLIntegral_def, changMarshallFunctional_eq_integral_unitCircleMeasure]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm

private lemma integrable_and_lintegral_exp_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun z ↦ Real.exp (‖normalizedRadialDilation f s z‖ ^ 2)) unitCircleMeasure ∧
      ∫⁻ z, ENNReal.ofReal (Real.exp (‖normalizedRadialDilation f s z‖ ^ 2)) ∂unitCircleMeasure =
        ENNReal.ofReal (changMarshallFunctional (normalizedRadialDilation f s)) ∧
      1 ≤ changMarshallFunctional (normalizedRadialDilation f s) := by
  have han := analyticOnNhd_normalizedRadialDilation hf hs
  have hcont :
      Continuous (fun θ : ℝ ↦ Real.exp (‖normalizedRadialDilation f s (unitCircleParam θ)‖ ^ 2)) :=
    Real.continuous_exp.comp
      (((han.continuousOn.comp_continuous continuous_unitCircleParam fun θ ↦
          sphere_subset_closedBall (unitCircleParam_mem_unitCircleSet θ)).norm).pow 2)
  have hint :
      Integrable (fun z ↦ Real.exp (‖normalizedRadialDilation f s z‖ ^ 2)) unitCircleMeasure :=
    integrable_unitCircleMeasure_iff.mpr hcont.integrableOn_Ioc
  have hae_eq : ∀ᵐ z ∂unitCircleMeasure, Real.exp (‖normalizedRadialDilation f s z‖ ^ 2) =
      Real.exp (‖radialBoundaryValue (normalizedRadialDilation f s) z‖ ^ 2) := by
    filter_upwards [ae_mem_unitCircleSet] with z hz
    rw [radialBoundaryValue_eq_of_continuousOn_closedBall han.continuousOn
      (mem_sphere_zero_iff_norm.mpr (mem_unitCircleSet_iff.mp hz))]
  have hint_eq : ∫ z, Real.exp (‖normalizedRadialDilation f s z‖ ^ 2) ∂unitCircleMeasure =
      changMarshallFunctional (normalizedRadialDilation f s) :=
    (integral_congr_ae hae_eq).trans (changMarshallFunctional_eq_integral_unitCircleMeasure _).symm
  have hlint :
      ∫⁻ z, ENNReal.ofReal (Real.exp (‖normalizedRadialDilation f s z‖ ^ 2)) ∂unitCircleMeasure =
        ENNReal.ofReal (changMarshallFunctional (normalizedRadialDilation f s)) := by
    rw [← hint_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
  have := isProbabilityMeasure_unitCircleMeasure
  have hge1 : 1 ≤ changMarshallFunctional (normalizedRadialDilation f s) := by
    rw [← hint_eq, ← show ∫ _z : ℂ, (1 : ℝ) ∂unitCircleMeasure = 1 by simp]
    exact integral_mono (integrable_const 1) hint fun _ ↦ Real.one_le_exp (sq_nonneg _)
  exact ⟨hint, hlint, hge1⟩

/-- Almost-everywhere radial convergence $g_r(z) \to f^*(z)$ on the unit circle as $r \to 1^-$ when
$f$ is analytic on `Metric.ball (0 : ℂ) 1` with $\mathrm{dirichletEnergy}(f) = 1$. -/
theorem ae_tendsto_normalizedRadialDilation_nhdsLT_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)) (hD : dirichletEnergy f = 1) :
    ∀ᵐ z ∂unitCircleMeasure,
      Tendsto (fun r : ℝ ↦ normalizedRadialDilation f r z) (𝓝[<] (1 : ℝ))
        (𝓝 (radialBoundaryValue f z)) := by
  obtain ⟨hfin, hI⟩ := (dirichletEnergy_eq_one_iff hf).mp hD
  have hden_lim : Tendsto
      (fun r : ℝ ↦ ((Real.sqrt (dirichletIntegral (fun w ↦ f ((r : ℂ) * w))) : ℝ) : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h1 := ((Complex.continuous_ofReal.comp Real.continuous_sqrt).tendsto 1).comp
      (hI ▸ tendsto_dirichletIntegral_comp_mul hf hfin)
    rw [Function.comp_apply, Real.sqrt_one, Complex.ofReal_one] at h1
    exact h1.congr fun _ ↦ rfl
  filter_upwards [ae_tendsto_radialBoundaryValue hf hfin] with z hz
  have hdiv := hz.div hden_lim one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun r ↦ (normalizedRadialDilation_def f r z).symm

/-- Fatou upper bound in extended nonnegative reals when $\mathrm{dirichletEnergy}(f) = 1$:
$\mathrm{changMarshallLIntegral}(f) \le \mathrm{ENNReal.ofReal}(J(g_r))$ for all $r \in (0, 1)$. -/
theorem changMarshallLIntegral_le_normalizedRadialDilation_of_dirichletEnergy_eq_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hD : dirichletEnergy f = 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    changMarshallLIntegral f ≤
      ENNReal.ofReal (changMarshallFunctional (normalizedRadialDilation f r)) := by
  let F : ℕ → ℂ → ℝ≥0∞ := fun n z ↦
    ENNReal.ofReal (Real.exp (‖normalizedRadialDilation f (radialSeq n) z‖ ^ 2))
  have hF_meas : ∀ n : ℕ, AEMeasurable (F n) unitCircleMeasure := fun n ↦
    have hint_n :=
      (integrable_and_lintegral_exp_normalizedRadialDilation hf (radialSeq_mem_Ioo n)).1
    ENNReal.measurable_ofReal.comp_aemeasurable hint_n.aemeasurable
  have hae_liminf : ∀ᵐ z ∂unitCircleMeasure,
      ENNReal.ofReal (Real.exp (‖radialBoundaryValue f z‖ ^ 2)) =
        Filter.liminf (fun n : ℕ ↦ F n z) atTop := by
    have hcont : Continuous (fun w : ℂ ↦ ENNReal.ofReal (Real.exp (‖w‖ ^ 2))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_norm.pow 2))
    filter_upwards [ae_tendsto_normalizedRadialDilation_nhdsLT_one hf hD] with z hz
    exact ((hcont.tendsto (radialBoundaryValue f z)).comp
      (hz.comp tendsto_radialSeq_nhdsLT_one)).liminf_eq.symm
  have hfatou : changMarshallLIntegral f ≤
      Filter.liminf (fun n : ℕ ↦ ∫⁻ z, F n z ∂unitCircleMeasure) atTop := by
    rw [changMarshallLIntegral_def, lintegral_congr_ae hae_liminf]
    exact lintegral_liminf_le' hF_meas
  have hant := antitoneOn_changMarshallFunctional_normalizedRadialDilation hf hne hf0
  have hev_le : ∀ᶠ n : ℕ in atTop, ∫⁻ z, F n z ∂unitCircleMeasure ≤
      ENNReal.ofReal (changMarshallFunctional (normalizedRadialDilation f r)) := by
    filter_upwards [tendsto_radialSeq_nhdsLT_one.eventually (Ioo_mem_nhdsLT hr.2)] with n hn
    rw [(integrable_and_lintegral_exp_normalizedRadialDilation hf (radialSeq_mem_Ioo n)).2.1]
    exact ENNReal.ofReal_le_ofReal (hant hr (radialSeq_mem_Ioo n) hn.1.le)
  exact hfatou.trans ((Filter.liminf_le_liminf hev_le).trans_eq tendsto_const_nhds.liminf_eq)

/-- Extended-real Chang--Marshall bound when $\mathrm{dirichletEnergy}(f) = 1$:
$\mathrm{changMarshallLIntegral}(f) \le \mathrm{ENNReal.ofReal}(\exp(1 / m))$ with
$m = \mathrm{analyticOrderNatAt}(f, 0)$. -/
theorem changMarshallLIntegral_le_exp_of_dirichletEnergy_eq_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hD : dirichletEnergy f = 1) :
    changMarshallLIntegral f ≤
      ENNReal.ofReal (Real.exp (1 / (analyticOrderNatAt f 0 : ℝ))) := by
  have hr : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  exact (changMarshallLIntegral_le_normalizedRadialDilation_of_dirichletEnergy_eq_one
    hf hne hf0 hD hr).trans
    (ENNReal.ofReal_le_ofReal (changMarshallFunctional_normalizedRadialDilation_le hf hne hf0 hr))

/-- Real Chang--Marshall bound by normalized radial dilations when
$\mathrm{dirichletEnergy}(f) = 1$: $J(f) \le J(g_r)$ for every $r \in (0, 1)$. -/
theorem changMarshallFunctional_le_normalizedRadialDilation_of_dirichletEnergy_eq_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hD : dirichletEnergy f = 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    changMarshallFunctional f ≤ changMarshallFunctional (normalizedRadialDilation f r) := by
  have hfin_J : changMarshallLIntegral f ≠ ⊤ :=
    (lt_of_le_of_lt (changMarshallLIntegral_le_exp_of_dirichletEnergy_eq_one hf hne hf0 hD)
      ENNReal.ofReal_lt_top).ne
  have hof := (integrableOn_and_ofReal_changMarshallFunctional_eq
    (aestronglyMeasurable_radialBoundaryValue hf (hD ▸ ENNReal.one_ne_top)) hfin_J).2.2.1
  have hle := changMarshallLIntegral_le_normalizedRadialDilation_of_dirichletEnergy_eq_one
    hf hne hf0 hD hr
  rw [← hof] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (changMarshallFunctional_nonneg _)).mp hle

/-- Filter upper-boundedness of $r \mapsto J(g_r)$ along $\mathcal{N}_{<}(1)$. -/
theorem isBoundedUnder_le_changMarshallFunctional_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0) :
    IsBoundedUnder (· ≤ ·) (𝓝[<] (1 : ℝ))
      (fun r : ℝ ↦ changMarshallFunctional (normalizedRadialDilation f r)) := by
  refine ⟨Real.exp (1 / (analyticOrderNatAt f 0 : ℝ)), eventually_map.mpr ?_⟩
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact changMarshallFunctional_normalizedRadialDilation_le hf hne hf0 hr

/-- Filter lower-boundedness of $r \mapsto J(g_r)$ along $\mathcal{N}_{<}(1)$. -/
theorem isBoundedUnder_ge_changMarshallFunctional_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)) :
    IsBoundedUnder (· ≥ ·) (𝓝[<] (1 : ℝ))
      (fun r : ℝ ↦ changMarshallFunctional (normalizedRadialDilation f r)) := by
  refine ⟨1, eventually_map.mpr ?_⟩
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (integrable_and_lintegral_exp_normalizedRadialDilation hf hr).2.2

/-- Filter coboundedness of $r \mapsto J(g_r)$ for `(· ≤ ·)` along $\mathcal{N}_{<}(1)$. -/
theorem isCoboundedUnder_le_changMarshallFunctional_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)) :
    IsCoboundedUnder (· ≤ ·) (𝓝[<] (1 : ℝ))
      (fun r : ℝ ↦ changMarshallFunctional (normalizedRadialDilation f r)) :=
  (isBoundedUnder_ge_changMarshallFunctional_normalizedRadialDilation hf).isCoboundedUnder_le

/-- Filter coboundedness of $r \mapsto J(g_r)$ for `(· ≥ ·)` along $\mathcal{N}_{<}(1)$. -/
theorem isCoboundedUnder_ge_changMarshallFunctional_normalizedRadialDilation {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0) :
    IsCoboundedUnder (· ≥ ·) (𝓝[<] (1 : ℝ))
      (fun r : ℝ ↦ changMarshallFunctional (normalizedRadialDilation f r)) :=
  (isBoundedUnder_le_changMarshallFunctional_normalizedRadialDilation
    hf hne hf0).isCoboundedUnder_ge

/-- Fatou lower-semicontinuity $J(f) \le \liminf_{r \uparrow 1} J(g_r)$ when
$\mathrm{dirichletEnergy}(f) = 1$. -/
theorem changMarshallFunctional_le_liminf_of_dirichletEnergy_eq_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hD : dirichletEnergy f = 1) :
    changMarshallFunctional f ≤
      Filter.liminf (fun r : ℝ ↦ changMarshallFunctional (normalizedRadialDilation f r))
        (𝓝[<] (1 : ℝ)) := by
  refine le_liminf_of_le
    (isCoboundedUnder_ge_changMarshallFunctional_normalizedRadialDilation hf hne hf0) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact changMarshallFunctional_le_normalizedRadialDilation_of_dirichletEnergy_eq_one
    hf hne hf0 hD hr

/-- Boundary radial lower-limit bound $\liminf_{r \uparrow 1} J(g_r) \le \exp(1 / m)$, where
$m = \mathrm{analyticOrderNatAt}(f, 0)$. -/
theorem liminf_changMarshallFunctional_normalizedRadialDilation_le {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0) :
    Filter.liminf (fun r : ℝ ↦ changMarshallFunctional (normalizedRadialDilation f r))
        (𝓝[<] (1 : ℝ)) ≤
      Real.exp (1 / (analyticOrderNatAt f 0 : ℝ)) := by
  refine liminf_le_of_le
    (isBoundedUnder_ge_changMarshallFunctional_normalizedRadialDilation hf) fun b hb ↦ ?_
  obtain ⟨r, hbr, hr_mem⟩ := (hb.and (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact hbr.trans (changMarshallFunctional_normalizedRadialDilation_le hf hne hf0 hr_mem)

/-- Sharp Chang--Marshall inequality for unit normalized Dirichlet energy: $J(f) \le \exp(1 / m)$
where $m = \mathrm{analyticOrderNatAt}(f, 0)$. -/
theorem changMarshallFunctional_le_exp_of_dirichletEnergy_eq_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hD : dirichletEnergy f = 1) :
    changMarshallFunctional f ≤ Real.exp (1 / (analyticOrderNatAt f 0 : ℝ)) :=
  (changMarshallFunctional_le_liminf_of_dirichletEnergy_eq_one hf hne hf0 hD).trans
    (liminf_changMarshallFunctional_normalizedRadialDilation_le hf hne hf0)

private lemma eq_const_mul_pow_of_changMarshallFunctional_eq_of_dirichletEnergy_eq_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (hD : dirichletEnergy f = 1)
    (heq : changMarshallFunctional f = Real.exp (1 / (analyticOrderNatAt f 0 : ℝ))) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = c * z ^ analyticOrderNatAt f 0 := by
  have hr₀ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hge := changMarshallFunctional_le_normalizedRadialDilation_of_dirichletEnergy_eq_one
    hf hne hf0 hD hr₀
  rw [heq] at hge
  exact eq_const_mul_pow_of_changMarshallFunctional_normalizedRadialDilation_eq hf hne hf0 hr₀
    (le_antisymm (changMarshallFunctional_normalizedRadialDilation_le hf hne hf0 hr₀) hge)

end UnitDirichletEnergy

/-! ### 2. Scaling, Concave-Power Bound, and Vanishing-Order Chang--Marshall Theorem -/

section VanishingOrderChangMarshall

private lemma integral_rpow_le_rpow_integral {μ : Measure ℂ} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Ioc (0 : ℝ) 1) {g : ℂ → ℝ}
    (hg_nn : ∀ᵐ z ∂μ, 0 ≤ g z) (hI_pos : 0 < ∫ z, g z ∂μ)
    (hg_int : Integrable g μ) (hgp_int : Integrable (fun z ↦ g z ^ p) μ) :
    ∫ z, g z ^ p ∂μ ≤ (∫ z, g z ∂μ) ^ p := by
  let I : ℝ := ∫ z, g z ∂μ
  have hae_le : ∀ᵐ z ∂μ, g z ^ p / I ^ p ≤ p * (g z / I) + (1 - p) := by
    filter_upwards [hg_nn] with z hz
    have hgm := Real.geom_mean_le_arith_mean2_weighted hp.1.le (sub_nonneg.mpr hp.2)
      (div_nonneg hz hI_pos.le) zero_le_one (add_sub_cancel p 1)
    rwa [Real.one_rpow, mul_one, mul_one, Real.div_rpow hz hI_pos.le p] at hgm
  have hint_rhs : Integrable (fun z ↦ p * (g z / I) + (1 - p)) μ :=
    ((hg_int.div_const I).const_mul p).add (integrable_const (1 - p))
  have hmono := integral_mono_ae (hgp_int.div_const (I ^ p)) hint_rhs hae_le
  have hrhs_eq : ∫ z, (p * (g z / I) + (1 - p)) ∂μ = 1 := by
    rw [integral_add ((hg_int.div_const I).const_mul p) (integrable_const (1 - p)),
      integral_const_mul, integral_div, integral_const, smul_eq_mul,
      show μ.real univ = 1 by simp, one_mul]
    change p * (I / I) + (1 - p) = 1
    rw [div_self hI_pos.ne', mul_one, add_sub_cancel]
  rw [integral_div, hrhs_eq] at hmono
  exact (div_le_one (Real.rpow_pos_of_pos hI_pos p)).mp hmono

private lemma ae_radialBoundaryValue_div_const {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hD : dirichletEnergy f ≠ ⊤) (c : ℂ) :
    ∀ᵐ z ∂unitCircleMeasure,
      radialBoundaryValue (fun w ↦ f w / c) z = radialBoundaryValue f z / c := by
  filter_upwards [ae_tendsto_radialBoundaryValue hf hD] with z hz
  exact (hz.div_const c).limUnder_eq

private lemma normalized_div_sqrt_props {f : ℂ → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1)) (hord : analyticOrderAt f 0 = (m : ℕ∞))
    (hD : dirichletEnergy f ≤ 1) :
    let f_tilde : ℂ → ℂ := fun z ↦ f z / ((Real.sqrt (dirichletIntegral f) : ℝ) : ℂ)
    0 < dirichletIntegral f ∧ dirichletIntegral f ≤ 1 ∧
      AnalyticOnNhd ℂ f_tilde (ball (0 : ℂ) 1) ∧ ¬ Set.EqOn f_tilde 0 (ball (0 : ℂ) 1) ∧
      f_tilde 0 = 0 ∧ analyticOrderNatAt f_tilde 0 = m ∧ dirichletEnergy f_tilde = 1 ∧
      Integrable (fun z ↦ Real.exp (‖radialBoundaryValue f_tilde z‖ ^ 2)) unitCircleMeasure ∧
      1 ≤ changMarshallFunctional f_tilde ∧
      changMarshallFunctional f_tilde ≤ Real.exp (1 / (m : ℝ)) ∧
      ∀ᵐ z ∂unitCircleMeasure,
        ‖radialBoundaryValue f_tilde z‖ ^ 2 =
          ‖radialBoundaryValue f z‖ ^ 2 / dirichletIntegral f := by
  have hfin : dirichletEnergy f ≠ ⊤ := (lt_of_le_of_lt hD ENNReal.one_lt_top).ne
  have hD_pos : 0 < dirichletIntegral f :=
    dirichletIntegral_pos_of_analyticOrderAt_eq hf hfin hm hord
  have hD_le : dirichletIntegral f ≤ 1 := dirichletIntegral_le_one_of_dirichletEnergy_le_one hf hD
  let s : ℝ := Real.sqrt (dirichletIntegral f)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
  have hs_ne : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  let f_tilde : ℂ → ℂ := fun z ↦ f z / ((s : ℝ) : ℂ)
  have hft_eq : f_tilde = fun z ↦ ((s : ℝ) : ℂ)⁻¹ * f z := by
    ext z; dsimp [f_tilde]; rw [div_eq_inv_mul]
  have hft_an : AnalyticOnNhd ℂ f_tilde (ball (0 : ℂ) 1) := hft_eq ▸ analyticOnNhd_const.mul hf
  have hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1) := not_eqOn_zero_of_analyticOrderAt_eq_natCast hord
  have hft_ne : ¬ Set.EqOn f_tilde 0 (ball (0 : ℂ) 1) := fun hz0 ↦
    hne fun z hz ↦ (div_eq_zero_iff.mp (hz0 hz)).resolve_right hs_ne
  have hf0 : f 0 = 0 := by
    simpa only [diskTaylorCoeff_zero] using
      diskTaylorCoeff_eq_zero_of_lt_analyticOrderAt hf hord (Nat.pos_of_ne_zero (by omega))
  have hft0 : f_tilde 0 = 0 := by dsimp [f_tilde]; rw [hf0, zero_div]
  obtain ⟨g, hg_an, hg_ne, hfg⟩ := (hf 0 (mem_ball_self zero_lt_one)).analyticOrderAt_eq_natCast.mp
    hord
  have hord_ft : analyticOrderAt f_tilde 0 = (m : ℕ∞) := by
    refine (hft_an 0 (mem_ball_self zero_lt_one)).analyticOrderAt_eq_natCast.mpr
      ⟨fun z ↦ ((s : ℝ) : ℂ)⁻¹ * g z, analyticAt_const.mul hg_an,
        mul_ne_zero (inv_ne_zero hs_ne) hg_ne, ?_⟩
    filter_upwards [hfg] with z hz
    dsimp [f_tilde]; rw [hz, div_eq_inv_mul]; ring
  have hft_ord : analyticOrderNatAt f_tilde 0 = m :=
    ENat.natCast_inj.mp
      ((Nat.cast_analyticOrderNatAt (hord_ft ▸ ENat.natCast_ne_top m)).trans hord_ft)
  have hft_D : dirichletEnergy f_tilde = 1 := by
    rw [hft_eq, dirichletEnergy_const_mul, ← ofReal_dirichletIntegral_eq hf hfin,
      ← ENNReal.ofReal_mul (sq_nonneg _), norm_inv, Complex.norm_of_nonneg hs_pos.le,
      inv_pow, Real.sq_sqrt hD_pos.le, inv_mul_cancel₀ hD_pos.ne', ENNReal.ofReal_one]
  have hft_finJ : changMarshallLIntegral f_tilde ≠ ⊤ :=
    (lt_of_le_of_lt
      (changMarshallLIntegral_le_exp_of_dirichletEnergy_eq_one hft_an hft_ne hft0 hft_D)
      ENNReal.ofReal_lt_top).ne
  obtain ⟨hft_int, _, _, hft_ge1⟩ := integrableOn_and_ofReal_changMarshallFunctional_eq
    (aestronglyMeasurable_radialBoundaryValue hft_an (hft_D ▸ ENNReal.one_ne_top)) hft_finJ
  have hft_le : changMarshallFunctional f_tilde ≤ Real.exp (1 / (m : ℝ)) := by
    simpa only [hft_ord] using
      changMarshallFunctional_le_exp_of_dirichletEnergy_eq_one hft_an hft_ne hft0 hft_D
  have hae_norm : ∀ᵐ z ∂unitCircleMeasure,
      ‖radialBoundaryValue f_tilde z‖ ^ 2 =
        ‖radialBoundaryValue f z‖ ^ 2 / dirichletIntegral f := by
    filter_upwards [ae_radialBoundaryValue_div_const hf hfin ((s : ℝ) : ℂ)] with z hz
    change ‖radialBoundaryValue (fun w ↦ f w / ((s : ℝ) : ℂ)) z‖ ^ 2 = _
    rw [hz, norm_div, Complex.norm_of_nonneg hs_pos.le, div_pow, Real.sq_sqrt hD_pos.le]
  exact ⟨hD_pos, hD_le, hft_an, hft_ne, hft0, hft_ord, hft_D, hft_int, hft_ge1, hft_le, hae_norm⟩

/-- **Exponential boundary integrability under vanishing-order normalization**: if $f$ is analytic
on `Metric.ball (0 : ℂ) 1`, vanishes to order $m \ge 1$ at the origin, and satisfies
$\mathrm{dirichletEnergy}(f) \le 1$, then $z \mapsto \exp(\|f^*(z)\|^2)$ is integrable against
`Complex.unitCircleMeasure`. -/
theorem integrable_exp_norm_radialBoundaryValue_sq_of_analyticOrderAt {f : ℂ → ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hord : analyticOrderAt f 0 = (m : ℕ∞)) (hD : dirichletEnergy f ≤ 1) :
    Integrable (fun z ↦ Real.exp (‖radialBoundaryValue f z‖ ^ 2)) unitCircleMeasure := by
  have hfin : dirichletEnergy f ≠ ⊤ := (lt_of_le_of_lt hD ENNReal.one_lt_top).ne
  obtain ⟨hD_pos, hD_le, _, _, _, _, _, hft_int, _, _, hae_norm⟩ :=
    normalized_div_sqrt_props hm hf hord hD
  refine hft_int.mono'
    ((Real.continuous_exp.comp (continuous_pow 2)).comp_aestronglyMeasurable
      (aestronglyMeasurable_radialBoundaryValue hf hfin).norm) ?_
  filter_upwards [hae_norm] with z hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (hz ▸ le_div_self (sq_nonneg _) hD_pos hD_le)

/-- **Concave-power scaling inequality for the Chang--Marshall functional**: if $f$ is analytic on
`Metric.ball (0 : ℂ) 1`, vanishes to order $m \ge 1$ at the origin, and satisfies
$\mathrm{dirichletEnergy}(f) \le 1$, then $J(f) \le J(f / \sqrt{D(f)})^{D(f)}$. -/
theorem changMarshallFunctional_le_rpow_div_sqrt_dirichletIntegral {f : ℂ → ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hord : analyticOrderAt f 0 = (m : ℕ∞)) (hD : dirichletEnergy f ≤ 1) :
    changMarshallFunctional f ≤
      changMarshallFunctional
        (fun z ↦ f z / ((Real.sqrt (dirichletIntegral f) : ℝ) : ℂ)) ^ dirichletIntegral f := by
  obtain ⟨hD_pos, hD_le, _, _, _, _, _, hft_int, hft_ge1, _, hae_norm⟩ :=
    normalized_div_sqrt_props hm hf hord hD
  let f_tilde : ℂ → ℂ := fun z ↦ f z / ((Real.sqrt (dirichletIntegral f) : ℝ) : ℂ)
  have hae_rpow : ∀ᵐ z ∂unitCircleMeasure, Real.exp (‖radialBoundaryValue f z‖ ^ 2) =
      Real.exp (‖radialBoundaryValue f_tilde z‖ ^ 2) ^ dirichletIntegral f := by
    filter_upwards [hae_norm] with z hz
    rw [← Real.exp_mul, hz, div_mul_cancel₀ _ hD_pos.ne']
  have := isProbabilityMeasure_unitCircleMeasure
  have hI_pos : 0 < ∫ z, Real.exp (‖radialBoundaryValue f_tilde z‖ ^ 2) ∂unitCircleMeasure := by
    rw [← changMarshallFunctional_eq_integral_unitCircleMeasure]
    exact zero_lt_one.trans_le hft_ge1
  rw [changMarshallFunctional_eq_integral_unitCircleMeasure, integral_congr_ae hae_rpow,
    changMarshallFunctional_eq_integral_unitCircleMeasure f_tilde]
  exact integral_rpow_le_rpow_integral ⟨hD_pos, hD_le⟩
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hI_pos hft_int
    ((integrable_exp_norm_radialBoundaryValue_sq_of_analyticOrderAt hm hf hord hD).congr hae_rpow)

/-- **Sharp vanishing-order Chang--Marshall inequality**: if $f$ is analytic on
`Metric.ball (0 : ℂ) 1`, vanishes to order $m \ge 1$ at the origin, and satisfies
$\mathrm{dirichletEnergy}(f) \le 1$, then $J(f) \le \exp(D(f) / m)$. -/
theorem changMarshallFunctional_le_exp_dirichletIntegral_div {f : ℂ → ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hord : analyticOrderAt f 0 = (m : ℕ∞)) (hD : dirichletEnergy f ≤ 1) :
    changMarshallFunctional f ≤ Real.exp (dirichletIntegral f / (m : ℝ)) := by
  obtain ⟨hD_pos, _, _, _, _, _, _, _, _, hft_le, _⟩ := normalized_div_sqrt_props hm hf hord hD
  refine (changMarshallFunctional_le_rpow_div_sqrt_dirichletIntegral hm hf hord hD).trans ?_
  refine (Real.rpow_le_rpow (changMarshallFunctional_nonneg _) hft_le hD_pos.le).trans_eq ?_
  rw [← Real.exp_mul]; congr 1; ring

/-- **Extended-real vanishing-order Chang--Marshall inequality**: if $f$ is analytic on
`Metric.ball (0 : ℂ) 1`, vanishes to order $m \ge 1$ at the origin, and satisfies
$\mathrm{dirichletEnergy}(f) \le 1$, then
$\mathrm{changMarshallLIntegral}(f) \le \mathrm{ENNReal.ofReal}(\exp(D(f) / m))$. -/
theorem changMarshallLIntegral_le_exp_dirichletIntegral_div {f : ℂ → ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hord : analyticOrderAt f 0 = (m : ℕ∞)) (hD : dirichletEnergy f ≤ 1) :
    changMarshallLIntegral f ≤ ENNReal.ofReal (Real.exp (dirichletIntegral f / (m : ℝ))) := by
  rw [changMarshallLIntegral_eq_ofReal_of_integrable
    (integrable_exp_norm_radialBoundaryValue_sq_of_analyticOrderAt hm hf hord hD)]
  exact ENNReal.ofReal_le_ofReal
    (changMarshallFunctional_le_exp_dirichletIntegral_div hm hf hord hD)

/-- **Sharp vanishing-order Chang--Marshall inequality in terms of `analyticOrderNatAt`**: for $f$
analytic and not identically zero on `Metric.ball (0 : ℂ) 1` with $f(0) = 0$ and
$\mathrm{dirichletEnergy}(f) \le 1$, $J(f) \le \exp(D(f) / \mathrm{analyticOrderNatAt}(f, 0))$. -/
theorem changMarshallFunctional_le_exp_div_analyticOrderNatAt {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hne : ¬ Set.EqOn f 0 (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hD : dirichletEnergy f ≤ 1) :
    changMarshallFunctional f ≤
      Real.exp (dirichletIntegral f / (analyticOrderNatAt f 0 : ℝ)) :=
  changMarshallFunctional_le_exp_dirichletIntegral_div
    (one_le_analyticOrderNatAt_of_apply_zero hf hne hf0) hf
    (Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_of_not_eqOn_zero hf hne)).symm hD

/-- **Equality characterization for the vanishing-order Chang--Marshall inequality**: for $m \ge 1$
and $f$ analytic on `Metric.ball (0 : ℂ) 1` with $\mathrm{analyticOrderAt}(f, 0) = m$ and
$\mathrm{dirichletEnergy}(f) \le 1$, equality $J(f) = \exp(D(f) / m)$ holds if and only if
$f(z) = c z^m$ on `Metric.ball (0 : ℂ) 1` for some $c \in \mathbb{C}$ with
$0 < \|c\| \le 1 / \sqrt{m}$. -/
theorem changMarshallFunctional_eq_exp_dirichletIntegral_div_iff {f : ℂ → ℂ} {m : ℕ}
    (hm : 1 ≤ m) (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1))
    (hord : analyticOrderAt f 0 = (m : ℕ∞)) (hD : dirichletEnergy f ≤ 1) :
    changMarshallFunctional f = Real.exp (dirichletIntegral f / (m : ℝ)) ↔
      ∃ c : ℂ, 0 < ‖c‖ ∧ ‖c‖ ≤ 1 / Real.sqrt (m : ℝ) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = c * z ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  constructor
  · intro heq
    obtain ⟨hD_pos, hD_le, hft_an, hft_ne, hft0, hft_ord, hft_D, _, _, hft_le, _⟩ :=
      normalized_div_sqrt_props hm hf hord hD
    let s : ℝ := Real.sqrt (dirichletIntegral f)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hD_pos
    have hs_ne : ((s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    let f_tilde : ℂ → ℂ := fun z ↦ f z / ((s : ℝ) : ℂ)
    have hexp_eq : Real.exp (1 / (m : ℝ)) ^ dirichletIntegral f =
        Real.exp (dirichletIntegral f / (m : ℝ)) := by rw [← Real.exp_mul]; congr 1; ring
    have hrpow_eq : changMarshallFunctional f_tilde ^ dirichletIntegral f =
        Real.exp (1 / (m : ℝ)) ^ dirichletIntegral f :=
      le_antisymm (Real.rpow_le_rpow (changMarshallFunctional_nonneg _) hft_le hD_pos.le)
        (by rw [hexp_eq, ← heq]
            exact changMarshallFunctional_le_rpow_div_sqrt_dirichletIntegral hm hf hord hD)
    have hft_eq_exp : changMarshallFunctional f_tilde = Real.exp (1 / (m : ℝ)) := by
      simpa only [Real.rpow_rpow_inv (changMarshallFunctional_nonneg _) hD_pos.ne',
        Real.rpow_rpow_inv (Real.exp_pos _).le hD_pos.ne'] using
        congrArg (fun x : ℝ ↦ x ^ (dirichletIntegral f)⁻¹) hrpow_eq
    obtain ⟨c₀, hc₀_ne, hc₀_eq⟩ :=
      eq_const_mul_pow_of_changMarshallFunctional_eq_of_dirichletEnergy_eq_one
        hft_an hft_ne hft0 hft_D (by simpa only [hft_ord] using hft_eq_exp)
    rw [hft_ord] at hc₀_eq
    let c : ℂ := ((s : ℝ) : ℂ) * c₀
    have hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = c * z ^ m := fun z hz ↦ by
      rw [← mul_div_cancel₀ (f z) hs_ne, hc₀_eq z hz]; dsimp [c]; ring
    have hc_pos : 0 < ‖c‖ := by
      dsimp [c]; rw [norm_mul, Complex.norm_of_nonneg hs_pos.le]
      exact mul_pos hs_pos (norm_pos_iff.mpr hc₀_ne)
    have hD_c : dirichletIntegral f = (m : ℝ) * ‖c‖ ^ 2 :=
      (dirichletIntegral_congr hfg).trans (dirichletIntegral_const_mul_pow c m)
    have hsq_le : ‖c‖ ^ 2 ≤ (1 / Real.sqrt (m : ℝ)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le, le_div_iff₀' hm_pos, ← hD_c]; exact hD_le
    exact ⟨c, hc_pos, (sq_le_sq₀ hc_pos.le (by positivity)).mp hsq_le, hfg⟩
  · rintro ⟨c, _, _, hfg⟩
    rw [changMarshallFunctional_congr hfg, changMarshallFunctional_const_mul_pow,
      dirichletIntegral_congr hfg, dirichletIntegral_const_mul_pow,
      mul_div_cancel_left₀ _ hm_pos.ne']

end VanishingOrderChangMarshall

/-! ### 3. Sharp Classical Chang--Marshall Inequality -/

section SharpChangMarshall

private lemma changMarshallFunctional_eq_one_of_eqOn_zero {f : ℂ → ℂ}
    (hzero : Set.EqOn f 0 (ball (0 : ℂ) 1)) : changMarshallFunctional f = 1 := by
  have hfg : Set.EqOn f (fun z ↦ (0 : ℂ) * z ^ 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    simpa using hzero hz
  rw [changMarshallFunctional_congr hfg, changMarshallFunctional_const_mul_pow]; simp

/-- **Chang--Marshall exponential boundary integrability**: for every analytic function $f$ on
`Metric.ball (0 : ℂ) 1` with $f(0) = 0$ and $\mathrm{dirichletEnergy}(f) \le 1$,
$z \mapsto \exp(\|f^*(z)\|^2)$ is integrable against `Complex.unitCircleMeasure`. -/
theorem integrable_exp_norm_radialBoundaryValue_sq {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hD : dirichletEnergy f ≤ 1) :
    Integrable (fun z ↦ Real.exp (‖radialBoundaryValue f z‖ ^ 2)) unitCircleMeasure := by
  by_cases hzero : Set.EqOn f 0 (ball (0 : ℂ) 1)
  · have := isProbabilityMeasure_unitCircleMeasure
    refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [ae_mem_unitCircleSet] with z hz
    have hz_sph : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (mem_unitCircleSet_iff.mp hz)
    have hzero' : Set.EqOn f (fun _ ↦ 0) (ball (0 : ℂ) 1) := hzero
    rw [radialBoundaryValue_congr hzero' hz_sph,
      radialBoundaryValue_eq_of_continuousOn_closedBall continuousOn_const hz_sph]; simp
  · exact integrable_exp_norm_radialBoundaryValue_sq_of_analyticOrderAt
      (one_le_analyticOrderNatAt_of_apply_zero hf hzero hf0) hf
      (Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_of_not_eqOn_zero hf hzero)).symm hD

/-- **Sharp Chang--Marshall inequality**: for every analytic function $f$ on
`Metric.ball (0 : ℂ) 1` with $f(0) = 0$ and $\mathrm{dirichletEnergy}(f) \le 1$, $J(f) \le e$. -/
theorem changMarshallFunctional_le_exp_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hD : dirichletEnergy f ≤ 1) :
    changMarshallFunctional f ≤ Real.exp 1 := by
  by_cases hzero : Set.EqOn f 0 (ball (0 : ℂ) 1)
  · rw [changMarshallFunctional_eq_one_of_eqOn_zero hzero]; exact Real.one_le_exp zero_le_one
  · have hm : (1 : ℝ) ≤ (analyticOrderNatAt f 0 : ℝ) := by
      exact_mod_cast one_le_analyticOrderNatAt_of_apply_zero hf hzero hf0
    exact (changMarshallFunctional_le_exp_div_analyticOrderNatAt hf hzero hf0 hD).trans
      (Real.exp_le_exp.mpr ((div_le_self (dirichletIntegral_nonneg f) hm).trans
        (dirichletIntegral_le_one_of_dirichletEnergy_le_one hf hD)))

/-- **Extended-real sharp Chang--Marshall inequality**: for every analytic function $f$ on
`Metric.ball (0 : ℂ) 1` with $f(0) = 0$ and $\mathrm{dirichletEnergy}(f) \le 1$,
$\mathrm{changMarshallLIntegral}(f) \le \mathrm{ENNReal.ofReal}(e)$. -/
theorem changMarshallLIntegral_le_exp_one {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hD : dirichletEnergy f ≤ 1) :
    changMarshallLIntegral f ≤ ENNReal.ofReal (Real.exp 1) := by
  rw [changMarshallLIntegral_eq_ofReal_of_integrable
    (integrable_exp_norm_radialBoundaryValue_sq hf hf0 hD)]
  exact ENNReal.ofReal_le_ofReal (changMarshallFunctional_le_exp_one hf hf0 hD)

/-- **Equality characterization for the sharp Chang--Marshall inequality**: for $f$ analytic on
`Metric.ball (0 : ℂ) 1` with $f(0) = 0$ and $\mathrm{dirichletEnergy}(f) \le 1$, equality
$J(f) = e$ holds if and only if $f(z) = e^{i\alpha} z$ on `Metric.ball (0 : ℂ) 1` for some
$\alpha \in \mathbb{R}$. -/
theorem changMarshallFunctional_eq_exp_one_iff {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hD : dirichletEnergy f ≤ 1) :
    changMarshallFunctional f = Real.exp 1 ↔
      ∃ α : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        f z = Complex.exp (Complex.I * (α : ℂ)) * z := by
  constructor
  · intro heq1
    have hne : ¬ Set.EqOn f 0 (ball (0 : ℂ) 1) := fun hzero ↦ by
      linarith [changMarshallFunctional_eq_one_of_eqOn_zero hzero,
        Real.one_lt_exp_iff.mpr zero_lt_one]
    let m : ℕ := analyticOrderNatAt f 0
    have hm : 1 ≤ m := one_le_analyticOrderNatAt_of_apply_zero hf hne hf0
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hord : analyticOrderAt f 0 = (m : ℕ∞) :=
      (Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_of_not_eqOn_zero hf hne)).symm
    have hD_le1 : dirichletIntegral f ≤ 1 :=
      dirichletIntegral_le_one_of_dirichletEnergy_le_one hf hD
    have hdiv_le_D : dirichletIntegral f / (m : ℝ) ≤ dirichletIntegral f :=
      div_le_self (dirichletIntegral_nonneg f) hm_ge1
    have h1_le_div : 1 ≤ dirichletIntegral f / (m : ℝ) := Real.exp_le_exp.mp
      (heq1 ▸ changMarshallFunctional_le_exp_dirichletIntegral_div hm hf hord hD)
    have hD_eq1 : dirichletIntegral f = 1 := le_antisymm hD_le1 (h1_le_div.trans hdiv_le_D)
    have hdiv_eq1 : dirichletIntegral f / (m : ℝ) = 1 :=
      le_antisymm (hdiv_le_D.trans_eq hD_eq1) h1_le_div
    have hm_eq1 : m = 1 := by
      rw [hD_eq1, div_eq_one_iff_eq (by positivity)] at hdiv_eq1
      exact_mod_cast hdiv_eq1.symm
    obtain ⟨c, hc_pos, _, hfg⟩ :=
      (changMarshallFunctional_eq_exp_dirichletIntegral_div_iff hm hf hord hD).mp
        (by rw [hdiv_eq1, heq1])
    rw [hm_eq1] at hfg
    have hc_norm1 : ‖c‖ = 1 := by
      have hDc := (dirichletIntegral_congr hfg).trans (dirichletIntegral_const_mul_pow c 1)
      rw [hD_eq1] at hDc; push_cast at hDc; nlinarith [hc_pos]
    refine ⟨Complex.arg c, fun z hz ↦ ?_⟩
    have hc_exp : Complex.exp (Complex.I * (Complex.arg c : ℂ)) = c := by
      have harg := Complex.norm_mul_exp_arg_mul_I c
      rwa [hc_norm1, Complex.ofReal_one, one_mul, mul_comm] at harg
    rw [hc_exp]; simpa only [pow_one] using hfg z hz
  · rintro ⟨α, hfg⟩
    let c : ℂ := Complex.exp (Complex.I * (α : ℂ))
    have hfg1 : Set.EqOn f (fun z ↦ c * z ^ 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
      simpa only [c, pow_one] using hfg z hz
    have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α
    rw [changMarshallFunctional_congr hfg1, changMarshallFunctional_const_mul_pow, hc_norm, one_pow]

end SharpChangMarshall

/-! ### 4. Andreev--Matheson Supremum Problem and Subcritical/Critical Finiteness -/

section AndreevMatheson

/-- Admissible class of analytic functions on the open unit disk `Metric.ball (0 : ℂ) 1` vanishing
at the origin with normalized Dirichlet energy at most $1$. -/
def changMarshallAdmissibleSet : Set (ℂ → ℂ) :=
  {f : ℂ → ℂ | AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ dirichletEnergy f ≤ 1}

/-- Definitional expansion of `Complex.changMarshallAdmissibleSet`. -/
theorem changMarshallAdmissibleSet_def :
    changMarshallAdmissibleSet =
      {f : ℂ → ℂ |
        AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ dirichletEnergy f ≤ 1} := by
  rfl

@[simp, grind =]
theorem mem_changMarshallAdmissibleSet_iff {f : ℂ → ℂ} :
    f ∈ changMarshallAdmissibleSet ↔
      AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) ∧ f 0 = 0 ∧ dirichletEnergy f ≤ 1 := by
  rfl

private lemma exp_I_mul_id_mem_changMarshallAdmissibleSet (α : ℝ) :
    (fun z : ℂ ↦ Complex.exp (Complex.I * (α : ℂ)) * z) ∈ changMarshallAdmissibleSet := by
  let c : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α
  refine ⟨analyticOnNhd_const.mul analyticOnNhd_id, by simp, ?_⟩
  rw [show (fun z : ℂ ↦ c * z) = fun z : ℂ ↦ c * z ^ 1 by ext z; simp,
    dirichletEnergy_const_mul_pow, hc_norm]
  simp

/-- The Chang--Marshall admissible set `Complex.changMarshallAdmissibleSet` is nonempty. -/
theorem changMarshallAdmissibleSet_nonempty : changMarshallAdmissibleSet.Nonempty :=
  ⟨_, exp_I_mul_id_mem_changMarshallAdmissibleSet 0⟩

/-- The image of `Complex.changMarshallAdmissibleSet` under `Complex.changMarshallFunctional` is
bounded above. -/
theorem bddAbove_image_changMarshallFunctional :
    BddAbove (changMarshallFunctional '' changMarshallAdmissibleSet) :=
  ⟨Real.exp 1, by
    rintro _ ⟨f, ⟨hf, hf0, hD⟩, rfl⟩; exact changMarshallFunctional_le_exp_one hf hf0 hD⟩

/-- **Resolution of the Andreev--Matheson problem (`IsGreatest`)**: $e$ is the greatest element of
the image of `Complex.changMarshallAdmissibleSet` under `Complex.changMarshallFunctional`. -/
theorem isGreatest_changMarshallFunctional :
    IsGreatest (changMarshallFunctional '' changMarshallAdmissibleSet) (Real.exp 1) := by
  have h0 := exp_I_mul_id_mem_changMarshallAdmissibleSet 0
  refine ⟨⟨_, h0, ?_⟩, ?_⟩
  · exact (changMarshallFunctional_eq_exp_one_iff h0.1 h0.2.1 h0.2.2).mpr ⟨0, fun _ _ ↦ rfl⟩
  · rintro _ ⟨f, ⟨hf, hf0, hD⟩, rfl⟩; exact changMarshallFunctional_le_exp_one hf hf0 hD

/-- **Exact value of the Chang--Marshall supremum**: $\sup_{f \in \mathcal{A}} J(f) = e$. -/
theorem sSup_changMarshallFunctional_eq_exp_one :
    sSup (changMarshallFunctional '' changMarshallAdmissibleSet) = Real.exp 1 :=
  isGreatest_changMarshallFunctional.csSup_eq

/-- **Global maximizer classification for the Andreev--Matheson problem**: $f$ belongs to
`Complex.changMarshallAdmissibleSet` and attains $\sup_{g \in \mathcal{A}} J(g)$ if and only if
$f(z) = e^{i\alpha} z$ on `Metric.ball (0 : ℂ) 1` for some $\alpha \in \mathbb{R}$. -/
theorem mem_changMarshallAdmissibleSet_and_eq_sSup_iff {f : ℂ → ℂ} :
    f ∈ changMarshallAdmissibleSet ∧
        changMarshallFunctional f =
          sSup (changMarshallFunctional '' changMarshallAdmissibleSet) ↔
      ∃ α : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1,
        f z = Complex.exp (Complex.I * (α : ℂ)) * z := by
  rw [sSup_changMarshallFunctional_eq_exp_one]
  refine ⟨fun ⟨⟨hf, hf0, hD⟩, heq⟩ ↦ (changMarshallFunctional_eq_exp_one_iff hf hf0 hD).mp heq, ?_⟩
  rintro ⟨α, hfg⟩
  have hg_mem := exp_I_mul_id_mem_changMarshallAdmissibleSet α
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := fun z hz ↦
    (hg_mem.1 z hz).congr
      (eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ (hfg w hw).symm)
  have hf0 : f 0 = 0 := by rw [hfg 0 (mem_ball_self zero_lt_one), mul_zero]
  have hf_D : dirichletEnergy f ≤ 1 := (dirichletEnergy_congr hfg).trans_le hg_mem.2.2
  exact ⟨⟨hf_an, hf0, hf_D⟩, (changMarshallFunctional_eq_exp_one_iff hf_an hf0 hf_D).mpr ⟨α, hfg⟩⟩

/-- **Subcritical and critical exponential boundary integrability ($\alpha \le 1$)**: for every
$\alpha \le 1$ and $f \in \mathrm{changMarshallAdmissibleSet}$,
$z \mapsto \exp(\alpha \|f^*(z)\|^2)$ is integrable against `Complex.unitCircleMeasure`. -/
theorem integrable_exp_mul_norm_radialBoundaryValue_sq {α : ℝ} (hα : α ≤ 1) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    (hD : dirichletEnergy f ≤ 1) :
    Integrable (fun z ↦ Real.exp (α * ‖radialBoundaryValue f z‖ ^ 2)) unitCircleMeasure := by
  have hfin : dirichletEnergy f ≠ ⊤ := (lt_of_le_of_lt hD ENNReal.one_lt_top).ne
  refine (integrable_exp_norm_radialBoundaryValue_sq hf hf0 hD).mono'
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).comp_aestronglyMeasurable
      (aestronglyMeasurable_radialBoundaryValue hf hfin).norm)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hα (sq_nonneg _)).trans_eq (one_mul _))

/-- **Finiteness of the Beurling--Moser--Chang--Marshall supremum for $\alpha \le 1$**: the set of
boundary integrals $\int_{\mathbb{T}} \exp(\alpha \|f^*(z)\|^2)\,\mathrm{d}\mu(z)$ over
`Complex.changMarshallAdmissibleSet` is bounded above whenever $\alpha \le 1$. -/
theorem bddAbove_image_exp_mul_norm_radialBoundaryValue_sq {α : ℝ} (hα : α ≤ 1) :
    BddAbove
      ((fun f : ℂ → ℂ ↦
          ∫ z, Real.exp (α * ‖radialBoundaryValue f z‖ ^ 2) ∂unitCircleMeasure) ''
        changMarshallAdmissibleSet) := by
  refine ⟨Real.exp 1, ?_⟩
  rintro _ ⟨f, ⟨hf, hf0, hD⟩, rfl⟩
  have hle : ∫ z, Real.exp (α * ‖radialBoundaryValue f z‖ ^ 2) ∂unitCircleMeasure ≤
      changMarshallFunctional f := by
    rw [changMarshallFunctional_eq_integral_unitCircleMeasure]
    exact integral_mono (integrable_exp_mul_norm_radialBoundaryValue_sq hα hf hf0 hD)
      (integrable_exp_norm_radialBoundaryValue_sq hf hf0 hD) fun z ↦
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hα (sq_nonneg _)).trans_eq (one_mul _))
  exact hle.trans (changMarshallFunctional_le_exp_one hf hf0 hD)

end AndreevMatheson

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Monomial extremizer non-vacuity witness**: for every $m \ge 1$ and $c \in \mathbb{C}$ with
$0 < \|c\| \le 1 / \sqrt{m}$, $z \mapsto c z^m$ satisfies all hypotheses of the vanishing-order
Chang--Marshall inequality and attains equality $J(f) = \exp(D(f) / m)$. -/
theorem monomial_witness_changMarshall_eq {m : ℕ} (hm : 1 ≤ m) {c : ℂ}
    (hc_pos : 0 < ‖c‖) (hc_le : ‖c‖ ≤ 1 / Real.sqrt (m : ℝ)) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ c * z ^ m) (Metric.ball (0 : ℂ) 1) ∧
      analyticOrderAt (fun z : ℂ ↦ c * z ^ m) 0 = (m : ℕ∞) ∧
      dirichletEnergy (fun z : ℂ ↦ c * z ^ m) ≤ 1 ∧
      changMarshallFunctional (fun z : ℂ ↦ c * z ^ m) =
        Real.exp (dirichletIntegral (fun z : ℂ ↦ c * z ^ m) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ c * z ^ m) (ball (0 : ℂ) 1) :=
    analyticOnNhd_const.mul (analyticOnNhd_id.pow m)
  have hord : analyticOrderAt (fun z : ℂ ↦ c * z ^ m) 0 = (m : ℕ∞) :=
    (analyticAt_const.mul (analyticAt_id.pow m)).analyticOrderAt_eq_natCast.mpr
      ⟨fun _ : ℂ ↦ c, analyticAt_const, norm_pos_iff.mp hc_pos,
        Eventually.of_forall fun z ↦ by simp [mul_comm]⟩
  have hD : dirichletEnergy (fun z : ℂ ↦ c * z ^ m) ≤ 1 := by
    rw [dirichletEnergy_const_mul_pow, ← ENNReal.ofReal_one]
    have h1 := pow_le_pow_left₀ hc_pos.le hc_le 2
    rw [div_pow, one_pow, Real.sq_sqrt hm_pos.le] at h1
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hm_pos).mp h1)
  exact ⟨han, hord, hD,
    (changMarshallFunctional_eq_exp_dirichletIntegral_div_iff hm han hord hD).mpr
      ⟨c, hc_pos, hc_le, fun _ _ ↦ rfl⟩⟩

private lemma half_lt_norm_one_sub_div_two {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) < ‖1 - z / 2‖ := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_half : ‖z / 2‖ < 1 / 2 := by rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  linarith [show (1 : ℝ) ≤ ‖1 - z / 2‖ + ‖z / 2‖ by simpa using norm_add_le (1 - z / 2) (z / 2)]

private lemma ten_mul_one_sub_div_two_ne_zero {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (10 : ℂ) * (1 - z / 2) ≠ 0 :=
  mul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (by linarith [half_lt_norm_one_sub_div_two hz]))

/-- The rational holomorphic function $f(z) = z^2 / (10 (1 - z / 2))$ is analytic on
`Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_sq_div_ten_mul_one_sub_half :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ 2 / (10 * (1 - z / 2))) (Metric.ball (0 : ℂ) 1) :=
  (analyticOnNhd_id.pow 2).div
    (analyticOnNhd_const.mul
      (analyticOnNhd_const.sub (analyticOnNhd_id.div analyticOnNhd_const fun _ _ ↦ two_ne_zero)))
    fun _ hz ↦ ten_mul_one_sub_div_two_ne_zero hz

/-- The rational holomorphic function $f(z) = z^2 / (10 (1 - z / 2))$ has analytic vanishing order
$2$ at the origin. -/
theorem analyticOrderAt_sq_div_ten_mul_one_sub_half :
    analyticOrderAt (fun z : ℂ ↦ z ^ 2 / (10 * (1 - z / 2))) 0 = (2 : ℕ∞) :=
  (analyticOnNhd_sq_div_ten_mul_one_sub_half 0
    (mem_ball_self zero_lt_one)).analyticOrderAt_eq_natCast.mpr
    ⟨fun z : ℂ ↦ (10 * (1 - z / 2))⁻¹,
      (analyticAt_const.mul
        (analyticAt_const.sub (analyticAt_id.div analyticAt_const two_ne_zero))).inv (by norm_num),
      by norm_num, Eventually.of_forall fun _ ↦ by simp [div_eq_mul_inv]⟩

/-- The rational holomorphic function $f(z) = z^2 / (10 (1 - z / 2))$ has normalized Dirichlet
energy at most $1$ on `Metric.ball (0 : ℂ) 1`. -/
theorem dirichletEnergy_sq_div_ten_mul_one_sub_half_le_one :
    dirichletEnergy (fun z : ℂ ↦ z ^ 2 / (10 * (1 - z / 2))) ≤ 1 := by
  let f : ℂ → ℂ := fun z ↦ z ^ 2 / (10 * (1 - z / 2))
  have hderiv_le : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv f z‖ ≤ 1 := fun z hz ↦ by
    have hden_ne : (10 : ℂ) * (1 - z / 2) ≠ 0 := ten_mul_one_sub_div_two_ne_zero hz
    have hd_den : HasDerivAt (fun w : ℂ ↦ (10 : ℂ) * (1 - w / 2)) (-5 : ℂ) z :=
      ((((hasDerivAt_id z).div_const (2 : ℂ)).const_sub (1 : ℂ)).const_mul (10 : ℂ)).congr_deriv
        (by norm_num)
    have hdiv_at : HasDerivAt f
        (((2 : ℂ) * z ^ 1 * ((10 : ℂ) * (1 - z / 2)) - z ^ 2 * (-5 : ℂ)) /
          ((10 : ℂ) * (1 - z / 2)) ^ 2) z :=
      ((hasDerivAt_pow 2 z).div hd_den hden_ne).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hdf : deriv f z = z * (4 - z) / (20 * (1 - z / 2) ^ 2) := by
      rw [hdiv_at.deriv]
      have h1_ne : 1 - z / 2 ≠ 0 := fun h0 ↦ hden_ne (by rw [h0, mul_zero])
      field_simp [h1_ne]; ring
    rw [hdf, norm_div, norm_mul, norm_mul, norm_pow, show ‖(20 : ℂ)‖ = (20 : ℝ) by norm_num]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h4z : ‖(4 : ℂ) - z‖ ≤ 5 := by
      have hsub := norm_sub_le (4 : ℂ) z
      rw [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num] at hsub; linarith
    have hnum_le : ‖z‖ * ‖(4 : ℂ) - z‖ ≤ 5 := by
      nlinarith [norm_nonneg z, norm_nonneg ((4 : ℂ) - z)]
    have hden_gt : (5 : ℝ) < 20 * ‖1 - z / 2‖ ^ 2 := by nlinarith [half_lt_norm_one_sub_div_two hz]
    exact (div_le_one (by linarith)).mpr (hnum_le.trans hden_gt.le)
  have hae : ∀ᵐ z ∂diskAreaMeasure, ENNReal.ofReal (‖deriv f z‖ ^ 2) ≤ 1 := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg (deriv f z), hderiv_le z hz])
  exact (dirichletEnergy_def f).trans_le ((lintegral_mono_ae hae).trans_eq (by simp))

/-- The rational holomorphic function $f(z) = z^2 / (10 (1 - z / 2))$ has infinitely many nonzero
Taylor coefficients at the origin. -/
theorem infinite_diskTaylorCoeff_sq_div_ten_mul_one_sub_half :
    Set.Infinite {n : ℕ | diskTaylorCoeff (fun z : ℂ ↦ z ^ 2 / (10 * (1 - z / 2))) n ≠ 0} := by
  let f : ℂ → ℂ := fun z ↦ z ^ 2 / (10 * (1 - z / 2))
  intro hfin
  let P : ℂ → ℂ := fun z ↦ ∑ n ∈ hfin.toFinset, diskTaylorCoeff f n * z ^ n
  let Q : ℂ → ℂ := fun z ↦ (10 * (1 - z / 2)) * P z - z ^ 2
  have hpow_an : ∀ n : ℕ, AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ n) univ := fun n ↦ by
    induction n with
    | zero => simpa only [pow_zero] using analyticOnNhd_const
    | succ n ih => simpa only [pow_succ] using ih.mul analyticOnNhd_id
  have hP_an : AnalyticOnNhd ℂ P univ := by
    have hsum_an : ∀ s : Finset ℕ,
        AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑ n ∈ s, diskTaylorCoeff f n * z ^ n) univ := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa only [Finset.sum_empty] using analyticOnNhd_const
      | cons a s has ih =>
        have hterm : AnalyticOnNhd ℂ (fun z : ℂ ↦ diskTaylorCoeff f a * z ^ a) univ :=
          analyticOnNhd_const.mul (hpow_an a)
        exact fun z hz ↦ ((hterm z hz).add (ih z hz)).congr
          (Eventually.of_forall fun w ↦ by simp [Finset.sum_insert has])
    exact hsum_an hfin.toFinset
  have hQ_an : AnalyticOnNhd ℂ Q univ := fun z hz ↦ by
    have hlin : AnalyticOnNhd ℂ (fun w : ℂ ↦ (10 : ℂ) * (1 - w / 2) * P w) univ :=
      (analyticOnNhd_const.mul
        (analyticOnNhd_const.sub
          (analyticOnNhd_id.div analyticOnNhd_const fun _ _ ↦ two_ne_zero))).mul hP_an
    exact ((hlin z hz).sub (hpow_an 2 z hz)).congr (Eventually.of_forall fun _ ↦ rfl)
  have hQ_ball : ∀ z ∈ ball (0 : ℂ) 1, Q z = 0 := fun z hz ↦ by
    have hsum := hasSum_diskTaylorCoeff_mul_pow_unit analyticOnNhd_sq_div_ten_mul_one_sub_half hz
    have hPf : P z = f z := by
      dsimp only [f]; rw [← hsum.tsum_eq]; symm
      refine tsum_eq_sum fun n hn ↦ ?_
      have h0 : diskTaylorCoeff f n = 0 := by
        by_contra hne; exact hn (hfin.mem_toFinset.mpr hne)
      rw [h0, zero_mul]
    dsimp [Q]; rw [hPf]; dsimp [f]
    rw [mul_div_cancel₀ _ (ten_mul_one_sub_div_two_ne_zero hz), sub_self]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Q z = 0 :=
    ((eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hQ_ball).filter_mono
      nhdsWithin_le_nhds).frequently
  have hQ2 : Q 2 = 0 := (hQ_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (mem_univ (0 : ℂ)) hfreq) (mem_univ (2 : ℂ))
  dsimp [Q] at hQ2; norm_num at hQ2

/-- **Non-monomial strict-inequality witness**: the rational holomorphic function
$f(z) = z^2 / (10 (1 - z / 2))$ satisfies all hypotheses of the vanishing-order Chang--Marshall
inequality with $m = 2$, has infinitely many nonzero Taylor coefficients on $\mathbb{D}$, and
satisfies the strict inequality $J(f) < \exp(D(f) / 2)$. -/
theorem changMarshallFunctional_sq_div_ten_mul_one_sub_half_lt :
    changMarshallFunctional (fun z : ℂ ↦ z ^ 2 / (10 * (1 - z / 2))) <
      Real.exp (dirichletIntegral (fun z : ℂ ↦ z ^ 2 / (10 * (1 - z / 2))) / 2) := by
  let f : ℂ → ℂ := fun z ↦ z ^ 2 / (10 * (1 - z / 2))
  have hm : 1 ≤ (2 : ℕ) := by decide
  have han := analyticOnNhd_sq_div_ten_mul_one_sub_half
  have hord := analyticOrderAt_sq_div_ten_mul_one_sub_half
  have hD := dirichletEnergy_sq_div_ten_mul_one_sub_half_le_one
  have hle := changMarshallFunctional_le_exp_dirichletIntegral_div hm han hord hD
  have hne : changMarshallFunctional f ≠ Real.exp (dirichletIntegral f / (2 : ℕ)) := fun heq ↦ by
    obtain ⟨c, _, _, hfg⟩ :=
      (changMarshallFunctional_eq_exp_dirichletIntegral_div_iff hm han hord hD).mp heq
    have h1 := hfg (1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
    have h2 := hfg (-1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
    have heq_val : f (1 / 2) = f (-1 / 2) := by dsimp only [f]; rw [h1, h2]; ring
    dsimp [f] at heq_val; norm_num at heq_val
  simpa only [Nat.cast_ofNat] using lt_of_le_of_ne hle hne

end NonVacuityWitnesses

end Complex
