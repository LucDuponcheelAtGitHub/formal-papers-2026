module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zak Sattar, "Geometric desingularisation of
the sharp-to-smooth travelling wave transition", arXiv:2608.23489 (v2),
https://arxiv.org/abs/2608.23489. Original paper copyright (c) 2026 Zak Sattar, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_23489.BlowUpCharts
public import Papers.arxiv_2608_23489.OuterExpansion

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Singular Orbit Segments in Charts $K_1$ and $K_2$

Construction of the singular orbit segments $\Gamma_1 = \Gamma_1^- \cup \Gamma_1^+$ in chart
$K_1$ and $\Gamma_2$ in chart $K_2$, the stable separatrix $W_2^{\rm s}(Q_2^0)$, finite-time
crossing of $w_2 = 0$ for trajectories entering below the separatrix, exit sections
$\Sigma_1^{\rm out}$ and $\Sigma_2^{\rm out}$, and existence, uniqueness, and asymptotic
expansion of the smaller exit root $u_2^{\rm out}(\delta)$ from Zak Sattar, *Geometric
desingularisation of the sharp-to-smooth travelling wave transition*
(`arXiv:2608.23489v2`, Sections 2.2–2.3).

## Main declarations

- **Chart $K_1$ singular subsystems and $\Gamma_1 = \Gamma_1^- \cup \Gamma_1^+$**:
  `Papers.arxiv_2608_23489.chartK1LimEpsZero`, `Papers.arxiv_2608_23489.chartK1LimRZero`,
  `Papers.arxiv_2608_23489.singularOrbitK1Minus`,
  `Papers.arxiv_2608_23489.isIntegralCurve_singularOrbitK1Minus`,
  `Papers.arxiv_2608_23489.tendsto_singularOrbitK1Minus_atBot`,
  `Papers.arxiv_2608_23489.tendsto_singularOrbitK1Minus_atTop`,
  `Papers.arxiv_2608_23489.singularOrbitK1Plus`,
  `Papers.arxiv_2608_23489.isIntegralCurve_singularOrbitK1Plus`,
  `Papers.arxiv_2608_23489.tendsto_singularOrbitK1Plus_atBot`,
  `Papers.arxiv_2608_23489.sectionK1Out`, `Papers.arxiv_2608_23489.exitPointK1Out`,
  `Papers.arxiv_2608_23489.singularOrbitK1Plus_hits_exitPointK1Out`,
  `Papers.arxiv_2608_23489.tendsto_pertOuterCoeff_nhdsGT_zero`.
- **Chart $K_2$ singular subsystem, $\Gamma_2$, separatrix $W_2^{\rm s}(Q_2^0)$, and exit**:
  `Papers.arxiv_2608_23489.chartK2LimRZero`, `Papers.arxiv_2608_23489.entryPointK2In`,
  `Papers.arxiv_2608_23489.transitionK12_exitPointK1Out`,
  `Papers.arxiv_2608_23489.singularOrbitK2`,
  `Papers.arxiv_2608_23489.isIntegralCurve_singularOrbitK2`,
  `Papers.arxiv_2608_23489.singularOrbitK2_snd_eq`,
  `Papers.arxiv_2608_23489.singularOrbitK2_passes_entryPointK2In`,
  `Papers.arxiv_2608_23489.stableSeparatrixK2`,
  `Papers.arxiv_2608_23489.isIntegralCurve_stableSeparatrixK2`,
  `Papers.arxiv_2608_23489.tendsto_stableSeparatrixK2_atTop`,
  `Papers.arxiv_2608_23489.stableSeparatrixK2_lt_singularOrbitK2`,
  `Papers.arxiv_2608_23489.chartK2_below_separatrix_formula`,
  `Papers.arxiv_2608_23489.chartK2_below_separatrix_eventually_neg`,
  `Papers.arxiv_2608_23489.chartK2_below_separatrix_exists_zero`,
  `Papers.arxiv_2608_23489.sectionK2Out`, `Papers.arxiv_2608_23489.smallExitThreshold`,
  `Papers.arxiv_2608_23489.existsUnique_exitU2Out`, `Papers.arxiv_2608_23489.exitU2Out`,
  `Papers.arxiv_2608_23489.exitU2Out_asymptotic_bound`,
  `Papers.arxiv_2608_23489.exitU2Out_isBigO`, `Papers.arxiv_2608_23489.exitPointK2Out`,
  `Papers.arxiv_2608_23489.singularOrbitK2_hits_exitPointK2Out`.

## Source correspondence

- Section 2.2 (`\eqref{K_1 eps_1=0}`, `\eqref{K_1, r_1=0}`, `\eqref{w_1(r_1, eps_1)}`,
  lines 299–335): `chartK1LimEpsZero`, `chartK1LimRZero`, `singularOrbitK1Minus`,
  `singularOrbitK1Plus`, `sectionK1Out`, `exitPointK1Out`,
  `tendsto_pertOuterCoeff_nhdsGT_zero`.
- Section 2.3 (`\eqref{K_2 SL}`, lines 356–389): `chartK2LimRZero`, `entryPointK2In`,
  `singularOrbitK2`, `stableSeparatrixK2`, `chartK2_below_separatrix_formula`, `sectionK2Out`,
  `exitU2Out`, `exitPointK2Out`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_23489

open Filter MeasureTheory Set
open scoped Asymptotics Topology

/-! ### Private Algebraic and Calculus Helpers -/

private lemma one_add_natCast_pos_so (n : ℕ) : (0 : ℝ) < 1 + (n : ℝ) := by positivity

private lemma mul_minWaveSpeed_pos_so {n : ℕ} (hn : 1 ≤ n) : 0 < (n : ℝ) * minWaveSpeed n :=
  mul_pos (Nat.cast_pos.mpr hn) (minWaveSpeed_pos n)

private lemma rpow_inv_nat_pow_so {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ (1 / (n : ℝ))) ^ n = x := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hnr, Real.rpow_one]

private lemma rpow_neg_inv_nat_pow_so {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ (-1 / (n : ℝ))) ^ n = x⁻¹ := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, neg_div, neg_mul, one_div_mul_cancel hnr,
    Real.rpow_neg hx.le, Real.rpow_one]

private lemma hasDerivAt_rpow_of_pos_so {g : ℝ → ℝ} {g' p ξ : ℝ} (hg : 0 < g ξ)
    (hderiv : HasDerivAt g g' ξ) :
    HasDerivAt (fun t ↦ g t ^ p) (p * g ξ ^ (p - 1) * g') ξ := by
  convert hderiv.rpow_const (Or.inl hg.ne') using 1; ring

private lemma tendsto_rpow_neg_atTop_so {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ (-p)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_atTop hp).inv_tendsto_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [Real.rpow_neg hx.le]

private lemma eq_of_hasDerivAt_zero_so {f : ℝ → ℝ} (hf : ∀ s : ℝ, HasDerivAt f 0 s) (t₀ t₁ : ℝ) :
    f t₀ = f t₁ := by
  have hle : ∀ a b : ℝ, a ≤ b → f a = f b := fun a b hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope f hlt
        (fun s _ ↦ (hf s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hf s).differentiableAt.differentiableWithinAt)
      rw [(hf c).deriv] at hc
      linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')]
  rcases le_total t₀ t₁ with h | h
  · exact hle t₀ t₁ h
  · exact (hle t₁ t₀ h).symm

/-! ### 1. Chart $K_1$ Singular Subsystems and $\Gamma_1 = \Gamma_1^- \cup \Gamma_1^+$ -/

/-- Limiting subsystem of `chartK1Field n` on the invariant face $\{\varepsilon_1 = 0\}$. -/
noncomputable def chartK1LimEpsZero (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (p.1 ^ n * p.2 - minWaveSpeed n),
    √(1 + (n : ℝ)) * p.2 - 1 + p.1 ^ n * (1 - (1 + (n : ℝ)) * p.2 ^ 2))

/-- Definitional unfolding of `chartK1LimEpsZero`. -/
theorem chartK1LimEpsZero_def (n : ℕ) (p : ℝ × ℝ) :
    chartK1LimEpsZero n p = (p.1 * (p.1 ^ n * p.2 - minWaveSpeed n),
      √(1 + (n : ℝ)) * p.2 - 1 + p.1 ^ n * (1 - (1 + (n : ℝ)) * p.2 ^ 2)) := rfl

@[simp, grind =] theorem chartK1LimEpsZero_apply (n : ℕ) (p : ℝ × ℝ) :
    chartK1LimEpsZero n p = (p.1 * (p.1 ^ n * p.2 - minWaveSpeed n),
      √(1 + (n : ℝ)) * p.2 - 1 + p.1 ^ n * (1 - (1 + (n : ℝ)) * p.2 ^ 2)) := rfl

/-- Projection of `chartK1Field n` onto $\{\varepsilon_1 = 0\}$. -/
theorem chartK1Field_eps_zero (n : ℕ) (r₁ w₁ : ℝ) :
    chartK1Field n (r₁, w₁, 0) =
      ((chartK1LimEpsZero n (r₁, w₁)).1, (chartK1LimEpsZero n (r₁, w₁)).2, 0) := by
  have h1n := one_add_mul_minWaveSpeed n
  ext
  · simp
  · simp only [chartK1Field_def, chartK1LimEpsZero_def]; linear_combination w₁ * h1n
  · simp

/-- Limiting subsystem of `chartK1Field n` on the blow-up sphere $\{r_1 = 0\}$. -/
noncomputable def chartK1LimRZero (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (√(1 + (n : ℝ)) * p.1 - 1, √(1 + (n : ℝ)) * p.2)

/-- Definitional unfolding of `chartK1LimRZero`. -/
theorem chartK1LimRZero_def (n : ℕ) (p : ℝ × ℝ) :
    chartK1LimRZero n p = (√(1 + (n : ℝ)) * p.1 - 1, √(1 + (n : ℝ)) * p.2) := rfl

@[simp, grind =] theorem chartK1LimRZero_apply (n : ℕ) (p : ℝ × ℝ) :
    chartK1LimRZero n p = (√(1 + (n : ℝ)) * p.1 - 1, √(1 + (n : ℝ)) * p.2) := rfl

/-- Projection of `chartK1Field n` onto $\{r_1 = 0\}$ for $n \ge 1$. -/
theorem chartK1Field_r_zero {n : ℕ} (hn : 1 ≤ n) (w₁ ε₁ : ℝ) :
    chartK1Field n (0, w₁, ε₁) =
      (0, (chartK1LimRZero n (w₁, ε₁)).1, (chartK1LimRZero n (w₁, ε₁)).2) := by
  have h1n := one_add_mul_minWaveSpeed n
  have h0n : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  have h01n : (0 : ℝ) ^ (1 + n) = 0 := zero_pow (by omega)
  ext
  · simp
  · simp only [chartK1Field_def, chartK1LimRZero_def, h0n, h01n]; linear_combination w₁ * h1n
  · simp only [chartK1Field_def, chartK1LimRZero_def, h0n]; linear_combination ε₁ * h1n

/-- First singular orbit segment $\Gamma_1^-(\xi) = ((1 + e^{n c_{\min} \xi})^{-1/n}, c_{\min}, 0)$
connecting $Q_1^-$ to $P_1$ in chart $K_1$. -/
noncomputable def singularOrbitK1Minus (n : ℕ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  ((1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) ^ (-1 / (n : ℝ)), minWaveSpeed n, 0)

/-- Definitional unfolding of `singularOrbitK1Minus`. -/
theorem singularOrbitK1Minus_def (n : ℕ) (ξ : ℝ) :
    singularOrbitK1Minus n ξ =
      ((1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) ^ (-1 / (n : ℝ)), minWaveSpeed n, 0) := rfl

@[simp, grind =] theorem singularOrbitK1Minus_apply (n : ℕ) (ξ : ℝ) :
    singularOrbitK1Minus n ξ =
      ((1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) ^ (-1 / (n : ℝ)), minWaveSpeed n, 0) := rfl

/-- For $n \ge 1$, `singularOrbitK1Minus n` is a global integral curve of `chartK1Field n`. -/
theorem isIntegralCurve_singularOrbitK1Minus {n : ℕ} (hn : 1 ≤ n) :
    IsIntegralCurve (singularOrbitK1Minus n) (fun _ ↦ chartK1Field n) := by
  intro ξ
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let E : ℝ → ℝ := fun t ↦ 1 + Real.exp ((n : ℝ) * minWaveSpeed n * t)
  have hE_pos : ∀ t : ℝ, 0 < E t := fun t ↦ by dsimp only [E]; positivity
  have hE_deriv : HasDerivAt E
      ((n : ℝ) * minWaveSpeed n * Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) ξ := by
    have hlin : HasDerivAt (fun t ↦ (n : ℝ) * minWaveSpeed n * t) ((n : ℝ) * minWaveSpeed n) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul ((n : ℝ) * minWaveSpeed n)
    simpa [E, mul_comm] using (hlin.exp).const_add (1 : ℝ)
  have hr_deriv : HasDerivAt (fun t ↦ (singularOrbitK1Minus n t).1)
      ((singularOrbitK1Minus n ξ).1 *
        ((singularOrbitK1Minus n ξ).1 ^ n * minWaveSpeed n - minWaveSpeed n)) ξ := by
    refine (hasDerivAt_rpow_of_pos_so (hE_pos ξ) hE_deriv).congr_deriv ?_
    have hr_pow : (singularOrbitK1Minus n ξ).1 ^ n = (E ξ)⁻¹ := by
      rw [singularOrbitK1Minus_def]; exact rpow_neg_inv_nat_pow_so (hE_pos ξ) hn
    have hE_split : E ξ ^ (-1 / (n : ℝ) - 1) = (singularOrbitK1Minus n ξ).1 * (E ξ)⁻¹ := by
      rw [singularOrbitK1Minus_def, Real.rpow_sub (hE_pos ξ), Real.rpow_one, div_eq_mul_inv]
    rw [hE_split, hr_pow]
    have hE_ne : E ξ ≠ 0 := (hE_pos ξ).ne'
    have hexp_eq : Real.exp ((n : ℝ) * minWaveSpeed n * ξ) = E ξ - 1 := by dsimp only [E]; ring
    rw [hexp_eq]; field_simp [hnr, hE_ne]; ring
  have hw_deriv : HasDerivAt (fun t ↦ (singularOrbitK1Minus n t).2.1) 0 ξ := hasDerivAt_const ξ _
  have he_deriv : HasDerivAt (fun t ↦ (singularOrbitK1Minus n t).2.2) 0 ξ := hasDerivAt_const ξ _
  refine (hr_deriv.prodMk (hw_deriv.prodMk he_deriv)).congr_deriv ?_
  dsimp only
  rw [singularOrbitK1Minus_def, chartK1Field_eps_zero]
  have h1 : √(1 + (n : ℝ)) * minWaveSpeed n - 1 = 0 := by linarith [sqrt_mul_minWaveSpeed n]
  have h2 : 1 - (1 + (n : ℝ)) * minWaveSpeed n ^ 2 = 0 := by
    linarith [one_add_mul_minWaveSpeed_sq n]
  ext
  · simp
  · simp only [chartK1LimEpsZero_def]
    linear_combination
      -h1 - ((1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) ^ (-1 / (n : ℝ))) ^ n * h2
  · simp

/-- Backward limit $\lim_{\xi \to -\infty} \Gamma_1^-(\xi) = Q_1^- = (1, c_{\min}, 0)$
($n \ge 1$). -/
theorem tendsto_singularOrbitK1Minus_atBot {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (singularOrbitK1Minus n) atBot (𝓝 (equilQ1Minus n)) := by
  have hexp : Tendsto (fun ξ : ℝ ↦ 1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) atBot (𝓝 1) := by
    simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atBot (mul_minWaveSpeed_pos_so hn) tendsto_id))
  have hr : Tendsto (fun ξ ↦ (singularOrbitK1Minus n ξ).1) atBot (𝓝 1) := by
    simpa [Function.comp_def, singularOrbitK1Minus_def] using
      (Real.continuousAt_rpow_const (1 : ℝ) (-1 / (n : ℝ)) (Or.inl one_ne_zero)).tendsto.comp hexp
  rw [equilQ1Minus_def]
  exact hr.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)

/-- Forward limit $\lim_{\xi \to +\infty} \Gamma_1^-(\xi) = P_1 = (0, c_{\min}, 0)$ ($n \ge 1$). -/
theorem tendsto_singularOrbitK1Minus_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (singularOrbitK1Minus n) atTop (𝓝 (equilP1 n)) := by
  have hexp : Tendsto (fun ξ : ℝ ↦ 1 + Real.exp ((n : ℝ) * minWaveSpeed n * ξ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (mul_minWaveSpeed_pos_so hn) tendsto_id))
  have hpos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hr : Tendsto (fun ξ ↦ (singularOrbitK1Minus n ξ).1) atTop (𝓝 0) := by
    simpa [Function.comp_def, singularOrbitK1Minus_def, neg_div] using
      (tendsto_rpow_neg_atTop_so hpos).comp hexp
  rw [equilP1_def]
  exact hr.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)

/-- Second singular orbit segment $\Gamma_1^+(\xi) = (0, c_{\min} + \alpha(n) e^{\sqrt{1+n}\,\xi},
e^{\sqrt{1+n}\,\xi})$ leaving $P_1$ along $\{r_1 = 0\}$ in chart $K_1$. -/
noncomputable def singularOrbitK1Plus (n : ℕ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  (0, minWaveSpeed n + pertAlpha n * Real.exp (√(1 + (n : ℝ)) * ξ),
    Real.exp (√(1 + (n : ℝ)) * ξ))

/-- Definitional unfolding of `singularOrbitK1Plus`. -/
theorem singularOrbitK1Plus_def (n : ℕ) (ξ : ℝ) :
    singularOrbitK1Plus n ξ =
      (0, minWaveSpeed n + pertAlpha n * Real.exp (√(1 + (n : ℝ)) * ξ),
        Real.exp (√(1 + (n : ℝ)) * ξ)) := rfl

@[simp, grind =] theorem singularOrbitK1Plus_apply (n : ℕ) (ξ : ℝ) :
    singularOrbitK1Plus n ξ =
      (0, minWaveSpeed n + pertAlpha n * Real.exp (√(1 + (n : ℝ)) * ξ),
        Real.exp (√(1 + (n : ℝ)) * ξ)) := rfl

/-- For $n \ge 1$, `singularOrbitK1Plus n` is a global integral curve of `chartK1Field n`. -/
theorem isIntegralCurve_singularOrbitK1Plus {n : ℕ} (hn : 1 ≤ n) :
    IsIntegralCurve (singularOrbitK1Plus n) (fun _ ↦ chartK1Field n) := by
  intro ξ
  have hexp_deriv : HasDerivAt (fun t ↦ Real.exp (√(1 + (n : ℝ)) * t))
      (√(1 + (n : ℝ)) * Real.exp (√(1 + (n : ℝ)) * ξ)) ξ := by
    have hlin : HasDerivAt (fun t ↦ √(1 + (n : ℝ)) * t) (√(1 + (n : ℝ))) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (√(1 + (n : ℝ)))
    simpa [mul_comm] using hlin.exp
  have hw_deriv : HasDerivAt (fun t ↦ (singularOrbitK1Plus n t).2.1)
      (pertAlpha n * (√(1 + (n : ℝ)) * Real.exp (√(1 + (n : ℝ)) * ξ))) ξ :=
    (hexp_deriv.const_mul (pertAlpha n)).const_add (minWaveSpeed n)
  refine ((hasDerivAt_const ξ (0 : ℝ)).prodMk (hw_deriv.prodMk hexp_deriv)).congr_deriv ?_
  dsimp only
  rw [singularOrbitK1Plus_def, chartK1Field_r_zero hn]
  have h1 : √(1 + (n : ℝ)) * minWaveSpeed n - 1 = 0 := by linarith [sqrt_mul_minWaveSpeed n]
  ext
  · simp
  · simp only [chartK1LimRZero_def]; linear_combination -h1
  · simp

/-- Backward limit $\lim_{\xi \to -\infty} \Gamma_1^+(\xi) = P_1 = (0, c_{\min}, 0)$. -/
theorem tendsto_singularOrbitK1Plus_atBot (n : ℕ) :
    Tendsto (singularOrbitK1Plus n) atBot (𝓝 (equilP1 n)) := by
  have hpos : (0 : ℝ) < √(1 + (n : ℝ)) := Real.sqrt_pos.mpr (one_add_natCast_pos_so n)
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (√(1 + (n : ℝ)) * ξ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot hpos tendsto_id)
  have hw : Tendsto (fun ξ ↦ (singularOrbitK1Plus n ξ).2.1) atBot (𝓝 (minWaveSpeed n)) := by
    simpa [singularOrbitK1Plus_def] using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  rw [equilP1_def]
  exact tendsto_const_nhds.prodMk_nhds (hw.prodMk_nhds hexp)

/-- Exit section $\Sigma_1^{\rm out} = \{(r_1, w_1, \rho) \mid r_1 \in [0, r_0],\,
w_1 \in [0, w_0]\}$ in chart $K_1$. -/
def sectionK1Out (r₀ w₀ ρ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 r₀ ∧ p.2.1 ∈ Icc 0 w₀ ∧ p.2.2 = ρ}

/-- Definitional unfolding of `sectionK1Out`. -/
theorem sectionK1Out_def (r₀ w₀ ρ : ℝ) :
    sectionK1Out r₀ w₀ ρ = {p | p.1 ∈ Icc 0 r₀ ∧ p.2.1 ∈ Icc 0 w₀ ∧ p.2.2 = ρ} := rfl

@[simp, grind =] theorem mem_sectionK1Out_iff {r₀ w₀ ρ : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ sectionK1Out r₀ w₀ ρ ↔ p.1 ∈ Icc 0 r₀ ∧ p.2.1 ∈ Icc 0 w₀ ∧ p.2.2 = ρ := Iff.rfl

/-- Exit point $P_1^{\rm out} = (0, c_{\min} + \alpha(n)\rho, \rho)$ of $\Gamma_1^+$ on
$\Sigma_1^{\rm out}$. -/
noncomputable def exitPointK1Out (n : ℕ) (ρ : ℝ) : ℝ × ℝ × ℝ :=
  (0, minWaveSpeed n + pertAlpha n * ρ, ρ)

/-- Definitional unfolding of `exitPointK1Out`. -/
theorem exitPointK1Out_def (n : ℕ) (ρ : ℝ) :
    exitPointK1Out n ρ = (0, minWaveSpeed n + pertAlpha n * ρ, ρ) := rfl

@[simp, grind =] theorem exitPointK1Out_apply (n : ℕ) (ρ : ℝ) :
    exitPointK1Out n ρ = (0, minWaveSpeed n + pertAlpha n * ρ, ρ) := rfl

/-- For $\rho > 0$, `singularOrbitK1Plus n` passes through `exitPointK1Out n ρ` at
$\xi = \frac{\ln \rho}{\sqrt{1+n}}$. -/
theorem singularOrbitK1Plus_hits_exitPointK1Out (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    singularOrbitK1Plus n (Real.log ρ / √(1 + (n : ℝ))) = exitPointK1Out n ρ := by
  have hs_ne : √(1 + (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (one_add_natCast_pos_so n)).ne'
  rw [singularOrbitK1Plus_def, exitPointK1Out_def, mul_div_cancel₀ _ hs_ne, Real.exp_log hρ]

/-- Membership $P_1^{\rm out} \in \Sigma_1^{\rm out}$ for $n \ge 1$, $0 \le r_0$, $0 < \rho$, and
$c_{\min} + \alpha(n)\rho \le w_0$. -/
theorem exitPointK1Out_mem_sectionK1Out {n : ℕ} (hn : 1 ≤ n) {r₀ w₀ ρ : ℝ}
    (hr₀ : 0 ≤ r₀) (hρ : 0 < ρ) (hw₀ : minWaveSpeed n + pertAlpha n * ρ ≤ w₀) :
    exitPointK1Out n ρ ∈ sectionK1Out r₀ w₀ ρ := by
  have hw_nonneg : 0 ≤ minWaveSpeed n + pertAlpha n * ρ := by
    have := minWaveSpeed_pos n; have := pertAlpha_pos hn; positivity
  exact ⟨⟨le_rfl, hr₀⟩, ⟨hw_nonneg, hw₀⟩, rfl⟩

/-- Leading-order matching coefficient limit
$\lim_{r_1 \to 0^+} \frac{\int_{r_1}^1 (1 - s^n)^{(1+n)/n}\,\mathrm{d}s}{(1 - r_1^n)^{(1+n)/n}}
= \alpha(n)$ for $n \ge 1$. -/
theorem tendsto_pertOuterCoeff_nhdsGT_zero {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r₁ : ℝ ↦
      (∫ s in r₁..1, (1 - s ^ n) ^ (((1 : ℝ) + n) / n)) /
        (1 - r₁ ^ n) ^ (((1 : ℝ) + n) / n)) (𝓝[>] 0) (𝓝 (pertAlpha n)) := by
  refine (tendsto_mul_pertProfileH1_nhdsGT_zero hn).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r₁ (hr₁ : 0 < r₁)
  rw [pertProfileH1_def, mul_div_assoc', mul_div_mul_left _ _ hr₁.ne']

/-! ### 2. Chart $K_2$ Singular Subsystem, $\Gamma_2$, Separatrix $W_2^{\rm s}(Q_2^0)$, and Exit -/

/-- Singular-limit subsystem of `chartK2Field n` on the blow-up sphere $\{r_2 = 0\}$. -/
noncomputable def chartK2LimRZero (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-minWaveSpeed n * p.1, minWaveSpeed n * p.2 - p.1 ^ n)

/-- Definitional unfolding of `chartK2LimRZero`. -/
theorem chartK2LimRZero_def (n : ℕ) (p : ℝ × ℝ) :
    chartK2LimRZero n p = (-minWaveSpeed n * p.1, minWaveSpeed n * p.2 - p.1 ^ n) := rfl

@[simp, grind =] theorem chartK2LimRZero_apply (n : ℕ) (p : ℝ × ℝ) :
    chartK2LimRZero n p = (-minWaveSpeed n * p.1, minWaveSpeed n * p.2 - p.1 ^ n) := rfl

/-- Projection of `chartK2Field n` onto $\{r_2 = 0\}$ for $n \ge 1$. -/
theorem chartK2Field_r_zero {n : ℕ} (hn : 1 ≤ n) (u₂ w₂ : ℝ) :
    chartK2Field n (u₂, w₂, 0) =
      ((chartK2LimRZero n (u₂, w₂)).1, (chartK2LimRZero n (u₂, w₂)).2, 0) := by
  have h0n : (0 : ℝ) ^ n = 0 := zero_pow (by omega)
  have h01n : (0 : ℝ) ^ (1 + n) = 0 := zero_pow (by omega)
  ext
  · simp only [chartK2Field_def, chartK2LimRZero_def, h0n]; ring
  · simp [h0n, h01n]
  · simp

/-- Entry point $P_2^{\rm in} = (\rho^{-1/(1+n)}, \rho^{-n/(1+n)}(c_{\min} + \alpha(n)\rho), 0)$
on $\Sigma_2^{\rm in} = \kappa_{12}(\Sigma_1^{\rm out})$. -/
noncomputable def entryPointK2In (n : ℕ) (ρ : ℝ) : ℝ × ℝ × ℝ :=
  (1 / ρ ^ (1 / (1 + (n : ℝ))),
    (1 / ρ ^ ((n : ℝ) / (1 + (n : ℝ)))) * (minWaveSpeed n + pertAlpha n * ρ), 0)

/-- Definitional unfolding of `entryPointK2In`. -/
theorem entryPointK2In_def (n : ℕ) (ρ : ℝ) :
    entryPointK2In n ρ = (1 / ρ ^ (1 / (1 + (n : ℝ))),
      (1 / ρ ^ ((n : ℝ) / (1 + (n : ℝ)))) * (minWaveSpeed n + pertAlpha n * ρ), 0) := rfl

@[simp, grind =] theorem entryPointK2In_apply (n : ℕ) (ρ : ℝ) :
    entryPointK2In n ρ = (1 / ρ ^ (1 / (1 + (n : ℝ))),
      (1 / ρ ^ ((n : ℝ) / (1 + (n : ℝ)))) * (minWaveSpeed n + pertAlpha n * ρ), 0) := rfl

/-- Transition compatibility $\kappa_{12}(P_1^{\rm out}) = P_2^{\rm in}$. -/
theorem transitionK12_exitPointK1Out (n : ℕ) (ρ : ℝ) :
    transitionK12 n (exitPointK1Out n ρ) = entryPointK2In n ρ := by
  ext
  · simp
  · simp only [transitionK12_def, exitPointK1Out_def, entryPointK2In_def]; ring
  · simp

/-- Singular orbit $\Gamma_2(\xi) = (e^{-c_{\min}\xi},
c_{\min} e^{-n c_{\min}\xi} + \alpha(n) e^{c_{\min}\xi}, 0)$ in chart $K_2$. -/
noncomputable def singularOrbitK2 (n : ℕ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.exp (-minWaveSpeed n * ξ),
    minWaveSpeed n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ) +
      pertAlpha n * Real.exp (minWaveSpeed n * ξ), 0)

/-- Definitional unfolding of `singularOrbitK2`. -/
theorem singularOrbitK2_def (n : ℕ) (ξ : ℝ) :
    singularOrbitK2 n ξ = (Real.exp (-minWaveSpeed n * ξ),
      minWaveSpeed n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ) +
        pertAlpha n * Real.exp (minWaveSpeed n * ξ), 0) := rfl

@[simp, grind =] theorem singularOrbitK2_apply (n : ℕ) (ξ : ℝ) :
    singularOrbitK2 n ξ = (Real.exp (-minWaveSpeed n * ξ),
      minWaveSpeed n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ) +
        pertAlpha n * Real.exp (minWaveSpeed n * ξ), 0) := rfl

/-- For $n \ge 1$, `singularOrbitK2 n` is a global integral curve of `chartK2Field n`. -/
theorem isIntegralCurve_singularOrbitK2 {n : ℕ} (hn : 1 ≤ n) :
    IsIntegralCurve (singularOrbitK2 n) (fun _ ↦ chartK2Field n) := by
  intro ξ
  have hu_deriv : HasDerivAt (fun t ↦ (singularOrbitK2 n t).1)
      (-minWaveSpeed n * Real.exp (-minWaveSpeed n * ξ)) ξ := by
    have hlin : HasDerivAt (fun t ↦ -minWaveSpeed n * t) (-minWaveSpeed n) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (-minWaveSpeed n)
    simpa [singularOrbitK2_def, mul_comm] using hlin.exp
  have he1 : HasDerivAt (fun t ↦ Real.exp (-(n : ℝ) * minWaveSpeed n * t))
      (-(n : ℝ) * minWaveSpeed n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ)) ξ := by
    have hlin : HasDerivAt (fun t ↦ -(n : ℝ) * minWaveSpeed n * t)
        (-(n : ℝ) * minWaveSpeed n) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (-(n : ℝ) * minWaveSpeed n)
    simpa [mul_comm] using hlin.exp
  have he2 : HasDerivAt (fun t ↦ Real.exp (minWaveSpeed n * t))
      (minWaveSpeed n * Real.exp (minWaveSpeed n * ξ)) ξ := by
    have hlin : HasDerivAt (fun t ↦ minWaveSpeed n * t) (minWaveSpeed n) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (minWaveSpeed n)
    simpa [mul_comm] using hlin.exp
  have hw_deriv : HasDerivAt (fun t ↦ (singularOrbitK2 n t).2.1)
      (minWaveSpeed n * (-(n : ℝ) * minWaveSpeed n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ)) +
        pertAlpha n * (minWaveSpeed n * Real.exp (minWaveSpeed n * ξ))) ξ :=
    (he1.const_mul (minWaveSpeed n)).add (he2.const_mul (pertAlpha n))
  refine (hu_deriv.prodMk (hw_deriv.prodMk (hasDerivAt_const ξ (0 : ℝ)))).congr_deriv ?_
  dsimp only
  rw [singularOrbitK2_def, chartK2Field_r_zero hn]
  have hexp_pow : (Real.exp (-minWaveSpeed n * ξ)) ^ n =
      Real.exp (-(n : ℝ) * minWaveSpeed n * ξ) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsq : (1 + (n : ℝ)) * minWaveSpeed n ^ 2 = 1 := one_add_mul_minWaveSpeed_sq n
  ext
  · simp
  · simp only [chartK2LimRZero_def, hexp_pow]
    linear_combination -Real.exp (-(n : ℝ) * minWaveSpeed n * ξ) * hsq
  · simp

/-- Graph relation $w_2(\xi) = c_{\min} u_2(\xi)^n + \frac{\alpha(n)}{u_2(\xi)}$ along
`singularOrbitK2 n`. -/
theorem singularOrbitK2_snd_eq (n : ℕ) (ξ : ℝ) :
    (singularOrbitK2 n ξ).2.1 =
      minWaveSpeed n * (singularOrbitK2 n ξ).1 ^ n + pertAlpha n / (singularOrbitK2 n ξ).1 := by
  have hexp_pow : (Real.exp (-minWaveSpeed n * ξ)) ^ n =
      Real.exp (-(n : ℝ) * minWaveSpeed n * ξ) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hexp_inv : pertAlpha n / Real.exp (-minWaveSpeed n * ξ) =
      pertAlpha n * Real.exp (minWaveSpeed n * ξ) := by
    rw [neg_mul, Real.exp_neg, div_inv_eq_mul]
  rw [singularOrbitK2_def, hexp_pow, hexp_inv]

/-- For $\rho > 0$, `singularOrbitK2 n` passes through `entryPointK2In n ρ` at
$\xi = \frac{\ln \rho}{(1 + n) c_{\min}}$. -/
theorem singularOrbitK2_passes_entryPointK2In (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    singularOrbitK2 n (Real.log ρ / ((1 + (n : ℝ)) * minWaveSpeed n)) = entryPointK2In n ρ := by
  have hc_ne : minWaveSpeed n ≠ 0 := minWaveSpeed_ne_zero n
  have h1n_ne : (1 + (n : ℝ)) ≠ 0 := (one_add_natCast_pos_so n).ne'
  let ξ₀ : ℝ := Real.log ρ / ((1 + (n : ℝ)) * minWaveSpeed n)
  have hu : Real.exp (-minWaveSpeed n * ξ₀) = 1 / ρ ^ (1 / (1 + (n : ℝ))) := by
    have harg : -minWaveSpeed n * ξ₀ = Real.log ρ * -(1 / (1 + (n : ℝ))) := by
      dsimp only [ξ₀]; field_simp [hc_ne, h1n_ne]
    rw [harg, ← Real.rpow_def_of_pos hρ, Real.rpow_neg hρ.le, inv_eq_one_div]
  have hw1 : Real.exp (-(n : ℝ) * minWaveSpeed n * ξ₀) =
      1 / ρ ^ ((n : ℝ) / (1 + (n : ℝ))) := by
    have harg : -(n : ℝ) * minWaveSpeed n * ξ₀ = Real.log ρ * -((n : ℝ) / (1 + (n : ℝ))) := by
      dsimp only [ξ₀]; field_simp [hc_ne, h1n_ne]
    rw [harg, ← Real.rpow_def_of_pos hρ, Real.rpow_neg hρ.le, inv_eq_one_div]
  have hw2 : Real.exp (minWaveSpeed n * ξ₀) = (1 / ρ ^ ((n : ℝ) / (1 + (n : ℝ)))) * ρ := by
    have harg : minWaveSpeed n * ξ₀ = Real.log ρ * (1 - (n : ℝ) / (1 + (n : ℝ))) := by
      dsimp only [ξ₀]; field_simp [hc_ne, h1n_ne]; ring
    rw [harg, ← Real.rpow_def_of_pos hρ, Real.rpow_sub hρ, Real.rpow_one,
      div_eq_mul_inv, mul_comm, inv_eq_one_div]
  rw [singularOrbitK2_def, entryPointK2In_def]
  change (Real.exp (-minWaveSpeed n * ξ₀),
    minWaveSpeed n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ₀) +
      pertAlpha n * Real.exp (minWaveSpeed n * ξ₀), 0) = _
  rw [hu, hw1, hw2]; ext <;> simp; ring

/-- Stable separatrix $W_2^{\rm s}(Q_2^0) = \{(e^{-c_{\min}\xi}, c_{\min} e^{-n c_{\min}\xi}, 0)\}$
of the origin $Q_2^0 = (0, 0, 0)$ in chart $K_2$. -/
noncomputable def stableSeparatrixK2 (n : ℕ) (ξ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.exp (-minWaveSpeed n * ξ), minWaveSpeed n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ), 0)

/-- Definitional unfolding of `stableSeparatrixK2`. -/
theorem stableSeparatrixK2_def (n : ℕ) (ξ : ℝ) :
    stableSeparatrixK2 n ξ =
      (Real.exp (-minWaveSpeed n * ξ),
        minWaveSpeed n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ), 0) := rfl

@[simp, grind =] theorem stableSeparatrixK2_apply (n : ℕ) (ξ : ℝ) :
    stableSeparatrixK2 n ξ =
      (Real.exp (-minWaveSpeed n * ξ),
        minWaveSpeed n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ), 0) := rfl

/-- For $n \ge 1$, `stableSeparatrixK2 n` is a global integral curve of `chartK2Field n`. -/
theorem isIntegralCurve_stableSeparatrixK2 {n : ℕ} (hn : 1 ≤ n) :
    IsIntegralCurve (stableSeparatrixK2 n) (fun _ ↦ chartK2Field n) := by
  intro ξ
  have hu_deriv : HasDerivAt (fun t ↦ (stableSeparatrixK2 n t).1)
      (-minWaveSpeed n * Real.exp (-minWaveSpeed n * ξ)) ξ := by
    have hlin : HasDerivAt (fun t ↦ -minWaveSpeed n * t) (-minWaveSpeed n) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (-minWaveSpeed n)
    simpa [stableSeparatrixK2_def, mul_comm] using hlin.exp
  have he1 : HasDerivAt (fun t ↦ Real.exp (-(n : ℝ) * minWaveSpeed n * t))
      (-(n : ℝ) * minWaveSpeed n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ)) ξ := by
    have hlin : HasDerivAt (fun t ↦ -(n : ℝ) * minWaveSpeed n * t)
        (-(n : ℝ) * minWaveSpeed n) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (-(n : ℝ) * minWaveSpeed n)
    simpa [mul_comm] using hlin.exp
  refine (hu_deriv.prodMk ((he1.const_mul (minWaveSpeed n)).prodMk
    (hasDerivAt_const ξ (0 : ℝ)))).congr_deriv ?_
  dsimp only
  rw [stableSeparatrixK2_def, chartK2Field_r_zero hn]
  have hexp_pow : (Real.exp (-minWaveSpeed n * ξ)) ^ n =
      Real.exp (-(n : ℝ) * minWaveSpeed n * ξ) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hsq : (1 + (n : ℝ)) * minWaveSpeed n ^ 2 = 1 := one_add_mul_minWaveSpeed_sq n
  ext
  · simp
  · simp only [chartK2LimRZero_def, hexp_pow]
    linear_combination -Real.exp (-(n : ℝ) * minWaveSpeed n * ξ) * hsq
  · simp

/-- Forward limit $\lim_{\xi \to +\infty} W_2^{\rm s}(Q_2^0)(\xi) = Q_2^0 = (0, 0, 0)$
($n \ge 1$). -/
theorem tendsto_stableSeparatrixK2_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (stableSeparatrixK2 n) atTop (𝓝 equilQ2Zero) := by
  have hc_neg : -minWaveSpeed n < 0 := neg_lt_zero.mpr (minWaveSpeed_pos n)
  have hnc_neg : -(n : ℝ) * minWaveSpeed n < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Nat.cast_pos.mpr hn)) (minWaveSpeed_pos n)
  have hu : Tendsto (fun ξ ↦ (stableSeparatrixK2 n ξ).1) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hc_neg tendsto_id)
  have hw : Tendsto (fun ξ ↦ (stableSeparatrixK2 n ξ).2.1) atTop (𝓝 0) := by
    simpa [stableSeparatrixK2_def] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hnc_neg tendsto_id))
  rw [equilQ2Zero_def]
  exact hu.prodMk_nhds (hw.prodMk_nhds tendsto_const_nhds)

/-- Strict separation: $\Gamma_2$ lies strictly above the stable separatrix
$w_2 = c_{\min} u_2^n$ for all $\xi \in \mathbb{R}$ and $n \ge 1$. -/
theorem stableSeparatrixK2_lt_singularOrbitK2 {n : ℕ} (hn : 1 ≤ n) (ξ : ℝ) :
    minWaveSpeed n * (singularOrbitK2 n ξ).1 ^ n < (singularOrbitK2 n ξ).2.1 := by
  rw [singularOrbitK2_snd_eq]
  have hpos : 0 < pertAlpha n / (singularOrbitK2 n ξ).1 :=
    div_pos (pertAlpha_pos hn) (Real.exp_pos _)
  linarith

/-- Exact closed-form solution on $\{r_2 = 0\}$ in chart $K_2$ for any integral curve $\gamma$
of `chartK2Field n` ($n \ge 1$) with $(\gamma(0)).2.2 = 0$. -/
theorem chartK2_below_separatrix_formula {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : IsIntegralCurve γ (fun _ ↦ chartK2Field n)) (hr₀ : (γ 0).2.2 = 0) (ξ : ℝ) :
    (γ ξ).1 = (γ 0).1 * Real.exp (-minWaveSpeed n * ξ) ∧
      (γ ξ).2.1 = minWaveSpeed n * (γ 0).1 ^ n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ) +
        ((γ 0).2.1 - minWaveSpeed n * (γ 0).1 ^ n) * Real.exp (minWaveSpeed n * ξ) := by
  have hr_all : ∀ t : ℝ, (γ t).2.2 = 0 := fun t ↦ by
    have hderiv : ∀ s : ℝ, HasDerivAt (fun x ↦ (γ x).2.2) 0 s := fun s ↦ by
      simpa [chartK2Field_def] using (hγ s).hasFDerivAt.snd.snd.hasDerivAt
    exact (eq_of_hasDerivAt_zero_so hderiv t 0).trans hr₀
  have hu_ode : ∀ s : ℝ, HasDerivAt (fun x ↦ (γ x).1) (-minWaveSpeed n * (γ s).1) s := by
    intro s
    have h := (hγ s).hasFDerivAt.fst.hasDerivAt
    have hprod : γ s = ((γ s).1, (γ s).2.1, 0) := by ext <;> simp [hr_all s]
    dsimp only at h
    rw [hprod, chartK2Field_r_zero hn] at h
    simpa [chartK2LimRZero_def] using h
  have hw_ode : ∀ s : ℝ,
      HasDerivAt (fun x ↦ (γ x).2.1) (minWaveSpeed n * (γ s).2.1 - (γ s).1 ^ n) s := by
    intro s
    have h := (hγ s).hasFDerivAt.snd.fst.hasDerivAt
    have hprod : γ s = ((γ s).1, (γ s).2.1, 0) := by ext <;> simp [hr_all s]
    dsimp only at h
    rw [hprod, chartK2Field_r_zero hn] at h
    simpa [chartK2LimRZero_def] using h
  have hu_const : ∀ s : ℝ,
      HasDerivAt (fun x ↦ Real.exp (minWaveSpeed n * x) * (γ x).1) 0 s := by
    intro s
    have hexp : HasDerivAt (fun x ↦ Real.exp (minWaveSpeed n * x))
        (minWaveSpeed n * Real.exp (minWaveSpeed n * s)) s := by
      have hlin : HasDerivAt (fun x ↦ minWaveSpeed n * x) (minWaveSpeed n) s := by
        simpa using (hasDerivAt_id s).const_mul (minWaveSpeed n)
      simpa [mul_comm] using hlin.exp
    refine (hexp.mul (hu_ode s)).congr_deriv ?_; ring
  have hu_eq : (γ ξ).1 = (γ 0).1 * Real.exp (-minWaveSpeed n * ξ) := by
    have h0 := eq_of_hasDerivAt_zero_so hu_const ξ 0
    simp only [mul_zero, Real.exp_zero, one_mul] at h0
    calc
      (γ ξ).1 = Real.exp (-minWaveSpeed n * ξ) * (Real.exp (minWaveSpeed n * ξ) * (γ ξ).1) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ = (γ 0).1 * Real.exp (-minWaveSpeed n * ξ) := by rw [h0, mul_comm]
  have hgap_const : ∀ s : ℝ, HasDerivAt
      (fun x ↦ Real.exp (-minWaveSpeed n * x) * ((γ x).2.1 - minWaveSpeed n * (γ x).1 ^ n))
      0 s := by
    intro s
    have hexp : HasDerivAt (fun x ↦ Real.exp (-minWaveSpeed n * x))
        (-minWaveSpeed n * Real.exp (-minWaveSpeed n * s)) s := by
      have hlin : HasDerivAt (fun x ↦ -minWaveSpeed n * x) (-minWaveSpeed n) s := by
        simpa using (hasDerivAt_id s).const_mul (-minWaveSpeed n)
      simpa [mul_comm] using hlin.exp
    have hpow : HasDerivAt (fun x ↦ (γ x).1 ^ n)
        ((n : ℝ) * (γ s).1 ^ (n - 1) * (-minWaveSpeed n * (γ s).1)) s :=
      (hu_ode s).fun_pow n
    have hpow_simpl : (n : ℝ) * (γ s).1 ^ (n - 1) * (-minWaveSpeed n * (γ s).1) =
        -(n : ℝ) * minWaveSpeed n * (γ s).1 ^ n := by
      have h1 : (γ s).1 ^ (n - 1) * (γ s).1 = (γ s).1 ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      calc
        (n : ℝ) * (γ s).1 ^ (n - 1) * (-minWaveSpeed n * (γ s).1)
            = -(n : ℝ) * minWaveSpeed n * ((γ s).1 ^ (n - 1) * (γ s).1) := by ring
        _ = -(n : ℝ) * minWaveSpeed n * (γ s).1 ^ n := by rw [h1]
    have hdiff : HasDerivAt (fun x ↦ (γ x).2.1 - minWaveSpeed n * (γ x).1 ^ n)
        (minWaveSpeed n * (γ s).2.1 - (γ s).1 ^ n -
          minWaveSpeed n * (-(n : ℝ) * minWaveSpeed n * (γ s).1 ^ n)) s := by
      rw [← hpow_simpl]
      exact (hw_ode s).sub (hpow.const_mul (minWaveSpeed n))
    refine (hexp.mul hdiff).congr_deriv ?_
    have hsq := one_add_mul_minWaveSpeed_sq n
    linear_combination Real.exp (-minWaveSpeed n * s) * (γ s).1 ^ n * hsq
  have hgap_eq : (γ ξ).2.1 - minWaveSpeed n * (γ ξ).1 ^ n =
      ((γ 0).2.1 - minWaveSpeed n * (γ 0).1 ^ n) * Real.exp (minWaveSpeed n * ξ) := by
    have h0 := eq_of_hasDerivAt_zero_so hgap_const ξ 0
    simp only [mul_zero, Real.exp_zero, one_mul] at h0
    calc
      (γ ξ).2.1 - minWaveSpeed n * (γ ξ).1 ^ n
          = Real.exp (minWaveSpeed n * ξ) *
              (Real.exp (-minWaveSpeed n * ξ) * ((γ ξ).2.1 - minWaveSpeed n * (γ ξ).1 ^ n)) := by
            rw [← mul_assoc, ← Real.exp_add,
              show minWaveSpeed n * ξ + -minWaveSpeed n * ξ = 0 by ring, Real.exp_zero, one_mul]
      _ = ((γ 0).2.1 - minWaveSpeed n * (γ 0).1 ^ n) * Real.exp (minWaveSpeed n * ξ) := by
            rw [h0, mul_comm]
  have hexp_pow : (Real.exp (-minWaveSpeed n * ξ)) ^ n =
      Real.exp (-(n : ℝ) * minWaveSpeed n * ξ) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  refine ⟨hu_eq, ?_⟩
  rw [hu_eq, mul_pow, hexp_pow] at hgap_eq
  linarith

/-- Any trajectory on $\{r_2 = 0\}$ starting strictly below the stable separatrix
$w_2(0) < c_{\min} u_2(0)^n$ eventually satisfies $w_2(\xi) < 0$ as $\xi \to +\infty$. -/
theorem chartK2_below_separatrix_eventually_neg {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : IsIntegralCurve γ (fun _ ↦ chartK2Field n)) (hr₀ : (γ 0).2.2 = 0)
    (hbelow : (γ 0).2.1 < minWaveSpeed n * (γ 0).1 ^ n) :
    ∀ᶠ ξ in atTop, (γ ξ).2.1 < 0 := by
  have hc_pos : 0 < minWaveSpeed n := minWaveSpeed_pos n
  have hnc_neg : -(n : ℝ) * minWaveSpeed n < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Nat.cast_pos.mpr hn)) hc_pos
  have hlim1 : Tendsto
      (fun ξ ↦ minWaveSpeed n * (γ 0).1 ^ n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hnc_neg tendsto_id))
  have hlim2 : Tendsto
      (fun ξ ↦ ((γ 0).2.1 - minWaveSpeed n * (γ 0).1 ^ n) * Real.exp (minWaveSpeed n * ξ))
      atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hbelow)
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hc_pos tendsto_id))
  have hsum : Tendsto (fun ξ ↦
      minWaveSpeed n * (γ 0).1 ^ n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ) +
        ((γ 0).2.1 - minWaveSpeed n * (γ 0).1 ^ n) * Real.exp (minWaveSpeed n * ξ))
      atTop atBot :=
    Tendsto.add_atBot hlim1 hlim2
  filter_upwards [hsum.eventually (eventually_lt_atBot (0 : ℝ))] with ξ hlt
  rw [(chartK2_below_separatrix_formula hn hγ hr₀ ξ).2]
  exact hlt

/-- Any trajectory on $\{r_2 = 0\}$ starting in the strip $0 < w_2(0) < c_{\min} u_2(0)^n$
below the stable separatrix crosses $w_2 = 0$ in finite positive time $\xi > 0$. -/
theorem chartK2_below_separatrix_exists_zero {n : ℕ} (hn : 1 ≤ n) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : IsIntegralCurve γ (fun _ ↦ chartK2Field n)) (hr₀ : (γ 0).2.2 = 0)
    (hw₀ : 0 < (γ 0).2.1) (hbelow : (γ 0).2.1 < minWaveSpeed n * (γ 0).1 ^ n) :
    ∃ ξ > 0, (γ ξ).2.1 = 0 := by
  have hcont : Continuous (fun ξ ↦ (γ ξ).2.1) := by
    have hfun : (fun ξ ↦ (γ ξ).2.1) = fun ξ ↦
        minWaveSpeed n * (γ 0).1 ^ n * Real.exp (-(n : ℝ) * minWaveSpeed n * ξ) +
          ((γ 0).2.1 - minWaveSpeed n * (γ 0).1 ^ n) * Real.exp (minWaveSpeed n * ξ) :=
      funext fun ξ ↦ (chartK2_below_separatrix_formula hn hγ hr₀ ξ).2
    rw [hfun]; fun_prop
  obtain ⟨ξ₁, hξ₁_pos, hξ₁_neg⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (chartK2_below_separatrix_eventually_neg hn hγ hr₀ hbelow)).exists
  have hmem : (0 : ℝ) ∈ Icc (γ ξ₁).2.1 (γ 0).2.1 := ⟨hξ₁_neg.le, hw₀.le⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := intermediate_value_Icc' hξ₁_pos.le hcont.continuousOn hmem
  refine ⟨ξ, ?_, hξ_eq⟩
  rcases eq_or_lt_of_le hξ_mem.1 with rfl | hpos
  · linarith
  · exact hpos

/-- Exit section $\Sigma_2^{\rm out} = \{(u_2, 1/\delta, r_2) \mid u_2 \in [0, u_0],\,
r_2 \in [0, r_0]\}$ in chart $K_2$. -/
def sectionK2Out (u₀ δ r₀ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 u₀ ∧ p.2.1 = 1 / δ ∧ p.2.2 ∈ Icc 0 r₀}

/-- Definitional unfolding of `sectionK2Out`. -/
theorem sectionK2Out_def (u₀ δ r₀ : ℝ) :
    sectionK2Out u₀ δ r₀ = {p | p.1 ∈ Icc 0 u₀ ∧ p.2.1 = 1 / δ ∧ p.2.2 ∈ Icc 0 r₀} := rfl

@[simp, grind =] theorem mem_sectionK2Out_iff {u₀ δ r₀ : ℝ} {p : ℝ × ℝ × ℝ} :
    p ∈ sectionK2Out u₀ δ r₀ ↔ p.1 ∈ Icc 0 u₀ ∧ p.2.1 = 1 / δ ∧ p.2.2 ∈ Icc 0 r₀ := Iff.rfl

/-- Explicit smallness threshold for $\delta > 0$ guaranteeing existence and uniqueness of the
smaller exit root $u_2^{\rm out}(\delta) \in [\alpha(n)\delta, 2\alpha(n)\delta]$ and
forward convergence of $\Gamma_3^-(\delta)$ to $P_3$. -/
noncomputable def smallExitThreshold (n : ℕ) : ℝ :=
  (1 / ((n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n)) ^ (1 / (1 + (n : ℝ)))

/-- Definitional unfolding of `smallExitThreshold`. -/
theorem smallExitThreshold_def (n : ℕ) :
    smallExitThreshold n =
      (1 / ((n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n)) ^
        (1 / (1 + (n : ℝ))) := rfl

/-- For $n \ge 1$, `smallExitThreshold n` is strictly positive. -/
theorem smallExitThreshold_pos {n : ℕ} (hn : 1 ≤ n) : 0 < smallExitThreshold n := by
  rw [smallExitThreshold_def]
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα : 0 < pertAlpha n := pertAlpha_pos hn
  have hc : 0 < minWaveSpeed n := minWaveSpeed_pos n
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Bound $(n \cdot 2^{n+1} c_{\min} \alpha(n)^n) \delta^{1+n} \le 1$ for
$0 < \delta \le \delta_0(n)$. -/
theorem smallExitThreshold_bound {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) :
    (n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n) ≤ 1 := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα : 0 < pertAlpha n := pertAlpha_pos hn
  have hc : 0 < minWaveSpeed n := minWaveSpeed_pos n
  have hC_pos : 0 < (n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n := by positivity
  have hpow : δ ^ (1 + n) ≤ smallExitThreshold n ^ (1 + n) := pow_le_pow_left₀ hδ.le hδ_le _
  have hthr_pow : smallExitThreshold n ^ (1 + n) =
      1 / ((n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n) := by
    rw [smallExitThreshold_def, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel (one_add_natCast_pos_so n).ne',
      Real.rpow_one]
  rw [hthr_pow] at hpow
  calc
    (n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n)
        ≤ (n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n *
            (1 / ((n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n)) :=
          mul_le_mul_of_nonneg_left hpow hC_pos.le
    _ = 1 := mul_one_div_cancel hC_pos.ne'

/-- Existence and uniqueness of the smaller exit root $u_2^{\rm out}(\delta) \in
(0, 2\alpha(n)\delta]$ solving $\frac{1}{\delta} = c_{\min} u^n + \frac{\alpha(n)}{u}$. -/
theorem existsUnique_exitU2Out {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) :
    ∃! u : ℝ, u ∈ Ioc 0 (2 * pertAlpha n * δ) ∧
      1 / δ = minWaveSpeed n * u ^ n + pertAlpha n / u := by
  have hα : 0 < pertAlpha n := pertAlpha_pos hn
  have hc : 0 < minWaveSpeed n := minWaveSpeed_pos n
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsmall := smallExitThreshold_bound hn hδ hδ_le
  let a : ℝ := pertAlpha n * δ
  let b : ℝ := 2 * pertAlpha n * δ
  have ha_pos : 0 < a := mul_pos hα hδ
  have hb_pos : 0 < b := by dsimp only [b]; positivity
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  let g : ℝ → ℝ := fun u ↦ minWaveSpeed n * u ^ n + pertAlpha n / u
  have hga : 1 / δ ≤ g a := by
    dsimp only [g, a]
    have hdiv : pertAlpha n / (pertAlpha n * δ) = 1 / δ := by field_simp [hα.ne', hδ.ne']
    have hterm : 0 ≤ minWaveSpeed n * (pertAlpha n * δ) ^ n := by positivity
    linarith
  have hgb : g b ≤ 1 / δ := by
    dsimp only [g, b]
    have hdiv : pertAlpha n / (2 * pertAlpha n * δ) = 1 / (2 * δ) := by
      field_simp [hα.ne', hδ.ne']
    have hpow : (2 * pertAlpha n * δ) ^ n = 2 ^ n * pertAlpha n ^ n * δ ^ n := by ring
    have h2n : 2 ^ n * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) * (2 ^ n * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n)) ≤
          (n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hnonneg : 0 ≤ 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n) := by
          positivity
        calc
          (2 : ℝ) * (2 ^ n * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n))
              = 1 * (2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n)) := by
                rw [pow_succ]; ring
          _ ≤ (n : ℝ) * (2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n)) :=
                mul_le_mul_of_nonneg_right hn1 hnonneg
          _ = (n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n) := by ring
      linarith
    have hbound1 : minWaveSpeed n * (2 ^ n * pertAlpha n ^ n * δ ^ n) ≤ 1 / (2 * δ) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        minWaveSpeed n * (2 ^ n * pertAlpha n ^ n * δ ^ n) * (2 * δ)
            = 2 * (2 ^ n * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n)) := by
              rw [pow_add, pow_one]; ring
        _ ≤ 2 * (1 / 2) := by linarith
        _ = 1 := by norm_num
    have hhalf : 1 / (2 * δ) + 1 / (2 * δ) = 1 / δ := by ring
    rw [hdiv, hpow]; linarith
  have hcont : ContinuousOn g (Icc a b) := by
    refine (continuousOn_const.mul (continuousOn_id.pow n)).add ?_
    exact continuousOn_const.div continuousOn_id fun x hx ↦ (ha_pos.trans_le hx.1).ne'
  obtain ⟨u, hu_Icc, hu_eq_g⟩ := intermediate_value_Icc' hab hcont ⟨hgb, hga⟩
  have hu_mem : u ∈ Ioc 0 (2 * pertAlpha n * δ) := ⟨ha_pos.trans_le hu_Icc.1, hu_Icc.2⟩
  have hu_eq : 1 / δ = minWaveSpeed n * u ^ n + pertAlpha n / u := hu_eq_g.symm
  refine ⟨u, ⟨hu_mem, hu_eq⟩, ?_⟩
  intro v ⟨hv_mem, hv_eq⟩
  clear hu_Icc hu_eq_g
  by_contra hne
  have huv_ne_pair : u ≠ v := fun h ↦ hne h.symm
  wlog hlt : u < v generalizing u v
  · exact this v hv_mem hv_eq u hu_mem hu_eq (Ne.symm hne) huv_ne_pair.symm
      (lt_of_le_of_ne (not_lt.mp hlt) huv_ne_pair.symm)
  have hdiff_zero : g v - g u = 0 := by dsimp only [g]; linarith [hu_eq, hv_eq]
  have hfactor : g v - g u =
      (v - u) * (minWaveSpeed n * (∑ k ∈ Finset.range n, v ^ k * u ^ (n - 1 - k)) -
        pertAlpha n / (u * v)) := by
    have huv_ne : u * v ≠ 0 := mul_ne_zero hu_mem.1.ne' hv_mem.1.ne'
    have hgeom : v ^ n - u ^ n = (v - u) * ∑ k ∈ Finset.range n, v ^ k * u ^ (n - 1 - k) :=
      (geom_sum₂_mul v u n).symm.trans (mul_comm _ _)
    have hinv_diff : pertAlpha n / v - pertAlpha n / u =
        -(pertAlpha n * (v - u) / (u * v)) := by
      field_simp [hu_mem.1.ne', hv_mem.1.ne', huv_ne]; ring
    dsimp only [g]
    calc
      minWaveSpeed n * v ^ n + pertAlpha n / v - (minWaveSpeed n * u ^ n + pertAlpha n / u)
          = minWaveSpeed n * (v ^ n - u ^ n) + (pertAlpha n / v - pertAlpha n / u) := by ring
      _ = minWaveSpeed n * ((v - u) * ∑ k ∈ Finset.range n, v ^ k * u ^ (n - 1 - k)) -
            pertAlpha n * (v - u) / (u * v) := by rw [hgeom, hinv_diff]; ring
      _ = (v - u) * (minWaveSpeed n * (∑ k ∈ Finset.range n, v ^ k * u ^ (n - 1 - k)) -
            pertAlpha n / (u * v)) := by ring
  have hsum_le : ∑ k ∈ Finset.range n, v ^ k * u ^ (n - 1 - k) ≤ (n : ℝ) * b ^ (n - 1) := by
    have hterm : ∀ k ∈ Finset.range n, v ^ k * u ^ (n - 1 - k) ≤ b ^ (n - 1) := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      calc
        v ^ k * u ^ (n - 1 - k) ≤ b ^ k * b ^ (n - 1 - k) :=
          mul_le_mul (pow_le_pow_left₀ hv_mem.1.le hv_mem.2 k)
            (pow_le_pow_left₀ hu_mem.1.le hu_mem.2 _)
            (pow_nonneg hu_mem.1.le _) (pow_nonneg hb_pos.le _)
        _ = b ^ (k + (n - 1 - k)) := (pow_add b k (n - 1 - k)).symm
        _ = b ^ (n - 1) := by congr 1; omega
    calc
      ∑ k ∈ Finset.range n, v ^ k * u ^ (n - 1 - k)
          ≤ ∑ _k ∈ Finset.range n, b ^ (n - 1) := Finset.sum_le_sum hterm
      _ = (n : ℝ) * b ^ (n - 1) := by simp
  have huv_lt : u * v < b ^ 2 := by
    have hu_lt_b : u < b := hlt.trans_le hv_mem.2
    calc
      u * v < b * b :=
        mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hu_lt_b hv_mem.2 hu_mem.1.le hb_pos
      _ = b ^ 2 := (sq b).symm
  have hquot_gt : pertAlpha n / b ^ 2 < pertAlpha n / (u * v) :=
    div_lt_div_of_pos_left hα (mul_pos hu_mem.1 hv_mem.1) huv_lt
  have hpoly_le : minWaveSpeed n * ((n : ℝ) * b ^ (n - 1)) ≤ pertAlpha n / b ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have hb_pow : b ^ (n - 1) * b ^ 2 = 2 ^ (n + 1) * pertAlpha n ^ (n + 1) * δ ^ (1 + n) := by
      have hexp_eq : n - 1 + 2 = n + 1 := by omega
      calc
        b ^ (n - 1) * b ^ 2 = b ^ (n - 1 + 2) := (pow_add b (n - 1) 2).symm
        _ = b ^ (n + 1) := by rw [hexp_eq]
        _ = (2 * pertAlpha n * δ) ^ (n + 1) := rfl
        _ = 2 ^ (n + 1) * pertAlpha n ^ (n + 1) * δ ^ (1 + n) := by rw [add_comm 1 n]; ring
    calc
      minWaveSpeed n * ((n : ℝ) * b ^ (n - 1)) * b ^ 2
          = minWaveSpeed n * (n : ℝ) * (b ^ (n - 1) * b ^ 2) := by ring
      _ = ((n : ℝ) * 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ n * δ ^ (1 + n)) *
            pertAlpha n := by rw [hb_pow, pow_succ]; ring
      _ ≤ 1 * pertAlpha n := mul_le_mul_of_nonneg_right hsmall hα.le
      _ = pertAlpha n := one_mul _
  have hneg_fac : minWaveSpeed n * (∑ k ∈ Finset.range n, v ^ k * u ^ (n - 1 - k)) -
      pertAlpha n / (u * v) < 0 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le hc.le
    linarith
  have hprod_neg : g v - g u < 0 := by
    rw [hfactor]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hneg_fac
  linarith

/-- Smaller exit root $u_2^{\rm out}(\delta) \in (0, 2\alpha(n)\delta]$ of
$\frac{1}{\delta} = c_{\min} u^n + \frac{\alpha(n)}{u}$ on $\Sigma_2^{\rm out}$. -/
noncomputable def exitU2Out (n : ℕ) (δ : ℝ) : ℝ := by
  classical
  exact if h : ∃ u : ℝ, u ∈ Ioc 0 (2 * pertAlpha n * δ) ∧
      1 / δ = minWaveSpeed n * u ^ n + pertAlpha n / u then
    Classical.choose h
  else 0

/-- Definitional unfolding of `exitU2Out`. -/
theorem exitU2Out_def (n : ℕ) (δ : ℝ) :
    exitU2Out n δ = by
      classical
      exact if h : ∃ u : ℝ, u ∈ Ioc 0 (2 * pertAlpha n * δ) ∧
          1 / δ = minWaveSpeed n * u ^ n + pertAlpha n / u then
        Classical.choose h
      else 0 := rfl

/-- Defining equation $\frac{1}{\delta} = c_{\min} (u_2^{\rm out}(\delta))^n +
\frac{\alpha(n)}{u_2^{\rm out}(\delta)}$ and interval containment for
$0 < \delta \le \delta_0(n)$. -/
theorem exitU2Out_spec {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) :
    exitU2Out n δ ∈ Ioc 0 (2 * pertAlpha n * δ) ∧
      1 / δ = minWaveSpeed n * exitU2Out n δ ^ n + pertAlpha n / exitU2Out n δ := by
  have hex : ∃ u : ℝ, u ∈ Ioc 0 (2 * pertAlpha n * δ) ∧
      1 / δ = minWaveSpeed n * u ^ n + pertAlpha n / u :=
    (existsUnique_exitU2Out hn hδ hδ_le).exists
  simp only [exitU2Out_def, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Strict positivity $0 < u_2^{\rm out}(\delta)$ for $0 < \delta \le \delta_0(n)$. -/
theorem exitU2Out_pos {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) : 0 < exitU2Out n δ :=
  (exitU2Out_spec hn hδ hδ_le).1.1

/-- Uniqueness of `exitU2Out n δ` in $(0, 2\alpha(n)\delta]$. -/
theorem exitU2Out_unique {n : ℕ} (hn : 1 ≤ n) {δ u : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) (hu_mem : u ∈ Ioc 0 (2 * pertAlpha n * δ))
    (hu_eq : 1 / δ = minWaveSpeed n * u ^ n + pertAlpha n / u) :
    u = exitU2Out n δ :=
  (existsUnique_exitU2Out hn hδ hδ_le).unique ⟨hu_mem, hu_eq⟩ (exitU2Out_spec hn hδ hδ_le)

/-- Exact residual identity $u_2^{\rm out}(\delta) - \alpha(n)\delta =
c_{\min} \delta (u_2^{\rm out}(\delta))^{n+1}$. -/
theorem exitU2Out_sub_eq {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) :
    exitU2Out n δ - pertAlpha n * δ = minWaveSpeed n * δ * exitU2Out n δ ^ (n + 1) := by
  obtain ⟨hu_mem, hu_eq⟩ := exitU2Out_spec hn hδ hδ_le
  have hu_ne : exitU2Out n δ ≠ 0 := hu_mem.1.ne'
  have hδ_ne : δ ≠ 0 := hδ.ne'
  have h1 : pertAlpha n / exitU2Out n δ = 1 / δ - minWaveSpeed n * exitU2Out n δ ^ n := by
    linarith
  have h2 : pertAlpha n * δ = exitU2Out n δ * δ * (pertAlpha n / exitU2Out n δ) := by
    field_simp [hu_ne]
  rw [h2, h1, pow_succ]; field_simp [hδ_ne]; ring

/-- Quantitative $O(\delta^{2+n})$ bracket $\alpha(n)\delta \le u_2^{\rm out}(\delta) \le
\alpha(n)\delta + 2^{n+1} c_{\min} \alpha(n)^{n+1} \delta^{2+n}$. -/
theorem exitU2Out_asymptotic_bound {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) :
    0 ≤ exitU2Out n δ - pertAlpha n * δ ∧
      exitU2Out n δ - pertAlpha n * δ ≤
        2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ (n + 1) * δ ^ (2 + n) := by
  have hsub := exitU2Out_sub_eq hn hδ hδ_le
  have hu_mem := (exitU2Out_spec hn hδ hδ_le).1
  have hu_pos : 0 < exitU2Out n δ := hu_mem.1
  have hc_pos : 0 < minWaveSpeed n := minWaveSpeed_pos n
  rw [hsub]
  refine ⟨by positivity, ?_⟩
  have hpow : exitU2Out n δ ^ (n + 1) ≤ (2 * pertAlpha n * δ) ^ (n + 1) :=
    pow_le_pow_left₀ hu_pos.le hu_mem.2 (n + 1)
  calc
    minWaveSpeed n * δ * exitU2Out n δ ^ (n + 1)
        ≤ minWaveSpeed n * δ * (2 * pertAlpha n * δ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ (n + 1) * δ ^ (2 + n) := by
          rw [show 2 + n = 1 + (n + 1) by omega, pow_add, pow_one]; ring

/-- Asymptotic expansion $u_2^{\rm out}(\delta) - \alpha(n)\delta = \mathcal{O}(\delta^{2+n})$
as $\delta \to 0^+$. -/
theorem exitU2Out_isBigO {n : ℕ} (hn : 1 ≤ n) :
    (fun δ ↦ exitU2Out n δ - pertAlpha n * δ) =O[𝓝[>] 0] (fun δ ↦ δ ^ (2 + n)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 ^ (n + 1) * minWaveSpeed n * pertAlpha n ^ (n + 1), ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (smallExitThreshold_pos hn)] with δ hδ
  obtain ⟨h0, hup⟩ := exitU2Out_asymptotic_bound hn hδ.1 hδ.2
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (pow_nonneg hδ.1.le _)]
  linarith

/-- Exit point $P_2^{\rm out} = (u_2^{\rm out}(\delta), 1/\delta, 0)$ of $\Gamma_2$ on
$\Sigma_2^{\rm out}$. -/
noncomputable def exitPointK2Out (n : ℕ) (δ : ℝ) : ℝ × ℝ × ℝ :=
  (exitU2Out n δ, 1 / δ, 0)

/-- Definitional unfolding of `exitPointK2Out`. -/
theorem exitPointK2Out_def (n : ℕ) (δ : ℝ) :
    exitPointK2Out n δ = (exitU2Out n δ, 1 / δ, 0) := rfl

@[simp, grind =] theorem exitPointK2Out_apply (n : ℕ) (δ : ℝ) :
    exitPointK2Out n δ = (exitU2Out n δ, 1 / δ, 0) := rfl

/-- For $n \ge 1$ and $0 < \delta \le \delta_0(n)$, `singularOrbitK2 n` hits `exitPointK2Out n δ`
at $\xi = -\frac{\ln u_2^{\rm out}(\delta)}{c_{\min}}$. -/
theorem singularOrbitK2_hits_exitPointK2Out {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) :
    singularOrbitK2 n (-Real.log (exitU2Out n δ) / minWaveSpeed n) = exitPointK2Out n δ := by
  have hc_ne : minWaveSpeed n ≠ 0 := minWaveSpeed_ne_zero n
  have hu_pos : 0 < exitU2Out n δ := exitU2Out_pos hn hδ hδ_le
  have hu_eq : 1 / δ = minWaveSpeed n * exitU2Out n δ ^ n + pertAlpha n / exitU2Out n δ :=
    (exitU2Out_spec hn hδ hδ_le).2
  let ξ₁ : ℝ := -Real.log (exitU2Out n δ) / minWaveSpeed n
  have h1 : (singularOrbitK2 n ξ₁).1 = exitU2Out n δ := by
    have harg : -minWaveSpeed n * ξ₁ = Real.log (exitU2Out n δ) := by
      dsimp only [ξ₁]; field_simp [hc_ne]
    rw [singularOrbitK2_def, harg, Real.exp_log hu_pos]
  have h2 : (singularOrbitK2 n ξ₁).2.1 = 1 / δ := by
    rw [singularOrbitK2_snd_eq, h1, ← hu_eq]
  ext
  · exact h1
  · exact h2
  · simp

/-- Membership $P_2^{\rm out} \in \Sigma_2^{\rm out}$ when $2\alpha(n)\delta \le u_0$ and
$0 \le r_0$. -/
theorem exitPointK2Out_mem_sectionK2Out {n : ℕ} (hn : 1 ≤ n) {u₀ δ r₀ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ smallExitThreshold n) (hu₀ : 2 * pertAlpha n * δ ≤ u₀) (hr₀ : 0 ≤ r₀) :
    exitPointK2Out n δ ∈ sectionK2Out u₀ δ r₀ := by
  have hu_mem := (exitU2Out_spec hn hδ hδ_le).1
  exact ⟨⟨hu_mem.1.le, hu_mem.2.trans hu₀⟩, rfl, ⟨le_rfl, hr₀⟩⟩

end Papers.arxiv_2608_23489
