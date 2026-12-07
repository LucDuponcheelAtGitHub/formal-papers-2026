module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liam P. McGuinness, "Genuine certifiable
   randomness from a black-box", arXiv:2603.00401 (v3), https://arxiv.org/abs/2603.00401.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00401.AntipodalMetric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Phase Harmonics, Kraus Fourier Bounds, and Discrete Phase Grids

This module formalizes the pointwise trigonometric Fourier decompositions of two-outcome and
general Kraus/POVM single-outcome squared antipodal phase loss integrands, Cauchy-Schwarz
second-harmonic lower bounds and optimal readout phase achievability, continuous uniform and
antipodal prior interval integrals, discrete harmonic sums and antipodal `Finset` first-harmonic
vanishing, the regular $N$-point and 6-point experimental phase grids $\Theta_6$, and radix-2
uniqueness characterizations from `arXiv:2603.00401v3` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_00401.phaseLossIntegrand`, `Papers.arxiv_2603_00401.krausLossIntegrand`,
  `Papers.arxiv_2603_00401.phaseLossIntegrand_eq_trig`,
  `Papers.arxiv_2603_00401.phaseLossIntegrand_half_opt_eq`,
  `Papers.arxiv_2603_00401.krausLossIntegrand_eq_trig`,
  `Papers.arxiv_2603_00401.krausLoss_bound_of_secondHarmonic`: two-outcome and Kraus/POVM loss
  integrands, Fourier decompositions, and the lower bound $c(1 - R_2)/4$ for $0 \le r \le c$.
- `Papers.arxiv_2603_00401.uniform_phaseLoss_integral`,
  `Papers.arxiv_2603_00401.uniform_krausLoss_integral`,
  `Papers.arxiv_2603_00401.antipodal_integral_cos_pi_sub_eq_zero`,
  `Papers.arxiv_2603_00401.antipodal_krausLoss_integral`: continuous interval integrals against
  the uniform density $1/2$ and arbitrary antipodally symmetric densities on $[0, 2)$.
- `Papers.arxiv_2603_00401.IsFirstHarmonicBalanced`,
  `Papers.arxiv_2603_00401.IsSecondHarmonicBalanced`,
  `Papers.arxiv_2603_00401.antipodal_sum_exp_firstHarmonic_eq_zero`,
  `Papers.arxiv_2603_00401.antipodal_sum_cos_pi_sub_eq_zero`,
  `Papers.arxiv_2603_00401.regularPhaseGrid`, `Papers.arxiv_2603_00401.thetaSixGrid`,
  `Papers.arxiv_2603_00401.thetaSixFinset`: discrete harmonic balance predicates, automatic
  first-harmonic vanishing on antipodal finite sets, and the 6-phase set $\Theta_6$.
- `Papers.arxiv_2603_00401.modTwoPhase`, `Papers.arxiv_2603_00401.optPhaseEstimator`,
  `Papers.arxiv_2603_00401.optReadoutPhase`,
  `Papers.arxiv_2603_00401.cos_mul_add_sin_mul_optReadoutPhase`,
  `Papers.arxiv_2603_00401.phaseLossFormula_radixTwo_eq_quarter_iff`: modulo-2 reduction,
  optimal estimator $\hat{\theta}(x) = (\varphi + x) \bmod 2$, optimal readout phase achieving
  $\sqrt{A_2^2 + B_2^2}$, and radix-2 uniqueness at $\Phi = 1/2$, $\varphi \in \{0, 1\}$.

## Source correspondence

- `\label{eq:pdf}`, and POVM/Kraus analysis (Appendix,
  lines 529–537, 588–614 of `arXiv:2603.00401v3`): `phaseLossIntegrand`, `krausLossIntegrand`,
  `phaseLossIntegrand_eq_trig`, `phaseLossIntegrand_half_eq`, `phaseLossIntegrand_half_opt_eq`,
  `krausLossIntegrand_eq_trig`, `krausLoss_bound_of_secondHarmonic`.
- `\label{th:CRLB}`--(1)--(3), experimental phase set $\Theta_6$, and Appendix proofs (lines 398,
  406, 415–421, 590–645 of `arXiv:2603.00401v3`): `uniform_phaseLoss_integral`,
  `uniform_krausLoss_integral`, `antipodal_integral_cos_pi_sub_eq_zero`,
  `IsFirstHarmonicBalanced`, `IsSecondHarmonicBalanced`, `discrete_phaseLoss_average`,
  `discrete_phaseLoss_average_opt_of_secondHarmonic`, `antipodal_sum_exp_firstHarmonic_eq_zero`,
  `antipodal_sum_cos_pi_sub_eq_zero`, `regularPhaseGrid`, `thetaSixGrid`, `thetaSixFinset`,
  `modTwoPhase`, `optPhaseEstimator`, `optReadoutPhase`, `cos_mul_add_sin_mul_optReadoutPhase`,
  `quarter_le_phaseLossFormula`, `phaseLossFormula_optPhaseEstimator`,
  `phaseLossFormula_radixTwo_eq_quarter_iff`.
-/

public section

open scoped BigOperators
open MeasureTheory intervalIntegral

namespace Papers.arxiv_2603_00401

/-! ### 1. Pointwise Trigonometric Expansions and Kraus Fourier Bounds -/

/-- Pointwise expected squared antipodal phase error integrand for a two-outcome measurement with
modulation parameter `Φ`, readout phase `φ`, and outcome estimates `g₀`, `g₁` at phase `θ`. -/
noncomputable def phaseLossIntegrand (Φ φ g₀ g₁ θ : ℝ) : ℝ :=
  (1 / 2 - Φ * Real.cos (Real.pi * (θ - φ))) * Real.sin (Real.pi * (θ - g₁) / 2) ^ 2 +
    (1 / 2 + Φ * Real.cos (Real.pi * (θ - φ))) * Real.sin (Real.pi * (θ - g₀) / 2) ^ 2

theorem phaseLossIntegrand_def (Φ φ g₀ g₁ θ : ℝ) :
    phaseLossIntegrand Φ φ g₀ g₁ θ =
      (1 / 2 - Φ * Real.cos (Real.pi * (θ - φ))) * Real.sin (Real.pi * (θ - g₁) / 2) ^ 2 +
        (1 / 2 + Φ * Real.cos (Real.pi * (θ - φ))) * Real.sin (Real.pi * (θ - g₀) / 2) ^ 2 := by
  rfl

/-- `phaseLossIntegrand` expressed directly in terms of squared `antipodalDist`. -/
theorem phaseLossIntegrand_eq_antipodalDist_sq (Φ φ g₀ g₁ θ : ℝ) :
    phaseLossIntegrand Φ φ g₀ g₁ θ =
      (1 / 2 - Φ * Real.cos (Real.pi * (θ - φ))) * antipodalDist θ g₁ ^ 2 +
        (1 / 2 + Φ * Real.cos (Real.pi * (θ - φ))) * antipodalDist θ g₀ ^ 2 := by
  rw [phaseLossIntegrand_def, antipodalDist_sq, antipodalDist_sq]

/-- Single-outcome Kraus/POVM loss integrand `(c + r * cos (π * (θ - φ))) * sin²(π(θ - g)/2)` at
true phase `θ`, outcome weight `c`, modulation amplitude `r`, phase `φ`, and estimate `g`. -/
noncomputable def krausLossIntegrand (c r φ g θ : ℝ) : ℝ :=
  (c + r * Real.cos (Real.pi * (θ - φ))) * Real.sin (Real.pi * (θ - g) / 2) ^ 2

theorem krausLossIntegrand_def (c r φ g θ : ℝ) :
    krausLossIntegrand c r φ g θ =
      (c + r * Real.cos (Real.pi * (θ - φ))) * Real.sin (Real.pi * (θ - g) / 2) ^ 2 := by
  rfl

/-- `krausLossIntegrand` expressed in terms of squared `antipodalDist`. -/
theorem krausLossIntegrand_eq_antipodalDist_sq (c r φ g θ : ℝ) :
    krausLossIntegrand c r φ g θ =
      (c + r * Real.cos (Real.pi * (θ - φ))) * antipodalDist θ g ^ 2 := by
  rw [krausLossIntegrand_def, antipodalDist_sq]

/-- Decomposition of `phaseLossIntegrand` as a sum of two `krausLossIntegrand` outcome terms. -/
theorem phaseLossIntegrand_eq_add_krausLossIntegrand (Φ φ g₀ g₁ θ : ℝ) :
    phaseLossIntegrand Φ φ g₀ g₁ θ =
      krausLossIntegrand (1 / 2) (-Φ) φ g₁ θ + krausLossIntegrand (1 / 2) Φ φ g₀ θ := by
  rw [phaseLossIntegrand_def, krausLossIntegrand_def, krausLossIntegrand_def]; ring

private theorem sin_half_sq (x : ℝ) : Real.sin (x / 2) ^ 2 = (1 - Real.cos x) / 2 := by
  rw [show Real.cos x = Real.cos (2 * (x / 2)) by ring_nf, Real.cos_two_mul, Real.cos_sq']; ring

private theorem cos_half_sq (x : ℝ) : Real.cos (x / 2) ^ 2 = (1 + Real.cos x) / 2 := by
  rw [show Real.cos x = Real.cos (2 * (x / 2)) by ring_nf, Real.cos_two_mul]; ring

/-- Exact Fourier expansion of `krausLossIntegrand` into constant, first-harmonic, and
second-harmonic terms. -/
theorem krausLossIntegrand_eq_trig (c r φ g θ : ℝ) :
    krausLossIntegrand c r φ g θ =
      c / 2 - (r / 4) * Real.cos (Real.pi * (g - φ)) -
        (c / 2) * Real.cos (Real.pi * (θ - g)) +
        (r / 2) * Real.cos (Real.pi * (θ - φ)) -
        (r / 4) * Real.cos (2 * Real.pi * θ - Real.pi * (φ + g)) := by
  rw [krausLossIntegrand_def, sin_half_sq (Real.pi * (θ - g)),
    show Real.pi * (g - φ) = Real.pi * (θ - φ) - Real.pi * (θ - g) by ring,
    show 2 * Real.pi * θ - Real.pi * (φ + g) = Real.pi * (θ - φ) + Real.pi * (θ - g) by ring,
    Real.cos_sub, Real.cos_add]; ring

/-- Exact Fourier expansion of `phaseLossIntegrand` into constant, first-harmonic, and
second-harmonic terms. -/
theorem phaseLossIntegrand_eq_trig (Φ φ g₀ g₁ θ : ℝ) :
    phaseLossIntegrand Φ φ g₀ g₁ θ =
      1 / 2 + (Φ / 4) * (Real.cos (Real.pi * (g₁ - φ)) - Real.cos (Real.pi * (g₀ - φ))) -
        (1 / 4) * (Real.cos (Real.pi * (θ - g₁)) + Real.cos (Real.pi * (θ - g₀))) +
        (Φ / 4) *
          (Real.cos (2 * Real.pi * θ - Real.pi * (φ + g₁)) -
            Real.cos (2 * Real.pi * θ - Real.pi * (φ + g₀))) := by
  rw [phaseLossIntegrand_eq_add_krausLossIntegrand, krausLossIntegrand_eq_trig,
    krausLossIntegrand_eq_trig]; ring

/-- At `Φ = 1 / 2`, `phaseLossIntegrand` coincides with the Born-rule squared-cosine integrand. -/
theorem phaseLossIntegrand_half_eq (φ g₀ g₁ θ : ℝ) :
    phaseLossIntegrand (1 / 2) φ g₀ g₁ θ =
      Real.cos (Real.pi / 2 * (θ - φ + 1)) ^ 2 * Real.sin (Real.pi * (θ - g₁) / 2) ^ 2 +
        Real.cos (Real.pi / 2 * (θ - φ)) ^ 2 * Real.sin (Real.pi * (θ - g₀) / 2) ^ 2 := by
  rw [phaseLossIntegrand_def,
    show Real.pi / 2 * (θ - φ + 1) = (Real.pi * (θ - φ) + Real.pi) / 2 by ring,
    show Real.pi / 2 * (θ - φ) = Real.pi * (θ - φ) / 2 by ring,
    cos_half_sq, cos_half_sq, Real.cos_add_pi]; ring

/-- For antipodal outcome estimates `g₀ = φ` and `g₁ = φ + 1`, the first harmonics cancel
pointwise and `phaseLossIntegrand` reduces to `(1 / 2 - Φ / 2) - (Φ / 2) * cos (2πθ - 2πφ)`. -/
theorem phaseLossIntegrand_opt_eq (Φ φ θ : ℝ) :
    phaseLossIntegrand Φ φ φ (φ + 1) θ =
      (1 / 2 - Φ / 2) - (Φ / 2) * Real.cos (2 * Real.pi * θ - 2 * Real.pi * φ) := by
  rw [phaseLossIntegrand_eq_trig,
    show Real.pi * (φ + 1 - φ) = Real.pi by ring, show Real.pi * (φ - φ) = 0 by ring,
    show Real.pi * (θ - (φ + 1)) = Real.pi * (θ - φ) - Real.pi by ring,
    show 2 * Real.pi * θ - Real.pi * (φ + (φ + 1)) =
      (2 * Real.pi * θ - 2 * Real.pi * φ) - Real.pi by ring,
    show 2 * Real.pi * θ - Real.pi * (φ + φ) = 2 * Real.pi * θ - 2 * Real.pi * φ by ring,
    Real.cos_pi, Real.cos_zero, Real.cos_sub_pi, Real.cos_sub_pi]; ring

/-- At `Φ = 1 / 2` and `g₀ = φ`, `g₁ = φ + 1`, `phaseLossIntegrand` simplifies pointwise to
`1 / 4 - (1 / 4) * cos (2πθ - 2πφ)`. -/
theorem phaseLossIntegrand_half_opt_eq (φ θ : ℝ) :
    phaseLossIntegrand (1 / 2) φ φ (φ + 1) θ =
      1 / 4 - (1 / 4) * Real.cos (2 * Real.pi * θ - 2 * Real.pi * φ) := by
  rw [phaseLossIntegrand_opt_eq]; ring

/-- Cauchy-Schwarz upper bound `cos α * A₂ + sin α * B₂ ≤ √(A₂² + B₂²)` for all `α, A₂, B₂`. -/
theorem cos_mul_add_sin_mul_le_sqrt (α A₂ B₂ : ℝ) :
    Real.cos α * A₂ + Real.sin α * B₂ ≤ Real.sqrt (A₂ ^ 2 + B₂ ^ 2) := by
  have hlag : (Real.cos α * A₂ + Real.sin α * B₂) ^ 2 + (Real.sin α * A₂ - Real.cos α * B₂) ^ 2 =
      (Real.cos α ^ 2 + Real.sin α ^ 2) * (A₂ ^ 2 + B₂ ^ 2) := by ring
  rw [Real.cos_sq_add_sin_sq, one_mul] at hlag
  have hsq : (Real.cos α * A₂ + Real.sin α * B₂) ^ 2 ≤ Real.sqrt (A₂ ^ 2 + B₂ ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (Real.sin α * A₂ - Real.cos α * B₂)]
  have habs := sq_le_sq.mp hsq
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at habs
  exact (le_abs_self _).trans habs

/-- Lower bound `c * ((1 - √(A₂² + B₂²)) / 4)` on the integrated or averaged single-outcome Kraus
loss constant plus second-harmonic term whenever `0 ≤ r` and `r ≤ c`. -/
theorem krausLoss_bound_of_secondHarmonic (c r : ℝ) (hr0 : 0 ≤ r) (hrc : r ≤ c)
    (φ g A₂ B₂ : ℝ) :
    c * ((1 - Real.sqrt (A₂ ^ 2 + B₂ ^ 2)) / 4) ≤
      c / 2 - (r / 4) * Real.cos (Real.pi * (g - φ)) -
        (r / 4) *
          (Real.cos (Real.pi * (φ + g)) * A₂ + Real.sin (Real.pi * (φ + g)) * B₂) := by
  let R₂ : ℝ := Real.sqrt (A₂ ^ 2 + B₂ ^ 2)
  have hR0 : 0 ≤ R₂ := Real.sqrt_nonneg _
  have hr_cos : (r / 4) * Real.cos (Real.pi * (g - φ)) ≤ r / 4 := by
    nlinarith [Real.cos_le_one (Real.pi * (g - φ))]
  have hr_cs := mul_le_mul_of_nonneg_left (cos_mul_add_sin_mul_le_sqrt (Real.pi * (φ + g)) A₂ B₂)
    (show 0 ≤ r / 4 by linarith)
  have hrc_mul := mul_le_mul_of_nonneg_right hrc (show 0 ≤ (1 + R₂) / 4 by linarith)
  change c * ((1 - R₂) / 4) ≤ _; linarith

/-! ### 2. Continuous Uniform and Antipodal Interval Integrals -/

/-- For any density `π` integrable on `[0, 2]` and symmetric under `phaseAntipode` on `[0, 2)`,
all first-harmonic cosine integrals `∫ θ in 0..2, π θ * cos (π * (θ - α))` vanish. -/
theorem antipodal_integral_cos_pi_sub_eq_zero {π : ℝ → ℝ}
    (h_int : IntervalIntegrable π volume 0 2)
    (h_symm : ∀ θ ∈ Set.Ico (0 : ℝ) 2, π (phaseAntipode θ) = π θ) (α : ℝ) :
    (∫ θ in (0 : ℝ)..2, π θ * Real.cos (Real.pi * (θ - α))) = 0 := by
  let f : ℝ → ℝ := fun θ ↦ π θ * Real.cos (Real.pi * (θ - α))
  have hf := h_int.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.cos (Real.pi * (θ - α))).continuousOn
  have hf01 : IntervalIntegrable f volume 0 1 := hf.mono_set (by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc_right (by norm_num))
  have hf12 : IntervalIntegrable f volume 1 2 := hf.mono_set (by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
    exact Set.Icc_subset_Icc_left (by norm_num))
  change (∫ θ in (0 : ℝ)..2, f θ) = 0
  rw [← integral_add_adjacent_intervals hf01 hf12,
    show (∫ θ in (1 : ℝ)..2, f θ) = ∫ θ in (0 : ℝ)..1, f (θ + 1) by
      rw [integral_comp_add_right]; norm_num]
  have hcongr : (∫ θ in (0 : ℝ)..1, f (θ + 1)) = ∫ θ in (0 : ℝ)..1, -f θ :=
    integral_congr_Ioo_of_le zero_le_one fun θ hθ ↦ by
      dsimp [f]
      have hπ : π (θ + 1) = π θ := by
        rw [← phaseAntipode_of_lt_one hθ.2, h_symm θ ⟨hθ.1.le, by linarith [hθ.2]⟩]
      rw [hπ, show Real.pi * (θ + 1 - α) = Real.pi * (θ - α) + Real.pi by ring, Real.cos_add_pi]
      ring
  rw [hcongr, intervalIntegral.integral_neg, add_neg_cancel]

/-- The integral of the first harmonic `cos (π * (θ - c))` over `[0, 2]` vanishes for all `c`. -/
theorem integral_cos_pi_sub (c : ℝ) :
    (∫ θ in (0 : ℝ)..2, Real.cos (Real.pi * (θ - c))) = 0 := by
  simpa only [one_mul] using antipodal_integral_cos_pi_sub_eq_zero (π := fun _ ↦ (1 : ℝ))
    intervalIntegrable_const (fun _ _ ↦ rfl) c

/-- The integral of the second harmonic `cos (2 * π * θ - c)` over `[0, 2]` vanishes for all
`c`. -/
theorem integral_cos_two_pi_sub (c : ℝ) :
    (∫ θ in (0 : ℝ)..2, Real.cos (2 * Real.pi * θ - c)) = 0 := by
  let F : ℝ → ℝ := fun θ ↦ Real.sin (2 * Real.pi * θ - c) / (2 * Real.pi)
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt F (Real.cos (2 * Real.pi * θ - c)) θ :=
    fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t - c) (2 * Real.pi) θ := by
        simpa using ((hasDerivAt_id θ).const_mul (2 * Real.pi)).sub_const c
      simpa [mul_div_cancel_right₀ _ h2pi] using h1.sin.div_const (2 * Real.pi)
  rw [integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun θ ↦ Real.cos (2 * Real.pi * θ - c)).intervalIntegrable 0 2)]
  dsimp [F]
  rw [show 2 * Real.pi * 2 - c = (2 * Real.pi * 0 - c + 2 * Real.pi) + 2 * Real.pi by ring,
    Real.sin_add_two_pi, Real.sin_add_two_pi, sub_self]

/-- Decomposition of `∫ θ in 0..2, π θ * krausLossIntegrand c r φ g θ` for any antipodally
symmetric integrable density `π` on `[0, 2)` into constant and second-harmonic components. -/
theorem antipodal_krausLoss_integral {π : ℝ → ℝ}
    (h_int : IntervalIntegrable π volume 0 2)
    (h_symm : ∀ θ ∈ Set.Ico (0 : ℝ) 2, π (phaseAntipode θ) = π θ) (c r φ g : ℝ) :
    (∫ θ in (0 : ℝ)..2, π θ * krausLossIntegrand c r φ g θ) =
      (c / 2 - (r / 4) * Real.cos (Real.pi * (g - φ))) * (∫ θ in (0 : ℝ)..2, π θ) -
        (r / 4) * (Real.cos (Real.pi * (φ + g)) *
            (∫ θ in (0 : ℝ)..2, π θ * Real.cos (2 * Real.pi * θ)) +
          Real.sin (Real.pi * (φ + g)) *
            (∫ θ in (0 : ℝ)..2, π θ * Real.sin (2 * Real.pi * θ))) := by
  let C : ℝ := c / 2 - (r / 4) * Real.cos (Real.pi * (g - φ))
  have hcg := h_int.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.cos (Real.pi * (θ - g))).continuousOn
  have hcφ := h_int.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.cos (Real.pi * (θ - φ))).continuousOn
  have hc2 := h_int.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.cos (2 * Real.pi * θ)).continuousOn
  have hs2 := h_int.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.sin (2 * Real.pi * θ)).continuousOn
  have hfun : (fun θ ↦ π θ * krausLossIntegrand c r φ g θ) = fun θ ↦
      (C * π θ + (-(c / 2) * (π θ * Real.cos (Real.pi * (θ - g))) +
        (r / 2) * (π θ * Real.cos (Real.pi * (θ - φ))))) -
        (r / 4) * (Real.cos (Real.pi * (φ + g)) * (π θ * Real.cos (2 * Real.pi * θ)) +
          Real.sin (Real.pi * (φ + g)) * (π θ * Real.sin (2 * Real.pi * θ))) := by
    ext θ; rw [krausLossIntegrand_eq_trig, Real.cos_sub]; dsimp [C]; ring
  rw [hfun,
    integral_sub ((h_int.const_mul C).add ((hcg.const_mul _).add (hcφ.const_mul _)))
      (((hc2.const_mul _).add (hs2.const_mul _)).const_mul _),
    integral_add (h_int.const_mul C) ((hcg.const_mul _).add (hcφ.const_mul _)),
    integral_add (hcg.const_mul _) (hcφ.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_add (hc2.const_mul _) (hs2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    antipodal_integral_cos_pi_sub_eq_zero h_int h_symm g,
    antipodal_integral_cos_pi_sub_eq_zero h_int h_symm φ]; dsimp [C]; ring

/-- Closed-form interval integral of `krausLossIntegrand` against the uniform density `1 / 2`. -/
theorem uniform_krausLoss_integral (c r φ g : ℝ) :
    (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..2, krausLossIntegrand c r φ g θ) =
      c / 2 - (r / 4) * Real.cos (Real.pi * (g - φ)) := by
  have h := antipodal_krausLoss_integral (π := fun _ ↦ (1 : ℝ))
    intervalIntegrable_const (fun _ _ ↦ rfl) c r φ g
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul] at h
  have hc2 : (∫ θ in (0 : ℝ)..2, Real.cos (2 * Real.pi * θ)) = 0 := by
    simpa using integral_cos_two_pi_sub 0
  have hs2 : (∫ θ in (0 : ℝ)..2, Real.sin (2 * Real.pi * θ)) = 0 := by
    simpa [Real.cos_sub_pi_div_two] using integral_cos_two_pi_sub (Real.pi / 2)
  rw [h, hc2, hs2]; ring

/-- Expected squared antipodal error under the uniform prior density `1 / 2` on `[0, 2)`. -/
theorem uniform_phaseLoss_integral (Φ φ g₀ g₁ : ℝ) :
    (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..2, phaseLossIntegrand Φ φ g₀ g₁ θ) =
      1 / 2 + (Φ / 4) * (Real.cos (Real.pi * (g₁ - φ)) - Real.cos (Real.pi * (g₀ - φ))) := by
  simp only [phaseLossIntegrand_eq_add_krausLossIntegrand]
  have hi1 : IntervalIntegrable (krausLossIntegrand (1 / 2) (-Φ) φ g₁) volume 0 2 := by
    rw [funext (krausLossIntegrand_def (1 / 2) (-Φ) φ g₁)]
    exact (by fun_prop : Continuous _).intervalIntegrable 0 2
  have hi0 : IntervalIntegrable (krausLossIntegrand (1 / 2) Φ φ g₀) volume 0 2 := by
    rw [funext (krausLossIntegrand_def (1 / 2) Φ φ g₀)]
    exact (by fun_prop : Continuous _).intervalIntegrable 0 2
  rw [integral_add hi1 hi0, mul_add, uniform_krausLoss_integral, uniform_krausLoss_integral]; ring

/-- Expected squared antipodal error under the uniform prior density `1 / 2` at `Φ = 1 / 2`. -/
theorem uniform_phaseLoss_integral_half (φ g₀ g₁ : ℝ) :
    (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..2, phaseLossIntegrand (1 / 2) φ g₀ g₁ θ) =
      1 / 2 + (1 / 8 : ℝ) * (Real.cos (Real.pi * (g₁ - φ)) - Real.cos (Real.pi * (g₀ - φ))) := by
  rw [uniform_phaseLoss_integral]; ring

/-! ### 3. Discrete Harmonic Sums, Antipodal Finsets, and Phase Grids -/

/-- An `N`-point phase family `θ` is first-harmonic balanced if `∑ k, exp (i * π * θ_k) = 0`. -/
def IsFirstHarmonicBalanced {N : ℕ} (θ : Fin N → ℝ) : Prop :=
  ∑ k : Fin N, Complex.exp (Complex.I * ↑Real.pi * ↑(θ k)) = 0

theorem isFirstHarmonicBalanced_def {N : ℕ} (θ : Fin N → ℝ) :
    IsFirstHarmonicBalanced θ =
      (∑ k : Fin N, Complex.exp (Complex.I * ↑Real.pi * ↑(θ k)) = 0) := by rfl

@[simp, grind =]
theorem isFirstHarmonicBalanced_iff {N : ℕ} {θ : Fin N → ℝ} :
    IsFirstHarmonicBalanced θ ↔
      ∑ k : Fin N, Complex.exp (Complex.I * ↑Real.pi * ↑(θ k)) = 0 := by rfl

/-- An `N`-point phase family `θ` is second-harmonic balanced if `∑ k, exp (2iπ * θ_k) = 0`. -/
def IsSecondHarmonicBalanced {N : ℕ} (θ : Fin N → ℝ) : Prop :=
  ∑ k : Fin N, Complex.exp (2 * Complex.I * ↑Real.pi * ↑(θ k)) = 0

theorem isSecondHarmonicBalanced_def {N : ℕ} (θ : Fin N → ℝ) :
    IsSecondHarmonicBalanced θ =
      (∑ k : Fin N, Complex.exp (2 * Complex.I * ↑Real.pi * ↑(θ k)) = 0) := by rfl

@[simp, grind =]
theorem isSecondHarmonicBalanced_iff {N : ℕ} {θ : Fin N → ℝ} :
    IsSecondHarmonicBalanced θ ↔
      ∑ k : Fin N, Complex.exp (2 * Complex.I * ↑Real.pi * ↑(θ k)) = 0 := by rfl

private theorem sum_exp_firstHarmonic_shift {N : ℕ} {θ : Fin N → ℝ}
    (h1 : IsFirstHarmonicBalanced θ) (c : ℝ) :
    ∑ k : Fin N, Complex.exp (↑(Real.pi * (θ k - c)) * Complex.I) = 0 := by
  have h : (∑ k : Fin N, Complex.exp (↑(Real.pi * (θ k - c)) * Complex.I)) =
      (∑ k : Fin N, Complex.exp (Complex.I * ↑Real.pi * ↑(θ k))) *
        Complex.exp (-Complex.I * ↑Real.pi * ↑c) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h, isFirstHarmonicBalanced_iff.mp h1, zero_mul]

/-- If `θ` is first-harmonic balanced, then `∑ k, cos (π * (θ_k - c)) = 0` for every shift `c`. -/
theorem sum_cos_pi_sub_eq_zero {N : ℕ} {θ : Fin N → ℝ}
    (h1 : IsFirstHarmonicBalanced θ) (c : ℝ) :
    ∑ k : Fin N, Real.cos (Real.pi * (θ k - c)) = 0 := by
  simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using
    congrArg Complex.re (sum_exp_firstHarmonic_shift h1 c)

/-- If `θ` is first-harmonic balanced, then `∑ k, sin (π * (θ_k - c)) = 0` for every shift `c`. -/
theorem sum_sin_pi_sub_eq_zero {N : ℕ} {θ : Fin N → ℝ}
    (h1 : IsFirstHarmonicBalanced θ) (c : ℝ) :
    ∑ k : Fin N, Real.sin (Real.pi * (θ k - c)) = 0 := by
  simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using
    congrArg Complex.im (sum_exp_firstHarmonic_shift h1 c)

private theorem sum_exp_secondHarmonic_shift {N : ℕ} {θ : Fin N → ℝ}
    (h2 : IsSecondHarmonicBalanced θ) (c : ℝ) :
    ∑ k : Fin N, Complex.exp (↑(2 * Real.pi * θ k - c) * Complex.I) = 0 := by
  have h : (∑ k : Fin N, Complex.exp (↑(2 * Real.pi * θ k - c) * Complex.I)) =
      (∑ k : Fin N, Complex.exp (2 * Complex.I * ↑Real.pi * ↑(θ k))) *
        Complex.exp (-Complex.I * ↑c) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h, isSecondHarmonicBalanced_iff.mp h2, zero_mul]

/-- If `θ` is second-harmonic balanced, then `∑ k, cos (2 * π * θ_k - c) = 0` for every `c`. -/
theorem sum_cos_two_pi_sub_eq_zero {N : ℕ} {θ : Fin N → ℝ}
    (h2 : IsSecondHarmonicBalanced θ) (c : ℝ) :
    ∑ k : Fin N, Real.cos (2 * Real.pi * θ k - c) = 0 := by
  simpa only [Complex.re_sum, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using
    congrArg Complex.re (sum_exp_secondHarmonic_shift h2 c)

/-- If `θ` is second-harmonic balanced, then `∑ k, sin (2 * π * θ_k - c) = 0` for every `c`. -/
theorem sum_sin_two_pi_sub_eq_zero {N : ℕ} {θ : Fin N → ℝ}
    (h2 : IsSecondHarmonicBalanced θ) (c : ℝ) :
    ∑ k : Fin N, Real.sin (2 * Real.pi * θ k - c) = 0 := by
  simpa only [Complex.im_sum, Complex.exp_ofReal_mul_I_im, Complex.zero_im] using
    congrArg Complex.im (sum_exp_secondHarmonic_shift h2 c)

/-- Closed-form discrete uniform average of `phaseLossIntegrand` over any first- and
second-harmonic balanced `N`-point phase family. -/
theorem discrete_phaseLoss_average {N : ℕ} (hN : 0 < N) {θ : Fin N → ℝ}
    (h1 : IsFirstHarmonicBalanced θ) (h2 : IsSecondHarmonicBalanced θ) (Φ φ g₀ g₁ : ℝ) :
    ((N : ℝ)⁻¹) * (∑ k : Fin N, phaseLossIntegrand Φ φ g₀ g₁ (θ k)) =
      1 / 2 + (Φ / 4) * (Real.cos (Real.pi * (g₁ - φ)) - Real.cos (Real.pi * (g₀ - φ))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [phaseLossIntegrand_eq_trig]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_cos_pi_sub_eq_zero h1 g₁, sum_cos_pi_sub_eq_zero h1 g₀,
    sum_cos_two_pi_sub_eq_zero h2 (Real.pi * (φ + g₁)),
    sum_cos_two_pi_sub_eq_zero h2 (Real.pi * (φ + g₀))]
  simp only [add_zero, sub_zero, mul_zero]; exact inv_mul_cancel_left₀ hN0 _

/-- Discrete uniform average of `phaseLossIntegrand` at `Φ = 1 / 2` over a balanced family. -/
theorem discrete_phaseLoss_average_half {N : ℕ} (hN : 0 < N) {θ : Fin N → ℝ}
    (h1 : IsFirstHarmonicBalanced θ) (h2 : IsSecondHarmonicBalanced θ) (φ g₀ g₁ : ℝ) :
    ((N : ℝ)⁻¹) * (∑ k : Fin N, phaseLossIntegrand (1 / 2) φ g₀ g₁ (θ k)) =
      1 / 2 + (1 / 8 : ℝ) * (Real.cos (Real.pi * (g₁ - φ)) - Real.cos (Real.pi * (g₀ - φ))) := by
  rw [discrete_phaseLoss_average hN h1 h2]; ring

/-- At `g₀ = φ`, `g₁ = φ + 1`, any second-harmonic balanced `N`-point family achieves average
loss `1 / 2 - Φ / 2`. -/
theorem discrete_phaseLoss_average_opt_of_secondHarmonic {N : ℕ} (hN : 0 < N) {θ : Fin N → ℝ}
    (h2 : IsSecondHarmonicBalanced θ) (Φ φ : ℝ) :
    ((N : ℝ)⁻¹) * (∑ k : Fin N, phaseLossIntegrand Φ φ φ (φ + 1) (θ k)) = 1 / 2 - Φ / 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [phaseLossIntegrand_opt_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, sum_cos_two_pi_sub_eq_zero h2 (2 * Real.pi * φ),
    mul_zero, sub_zero]
  exact inv_mul_cancel_left₀ hN0 _

/-- At `Φ = 1 / 2`, any second-harmonic balanced `N`-point family achieves average loss `1 / 4`
at `g₀ = φ`, `g₁ = φ + 1`. -/
theorem discrete_phaseLoss_average_half_opt_of_secondHarmonic {N : ℕ} (hN : 0 < N)
    {θ : Fin N → ℝ} (h2 : IsSecondHarmonicBalanced θ) (φ : ℝ) :
    ((N : ℝ)⁻¹) * (∑ k : Fin N, phaseLossIntegrand (1 / 2) φ φ (φ + 1) (θ k)) = 1 / 4 := by
  rw [discrete_phaseLoss_average_opt_of_secondHarmonic hN h2]; ring

private theorem exp_pi_mul_phaseAntipode (θ : ℝ) :
    Complex.exp (Complex.I * ↑Real.pi * ↑(phaseAntipode θ)) =
      -Complex.exp (Complex.I * ↑Real.pi * ↑θ) := by
  rw [phaseAntipode_def]; split_ifs with hlt
  · rw [show Complex.I * ↑Real.pi * ↑(θ + 1) =
      Complex.I * ↑Real.pi * ↑θ + (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring
  · rw [show Complex.I * ↑Real.pi * ↑θ =
      Complex.I * ↑Real.pi * ↑(θ - 1) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-- Automatic first-harmonic vanishing for any finite phase set `S ⊆ [0, 2)` closed under
`phaseAntipode` with antipodally symmetric weights `π`. -/
theorem antipodal_sum_exp_firstHarmonic_eq_zero {S : Finset ℝ} {π : ℝ → ℝ}
    (h_ico : ∀ θ ∈ S, θ ∈ Set.Ico (0 : ℝ) 2)
    (h_closed : ∀ θ ∈ S, phaseAntipode θ ∈ S)
    (h_symm : ∀ θ ∈ S, π (phaseAntipode θ) = π θ) :
    ∑ θ ∈ S, (π θ : ℂ) * Complex.exp (Complex.I * ↑Real.pi * ↑θ) = 0 := by
  let f : ℝ → ℂ := fun θ ↦ (π θ : ℂ) * Complex.exp (Complex.I * ↑Real.pi * ↑θ)
  have hbij : (∑ θ ∈ S, f (phaseAntipode θ)) = ∑ θ ∈ S, f θ :=
    Finset.sum_bij (fun θ _ ↦ phaseAntipode θ) (fun θ hθ ↦ h_closed θ hθ)
      (fun θ₁ h₁ θ₂ h₂ heq ↦ by
        have h := congrArg phaseAntipode heq
        rwa [phaseAntipode_involutive (h_ico θ₁ h₁), phaseAntipode_involutive (h_ico θ₂ h₂)] at h)
      (fun y hy ↦ ⟨phaseAntipode y, h_closed y hy, phaseAntipode_involutive (h_ico y hy)⟩)
      (fun _ _ ↦ rfl)
  have hneg : (∑ θ ∈ S, f (phaseAntipode θ)) = -(∑ θ ∈ S, f θ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun θ hθ ↦ by
      dsimp [f]; rw [h_symm θ hθ, exp_pi_mul_phaseAntipode]; ring
  have hself : (∑ θ ∈ S, f θ) = -(∑ θ ∈ S, f θ) := hbij.symm.trans hneg
  change (∑ θ ∈ S, f θ) = 0
  apply Complex.ext <;>
    [have h := congrArg Complex.re hself; have h := congrArg Complex.im hself] <;>
    simp only [Complex.neg_re, Complex.neg_im] at h <;>
    linarith [Complex.zero_re, Complex.zero_im]

/-- For any finite phase set `S ⊆ [0, 2)` closed under `phaseAntipode` with antipodally symmetric
weights `π`, all weighted first-harmonic cosine sums `∑ θ ∈ S, π θ * cos (π * (θ - α))` vanish. -/
theorem antipodal_sum_cos_pi_sub_eq_zero {S : Finset ℝ} {π : ℝ → ℝ}
    (h_ico : ∀ θ ∈ S, θ ∈ Set.Ico (0 : ℝ) 2)
    (h_closed : ∀ θ ∈ S, phaseAntipode θ ∈ S)
    (h_symm : ∀ θ ∈ S, π (phaseAntipode θ) = π θ) (α : ℝ) :
    ∑ θ ∈ S, π θ * Real.cos (Real.pi * (θ - α)) = 0 := by
  have hshift : (∑ θ ∈ S, (π θ : ℂ) * Complex.exp (↑(Real.pi * (θ - α)) * Complex.I)) =
      (∑ θ ∈ S, (π θ : ℂ) * Complex.exp (Complex.I * ↑Real.pi * ↑θ)) *
        Complex.exp (-Complex.I * ↑Real.pi * ↑α) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun θ _ ↦ by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [antipodal_sum_exp_firstHarmonic_eq_zero h_ico h_closed h_symm, zero_mul] at hshift
  simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.zero_re] using congrArg Complex.re hshift

/-- Decomposition of `∑ θ ∈ S, π θ * krausLossIntegrand c r φ g θ` over any antipodally closed
`S ⊆ [0, 2)` with antipodally symmetric weights `π`. -/
theorem antipodal_sum_krausLossIntegrand {S : Finset ℝ} {π : ℝ → ℝ}
    (h_ico : ∀ θ ∈ S, θ ∈ Set.Ico (0 : ℝ) 2)
    (h_closed : ∀ θ ∈ S, phaseAntipode θ ∈ S)
    (h_symm : ∀ θ ∈ S, π (phaseAntipode θ) = π θ) (c r φ g : ℝ) :
    ∑ θ ∈ S, π θ * krausLossIntegrand c r φ g θ =
      (c / 2 - (r / 4) * Real.cos (Real.pi * (g - φ))) * (∑ θ ∈ S, π θ) -
        (r / 4) *
          (Real.cos (Real.pi * (φ + g)) * (∑ θ ∈ S, π θ * Real.cos (2 * Real.pi * θ)) +
            Real.sin (Real.pi * (φ + g)) * (∑ θ ∈ S, π θ * Real.sin (2 * Real.pi * θ))) := by
  let C : ℝ := c / 2 - (r / 4) * Real.cos (Real.pi * (g - φ))
  have hterm : ∀ θ : ℝ, π θ * krausLossIntegrand c r φ g θ =
      (C * π θ + (-(c / 2) * (π θ * Real.cos (Real.pi * (θ - g))) +
        (r / 2) * (π θ * Real.cos (Real.pi * (θ - φ))))) -
        (r / 4) * (Real.cos (Real.pi * (φ + g)) * (π θ * Real.cos (2 * Real.pi * θ)) +
          Real.sin (Real.pi * (φ + g)) * (π θ * Real.sin (2 * Real.pi * θ))) := fun θ ↦ by
    rw [krausLossIntegrand_eq_trig, Real.cos_sub]; dsimp [C]; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    antipodal_sum_cos_pi_sub_eq_zero h_ico h_closed h_symm g,
    antipodal_sum_cos_pi_sub_eq_zero h_ico h_closed h_symm φ]
  dsimp [C]; ring

/-- The regular `N`-point phase grid `θ_k = ε + 2 * k / N` shifted by `ε`. -/
noncomputable def regularPhaseGrid (N : ℕ) (ε : ℝ) (k : Fin N) : ℝ :=
  ε + 2 * (k.val : ℝ) / (N : ℝ)

theorem regularPhaseGrid_def (N : ℕ) (ε : ℝ) :
    regularPhaseGrid N ε = fun k : Fin N ↦ ε + 2 * (k.val : ℝ) / (N : ℝ) := by rfl

theorem regularPhaseGrid_apply (N : ℕ) (ε : ℝ) (k : Fin N) :
    regularPhaseGrid N ε k = ε + 2 * (k.val : ℝ) / (N : ℝ) := by rfl

/-- The 6-point experimental phase grid `Θ_6 = {0, 1/3, 2/3, 1, 4/3, 5/3}` indexed by `Fin 6`. -/
noncomputable def thetaSixGrid (k : Fin 6) : ℝ := (k.val : ℝ) / 3

theorem thetaSixGrid_def : thetaSixGrid = fun k : Fin 6 ↦ (k.val : ℝ) / 3 := by rfl

theorem thetaSixGrid_apply (k : Fin 6) : thetaSixGrid k = (k.val : ℝ) / 3 := by rfl

/-- `thetaSixGrid` coincides with the regular 6-point phase grid with offset `ε = 0`. -/
theorem thetaSixGrid_eq_regularPhaseGrid : thetaSixGrid = regularPhaseGrid 6 0 := by
  funext k; rw [thetaSixGrid_apply, regularPhaseGrid_apply]; ring

private theorem sum_range_exp_two_pi_div_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.range m, (Complex.exp (2 * Complex.I * ↑Real.pi / ↑m)) ^ k = 0 := by
  let z : ℂ := Complex.exp (2 * Complex.I * ↑Real.pi / ↑m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt_one : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hm)
  have hz_ne_one : z ≠ 1 := fun hz ↦ by
    have hre := congrArg Complex.re hz
    rw [show z = Complex.exp (↑(2 * Real.pi / (m : ℝ)) * Complex.I) by
        dsimp [z]; congr 1; push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hpos : 0 < 2 * Real.pi / (m : ℝ) := div_pos Real.two_pi_pos hm_pos
    have hzero := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos])
      (div_lt_self Real.two_pi_pos hm_gt_one)).mp hre
    linarith
  have hz_pow : z ^ m = 1 := by
    dsimp [z]; rw [← Complex.exp_nat_mul]
    rw [show (m : ℂ) * (2 * Complex.I * ↑Real.pi / ↑m) =
        ((m : ℂ) * (2 * Complex.I * ↑Real.pi)) / ↑m by ring,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      show 2 * Complex.I * ↑Real.pi = 2 * ↑Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  change ∑ k ∈ Finset.range m, z ^ k = 0
  rw [geom_sum_eq hz_ne_one, hz_pow, sub_self, zero_div]

/-- Every regular `N`-point phase grid with `N ≥ 2` is first-harmonic balanced. -/
theorem isFirstHarmonicBalanced_regularPhaseGrid {N : ℕ} (hN : 2 ≤ N) (ε : ℝ) :
    IsFirstHarmonicBalanced (regularPhaseGrid N ε) := by
  rw [isFirstHarmonicBalanced_iff]
  simp only [regularPhaseGrid_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ Complex.exp (Complex.I * ↑Real.pi * ↑(ε + 2 * (k : ℝ) / (N : ℝ))))]
  have hterm : ∀ k : ℕ, Complex.exp (Complex.I * ↑Real.pi * ↑(ε + 2 * (k : ℝ) / (N : ℝ))) =
      Complex.exp (Complex.I * ↑Real.pi * ↑ε) *
        (Complex.exp (2 * Complex.I * ↑Real.pi / ↑N)) ^ k := fun k ↦ by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [hterm]
  rw [← Finset.mul_sum, sum_range_exp_two_pi_div_eq_zero hN, mul_zero]

/-- Every regular `N`-point phase grid with `N ≥ 3` (including odd `N`, such as `N = 3`) is
second-harmonic balanced. -/
theorem isSecondHarmonicBalanced_regularPhaseGrid_of_three_le {N : ℕ} (hN : 3 ≤ N) (ε : ℝ) :
    IsSecondHarmonicBalanced (regularPhaseGrid N ε) := by
  rw [isSecondHarmonicBalanced_iff]
  simp only [regularPhaseGrid_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    Complex.exp (2 * Complex.I * ↑Real.pi * ↑(ε + 2 * (k : ℝ) / (N : ℝ))))]
  let z : ℂ := Complex.exp (4 * Complex.I * ↑Real.pi / ↑N)
  have hterm : ∀ k : ℕ,
      Complex.exp (2 * Complex.I * ↑Real.pi * ↑(ε + 2 * (k : ℝ) / (N : ℝ))) =
        Complex.exp (2 * Complex.I * ↑Real.pi * ↑ε) * z ^ k := fun k ↦ by
    dsimp [z]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_gt_two : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 2 < N)
  have hz_ne_one : z ≠ 1 := fun hz ↦ by
    have hre := congrArg Complex.re hz
    rw [show z = Complex.exp (↑(4 * Real.pi / (N : ℝ)) * Complex.I) by
        dsimp [z]; congr 1; push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hpos : 0 < 4 * Real.pi / (N : ℝ) := div_pos (by positivity) hN_pos
    have hlt : 4 * Real.pi / (N : ℝ) < 2 * Real.pi := by
      rw [div_lt_iff₀ hN_pos]
      nlinarith [Real.pi_pos]
    have hzero := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos]) hlt).mp hre
    linarith
  have hz_pow : z ^ N = 1 := by
    dsimp [z]; rw [← Complex.exp_nat_mul]
    rw [show (N : ℂ) * (4 * Complex.I * ↑Real.pi / ↑N) =
        ((N : ℂ) * (4 * Complex.I * ↑Real.pi)) / ↑N by ring,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)),
      show 4 * Complex.I * ↑Real.pi = ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  simp only [hterm]
  rw [← Finset.mul_sum, geom_sum_eq hz_ne_one, hz_pow, sub_self, zero_div, mul_zero]

/-- Every regular even `2 * M`-point phase grid with `M > 1` is second-harmonic balanced. -/
theorem isSecondHarmonicBalanced_regularPhaseGrid {M : ℕ} (hM : 1 < M) (ε : ℝ) :
    IsSecondHarmonicBalanced (regularPhaseGrid (2 * M) ε) :=
  isSecondHarmonicBalanced_regularPhaseGrid_of_three_le (by omega) ε

/-- The 6-point experimental phase grid `Θ_6` is first-harmonic balanced. -/
theorem isFirstHarmonicBalanced_thetaSixGrid : IsFirstHarmonicBalanced thetaSixGrid := by
  rw [thetaSixGrid_eq_regularPhaseGrid]
  exact isFirstHarmonicBalanced_regularPhaseGrid (by decide) 0

/-- The 6-point experimental phase grid `Θ_6` is second-harmonic balanced. -/
theorem isSecondHarmonicBalanced_thetaSixGrid : IsSecondHarmonicBalanced thetaSixGrid := by
  rw [thetaSixGrid_eq_regularPhaseGrid]
  exact isSecondHarmonicBalanced_regularPhaseGrid (M := 3) (by decide) 0

/-- The 6-point experimental phase grid `thetaSixGrid` is injective. -/
theorem injective_thetaSixGrid : Function.Injective thetaSixGrid := fun i j hij ↦ by
  rw [thetaSixGrid_apply, thetaSixGrid_apply] at hij
  exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))

/-- The 6-point experimental phase set `Θ_6 = {0, 1/3, 2/3, 1, 4/3, 5/3}` as a `Finset ℝ`. -/
noncomputable def thetaSixFinset : Finset ℝ :=
  Finset.univ.map ⟨thetaSixGrid, injective_thetaSixGrid⟩

theorem thetaSixFinset_def :
    thetaSixFinset = Finset.univ.map ⟨thetaSixGrid, injective_thetaSixGrid⟩ := by rfl

/-- Membership characterization for `thetaSixFinset`. -/
@[simp, grind =]
theorem mem_thetaSixFinset_iff {θ : ℝ} :
    θ ∈ thetaSixFinset ↔
      θ = 0 ∨ θ = 1 / 3 ∨ θ = 2 / 3 ∨ θ = 1 ∨ θ = 4 / 3 ∨ θ = 5 / 3 := by
  rw [thetaSixFinset_def, Finset.mem_map]
  simp only [Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, Fin.exists_fin_succ,
    Fin.exists_fin_zero, or_false, Fin.val_zero, Fin.val_succ, thetaSixGrid_apply,
    Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- Explicit brace-literal representation of `thetaSixFinset`. -/
theorem thetaSixFinset_eq [DecidableEq ℝ] :
    thetaSixFinset = ({0, 1 / 3, 2 / 3, 1, 4 / 3, 5 / 3} : Finset ℝ) := by
  ext θ; simp only [mem_thetaSixFinset_iff, Finset.mem_insert, Finset.mem_singleton]

/-- The experimental phase finset `thetaSixFinset` has cardinality `6`. -/
@[simp, grind =]
theorem card_thetaSixFinset : thetaSixFinset.card = 6 := by
  rw [thetaSixFinset_def, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every element of `thetaSixFinset` belongs to the canonical phase interval `[0, 2)`. -/
theorem thetaSixFinset_mem_Ico : ∀ θ ∈ thetaSixFinset, θ ∈ Set.Ico (0 : ℝ) 2 := by
  intro θ hθ; rw [mem_thetaSixFinset_iff] at hθ
  rcases hθ with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> norm_num

/-- `thetaSixFinset` is closed under the antipodal phase involution `phaseAntipode`. -/
theorem thetaSixFinset_phaseAntipode_mem :
    ∀ θ ∈ thetaSixFinset, phaseAntipode θ ∈ thetaSixFinset := by
  intro θ hθ; rw [mem_thetaSixFinset_iff] at hθ ⊢
  rcases hθ with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [phaseAntipode_def]; norm_num)

/-- The second complex harmonic sum over `thetaSixFinset` vanishes. -/
theorem sum_exp_two_pi_thetaSixFinset :
    ∑ θ ∈ thetaSixFinset, Complex.exp (2 * Complex.I * ↑Real.pi * ↑θ) = 0 := by
  rw [thetaSixFinset_def, Finset.sum_map]
  exact isSecondHarmonicBalanced_iff.mp isSecondHarmonicBalanced_thetaSixGrid

/-! ### 4. Modulo-2 Reduction, Optimal Estimator, and Radix-2 Uniqueness -/

/-- Reduction of a real phase `x` modulo `2` into the canonical interval `[0, 2)`. -/
noncomputable def modTwoPhase (x : ℝ) : ℝ := x - 2 * ↑⌊x / 2⌋

theorem modTwoPhase_def (x : ℝ) : modTwoPhase x = x - 2 * ↑⌊x / 2⌋ := by rfl

/-- `modTwoPhase x` always lies in `[0, 2)`. -/
theorem modTwoPhase_mem_Ico (x : ℝ) : modTwoPhase x ∈ Set.Ico (0 : ℝ) 2 := by
  rw [Set.mem_Ico, modTwoPhase_def]
  constructor <;> linarith [Int.floor_le (x / 2), Int.lt_floor_add_one (x / 2)]

/-- `modTwoPhase x` differs from `x` by an even integer `2 * k`. -/
theorem exists_int_modTwoPhase_eq (x : ℝ) : ∃ k : ℤ, modTwoPhase x = x - 2 * (k : ℝ) :=
  ⟨⌊x / 2⌋, modTwoPhase_def x⟩

/-- If `x ∈ [0, 2)`, then `modTwoPhase x = x`. -/
@[simp]
theorem modTwoPhase_eq_self {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 2) : modTwoPhase x = x := by
  rw [modTwoPhase_def]
  have hfloor : ⌊x / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp [hfloor]

/-- `sin^2 (π * (θ - x) / 2)` is invariant under replacing `x` by `modTwoPhase x`. -/
@[simp]
theorem sin_sq_modTwoPhase (θ x : ℝ) :
    Real.sin (Real.pi * (θ - modTwoPhase x) / 2) ^ 2 = Real.sin (Real.pi * (θ - x) / 2) ^ 2 := by
  rw [sin_half_sq, sin_half_sq,
    show Real.pi * (θ - modTwoPhase x) = Real.pi * (θ - x) + (⌊x / 2⌋ : ℝ) * (2 * Real.pi) by
      rw [modTwoPhase_def]; ring, Real.cos_add_int_mul_two_pi]

/-- `cos (π * (x - φ))` is invariant under replacing `x` by `modTwoPhase x`. -/
@[simp]
theorem cos_modTwoPhase_sub (x φ : ℝ) :
    Real.cos (Real.pi * (modTwoPhase x - φ)) = Real.cos (Real.pi * (x - φ)) := by
  rw [show Real.pi * (modTwoPhase x - φ) = Real.pi * (x - φ) - (⌊x / 2⌋ : ℝ) * (2 * Real.pi) by
    rw [modTwoPhase_def]; ring, Real.cos_sub_int_mul_two_pi]

/-- The second-harmonic cosine `cos (2π * x)` is invariant under `modTwoPhase`. -/
@[simp]
theorem cos_two_pi_mul_modTwoPhase (x : ℝ) :
    Real.cos (2 * Real.pi * modTwoPhase x) = Real.cos (2 * Real.pi * x) := by
  rw [show 2 * Real.pi * modTwoPhase x =
      2 * Real.pi * x - ((2 * ⌊x / 2⌋ : ℤ) : ℝ) * (2 * Real.pi) by
    rw [modTwoPhase_def]; push_cast; ring, Real.cos_sub_int_mul_two_pi]

/-- The second-harmonic sine `sin (2π * x)` is invariant under `modTwoPhase`. -/
@[simp]
theorem sin_two_pi_mul_modTwoPhase (x : ℝ) :
    Real.sin (2 * Real.pi * modTwoPhase x) = Real.sin (2 * Real.pi * x) := by
  rw [show 2 * Real.pi * modTwoPhase x =
      2 * Real.pi * x - ((2 * ⌊x / 2⌋ : ℤ) : ℝ) * (2 * Real.pi) by
    rw [modTwoPhase_def]; push_cast; ring, Real.sin_sub_int_mul_two_pi]

/-- Optimal phase estimator `(φ + x) mod 2` for binary outcome `x : Fin 2` and readout `φ`. -/
noncomputable def optPhaseEstimator (φ : ℝ) (x : Fin 2) : ℝ := modTwoPhase (φ + (x.val : ℝ))

theorem optPhaseEstimator_def (φ : ℝ) :
    optPhaseEstimator φ = fun x : Fin 2 ↦ modTwoPhase (φ + (x.val : ℝ)) := by rfl

theorem optPhaseEstimator_apply (φ : ℝ) (x : Fin 2) :
    optPhaseEstimator φ x = modTwoPhase (φ + (x.val : ℝ)) := by rfl

/-- `optPhaseEstimator φ x` takes values in `[0, 2)`. -/
theorem optPhaseEstimator_mem_Ico (φ : ℝ) (x : Fin 2) :
    optPhaseEstimator φ x ∈ Set.Ico (0 : ℝ) 2 := modTwoPhase_mem_Ico _

/-- `phaseLossIntegrand` on `optPhaseEstimator φ` agrees pointwise with `(φ, φ + 1)`. -/
theorem phaseLossIntegrand_optPhaseEstimator_eq (Φ φ θ : ℝ) :
    phaseLossIntegrand Φ φ (optPhaseEstimator φ 0) (optPhaseEstimator φ 1) θ =
      phaseLossIntegrand Φ φ φ (φ + 1) θ := by
  rw [phaseLossIntegrand_def, phaseLossIntegrand_def, optPhaseEstimator_apply,
    optPhaseEstimator_apply, sin_sq_modTwoPhase, sin_sq_modTwoPhase]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero]

/-- At `Φ = 1 / 2`, `phaseLossIntegrand` on `optPhaseEstimator φ` simplifies pointwise to
`1 / 4 - (1 / 4) * cos (2πθ - 2πφ)`. -/
theorem phaseLossIntegrand_half_optPhaseEstimator_eq (φ θ : ℝ) :
    phaseLossIntegrand (1 / 2) φ (optPhaseEstimator φ 0) (optPhaseEstimator φ 1) θ =
      1 / 4 - (1 / 4) * Real.cos (2 * Real.pi * θ - 2 * Real.pi * φ) := by
  rw [phaseLossIntegrand_optPhaseEstimator_eq, phaseLossIntegrand_half_opt_eq]

/-- Optimal readout phase `modTwoPhase (arg ⟨A₂, B₂⟩ / (2π)) ∈ [0, 2)` aligned with `(A₂, B₂)`. -/
noncomputable def optReadoutPhase (A₂ B₂ : ℝ) : ℝ :=
  modTwoPhase (Complex.arg ⟨A₂, B₂⟩ / (2 * Real.pi))

theorem optReadoutPhase_def (A₂ B₂ : ℝ) :
    optReadoutPhase A₂ B₂ = modTwoPhase (Complex.arg ⟨A₂, B₂⟩ / (2 * Real.pi)) := by rfl

/-- `optReadoutPhase A₂ B₂` always belongs to `[0, 2)`. -/
theorem optReadoutPhase_mem_Ico (A₂ B₂ : ℝ) :
    optReadoutPhase A₂ B₂ ∈ Set.Ico (0 : ℝ) 2 := modTwoPhase_mem_Ico _

/-- For any `(A₂, B₂ : ℝ)`, `φ_opt := optReadoutPhase A₂ B₂` achieves equality in the
second-harmonic Cauchy-Schwarz bound:
`cos (2π * φ_opt) * A₂ + sin (2π * φ_opt) * B₂ = √(A₂² + B₂²)`. -/
theorem cos_mul_add_sin_mul_optReadoutPhase (A₂ B₂ : ℝ) :
    Real.cos (2 * Real.pi * optReadoutPhase A₂ B₂) * A₂ +
        Real.sin (2 * Real.pi * optReadoutPhase A₂ B₂) * B₂ =
      Real.sqrt (A₂ ^ 2 + B₂ ^ 2) := by
  let z : ℂ := ⟨A₂, B₂⟩
  rw [optReadoutPhase_def, cos_two_pi_mul_modTwoPhase, sin_two_pi_mul_modTwoPhase,
    mul_div_cancel₀ _ Real.two_pi_pos.ne']
  change Real.cos (Complex.arg z) * A₂ + Real.sin (Complex.arg z) * B₂ =
    Real.sqrt (A₂ ^ 2 + B₂ ^ 2)
  rcases eq_or_ne z 0 with hz | hz
  · have hA : A₂ = 0 := by simpa [z] using congrArg Complex.re hz
    have hB : B₂ = 0 := by simpa [z] using congrArg Complex.im hz
    subst hA hB; simp
  · have hnorm_eq : ‖z‖ = Real.sqrt (A₂ ^ 2 + B₂ ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_mk]; ring_nf
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hz)
    calc
      ‖z‖ * (Real.cos (Complex.arg z) * A₂ + Real.sin (Complex.arg z) * B₂) =
          (‖z‖ * Real.cos (Complex.arg z)) * A₂ + (‖z‖ * Real.sin (Complex.arg z)) * B₂ := by ring
      _ = A₂ ^ 2 + B₂ ^ 2 := by rw [Complex.norm_mul_cos_arg z, Complex.norm_mul_sin_arg z]; ring
      _ = Real.sqrt (A₂ ^ 2 + B₂ ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ = ‖z‖ * Real.sqrt (A₂ ^ 2 + B₂ ^ 2) := by rw [hnorm_eq]; ring

/-- Existence of an optimal readout phase `φ_opt ∈ [0, 2)` achieving `√(A₂² + B₂²)`. -/
theorem exists_mem_Ico_cos_mul_add_sin_mul_eq_sqrt (A₂ B₂ : ℝ) :
    ∃ φ_opt ∈ Set.Ico (0 : ℝ) 2,
      Real.cos (2 * Real.pi * φ_opt) * A₂ + Real.sin (2 * Real.pi * φ_opt) * B₂ =
        Real.sqrt (A₂ ^ 2 + B₂ ^ 2) :=
  ⟨optReadoutPhase A₂ B₂, optReadoutPhase_mem_Ico A₂ B₂,
    cos_mul_add_sin_mul_optReadoutPhase A₂ B₂⟩

/-- Continuous integral of `π θ * phaseLossIntegrand (1 / 2) φ` under `optPhaseEstimator φ` in
terms of the total mass and second-harmonic expectations of `π`. -/
theorem integral_phaseLossIntegrand_half_optPhaseEstimator {π : ℝ → ℝ}
    (h_int : IntervalIntegrable π volume 0 2) (φ : ℝ) :
    (∫ θ in (0 : ℝ)..2,
        π θ * phaseLossIntegrand (1 / 2) φ (optPhaseEstimator φ 0) (optPhaseEstimator φ 1) θ) =
      (1 / 4) * (∫ θ in (0 : ℝ)..2, π θ) -
        (1 / 4) *
          (Real.cos (2 * Real.pi * φ) *
              (∫ θ in (0 : ℝ)..2, π θ * Real.cos (2 * Real.pi * θ)) +
            Real.sin (2 * Real.pi * φ) *
              (∫ θ in (0 : ℝ)..2, π θ * Real.sin (2 * Real.pi * θ))) := by
  have hc2 := h_int.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.cos (2 * Real.pi * θ)).continuousOn
  have hs2 := h_int.mul_continuousOn
    (by fun_prop : Continuous fun θ ↦ Real.sin (2 * Real.pi * θ)).continuousOn
  have hfun : (fun θ ↦
      π θ * phaseLossIntegrand (1 / 2) φ (optPhaseEstimator φ 0) (optPhaseEstimator φ 1) θ) =
      fun θ ↦ (1 / 4 : ℝ) * π θ - (1 / 4 : ℝ) *
        (Real.cos (2 * Real.pi * φ) * (π θ * Real.cos (2 * Real.pi * θ)) +
          Real.sin (2 * Real.pi * φ) * (π θ * Real.sin (2 * Real.pi * θ))) := by
    ext θ; rw [phaseLossIntegrand_half_optPhaseEstimator_eq, Real.cos_sub]; ring
  rw [hfun,
    integral_sub (h_int.const_mul _) (((hc2.const_mul _).add (hs2.const_mul _)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_add (hc2.const_mul _) (hs2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Discrete sum of `π θ * phaseLossIntegrand (1 / 2) φ` under `optPhaseEstimator φ` over any
`S : Finset ℝ` in terms of the total weight and second-harmonic sums of `π`. -/
theorem sum_phaseLossIntegrand_half_optPhaseEstimator (S : Finset ℝ) (π : ℝ → ℝ) (φ : ℝ) :
    ∑ θ ∈ S,
        π θ * phaseLossIntegrand (1 / 2) φ (optPhaseEstimator φ 0) (optPhaseEstimator φ 1) θ =
      (1 / 4) * (∑ θ ∈ S, π θ) -
        (1 / 4) *
          (Real.cos (2 * Real.pi * φ) * (∑ θ ∈ S, π θ * Real.cos (2 * Real.pi * θ)) +
            Real.sin (2 * Real.pi * φ) * (∑ θ ∈ S, π θ * Real.sin (2 * Real.pi * θ))) := by
  have hterm : ∀ θ : ℝ,
      π θ * phaseLossIntegrand (1 / 2) φ (optPhaseEstimator φ 0) (optPhaseEstimator φ 1) θ =
        (1 / 4 : ℝ) * π θ - (1 / 4 : ℝ) *
          (Real.cos (2 * Real.pi * φ) * (π θ * Real.cos (2 * Real.pi * θ)) +
            Real.sin (2 * Real.pi * φ) * (π θ * Real.sin (2 * Real.pi * θ))) := fun θ ↦ by
    rw [phaseLossIntegrand_half_optPhaseEstimator_eq, Real.cos_sub]; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Universal lower bound `1 / 4` on the integrated/averaged phase loss for `Φ ∈ [0, 1 / 2]`. -/
theorem quarter_le_phaseLossFormula {Φ : ℝ} (hΦ : Φ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (φ g₀ g₁ : ℝ) :
    (1 / 4 : ℝ) ≤
      1 / 2 + (Φ / 4) * (Real.cos (Real.pi * (g₁ - φ)) - Real.cos (Real.pi * (g₀ - φ))) := by
  have hdiff : 0 ≤ Real.cos (Real.pi * (g₁ - φ)) - Real.cos (Real.pi * (g₀ - φ)) + 2 := by
    linarith [Real.neg_one_le_cos (Real.pi * (g₁ - φ)), Real.cos_le_one (Real.pi * (g₀ - φ))]
  have hmul := mul_nonneg (show 0 ≤ Φ / 4 by linarith [hΦ.1]) hdiff
  linarith [hΦ.2]

/-- `optPhaseEstimator φ` achieves the minimum expected loss `1 / 4` at `Φ = 1 / 2`. -/
theorem phaseLossFormula_optPhaseEstimator (φ : ℝ) :
    1 / 2 + ((1 / 2 : ℝ) / 4) *
      (Real.cos (Real.pi * (optPhaseEstimator φ 1 - φ)) -
        Real.cos (Real.pi * (optPhaseEstimator φ 0 - φ))) = 1 / 4 := by
  rw [optPhaseEstimator_apply, optPhaseEstimator_apply, cos_modTwoPhase_sub, cos_modTwoPhase_sub]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, add_zero,
    add_sub_cancel_left, sub_self, mul_one, Real.cos_pi, mul_zero, Real.cos_zero]; ring

/-- Under the uniform prior on `[0, 2)`, `optPhaseEstimator φ` achieves expected loss `1 / 4` at
`Φ = 1 / 2` for every readout phase `φ`. -/
theorem uniform_phaseLoss_integral_optPhaseEstimator (φ : ℝ) :
    (1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..2,
      phaseLossIntegrand (1 / 2) φ (optPhaseEstimator φ 0) (optPhaseEstimator φ 1) θ) =
      1 / 4 := by
  rw [uniform_phaseLoss_integral, phaseLossFormula_optPhaseEstimator]

/-- Over any first- and second-harmonic balanced `N`-point phase family, `optPhaseEstimator φ`
achieves expected loss `1 / 4` at `Φ = 1 / 2` for every readout phase `φ`. -/
theorem discrete_phaseLoss_average_optPhaseEstimator {N : ℕ} (hN : 0 < N) {θ : Fin N → ℝ}
    (h1 : IsFirstHarmonicBalanced θ) (h2 : IsSecondHarmonicBalanced θ) (φ : ℝ) :
    ((N : ℝ)⁻¹) * (∑ k : Fin N,
      phaseLossIntegrand (1 / 2) φ (optPhaseEstimator φ 0) (optPhaseEstimator φ 1) (θ k)) =
      1 / 4 := by
  rw [discrete_phaseLoss_average hN h1 h2, phaseLossFormula_optPhaseEstimator]

/-- Over any second-harmonic balanced `N`-point phase family (including odd `N > 2`),
`optPhaseEstimator φ` achieves expected loss `1 / 4` at `Φ = 1 / 2`. -/
theorem discrete_phaseLoss_average_optPhaseEstimator_of_secondHarmonic {N : ℕ} (hN : 0 < N)
    {θ : Fin N → ℝ} (h2 : IsSecondHarmonicBalanced θ) (φ : ℝ) :
    ((N : ℝ)⁻¹) * (∑ k : Fin N,
      phaseLossIntegrand (1 / 2) φ (optPhaseEstimator φ 0) (optPhaseEstimator φ 1) (θ k)) =
      1 / 4 := by
  simp only [phaseLossIntegrand_optPhaseEstimator_eq]
  exact discrete_phaseLoss_average_half_opt_of_secondHarmonic hN h2 φ

private theorem eq_of_cos_pi_sub_eq_one {b φ : ℝ} (hb : b = 0 ∨ b = 1)
    (hφ : φ ∈ Set.Ico (0 : ℝ) 2) (hc : Real.cos (Real.pi * (b - φ)) = 1) : φ = b := by
  have hb01 : 0 ≤ b ∧ b ≤ 1 := by rcases hb with rfl | rfl <;> constructor <;> norm_num
  rcases mul_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt
    (by nlinarith [hφ.2, hb01.1, Real.pi_pos])
    (by nlinarith [hφ.1, hb01.2, Real.pi_pos])).mp hc) with hpi | hsub
  · exact absurd hpi Real.pi_ne_zero
  · linarith

/-- Radix-2 uniqueness characterization: for `Φ ∈ [0, 1 / 2]`, `φ ∈ [0, 2)`, and radix-2 outcome
estimates `g₀, g₁ ∈ {0, 1}`, the expected squared antipodal error equals `1 / 4` if and only if
`Φ = 1 / 2` and either `(φ = 0 ∧ g₀ = 0 ∧ g₁ = 1)` or `(φ = 1 ∧ g₀ = 1 ∧ g₁ = 0)`. -/
theorem phaseLossFormula_radixTwo_eq_quarter_iff {Φ φ g₀ g₁ : ℝ}
    (hΦ : Φ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hφ : φ ∈ Set.Ico (0 : ℝ) 2)
    (hg₀ : g₀ = 0 ∨ g₀ = 1) (hg₁ : g₁ = 0 ∨ g₁ = 1) :
    1 / 2 + (Φ / 4) * (Real.cos (Real.pi * (g₁ - φ)) - Real.cos (Real.pi * (g₀ - φ))) = 1 / 4 ↔
      Φ = 1 / 2 ∧ ((φ = 0 ∧ g₀ = 0 ∧ g₁ = 1) ∨ (φ = 1 ∧ g₀ = 1 ∧ g₁ = 0)) := by
  constructor
  · intro h
    have hc1 := Real.neg_one_le_cos (Real.pi * (g₁ - φ))
    have hc0 := Real.cos_le_one (Real.pi * (g₀ - φ))
    have hmul := mul_nonneg (show 0 ≤ Φ / 4 by linarith [hΦ.1])
      (show 0 ≤ Real.cos (Real.pi * (g₁ - φ)) - Real.cos (Real.pi * (g₀ - φ)) + 2 by linarith)
    have hΦ_eq : Φ = 1 / 2 := by linarith [hΦ.2]
    subst hΦ_eq
    have hc0_eq : Real.cos (Real.pi * (g₀ - φ)) = 1 := by linarith
    have hc1_eq : Real.cos (Real.pi * (g₁ - φ)) = -1 := by linarith
    have hφ_eq : φ = g₀ := eq_of_cos_pi_sub_eq_one hg₀ hφ hc0_eq
    refine ⟨rfl, ?_⟩
    rcases hg₀ with rfl | rfl <;> subst hφ_eq
    · left; refine ⟨rfl, rfl, ?_⟩
      rcases hg₁ with rfl | rfl
      · rw [sub_zero, mul_zero, Real.cos_zero] at hc1_eq; norm_num at hc1_eq
      · rfl
    · right; refine ⟨rfl, rfl, ?_⟩
      rcases hg₁ with rfl | rfl
      · rfl
      · rw [sub_self, mul_zero, Real.cos_zero] at hc1_eq; norm_num at hc1_eq
  · rintro ⟨rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · simp only [sub_zero, mul_one, Real.cos_pi, mul_zero, Real.cos_zero]; ring
    · rw [show Real.pi * (0 - 1) = -Real.pi by ring, Real.cos_neg, Real.cos_pi,
        sub_self, mul_zero, Real.cos_zero]; ring

end Papers.arxiv_2603_00401
