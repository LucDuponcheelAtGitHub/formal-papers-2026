module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Escobedo, J. J. L. Velázquez, "On the onset of correlations in Wave Turbulence close to
singularities", arXiv:2605.02540 (v1), https://arxiv.org/abs/2605.02540. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2605_02540.NonMarkovian

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Section 6 Semi-Infinite Non-Markovian Memory Operator and Unit-Weight Limit

Formalizes Section 6 (lines 3003–3030) of M. Escobedo and J. J. L. Velázquez, *On the onset of
correlations in Wave Turbulence close to singularities* (`arXiv:2605.02540v1`), continuing
`NonMarkovian.lean`:
- **Oscillatory cosine kernel (`section6OscillatoryKernel`)** and rescaled semi-infinite memory
  operator `section6HalfLineIntegral` over `Set.Iic τ`;
- **Time-scale changes & Fubini–DCT Markovian limit**: `section6HalfLineIntegral_eq_unscaled`,
  `section6HalfLineIntegral_eq_Ioi`, and `tendsto_section6HalfLineIntegral_markovian` proving
  convergence to `ψ(0) * F(τ)` as `ε → 0⁺`;
- **Finite-cutoff comparison & `1 ≠ 8π` witness**: `section6_oscillatoryKernel_rescale`,
  `section6CosIntegral`, `section6CosIntegral_eq_sin_div`, `tendsto_section6CosIntegral_markovian`,
  and `section6_vs_wtKinetic_markovian_discrepancy`.

## Main declarations

- `section6OscillatoryKernel`, `section6HalfLineIntegral`
- `section6HalfLineIntegral_eq_unscaled`, `section6HalfLineIntegral_eq_Ioi`
- `tendsto_section6HalfLineIntegral_markovian`, `section6_oscillatoryKernel_rescale`
- `section6CosIntegral`, `section6CosIntegral_eq_oscillatoryCosIntegral`
- `section6CosIntegral_eq_sin_div`, `section6CosIntegral_zero`
- `tendsto_section6CosIntegral_markovian_interval`, `tendsto_section6CosIntegral_markovian`
- `section6_vs_wtKinetic_markovian_discrepancy`

## Source correspondence & errata

- `PaperHierarchies4CC_copia_5.tex`, Section 6 (lines 3003–3030).
- Statement notes (`arXiv:2605.02540v1`): line 3014 integrates over `s ∈ (-∞, t]` (rescaled
  `σ ∈ (-∞, τ]`, requiring an integrable memory weight `F(σ)` for convergence at `-∞`); line
  3017 prints `,;s`; lines 3021–3027 write `\mathbb{K}[f](k_1, \eta_2; \eta_3, \eta_4; s)` on
  the left and `(k_1, k_2, \xi_1, \xi_2)` on the right while repeating `\delta(\xi_1 + \xi_2 -
  k_1 - k_2)` from line 3012; and `(1 / π) cos((t - s)Ω)` yields unit Dirac weight `1 · F(τ)` as
  `ε → 0⁺` vs. `\label{S5E4}`'s `8π` (`section6_vs_wtKinetic_markovian_discrepancy`).
-/

public section

namespace Papers.arxiv_2605_02540

open Filter MeasureTheory Set Complex
open scoped BigOperators Topology

private lemma ae_ne_zero_real : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [Filter.Eventually, MeasureTheory.mem_ae_iff,
    show {x : ℝ | x ≠ 0}ᶜ = ({0} : Set ℝ) by ext x; simp]
  exact MeasureTheory.measure_singleton (0 : ℝ)


private theorem tendsto_symmetric_sinc_integral :
    Tendsto (fun R : ℝ ↦ ∫ θ in (-R)..R, Real.sin θ / θ) atTop (𝓝 Real.pi) := by
  have hae : ∀ a b : ℝ, (∫ θ in a..b, Real.sin θ / θ) = ∫ θ in a..b, Real.sinc θ := fun a b ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_zero_real] with θ hθ _
    exact (Real.sinc_of_ne_zero hθ).symm
  have heven : ∀ R : ℝ, (∫ θ in (-R)..R, Real.sin θ / θ) =
      2 * ∫ θ in (0 : ℝ)..R, Real.sinc θ := fun R ↦ by
    have hcont : Continuous (fun θ : ℝ ↦ Real.sinc θ) := Real.continuous_sinc
    rw [hae (-R) R, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)]
    have hcomp := intervalIntegral.integral_comp_neg (fun θ ↦ Real.sinc θ) (a := (0 : ℝ)) (b := R)
    have hsymm : (fun θ ↦ Real.sinc (-θ)) = fun θ ↦ Real.sinc θ := by
      ext θ; by_cases h0 : θ = 0
      · simp [h0]
      · rw [Real.sinc_of_ne_zero (neg_ne_zero.mpr h0), Real.sinc_of_ne_zero h0,
          Real.sin_neg, neg_div_neg_eq]
    rw [hsymm, neg_zero] at hcomp; rw [← hcomp]; ring
  simp_rw [heven]
  simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
    TauCeti.Contour.tendsto_integral_sinc_atTop.const_mul (2 : ℝ)

private theorem tendsto_integral_mul_sin_atTop {M : ℝ} (hM : 0 < M) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) :
    Tendsto (fun lam : ℝ ↦ ∫ Ω in (-M)..M, g Ω * Real.sin (lam * Ω)) atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hg.continuous_deriv le_rfl).continuousOn
  let C : ℝ := max C₀ 0
  have hC_bound : ∀ Ω ∈ Set.uIcc (-M) M, |deriv g Ω| ≤ C := fun Ω hΩ ↦
    le_trans (by simpa [Real.norm_eq_abs] using hC₀ Ω hΩ) (le_max_left _ _)
  have hbound : ∀ lam : ℝ, 0 < lam →
      |∫ Ω in (-M)..M, g Ω * Real.sin (lam * Ω)| ≤ (|g M| + |g (-M)| + 2 * M * C) / lam := by
    intro lam hlam
    have hlam_ne : lam ≠ 0 := hlam.ne'
    let v : ℝ → ℝ := fun Ω ↦ -(Real.cos (lam * Ω) / lam)
    have hu : ∀ Ω ∈ Set.uIcc (-M) M, HasDerivAt g (deriv g Ω) Ω :=
      fun Ω _ ↦ (hg.differentiable (by norm_num) Ω).hasDerivAt
    have hv : ∀ Ω ∈ Set.uIcc (-M) M, HasDerivAt v (Real.sin (lam * Ω)) Ω := fun Ω _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ lam * x) lam Ω := by
        simpa using (hasDerivAt_id Ω).const_mul lam
      have hdiv : HasDerivAt (fun x : ℝ ↦ -(Real.cos (lam * x) / lam))
          (-(-Real.sin (lam * Ω) * lam / lam)) Ω := (hlin.cos.div_const lam).neg
      rwa [show -(-Real.sin (lam * Ω) * lam / lam) = Real.sin (lam * Ω) by
        field_simp [hlam_ne]] at hdiv
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      ((hg.continuous_deriv le_rfl).intervalIntegrable (-M) M)
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable (-M) M)]
    have h1 : |g M * v M - g (-M) * v (-M)| ≤ (|g M| + |g (-M)|) / lam := by
      have hcosM : |Real.cos (lam * M)| ≤ 1 := Real.abs_cos_le_one _
      have hcosN : |Real.cos (lam * (-M))| ≤ 1 := Real.abs_cos_le_one _
      calc |g M * v M - g (-M) * v (-M)|
        _ ≤ |g M * v M| + |g (-M) * v (-M)| := abs_sub _ _
        _ = |g M| * (|Real.cos (lam * M)| / lam) + |g (-M)| * (|Real.cos (lam * (-M))| / lam) := by
            simp [v, abs_mul, abs_div, abs_of_pos hlam]
        _ ≤ |g M| * (1 / lam) + |g (-M)| * (1 / lam) := by gcongr
        _ = (|g M| + |g (-M)|) / lam := by ring
    have h2 : |∫ Ω in (-M)..M, deriv g Ω * v Ω| ≤ (2 * M * C) / lam := by
      have hle : -M ≤ M := by linarith
      calc |∫ Ω in (-M)..M, deriv g Ω * v Ω|
        _ ≤ ∫ Ω in (-M)..M, |deriv g Ω * v Ω| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _ in (-M)..M, C / lam := by
            refine intervalIntegral.integral_mono_on hle ?_ intervalIntegrable_const fun Ω hΩ ↦ ?_
            · exact ((hg.continuous_deriv le_rfl).mul (((Real.continuous_cos.comp
                (continuous_const.mul continuous_id)).div_const lam).neg)).abs.intervalIntegrable
                (-M) M
            · have hΩ' : Ω ∈ Set.uIcc (-M) M := by rwa [Set.uIcc_of_le hle]
              have hcos : |Real.cos (lam * Ω)| ≤ 1 := Real.abs_cos_le_one _
              calc |deriv g Ω * v Ω| = |deriv g Ω| * (|Real.cos (lam * Ω)| / lam) := by
                    simp [v, abs_mul, abs_div, abs_of_pos hlam]
                _ ≤ C * (1 / lam) := by gcongr; exact hC_bound Ω hΩ'
                _ = C / lam := by ring
        _ = (2 * M * C) / lam := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hcomb : (|g M| + |g (-M)|) / lam + (2 * M * C) / lam =
        (|g M| + |g (-M)| + 2 * M * C) / lam := by ring
    linarith [abs_sub (g M * v M - g (-M) * v (-M)) (∫ Ω in (-M)..M, deriv g Ω * v Ω)]
  have hzero : Tendsto (fun lam : ℝ ↦ (|g M| + |g (-M)| + 2 * M * C) / lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  simpa [Real.norm_eq_abs] using hbound lam hlam

private lemma exists_c1_secant_of_contDiff_two {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ ∀ Ω : ℝ, ψ Ω = ψ 0 + Ω * g Ω := by
  let g : ℝ → ℝ := fun Ω ↦ ∫ t in (0 : ℝ)..1, deriv ψ (t * Ω)
  have hg_eq : ∀ Ω : ℝ, ψ Ω = ψ 0 + Ω * g Ω := fun Ω ↦ by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ ψ (s * Ω)) (Ω * deriv ψ (t * Ω)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ s * Ω) Ω t := by
        simpa using (hasDerivAt_id t).mul_const Ω
      have h1 : HasDerivAt (fun s ↦ ψ (s * Ω)) (deriv ψ (t * Ω) * Ω) t :=
        ((hψ.differentiable (by norm_num) (t * Ω)).hasDerivAt).comp t hlin
      rwa [mul_comm] at h1
    have hcont : Continuous (fun t : ℝ ↦ Ω * deriv ψ (t * Ω)) :=
      continuous_const.mul ((hψ.continuous_deriv (by norm_num)).comp
        (continuous_id.mul continuous_const))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 1)
    simp only [one_mul, zero_mul] at hftc
    rw [intervalIntegral.integral_const_mul] at hftc; linarith
  have hdψ : ContDiff ℝ 1 (deriv ψ) :=
    (contDiff_succ_iff_deriv.mp (hψ : ContDiff ℝ ((1 : ℕ) + 1) ψ)).2.2
  have hg_hasDeriv : ∀ Ω : ℝ,
      HasDerivAt g (∫ t in (0 : ℝ)..1, t * deriv (deriv ψ) (t * Ω)) Ω := fun Ω ↦ by
    have hcont_d2 : Continuous (fun p : ℝ × ℝ ↦ p.1 * deriv (deriv ψ) (p.1 * p.2)) :=
      continuous_fst.mul ((hdψ.continuous_deriv le_rfl).comp (continuous_fst.mul continuous_snd))
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall Ω 1)).exists_bound_of_continuousOn
      hcont_d2.continuousOn
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x t ↦ deriv ψ (t * x)) (F' := fun x t ↦ t * deriv (deriv ψ) (t * x))
      (bound := fun _ ↦ max C 0) (a := 0) (b := 1) (x₀ := Ω) (Metric.ball_mem_nhds Ω zero_lt_one)
      (Eventually.of_forall fun _ ↦
        (hdψ.continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)
      ((hdψ.continuous.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
      ((continuous_id.mul ((hdψ.continuous_deriv le_rfl).comp
        (continuous_id.mul continuous_const))).aestronglyMeasurable)
      (Eventually.of_forall fun t ht x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact le_trans (hC (t, x) ⟨⟨ht.1.le, ht.2⟩, Metric.ball_subset_closedBall hx⟩)
          (le_max_left _ _))
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun t _ x _ ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ t * y) t x := by
          simpa using (hasDerivAt_id x).const_mul t
        have h1 : HasDerivAt (fun y ↦ deriv ψ (t * y)) (deriv (deriv ψ) (t * x) * t) x :=
          ((hdψ.differentiable (by norm_num) (t * x)).hasDerivAt).comp x hlin
        rwa [mul_comm] at h1)).2
  refine ⟨g, contDiff_one_iff_deriv.mpr ⟨fun Ω ↦ (hg_hasDeriv Ω).differentiableAt, ?_⟩, hg_eq⟩
  rw [show deriv g = fun Ω ↦ ∫ t in (0 : ℝ)..1, t * deriv (deriv ψ) (t * Ω) from
    funext fun Ω ↦ (hg_hasDeriv Ω).deriv]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_snd.mul ((hdψ.continuous_deriv le_rfl).comp (continuous_snd.mul continuous_fst)))
    0 1


private lemma integral_mul_eq_intervalIntegral_of_hasCompactSupport {ψ : ℝ → ℝ}
    (hsupp : HasCompactSupport ψ) :
    ∃ M > 0, ∀ K : ℝ → ℝ, (∫ Ω : ℝ, ψ Ω * K Ω) = ∫ Ω in (-M)..M, ψ Ω * K Ω := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hM : 0 < M := by positivity
  refine ⟨M, hM, fun K ↦ ?_⟩
  rw [intervalIntegral.integral_of_le (by linarith : -M ≤ M)]; symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun Ω hΩ ↦ ?_
  have hge : M ≤ |Ω| := by
    rcases not_and_or.mp hΩ with h1 | h2
    · linarith [not_lt.mp h1, neg_le_abs Ω]
    · linarith [not_le.mp h2, le_abs_self Ω]
  have hnot_ball : Ω ∉ Metric.closedBall (0 : ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]
    exact lt_of_lt_of_le (by dsimp [M]; linarith [le_max_left R 0]) hge
  have hzero : ψ Ω = 0 := by
    by_contra hne; exact hnot_ball (hR (subset_tsupport ψ hne))
  rw [hzero, zero_mul]


/-! ### Section 6: Rescaled non-Markovian kinetic operator and semi-infinite memory limit -/

section Section6NonMarkovian

/-- The oscillatory kernel in the simplified non-Markovian kinetic equation:
`(1 / π) cos((t - s) (‖k₁‖² + ‖η₂‖² - ‖η₃‖² - ‖η₄‖²))`. -/
noncomputable def section6OscillatoryKernel (k₁ η₂ η₃ η₄ : Vec3) (t s : ℝ) : ℝ :=
  (1 / Real.pi) * Real.cos ((t - s) * resonanceFreq k₁ η₂ η₃ η₄)

/-- Unfolding lemma for `section6OscillatoryKernel`. -/
theorem section6OscillatoryKernel_def (k₁ η₂ η₃ η₄ : Vec3) (t s : ℝ) :
    section6OscillatoryKernel k₁ η₂ η₃ η₄ t s =
      (1 / Real.pi) * Real.cos ((t - s) * resonanceFreq k₁ η₂ η₃ η₄) := by
  rw [section6OscillatoryKernel]

@[simp, grind =]
theorem section6OscillatoryKernel_apply (k₁ η₂ η₃ η₄ : Vec3) (t s : ℝ) :
    section6OscillatoryKernel k₁ η₂ η₃ η₄ t s =
      (1 / Real.pi) * Real.cos ((t - s) * resonanceFreq k₁ η₂ η₃ η₄) := by
  rw [section6OscillatoryKernel]

/-- **Semi-infinite non-Markovian memory integral over `(-∞, τ]`**:
`∫_{σ ∈ Iic τ} (1 / (π ε²)) cos(((τ - σ) / ε²) Ω) F(σ) dσ`, obtained from the unscaled
`(-∞, τ / ε²]` time memory integral via `τ = ε² t`, `σ = ε² s`. -/
noncomputable def section6HalfLineIntegral (τ ε Ω : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ σ in Set.Iic τ, (1 / (Real.pi * ε ^ 2)) * Real.cos ((τ - σ) / ε ^ 2 * Ω) * F σ

/-- Unfolding lemma for `section6HalfLineIntegral`. -/
theorem section6HalfLineIntegral_def (τ ε Ω : ℝ) (F : ℝ → ℝ) :
    section6HalfLineIntegral τ ε Ω F =
      ∫ σ in Set.Iic τ, (1 / (Real.pi * ε ^ 2)) * Real.cos ((τ - σ) / ε ^ 2 * Ω) * F σ := by
  rw [section6HalfLineIntegral]

@[simp, grind =]
theorem section6HalfLineIntegral_apply (τ ε Ω : ℝ) (F : ℝ → ℝ) :
    section6HalfLineIntegral τ ε Ω F =
      ∫ σ in Set.Iic τ, (1 / (Real.pi * ε ^ 2)) * Real.cos ((τ - σ) / ε ^ 2 * Ω) * F σ := by
  rw [section6HalfLineIntegral]

/-- **Exact time-scale change on the semi-infinite memory domain `(-∞, τ / ε²] ≃ (-∞, τ]`**:
for any `ε > 0`, `τ Ω : ℝ`, and memory weight `F : ℝ → ℝ`,
`∫_{s ∈ Iic (τ / ε²)} (1 / π) cos((τ / ε² - s) Ω) F(ε² s) ds = section6HalfLineIntegral τ ε Ω F`. -/
theorem section6HalfLineIntegral_eq_unscaled {ε : ℝ} (hε : 0 < ε) (τ Ω : ℝ) (F : ℝ → ℝ) :
    (∫ s in Set.Iic (τ / ε ^ 2),
        (1 / Real.pi) * Real.cos ((τ / ε ^ 2 - s) * Ω) * F (ε ^ 2 * s)) =
      section6HalfLineIntegral τ ε Ω F := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε.ne'
  have hε2_ne : ε ^ 2 ≠ 0 := hε2_pos.ne'
  let g : ℝ → ℝ := fun σ ↦ (1 / (Real.pi * ε ^ 2)) * Real.cos ((τ - σ) / ε ^ 2 * Ω) * F σ
  have hsub : (fun s : ℝ ↦ (Set.Iic (τ / ε ^ 2)).indicator
      (fun u ↦ (1 / Real.pi) * Real.cos ((τ / ε ^ 2 - u) * Ω) * F (ε ^ 2 * u)) s) =
      fun s ↦ (Set.Iic τ).indicator (fun σ ↦ ε ^ 2 * g σ) (ε ^ 2 * s) := by
    ext s
    have hmem : s ∈ Set.Iic (τ / ε ^ 2) ↔ ε ^ 2 * s ∈ Set.Iic τ := by
      simp only [Set.mem_Iic, le_div_iff₀ hε2_pos, mul_comm s (ε ^ 2)]
    by_cases hs : s ∈ Set.Iic (τ / ε ^ 2)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hmem.mp hs)]
      dsimp only [g]
      rw [show (τ - ε ^ 2 * s) / ε ^ 2 * Ω = (τ / ε ^ 2 - s) * Ω by field_simp [hε2_ne]]
      field_simp [hε2_ne]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt hmem.mpr hs)]
  rw [← MeasureTheory.integral_indicator measurableSet_Iic, hsub,
    MeasureTheory.Measure.integral_comp_mul_left
      (fun σ ↦ (Set.Iic τ).indicator (fun y ↦ ε ^ 2 * g y) σ) (ε ^ 2),
    abs_inv, abs_of_pos hε2_pos, smul_eq_mul, MeasureTheory.integral_indicator measurableSet_Iic,
    section6HalfLineIntegral_def]
  simp_rw [MeasureTheory.integral_const_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hε2_ne, one_mul]

/-- **Change of variables `u = (τ - σ) / ε²` mapping `Set.Iic τ` onto `Set.Ioi 0`**:
for any `ε > 0`, `τ Ω : ℝ`, and `F : ℝ → ℝ`,
`section6HalfLineIntegral τ ε Ω F = (1 / π) ∫_{u ∈ Ioi 0} cos(u Ω) F(τ - ε² u) du`. -/
theorem section6HalfLineIntegral_eq_Ioi {ε : ℝ} (hε : 0 < ε) (τ Ω : ℝ) (F : ℝ → ℝ) :
    section6HalfLineIntegral τ ε Ω F =
      (1 / Real.pi) * ∫ u in Set.Ioi (0 : ℝ), Real.cos (u * Ω) * F (τ - ε ^ 2 * u) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε.ne'
  have hε2_ne : ε ^ 2 ≠ 0 := hε2_pos.ne'
  let f : ℝ → ℝ := fun u ↦ (1 / Real.pi) * (Real.cos (u * Ω) * F (τ - ε ^ 2 * u))
  have href : (∫ x in Set.Iio (0 : ℝ), f (-x)) = ∫ x in Set.Ioi (0 : ℝ), f x := by
    have hneg := integral_comp_neg_Iic (0 : ℝ) f
    rw [neg_zero, MeasureTheory.integral_Iic_eq_integral_Iio] at hneg
    exact hneg
  have hshift : (∫ x in Set.Iio (0 : ℝ), f (-x)) =
      ∫ y in Set.Iio (τ / ε ^ 2), f (τ / ε ^ 2 - y) := by
    let T := Homeomorph.addLeft (-(τ / ε ^ 2))
    have hcomp := MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) (-(τ / ε ^ 2))
    have heq := hcomp.setIntegral_preimage_emb T.measurableEmbedding
      (fun x ↦ f (-x)) (Set.Iio (0 : ℝ))
    have hpre : (fun x : ℝ ↦ -(τ / ε ^ 2) + x) ⁻¹' Set.Iio (0 : ℝ) = Set.Iio (τ / ε ^ 2) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iio]
      constructor <;> intro hy <;> linarith
    rw [hpre] at heq
    refine Eq.trans heq.symm ?_
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun y _ ↦ ?_
    exact congrArg f (by ring : -(-(τ / ε ^ 2) + y) = τ / ε ^ 2 - y)
  have hscale : (∫ y in Set.Iio (τ / ε ^ 2), f (τ / ε ^ 2 - y)) =
      (ε ^ 2)⁻¹ * ∫ σ in Set.Iio τ, f ((τ - σ) / ε ^ 2) := by
    have hsub : (fun y : ℝ ↦ (Set.Iio (τ / ε ^ 2)).indicator (fun x ↦ f (τ / ε ^ 2 - x)) y) =
        fun y ↦ (Set.Iio τ).indicator (fun σ ↦ f ((τ - σ) / ε ^ 2)) (ε ^ 2 * y) := by
      ext y
      have hmem : y ∈ Set.Iio (τ / ε ^ 2) ↔ ε ^ 2 * y ∈ Set.Iio τ := by
        simp only [Set.mem_Iio, lt_div_iff₀ hε2_pos, mul_comm y (ε ^ 2)]
      by_cases hy : y ∈ Set.Iio (τ / ε ^ 2)
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmem.mp hy)]
        dsimp [f]; rw [show (τ - ε ^ 2 * y) / ε ^ 2 = τ / ε ^ 2 - y by field_simp [hε2_ne]]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hmem.mpr hy)]
    rw [← MeasureTheory.integral_indicator measurableSet_Iio, hsub,
      MeasureTheory.Measure.integral_comp_mul_left
        (fun σ ↦ (Set.Iio τ).indicator (fun s ↦ f ((τ - s) / ε ^ 2)) σ) (ε ^ 2),
      abs_inv, abs_of_pos hε2_pos, smul_eq_mul, MeasureTheory.integral_indicator measurableSet_Iio]
  rw [section6HalfLineIntegral_def, MeasureTheory.integral_Iic_eq_integral_Iio,
    ← MeasureTheory.integral_const_mul, ← href, hshift, hscale, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Iio fun σ _ ↦ ?_
  dsimp only [f]
  have hcancel : (ε ^ 2)⁻¹ * (1 / Real.pi * (Real.cos ((τ - σ) / ε ^ 2 * Ω) *
      F (τ - ε ^ 2 * ((τ - σ) / ε ^ 2)))) =
      1 / (Real.pi * ε ^ 2) * Real.cos ((τ - σ) / ε ^ 2 * Ω) * F σ := by
    rw [mul_div_cancel₀ _ hε2_ne, sub_sub_cancel]
    field_simp [Real.pi_ne_zero, hε2_ne]
  exact hcancel.symm

private lemma cosine_transform_second_deriv_bound {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
      |∫ Ω : ℝ, ψ Ω * Real.cos (u * Ω)| ≤ C / (1 + u ^ 2) := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hM : 0 < M := by positivity
  have hM_le : -M ≤ M := by linarith
  have hψ_vanish : ∀ Ω : ℝ, M ≤ |Ω| → ψ Ω = 0 := fun Ω hΩ ↦ by
    by_contra hne
    have hmem : Ω ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport ψ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    dsimp [M] at hΩ; linarith [le_max_left R 0]
  have hderiv_vanish : ∀ Ω : ℝ, M ≤ |Ω| → deriv ψ Ω = 0 := fun Ω hΩ ↦ by
    by_contra hne
    have hmem : Ω ∈ tsupport (deriv ψ) := subset_tsupport (deriv ψ) hne
    exact absurd (hR (tsupport_deriv_subset hmem)) (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le]
      dsimp [M] at hΩ; linarith [le_max_left R 0])
  have hψ_M : ψ M = 0 ∧ ψ (-M) = 0 :=
    ⟨hψ_vanish M (by rw [abs_of_pos hM]), hψ_vanish (-M) (by rw [abs_neg, abs_of_pos hM])⟩
  have hdψ_M : deriv ψ M = 0 ∧ deriv ψ (-M) = 0 :=
    ⟨hderiv_vanish M (by rw [abs_of_pos hM]), hderiv_vanish (-M) (by rw [abs_neg, abs_of_pos hM])⟩
  have hddψ : Continuous (deriv (deriv ψ)) :=
    (contDiff_succ_iff_deriv.mp (hψ : ContDiff ℝ ((1 : ℕ) + 1) ψ)).2.2.continuous_deriv le_rfl
  obtain ⟨K₀, hK₀⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hψ.continuous.continuousOn : ContinuousOn ψ (Set.uIcc (-M) M))
  obtain ⟨K₂, hK₂⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hddψ.continuousOn : ContinuousOn (deriv (deriv ψ)) (Set.uIcc (-M) M))
  let C₀ : ℝ := 2 * M * max K₀ 0
  let C₂ : ℝ := 2 * M * max K₂ 0
  let C : ℝ := C₀ + C₂
  have hC : 0 ≤ C := by dsimp [C, C₀, C₂]; positivity
  refine ⟨C, hC, fun u ↦ ?_⟩
  have heq : (∫ Ω : ℝ, ψ Ω * Real.cos (u * Ω)) =
      ∫ Ω in (-M)..M, ψ Ω * Real.cos (u * Ω) := by
    rw [intervalIntegral.integral_of_le hM_le]; symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun Ω hΩ ↦ ?_
    have hge : M ≤ |Ω| := by
      rcases not_and_or.mp hΩ with h1 | h2
      · linarith [not_lt.mp h1, neg_le_abs Ω]
      · linarith [not_le.mp h2, le_abs_self Ω]
    rw [hψ_vanish Ω hge, zero_mul]
  rw [heq]
  have hbd0 : |∫ Ω in (-M)..M, ψ Ω * Real.cos (u * Ω)| ≤ C₀ := by
    calc |∫ Ω in (-M)..M, ψ Ω * Real.cos (u * Ω)|
      _ ≤ ∫ Ω in (-M)..M, |ψ Ω * Real.cos (u * Ω)| :=
          intervalIntegral.abs_integral_le_integral_abs hM_le
      _ ≤ ∫ _ in (-M)..M, max K₀ 0 := by
          refine intervalIntegral.integral_mono_on hM_le ?_ intervalIntegrable_const fun Ω hΩ ↦ ?_
          · exact ((hψ.continuous.mul (Real.continuous_cos.comp
              (continuous_const.mul continuous_id))).abs).intervalIntegrable (-M) M
          · have hΩ' : Ω ∈ Set.uIcc (-M) M := by rwa [Set.uIcc_of_le hM_le]
            have hKΩ : |ψ Ω| ≤ max K₀ 0 :=
              le_trans (by simpa [Real.norm_eq_abs] using hK₀ Ω hΩ') (le_max_left _ _)
            calc |ψ Ω * Real.cos (u * Ω)| = |ψ Ω| * |Real.cos (u * Ω)| := abs_mul _ _
              _ ≤ max K₀ 0 * 1 := mul_le_mul hKΩ (Real.abs_cos_le_one _)
                  (abs_nonneg _) (le_max_right _ _)
              _ = max K₀ 0 := mul_one _
      _ = C₀ := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [C₀]; ring
  by_cases hu : u = 0
  · subst hu
    have hC₂0 : 0 ≤ C₂ := by dsimp [C₂]; positivity
    simpa [C] using le_trans hbd0 (le_add_of_nonneg_right hC₂0)
  · have hcos_ibp : (∫ Ω in (-M)..M, ψ Ω * Real.cos (u * Ω)) =
        -(u⁻¹) * ∫ Ω in (-M)..M, deriv ψ Ω * Real.sin (u * Ω) := by
      have hu1 : ∀ Ω ∈ Set.uIcc (-M) M, HasDerivAt ψ (deriv ψ Ω) Ω :=
        fun Ω _ ↦ (hψ.differentiable (by norm_num) Ω).hasDerivAt
      have hv1 : ∀ Ω ∈ Set.uIcc (-M) M,
          HasDerivAt (fun x : ℝ ↦ Real.sin (u * x) / u) (Real.cos (u * Ω)) Ω := fun Ω _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ u * x) u Ω := by
          simpa using (hasDerivAt_id Ω).const_mul u
        have hdiv := hlin.sin.div_const u
        rwa [mul_div_cancel_right₀ _ hu] at hdiv
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu1 hv1
        ((hψ.continuous_deriv (by norm_num)).intervalIntegrable (-M) M)
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (-M) M),
        hψ_M.1, hψ_M.2, zero_mul, zero_mul, sub_self, zero_sub,
        ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun Ω _ ↦ by ring
    have hsin_ibp : (∫ Ω in (-M)..M, deriv ψ Ω * Real.sin (u * Ω)) =
        u⁻¹ * ∫ Ω in (-M)..M, deriv (deriv ψ) Ω * Real.cos (u * Ω) := by
      have hdψ1 : ContDiff ℝ 1 (deriv ψ) :=
        (contDiff_succ_iff_deriv.mp (hψ : ContDiff ℝ ((1 : ℕ) + 1) ψ)).2.2
      have hu2 : ∀ Ω ∈ Set.uIcc (-M) M, HasDerivAt (deriv ψ) (deriv (deriv ψ) Ω) Ω :=
        fun Ω _ ↦ (hdψ1.differentiable (by norm_num) Ω).hasDerivAt
      have hv2 : ∀ Ω ∈ Set.uIcc (-M) M,
          HasDerivAt (fun x : ℝ ↦ -(Real.cos (u * x) / u)) (Real.sin (u * Ω)) Ω := fun Ω _ ↦ by
        have hlin : HasDerivAt (fun x : ℝ ↦ u * x) u Ω := by
          simpa using (hasDerivAt_id Ω).const_mul u
        have hdiv := (hlin.cos.div_const u).neg
        rwa [show -(-Real.sin (u * Ω) * u / u) = Real.sin (u * Ω) by field_simp [hu]] at hdiv
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu2 hv2
        (hddψ.intervalIntegrable (-M) M)
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable (-M) M),
        hdψ_M.1, hdψ_M.2, zero_mul, zero_mul, sub_self, zero_sub,
        ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun Ω _ ↦ by ring
    have hbd2_int : |∫ Ω in (-M)..M, deriv (deriv ψ) Ω * Real.cos (u * Ω)| ≤ C₂ := by
      calc |∫ Ω in (-M)..M, deriv (deriv ψ) Ω * Real.cos (u * Ω)|
        _ ≤ ∫ Ω in (-M)..M, |deriv (deriv ψ) Ω * Real.cos (u * Ω)| :=
            intervalIntegral.abs_integral_le_integral_abs hM_le
        _ ≤ ∫ _ in (-M)..M, max K₂ 0 := by
            refine intervalIntegral.integral_mono_on hM_le ?_ intervalIntegrable_const fun Ω hΩ ↦ ?_
            · exact ((hddψ.mul (Real.continuous_cos.comp
                (continuous_const.mul continuous_id))).abs).intervalIntegrable (-M) M
            · have hΩ' : Ω ∈ Set.uIcc (-M) M := by rwa [Set.uIcc_of_le hM_le]
              have hKΩ : |deriv (deriv ψ) Ω| ≤ max K₂ 0 :=
                le_trans (by simpa [Real.norm_eq_abs] using hK₂ Ω hΩ') (le_max_left _ _)
              calc |deriv (deriv ψ) Ω * Real.cos (u * Ω)|
                _ = |deriv (deriv ψ) Ω| * |Real.cos (u * Ω)| := abs_mul _ _
                _ ≤ max K₂ 0 * 1 := mul_le_mul hKΩ (Real.abs_cos_le_one _)
                    (abs_nonneg _) (le_max_right _ _)
                _ = max K₂ 0 := mul_one _
        _ = C₂ := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp [C₂]; ring
    have hbd2 : u ^ 2 * |∫ Ω in (-M)..M, ψ Ω * Real.cos (u * Ω)| ≤ C₂ := by
      rw [hcos_ibp, hsin_ibp, abs_mul, abs_neg, abs_inv, abs_mul, abs_inv]
      have husq : u ^ 2 * ((|u|)⁻¹ * ((|u|)⁻¹ *
          |∫ Ω in (-M)..M, deriv (deriv ψ) Ω * Real.cos (u * Ω)|)) =
          |∫ Ω in (-M)..M, deriv (deriv ψ) Ω * Real.cos (u * Ω)| := by
        have hpos : 0 < |u| := abs_pos.mpr hu
        field_simp [hpos.ne']
        rw [sq_abs]
      rw [husq]; exact hbd2_int
    have hsum : (1 + u ^ 2) * |∫ Ω in (-M)..M, ψ Ω * Real.cos (u * Ω)| ≤ C₀ + C₂ := by
      rw [add_mul, one_mul]; exact add_le_add hbd0 hbd2
    exact (le_div_iff₀ (by positivity : 0 < 1 + u ^ 2)).mpr (by linarith)

private lemma continuous_cosine_transform_mul {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    Continuous (fun u : ℝ ↦ (1 / Real.pi) * ∫ Ω : ℝ, ψ Ω * Real.cos (u * Ω)) := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R 0 + 1
  have hM : 0 < M := by positivity
  have hM_le : -M ≤ M := by linarith
  have hψ_vanish : ∀ Ω : ℝ, M ≤ |Ω| → ψ Ω = 0 := fun Ω hΩ ↦ by
    by_contra hne
    have hmem : Ω ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport ψ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    dsimp [M] at hΩ; linarith [le_max_left R 0]
  have heq : (fun u : ℝ ↦ (1 / Real.pi) * ∫ Ω : ℝ, ψ Ω * Real.cos (u * Ω)) =
      fun u : ℝ ↦ (1 / Real.pi) * ∫ Ω in (-M)..M, ψ Ω * Real.cos (u * Ω) := by
    ext u; congr 1
    rw [intervalIntegral.integral_of_le hM_le]; symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun Ω hΩ ↦ ?_
    have hge : M ≤ |Ω| := by
      rcases not_and_or.mp hΩ with h1 | h2
      · linarith [not_lt.mp h1, neg_le_abs Ω]
      · linarith [not_le.mp h2, le_abs_self Ω]
    rw [hψ_vanish Ω hge, zero_mul]
  rw [heq]
  have hcont_un : Continuous (Function.uncurry fun u Ω : ℝ ↦ ψ Ω * Real.cos (u * Ω)) :=
    (hψ.continuous.comp continuous_snd).mul
      (Real.continuous_cos.comp (continuous_fst.mul continuous_snd))
  have hcont_int := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hcont_un (-M) M
  exact continuous_const.mul hcont_int

private lemma integrable_cos_transform_of_mem {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    IntegrableOn (fun u : ℝ ↦ (1 / Real.pi) * ∫ Ω : ℝ, ψ Ω * Real.cos (u * Ω))
      (Set.Ioi (0 : ℝ)) := by
  obtain ⟨C, _, hbd⟩ := cosine_transform_second_deriv_bound hψ hsupp
  have hint_full : Integrable (fun u : ℝ ↦ (1 / Real.pi) * C * (1 + u ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)).const_mul
      ((1 / Real.pi) * C)
  refine hint_full.integrableOn.mono'
    ((continuous_cosine_transform_mul hψ hsupp).aestronglyMeasurable.restrict) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
  calc (1 / Real.pi) * |∫ Ω : ℝ, ψ Ω * Real.cos (u * Ω)|
    _ ≤ (1 / Real.pi) * (C / (1 + u ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbd u) (by positivity)
    _ = (1 / Real.pi) * C * (1 + u ^ 2)⁻¹ := by ring

private lemma integral_Ioi_cosine_transform_eq {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    (∫ u in Set.Ioi (0 : ℝ), (1 / Real.pi) * ∫ Ω : ℝ, ψ Ω * Real.cos (u * Ω)) = ψ 0 := by
  let H : ℝ → ℝ := fun u ↦ (1 / Real.pi) * ∫ Ω : ℝ, ψ Ω * Real.cos (u * Ω)
  have hH_int : IntegrableOn H (Set.Ioi (0 : ℝ)) := integrable_cos_transform_of_mem hψ hsupp
  have hlim1 : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, H u) atTop
      (𝓝 (∫ u in Set.Ioi (0 : ℝ), H u)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hH_int tendsto_id
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let M' : ℝ := max R₀ 0 + 1
  have hM' : 0 < M' := by positivity
  have hM'_le : -M' ≤ M' := by linarith
  have hψ_vanish : ∀ Ω : ℝ, M' ≤ |Ω| → ψ Ω = 0 := fun Ω hΩ ↦ by
    by_contra hne
    have hmem : Ω ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ (subset_tsupport ψ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    dsimp [M'] at hΩ; linarith [le_max_left R₀ 0]
  have hHeq : ∀ u : ℝ, H u = (1 / Real.pi) * ∫ Ω in (-M')..M', ψ Ω * Real.cos (u * Ω) :=
    fun u ↦ by
      dsimp [H]; congr 1
      rw [intervalIntegral.integral_of_le hM'_le]; symm
      refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun Ω hΩ ↦ ?_
      have hge : M' ≤ |Ω| := by
        rcases not_and_or.mp hΩ with h1 | h2
        · linarith [not_lt.mp h1, neg_le_abs Ω]
        · linarith [not_le.mp h2, le_abs_self Ω]
      rw [hψ_vanish Ω hge, zero_mul]
  have hR_eval : ∀ R : ℝ, 0 < R →
      (∫ u in (0 : ℝ)..R, H u) = (1 / (2 * Real.pi)) *
        ∫ Ω in (-M')..M', ψ Ω * oscillatoryCosIntegral (2 * R) 1 Ω := fun R hRpos ↦ by
    have hFub_int : IntegrableOn (Function.uncurry fun u Ω : ℝ ↦ ψ Ω * Real.cos (u * Ω))
        (Set.uIoc 0 R ×ˢ Set.uIoc (-M') M') volume := by
      have hcont_un : Continuous (Function.uncurry fun u Ω : ℝ ↦ ψ Ω * Real.cos (u * Ω)) :=
        (hψ.continuous.comp continuous_snd).mul
          (Real.continuous_cos.comp (continuous_fst.mul continuous_snd))
      have hint_icc := hcont_un.continuousOn.integrableOn_compact
        (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
        (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc 0 R ×ˢ Set.Icc (-M') M'))
      refine hint_icc.mono_set (Set.prod_mono ?_ ?_)
      · rw [Set.uIoc_of_le hRpos.le]; exact Set.Ioc_subset_Icc_self
      · rw [Set.uIoc_of_le hM'_le]; exact Set.Ioc_subset_Icc_self
    have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
      (F := fun u Ω : ℝ ↦ ψ Ω * Real.cos (u * Ω)) (a := 0) (b := R) (c := -M') (d := M')
      hFub_int
    calc (∫ u in (0 : ℝ)..R, H u)
      _ = (1 / Real.pi) * ∫ u in (0 : ℝ)..R, ∫ Ω in (-M')..M', ψ Ω * Real.cos (u * Ω) := by
          simp_rw [hHeq]; rw [intervalIntegral.integral_const_mul]
      _ = (1 / Real.pi) * ∫ Ω in (-M')..M', ∫ u in (0 : ℝ)..R, ψ Ω * Real.cos (u * Ω) := by
          rw [hswap]
      _ = (1 / (2 * Real.pi)) * ∫ Ω in (-M')..M', ψ Ω * oscillatoryCosIntegral (2 * R) 1 Ω := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun Ω _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]
          have hosc : oscillatoryCosIntegral (2 * R) 1 Ω =
              2 * ∫ u in (0 : ℝ)..R, Real.cos (u * Ω) := by
            rw [oscillatoryCosIntegral_eq_forward]
            have hsimp : (fun σ : ℝ ↦ (1 / (1 : ℝ) ^ 2) * Real.cos (σ * Ω / (2 * (1 : ℝ) ^ 2))) =
                fun σ ↦ Real.cos (σ * Ω / 2) := by
              ext σ; ring_nf
            have hsub2 : ∫ σ in (0 : ℝ)..R, Real.cos (σ * Ω) =
                (2⁻¹ : ℝ) * ∫ σ in (0 : ℝ)..2 * R, Real.cos (σ * Ω / 2) := by
              have hc := intervalIntegral.integral_comp_mul_left
                (fun s : ℝ ↦ Real.cos (s * Ω / 2)) (by norm_num : (2 : ℝ) ≠ 0)
                (a := (0 : ℝ)) (b := R)
              simpa [mul_zero, smul_eq_mul,
                show ∀ x : ℝ, 2 * x * Ω / 2 = x * Ω from fun x ↦ by ring] using hc
            rw [hsimp]
            have hmul2 := congrArg (fun x ↦ 2 * x) hsub2
            simp only [← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
              one_mul] at hmul2
            exact hmul2.symm
          rw [hosc]
          have hcomm : (∫ u in (0 : ℝ)..R, Real.cos (u * Ω)) =
              ∫ x in (0 : ℝ)..R, Real.cos (Ω * x) :=
            intervalIntegral.integral_congr fun x _ ↦ by rw [mul_comm]
          rw [hcomm]
          have hc : (1 / Real.pi) * (ψ Ω * ∫ x in (0 : ℝ)..R, Real.cos (Ω * x)) =
              (1 / (2 * Real.pi)) * (ψ Ω * (2 * ∫ x in (0 : ℝ)..R, Real.cos (Ω * x))) := by
            field_simp [Real.pi_ne_zero]
          exact hc
  obtain ⟨g, hg_c1, hg_eq⟩ := exists_c1_secant_of_contDiff_two hψ
  have hterm1 : Tendsto (fun R : ℝ ↦
      (1 / (2 * Real.pi)) * (2 * ψ 0 * ∫ θ in (-(R * M'))..(R * M'), Real.sin θ / θ))
      atTop (𝓝 (ψ 0)) := by
    have hlim := ((tendsto_symmetric_sinc_integral.comp
      (Filter.Tendsto.atTop_mul_const hM' tendsto_id)).const_mul (2 * ψ 0)).const_mul
      (1 / (2 * Real.pi))
    rwa [show (1 / (2 * Real.pi)) * (2 * ψ 0 * Real.pi) = ψ 0 by
      field_simp [Real.pi_ne_zero]] at hlim
  have hterm2 : Tendsto (fun R : ℝ ↦
      (1 / (2 * Real.pi)) * (2 * ∫ Ω in (-M')..M', g Ω * Real.sin (R * Ω)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_integral_mul_sin_atTop hM' hg_c1).const_mul (2 : ℝ)).const_mul
      (1 / (2 * Real.pi))
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, H u) atTop (𝓝 (ψ 0)) := by
    refine (by simpa [M', mul_add] using hterm1.add hterm2 : Tendsto (fun R : ℝ ↦
      (1 / (2 * Real.pi)) * (2 * ψ 0 * ∫ θ in (-(R * M'))..(R * M'), Real.sin θ / θ) +
        (1 / (2 * Real.pi)) * (2 * ∫ Ω in (-M')..M', g Ω * Real.sin (R * Ω)))
      atTop (𝓝 (ψ 0))).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hRpos
    rw [hR_eval R hRpos]
    have hae : ∀ᵐ Ω ∂volume, Ω ∈ Set.uIoc (-M') M' →
        ψ Ω * oscillatoryCosIntegral (2 * R) 1 Ω =
          2 * ψ 0 * (Real.sin (R * Ω) / Ω) + 2 * (g Ω * Real.sin (R * Ω)) := by
      filter_upwards [ae_ne_zero_real] with Ω hΩ _
      rw [oscillatoryCosIntegral_eq_sin_div one_ne_zero hΩ, hg_eq Ω,
        show 2 * R * Ω / (2 * (1 : ℝ) ^ 2) = R * Ω by ring]
      field_simp [hΩ]
    rw [intervalIntegral.integral_congr_ae hae]
    have hint_sin : IntervalIntegrable
        (fun Ω : ℝ ↦ 2 * ψ 0 * (Real.sin (R * Ω) / Ω)) volume (-M') M' := by
      have hcont : Continuous (fun Ω : ℝ ↦ 2 * ψ 0 * (R * Real.sinc (R * Ω))) :=
        continuous_const.mul (continuous_const.mul (Real.continuous_sinc.comp
          (continuous_const.mul continuous_id)))
      refine (hcont.intervalIntegrable (-M') M').congr_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_of_ae ae_ne_zero_real] with Ω hΩ
      rw [Real.sinc_of_ne_zero (mul_ne_zero hRpos.ne' hΩ)]; field_simp [hRpos.ne', hΩ]
    have hint_rem : IntervalIntegrable (fun Ω : ℝ ↦ 2 * (g Ω * Real.sin (R * Ω)))
        volume (-M') M' :=
      (continuous_const.mul (hg_c1.continuous.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable
        (-M') M'
    rw [intervalIntegral.integral_add hint_sin hint_rem,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add]
    have hsub := intervalIntegral.integral_comp_mul_left (fun θ : ℝ ↦ Real.sin θ / θ) hRpos.ne'
      (a := -M') (b := M')
    rw [show (fun Ω : ℝ ↦ Real.sin (R * Ω) / (R * Ω)) =
        fun Ω : ℝ ↦ R⁻¹ * (Real.sin (R * Ω) / Ω) by ext Ω; field_simp [hRpos.ne'],
      intervalIntegral.integral_const_mul, mul_neg, smul_eq_mul] at hsub
    have hsinc_eq := (mul_left_cancel₀ (inv_ne_zero hRpos.ne') hsub).symm
    have hmul_eq : R * M' = R * max R₀ 0 + R * 1 := by dsimp [M']; ring
    rw [hmul_eq] at hsinc_eq
    dsimp only [M'] at hsinc_eq ⊢
    rw [hsinc_eq]
    ring
  exact tendsto_nhds_unique hlim1 hlim2

private lemma integrableOn_comp_sub_mul_Ioi {F : ℝ → ℝ} {τ c : ℝ} (hc : 0 < c)
    (hF : IntegrableOn F (Set.Iic τ)) :
    IntegrableOn (fun u : ℝ ↦ F (τ - c * u)) (Set.Ioi (0 : ℝ)) := by
  have hc_ne : c ≠ 0 := hc.ne'
  have hmem : ∀ u : ℝ, u ∈ Set.Ioi (0 : ℝ) ↔ τ - c * u ∈ Set.Iio τ := fun u ↦ by
    simp only [Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro h <;> nlinarith
  have hind : (Set.Ioi (0 : ℝ)).indicator (fun u ↦ F (τ - c * u)) =
      fun u ↦ (Set.Iio τ).indicator F (τ - c * u) := by
    ext u
    by_cases hu : u ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((hmem u).mp hu)]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt (hmem u).mpr hu)]
  have hIio : Integrable ((Set.Iio τ).indicator F) volume :=
    (integrable_indicator_iff measurableSet_Iio).mpr (hF.mono_set Set.Iio_subset_Iic_self)
  have heq : (fun u : ℝ ↦ (Set.Iio τ).indicator F (τ - c * u)) =
      fun u ↦ (Set.Iio τ).indicator F (τ + -(c * u)) := by
    ext u; rw [sub_eq_add_neg]
  have h1 : Integrable (fun x : ℝ ↦ (Set.Iio τ).indicator F (τ + x)) volume :=
    (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) τ).integrable_comp_emb
      (Homeomorph.addLeft τ).measurableEmbedding |>.mpr hIio
  have h2 : Integrable (fun x : ℝ ↦ (Set.Iio τ).indicator F (τ + -x)) volume :=
    (MeasureTheory.Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding |>.mpr h1
  have h3 : Integrable (fun u : ℝ ↦ (Set.Iio τ).indicator F (τ + -(c * u))) volume :=
    (MeasureTheory.integrable_comp_mul_left_iff (fun x ↦ (Set.Iio τ).indicator F (τ + -x))
      hc_ne).mpr h2
  rw [← integrable_indicator_iff measurableSet_Ioi, hind, heq]
  exact h3

/-- **Full-line Markovian Dirichlet limit for the semi-infinite `(-∞, τ]` memory integral**:
for any `τ : ℝ`, compactly supported `C²` test function `ψ : ℝ → ℝ`, and bounded,
integrable memory profile `F : ℝ → ℝ` continuous at `τ` (`IntegrableOn F (Set.Iic τ)`,
`∃ B, ∀ σ ≤ τ, |F σ| ≤ B`),
`∫_{Ω ∈ ℝ} ψ(Ω) section6HalfLineIntegral τ ε Ω F dΩ → ψ(0) * F(τ)` as `ε → 0⁺`. -/
theorem tendsto_section6HalfLineIntegral_markovian {τ : ℝ} {ψ F : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ)
    (hF_int : IntegrableOn F (Set.Iic τ))
    (hF_bdd : ∃ B : ℝ, ∀ σ ≤ τ, |F σ| ≤ B)
    (hF_cont : ContinuousAt F τ) :
    Tendsto (fun ε : ℝ ↦ ∫ Ω : ℝ, ψ Ω * section6HalfLineIntegral τ ε Ω F)
      (𝓝[>] 0) (𝓝 (ψ 0 * F τ)) := by
  obtain ⟨B, hB⟩ := hF_bdd
  let B₀ : ℝ := max B 0
  have hB₀ : ∀ σ ≤ τ, |F σ| ≤ B₀ := fun σ hσ ↦ le_trans (hB σ hσ) (le_max_left _ _)
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let M : ℝ := max R₀ 0 + 1
  have hM : 0 < M := by positivity
  have hψ_vanish : ∀ Ω : ℝ, M ≤ |Ω| → ψ Ω = 0 := fun Ω hΩ ↦ by
    by_contra hne
    have hmem : Ω ∈ Metric.closedBall (0 : ℝ) R₀ := hR₀ (subset_tsupport ψ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    dsimp [M] at hΩ; linarith [le_max_left R₀ 0]
  let H : ℝ → ℝ := fun u ↦ (1 / Real.pi) * ∫ Ω : ℝ, ψ Ω * Real.cos (u * Ω)
  have hH_eq : ∀ ε > 0, (∫ Ω : ℝ, ψ Ω * section6HalfLineIntegral τ ε Ω F) =
      ∫ u in Set.Ioi (0 : ℝ), F (τ - ε ^ 2 * u) * H u := fun ε hε ↦ by
    have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε.ne'
    have hcomp_eq : ∀ Ω : ℝ, ψ Ω * section6HalfLineIntegral τ ε Ω F =
        ∫ u in Set.Ioi (0 : ℝ), (1 / Real.pi) * (ψ Ω * Real.cos (u * Ω)) * F (τ - ε ^ 2 * u) :=
      fun Ω ↦ by
        rw [section6HalfLineIntegral_eq_Ioi hε, ← mul_assoc,
          ← MeasureTheory.integral_const_mul (ψ Ω * (1 / Real.pi))
            (fun u : ℝ ↦ Real.cos (u * Ω) * F (τ - ε ^ 2 * u))]
        refine MeasureTheory.setIntegral_congr_fun
          (μ := volume) (measurableSet_Ioi (a := (0 : ℝ))) fun u _ ↦ ?_
        ring
    simp_rw [hcomp_eq]
    have hzero_compl : ∀ Ω : ℝ, Ω ∉ Set.Icc (-M) M →
        (∫ u in Set.Ioi (0 : ℝ),
          (1 / Real.pi) * (ψ Ω * Real.cos (u * Ω)) * F (τ - ε ^ 2 * u)) = 0 := fun Ω hΩ ↦ by
      have hge : M ≤ |Ω| := by
        rcases not_and_or.mp hΩ with h1 | h2
        · linarith [not_le.mp h1, neg_le_abs Ω]
        · linarith [not_le.mp h2, le_abs_self Ω]
      simp [hψ_vanish Ω hge]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl]
    let Φ : ℝ × ℝ → ℝ := fun p ↦
      (1 / Real.pi) * (ψ p.1 * Real.cos (p.2 * p.1)) * F (τ - ε ^ 2 * p.2)
    have hF_scale : IntegrableOn (fun u : ℝ ↦ F (τ - ε ^ 2 * u)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_comp_sub_mul_Ioi hε2_pos hF_int
    have hΦ_int : Integrable Φ ((volume.restrict (Set.Icc (-M) M)).prod
        (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hψ_int : IntegrableOn (fun Ω : ℝ ↦ (1 / Real.pi) * |ψ Ω|) (Set.Icc (-M) M) :=
        ((continuous_const.mul hψ.continuous.abs).continuousOn.integrableOn_Icc)
      have hmeas : AEStronglyMeasurable Φ
          ((volume.restrict (Set.Icc (-M) M)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        have hF_meas : AEStronglyMeasurable (fun u : ℝ ↦ F (τ - ε ^ 2 * u))
            (volume.restrict (Set.Ioi (0 : ℝ))) := hF_scale.aestronglyMeasurable
        have hm1 : AEStronglyMeasurable
            (fun p : ℝ × ℝ ↦ (1 / Real.pi) * (ψ p.1 * Real.cos (p.2 * p.1)))
            ((volume.restrict (Set.Icc (-M) M)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
          (continuous_const.mul ((hψ.continuous.comp continuous_fst).mul
            (Real.continuous_cos.comp (continuous_snd.mul continuous_fst)))).aestronglyMeasurable
        have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ F (τ - ε ^ 2 * p.2))
            ((volume.restrict (Set.Icc (-M) M)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
          hF_meas.comp_snd
        exact hm1.mul hm2
      have hmaj : Integrable (fun p : ℝ × ℝ ↦ ((1 / Real.pi) * |ψ p.1|) * |F (τ - ε ^ 2 * p.2)|)
          ((volume.restrict (Set.Icc (-M) M)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
        hψ_int.integrable.mul_prod (hF_scale.norm : Integrable _ _)
      refine hmaj.mono' hmeas ?_
      filter_upwards with ⟨Ω, u⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 1 / Real.pi)]
      calc (1 / Real.pi) * (|ψ Ω| * |Real.cos (u * Ω)|) * |F (τ - ε ^ 2 * u)|
        _ ≤ (1 / Real.pi) * (|ψ Ω| * 1) * |F (τ - ε ^ 2 * u)| := by
            gcongr; exact Real.abs_cos_le_one _
        _ = (1 / Real.pi) * |ψ Ω| * |F (τ - ε ^ 2 * u)| := by ring
    have hswap := MeasureTheory.integral_integral_swap (f := fun Ω u ↦ Φ (Ω, u)) hΦ_int
    rw [hswap]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hinner_eq : (∫ Ω in Set.Icc (-M) M, Φ (Ω, u)) = F (τ - ε ^ 2 * u) * H u := by
      have hsub : (∫ Ω in Set.Icc (-M) M, Φ (Ω, u)) =
          (1 / Real.pi * F (τ - ε ^ 2 * u)) * ∫ Ω in Set.Icc (-M) M, ψ Ω * Real.cos (u * Ω) := by
        rw [← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun Ω _ ↦ by
          dsimp [Φ]; ring
      have hfull : (∫ Ω in Set.Icc (-M) M, ψ Ω * Real.cos (u * Ω)) =
          ∫ Ω : ℝ, ψ Ω * Real.cos (u * Ω) := by
        refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun Ω hΩ ↦ ?_
        have hge : M ≤ |Ω| := by
          rcases not_and_or.mp hΩ with h1 | h2
          · linarith [not_le.mp h1, neg_le_abs Ω]
          · linarith [not_le.mp h2, le_abs_self Ω]
        rw [hψ_vanish Ω hge, zero_mul]
      rw [hsub, hfull]; dsimp [H]; ring
    exact hinner_eq
  have hH_int : IntegrableOn H (Set.Ioi (0 : ℝ)) := integrable_cos_transform_of_mem hψ hsupp
  have hbound_int : Integrable (fun u : ℝ ↦ B₀ * ‖H u‖) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hH_int.norm : Integrable _ _).const_mul B₀
  have hDCT : Tendsto (fun ε : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ), F (τ - ε ^ 2 * u) * H u)
      (𝓝[>] 0) (𝓝 (∫ u in Set.Ioi (0 : ℝ), (F τ * H u))) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (bound := fun u ↦ B₀ * ‖H u‖) ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hF_scale_meas : AEStronglyMeasurable (fun u : ℝ ↦ F (τ - ε ^ 2 * u))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (integrableOn_comp_sub_mul_Ioi (sq_pos_of_ne_zero hε.ne') hF_int).aestronglyMeasurable
      exact hF_scale_meas.mul hH_int.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hle : τ - ε ^ 2 * u ≤ τ := by
        have hu' : 0 < u := hu
        have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
        linarith [mul_nonneg hε2 hu'.le]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB₀ _ hle) (abs_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hinner_tend : Tendsto (fun ε : ℝ ↦ τ - ε ^ 2 * u) (𝓝[>] 0) (𝓝 τ) := by
        have hc : Tendsto (fun ε : ℝ ↦ τ - ε ^ 2 * u) (𝓝 (0 : ℝ)) (𝓝 (τ - (0 : ℝ) ^ 2 * u)) :=
          (continuous_const.sub ((continuous_pow 2).mul continuous_const)).continuousAt.tendsto
        simpa using hc.mono_left nhdsWithin_le_nhds
      exact (hF_cont.tendsto.comp hinner_tend).mul_const (H u)
  have hlim_val : (∫ u in Set.Ioi (0 : ℝ), F τ * H u) = ψ 0 * F τ := by
    rw [MeasureTheory.integral_const_mul, integral_Ioi_cosine_transform_eq hψ hsupp, mul_comm]
  rw [hlim_val] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (hH_eq ε hε).symm

/-- **Time-scale change on finite memory cutoffs `[a / ε², τ / ε²]`**:
under `τ = ε² t` and `σ = ε² s` (`ε > 0`), the time integral over `[a / ε², τ / ε²]`
transforms into `∫_a^τ (1 / (π ε²)) cos(((τ - σ) / ε²) Ω) F(σ) dσ`. -/
theorem section6_oscillatoryKernel_rescale {ε a τ : ℝ} (hε : 0 < ε)
    (k₁ η₂ η₃ η₄ : Vec3) (F : ℝ → ℝ) :
    (∫ s in (a / ε ^ 2)..(τ / ε ^ 2),
        section6OscillatoryKernel k₁ η₂ η₃ η₄ (τ / ε ^ 2) s * F (ε ^ 2 * s)) =
      ∫ σ in a..τ,
        (1 / (Real.pi * ε ^ 2)) *
          Real.cos ((τ - σ) / ε ^ 2 * resonanceFreq k₁ η₂ η₃ η₄) * F σ := by
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hε)
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun σ ↦ (1 / (Real.pi * ε ^ 2)) *
      Real.cos ((τ - σ) / ε ^ 2 * resonanceFreq k₁ η₂ η₃ η₄) * F σ)
    hε2 (a := a / ε ^ 2) (b := τ / ε ^ 2)
  rw [mul_div_cancel₀ _ hε2, mul_div_cancel₀ _ hε2] at hsub
  have hsub2 := congrArg (fun x ↦ ε ^ 2 * x) hsub
  simp only [smul_eq_mul] at hsub2
  rw [← mul_assoc, mul_inv_cancel₀ hε2, one_mul, ← intervalIntegral.integral_const_mul] at hsub2
  rw [← hsub2]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [section6OscillatoryKernel_def, show (τ - ε ^ 2 * s) / ε ^ 2 * resonanceFreq k₁ η₂ η₃ η₄ =
    (τ / ε ^ 2 - s) * resonanceFreq k₁ η₂ η₃ η₄ by field_simp [hε2]]
  field_simp [hε2]

/-- Finite-horizon `[0, τ]` oscillatory cosine integral for comparison with the unit-weight
half-line kernel: `∫_0^τ (1 / (π ε²)) cos(((τ - σ) / ε²) Ω) dσ`. -/
noncomputable def section6CosIntegral (τ ε Ω : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..τ, (1 / (Real.pi * ε ^ 2)) * Real.cos ((τ - σ) / ε ^ 2 * Ω)

/-- Unfolding lemma for `section6CosIntegral`. -/
theorem section6CosIntegral_def (τ ε Ω : ℝ) :
    section6CosIntegral τ ε Ω =
      ∫ σ in (0 : ℝ)..τ, (1 / (Real.pi * ε ^ 2)) * Real.cos ((τ - σ) / ε ^ 2 * Ω) := by
  rw [section6CosIntegral]

@[simp, grind =]
theorem section6CosIntegral_apply (τ ε Ω : ℝ) :
    section6CosIntegral τ ε Ω =
      ∫ σ in (0 : ℝ)..τ, (1 / (Real.pi * ε ^ 2)) * Real.cos ((τ - σ) / ε ^ 2 * Ω) := by
  rw [section6CosIntegral]

/-- Exact scaling bridge `section6CosIntegral τ ε Ω = (1 / (2π)) * oscillatoryCosIntegral (2τ) ε Ω`
via `u = 2 σ`. -/
theorem section6CosIntegral_eq_oscillatoryCosIntegral (τ ε Ω : ℝ) :
    section6CosIntegral τ ε Ω = (1 / (2 * Real.pi)) * oscillatoryCosIntegral (2 * τ) ε Ω := by
  rw [section6CosIntegral_def, oscillatoryCosIntegral_def]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ (1 / ε ^ 2) * Real.cos ((2 * τ - u) * Ω / (2 * ε ^ 2)))
    (by norm_num : (2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := τ)
  rw [mul_zero, smul_eq_mul] at hsub
  have hmul :
      (1 / Real.pi) * ∫ x in (0 : ℝ)..τ, 1 / ε ^ 2 * Real.cos ((2 * τ - 2 * x) * Ω / (2 * ε ^ 2)) =
      (1 / Real.pi) * ((2 : ℝ)⁻¹ * ∫ x in (0 : ℝ)..2 * τ,
        1 / ε ^ 2 * Real.cos ((2 * τ - x) * Ω / (2 * ε ^ 2))) :=
    congrArg (fun x ↦ (1 / Real.pi) * x) hsub
  rw [← mul_assoc, show (1 / Real.pi) * (2 : ℝ)⁻¹ = 1 / (2 * Real.pi) by ring,
    ← intervalIntegral.integral_const_mul] at hmul
  rw [← hmul]
  exact intervalIntegral.integral_congr fun σ _ ↦ by
    rw [show (2 * τ - 2 * σ) * Ω / (2 * ε ^ 2) = (τ - σ) / ε ^ 2 * Ω by ring]; ring

/-- **Exact evaluation of `section6CosIntegral` off resonance**:
for `ε ≠ 0` and `Ω ≠ 0`, `section6CosIntegral τ ε Ω = (1 / (π Ω)) sin(τ Ω / ε²)`. -/
theorem section6CosIntegral_eq_sin_div {τ ε Ω : ℝ} (hε : ε ≠ 0) (hΩ : Ω ≠ 0) :
    section6CosIntegral τ ε Ω = (1 / (Real.pi * Ω)) * Real.sin (τ * Ω / ε ^ 2) := by
  rw [section6CosIntegral_eq_oscillatoryCosIntegral, oscillatoryCosIntegral_eq_sin_div hε hΩ,
    show 2 * τ * Ω / (2 * ε ^ 2) = τ * Ω / ε ^ 2 by ring]
  ring

/-- Value of `section6CosIntegral` at resonance `Ω = 0`: `τ / (π ε²)`. -/
theorem section6CosIntegral_zero (τ ε : ℝ) :
    section6CosIntegral τ ε 0 = τ / (Real.pi * ε ^ 2) := by
  rw [section6CosIntegral_eq_oscillatoryCosIntegral, oscillatoryCosIntegral_zero]; ring

/-- **Compact-interval Markovian limit of the `[0, τ]` cutoff kernel**:
for `τ > 0`, `M > 0`, and `ContDiff ℝ 2 ψ`, `∫_{-M}^M ψ(Ω) section6CosIntegral τ ε Ω dΩ → ψ(0)`
as `ε → 0⁺`. -/
theorem tendsto_section6CosIntegral_markovian_interval {τ M : ℝ} (hτ : 0 < τ) (hM : 0 < M)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Tendsto (fun ε : ℝ ↦ ∫ Ω in (-M)..M, ψ Ω * section6CosIntegral τ ε Ω)
      (𝓝[>] 0) (𝓝 (ψ 0)) := by
  have hrew : ∀ ε : ℝ, (∫ Ω in (-M)..M, ψ Ω * section6CosIntegral τ ε Ω) =
      (1 / (2 * Real.pi)) * ∫ Ω in (-M)..M, ψ Ω * oscillatoryCosIntegral (2 * τ) ε Ω := fun ε ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun Ω _ ↦ by
      rw [section6CosIntegral_eq_oscillatoryCosIntegral]; ring
  simp_rw [hrew]
  have hlim := (tendsto_oscillatoryCosIntegral_markovian_interval
    (by positivity : 0 < 2 * τ) hM hψ).const_mul (1 / (2 * Real.pi))
  rwa [show (1 / (2 * Real.pi)) * (2 * Real.pi * ψ 0) = ψ 0 by field_simp [Real.pi_ne_zero]]
    at hlim

/-- **Full-line Markovian Dirichlet limit of the `[0, τ]` cutoff kernel**:
for any `τ > 0` and any compactly supported `C²` test function `ψ : ℝ → ℝ`, as `ε → 0⁺`,
`∫_{ℝ} ψ(Ω) section6CosIntegral τ ε Ω dΩ → ψ(0)`. -/
theorem tendsto_section6CosIntegral_markovian {τ : ℝ} (hτ : 0 < τ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    Tendsto (fun ε : ℝ ↦ ∫ Ω : ℝ, ψ Ω * section6CosIntegral τ ε Ω)
      (𝓝[>] 0) (𝓝 (ψ 0)) := by
  obtain ⟨M, hM, heq⟩ := integral_mul_eq_intervalIntegral_of_hasCompactSupport hsupp
  simp_rw [heq]; exact tendsto_section6CosIntegral_markovian_interval hτ hM hψ

/-- **Dirac-weight witness on the semi-infinite `(-∞, τ]` memory integral vs. `8π`**:
for any `τ > 0`, on a compactly supported `C²` bump function `ψ` with `ψ 0 = 1` and the decaying
exponential memory profile `F σ := Real.exp (σ - τ)` (`F τ = 1`), the semi-infinite integral
`section6HalfLineIntegral τ ε Ω F` converges to unit weight `1 · F τ = 1` as `ε → 0⁺`,
whereas the wave-turbulence kinetic prefactor `4` with half-phase cosine yields weight `8π ≠ 1`. -/
theorem section6_vs_wtKinetic_markovian_discrepancy {τ : ℝ} (hτ : 0 < τ) :
    let F : ℝ → ℝ := fun σ ↦ Real.exp (σ - τ)
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ ψ 0 = 1 ∧ F τ = 1 ∧
      Tendsto (fun ε : ℝ ↦ ∫ Ω : ℝ, ψ Ω * section6HalfLineIntegral τ ε Ω F) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun ε : ℝ ↦ ∫ Ω : ℝ, ψ Ω * section6CosIntegral τ ε Ω) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun ε : ℝ ↦ 4 * ∫ Ω : ℝ, ψ Ω * oscillatoryCosIntegral τ ε Ω)
        (𝓝[>] 0) (𝓝 (8 * Real.pi)) ∧ (1 : ℝ) ≠ 8 * Real.pi := by
  intro F
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have hFτ : F τ = 1 := by simp [F]
  have hF_bdd : ∃ B : ℝ, ∀ σ ≤ τ, |F σ| ≤ B := ⟨1, fun σ hσ ↦ by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith⟩
  have hF_cont : ContinuousAt F τ :=
    (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousAt
  have hF_int : IntegrableOn F (Set.Iic τ) := by
    have hpow : IntegrableOn (fun x : ℝ ↦ Real.exp (-τ) * Real.exp x) (Set.Iic τ) :=
      (integrableOn_exp_Iic τ).const_mul (Real.exp (-τ))
    refine hpow.congr_fun (fun σ _ ↦ ?_) measurableSet_Iic
    dsimp [F]; rw [← Real.exp_add, neg_add_eq_sub]
  refine ⟨b, b.contDiff, b.hasCompactSupport, hb0, hFτ, ?_, ?_, ?_, ?_⟩
  · simpa [hb0, hFτ] using tendsto_section6HalfLineIntegral_markovian
      b.contDiff b.hasCompactSupport hF_int hF_bdd hF_cont
  · simpa [hb0] using tendsto_section6CosIntegral_markovian hτ b.contDiff b.hasCompactSupport
  · simpa [hb0] using tendsto_wtKinetic_eight_pi_markovian hτ b.contDiff b.hasCompactSupport
  · exact ne_of_lt (by linarith [Real.two_le_pi])

end Section6NonMarkovian

end Papers.arxiv_2605_02540
