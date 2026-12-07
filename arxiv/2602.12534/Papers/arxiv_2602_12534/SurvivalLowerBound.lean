module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.TruncatedGaussianSampler

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Survival Probability Lower Bound and Gradient Sampler Runtime

High-probability survival-probability lower bound on the observed feature distribution
(`lem:survivalProbabilityLowerBound`) and polynomial runtime guarantee for the gradient sampler
(`cor:gradientSamplerRuntime`) from Section 3.3 and Appendix E of *Linear Regression with Unknown
Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), proved under standard Lean axioms:
- `expected_survivalProb_obsFeatureMeasure_ge`: Jensen lower bound on
  $\mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[p(x, w; S)]$.
- `obsFeatureMeasure_norm_sub_obsMean_gt_le`: $\frac{1}{2}$-net norm tail bound on
  $x - \mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[x]$.
- `survivalProb_lower_bound_obsFeatureMeasure` and
  `gradientSampler_steps_poly_bound_obsFeatureMeasure`.

## Main declarations

- `Papers.«arxiv-2602.12534».expected_survivalProb_obsFeatureMeasure_ge`
- `Papers.«arxiv-2602.12534».obsFeatureMeasure_norm_sub_obsMean_gt_le`
- `Papers.«arxiv-2602.12534».survivalProb_lower_bound_obsFeatureMeasure`
- `Papers.«arxiv-2602.12534».gradientSampler_steps_poly_bound_obsFeatureMeasure`

## Source correspondence

- `lem:survivalProbabilityLowerBound`: `expected_survivalProb_obsFeatureMeasure_ge`,
  `obsFeatureMeasure_norm_sub_obsMean_gt_le`, `survivalProb_lower_bound_obsFeatureMeasure`
- `cor:gradientSamplerRuntime`: `gradientSampler_steps_poly_bound_obsFeatureMeasure`

## Formalization notes

- `lem:survivalProbabilityLowerBound` (`main.tex` L2455–2465, L4372, L4419, L4502):
  In L4372, bounding $\mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[p_S(x)^2 \langle w - w^\star, x
  \rangle^2]$ via `asmp:moments` incurs an additional $1/\alpha$ factor when passing from
  $\mathcal{D}_{\mathrm{obs}}$ to $\mathcal{D}$; moreover, absorbing additive constants such as
  $2 + 2 \log(1/(\alpha - \varepsilon))$ and $\|w^\star\|_2^2 \sigma^2$ into $\Lambda^{12} / \rho^8$
  fails when $\Lambda = \rho \ll 1$. We state the exact explicit exponent `E` valid for all
  $\Lambda \ge 0$ and $\rho > 0$.
- `cor:gradientSamplerRuntime` (`main.tex` L2470): the statement omits the hypothesis
  $w^\star \in \mathcal{P}$ needed to invoke `lem:survivalProbabilityLowerBound`; included
  explicitly as `hwStar`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Survival probability lower bound (`lem:survivalProbabilityLowerBound`)
and gradient sampler runtime (`cor:gradientSamplerRuntime`) -/

section SurvivalLowerBoundAndRuntime

variable {d : ℕ}

private lemma integral_exp_neg_mul_ge_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q w : Ω → ℝ} {A B : ℝ} (hw_nn : ∀ ω, 0 ≤ w ω) (hA_pos : 0 < A)
    (hA_eq : ∫ ω, w ω ∂μ = A) (hB_eq : ∫ ω, q ω * w ω ∂μ = B) (hw_int : Integrable w μ)
    (hqw_int : Integrable (fun ω ↦ q ω * w ω) μ)
    (hexp_int : Integrable (fun ω ↦ Real.exp (-q ω) * w ω) μ) :
    A * Real.exp (-B / A) ≤ ∫ ω, Real.exp (-q ω) * w ω ∂μ := by
  set L := -B / A
  have h1 : Integrable (fun ω ↦ (1 - L) * w ω) μ := hw_int.const_mul (1 - L)
  have h1sub : Integrable (fun ω ↦ (1 - L) * w ω - q ω * w ω) μ := h1.sub hqw_int
  have hi := integral_mono (h1sub.const_mul (Real.exp L)) hexp_int fun ω ↦ by
    calc Real.exp L * ((1 - L) * w ω - q ω * w ω)
        = Real.exp L * w ω * (-q ω - L + 1) := by ring
      _ ≤ Real.exp L * w ω * Real.exp (-q ω - L) := mul_le_mul_of_nonneg_left
          (Real.add_one_le_exp (-q ω - L)) (mul_nonneg (Real.exp_nonneg L) (hw_nn ω))
      _ = Real.exp (-q ω) * w ω := by rw [mul_right_comm, ← Real.exp_add, add_sub_cancel]
  rw [integral_const_mul, integral_sub h1 hqw_int, integral_const_mul, hA_eq, hB_eq] at hi
  rwa [show Real.exp L * ((1 - L) * A - B) = A * Real.exp (-B / A) by
    dsimp [L]; field_simp [hA_pos.ne']; ring] at hi

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf1 : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂μ := by
  set m := ∫ ω, f ω ∂μ
  have hnn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 := integral_sub (hf2.add (integrable_const (m ^ 2))) (hf1.const_mul (2 * m))
  have h2 := integral_add hf2 (integrable_const (m ^ 2))
  have h3 : ∫ ω, 2 * m * f ω ∂μ = 2 * m * m := integral_const_mul _ _
  have hexp : ∫ ω, (f ω - m) ^ 2 ∂μ = ∫ ω, ((f ω ^ 2 + m ^ 2) - 2 * m * f ω) ∂μ :=
    integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  dsimp only [Pi.sub_apply, Pi.add_apply] at h1 h2
  linarith [show ∫ _ : Ω, m ^ 2 ∂μ = m ^ 2 by simp]

private lemma norm_sub_le_of_mem_projectionBall {wHat w wStar : Euc d} {Λ ρ α : ℝ}
    (hwStar : wStar ∈ projectionBall wHat Λ ρ α) (hw : w ∈ projectionBall wHat Λ ρ α) :
    ‖w - wStar‖ ≤ 12 * Λ / (ρ ^ 2 * α) := by
  rw [mem_projectionBall_iff, dist_eq_norm] at hw hwStar
  have htri := norm_sub_le_norm_sub_add_norm_sub w wHat wStar
  rw [norm_sub_rev wHat wStar] at htri
  linarith [show 6 * Λ / (ρ ^ 2 * α) + 6 * Λ / (ρ ^ 2 * α) = 12 * Λ / (ρ ^ 2 * α) by ring]

/-- Step 1 of `lem:survivalProbabilityLowerBound` (`main.tex` L4349–4428): Jensen lower bound on
the expected survival probability $\mathbb{E}_{x \sim \mathcal{D}_{\mathrm{obs}}}[p(x, w; S)]$ for
$w, w^\star \in \mathcal{P} = \overline{B}(\hat{w}, 6 \Lambda / (\rho^2 \alpha))$. -/
theorem expected_survivalProb_obsFeatureMeasure_ge {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar wHat w : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ}
    {α Λ M ρ ε : ℝ} (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hρ : 0 < ρ) (hε_lt : ε < α)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε)
    (hwStar : wStar ∈ projectionBall wHat Λ ρ α) (hw : w ∈ projectionBall wHat Λ ρ α) :
    Real.exp (-(2 + 2 * Real.log (1 / (α - ε)) +
        144 * Λ ^ 4 / (ρ ^ 4 * α ^ 3 * (α - ε) ^ 2))) ≤
      ∫ x, survivalProb x w S ∂(obsFeatureMeasure D wStar SStar) := by
  set Dobs := obsFeatureMeasure D wStar SStar; have hZ_pos := hmass.expectedSurvivalProb_pos
  have _ := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hZ_pos
  have hα := hmass.1; have hαε : 0 < α - ε := sub_pos.mpr hε_lt
  set pS := fun x ↦ survivalProb x wStar S; set pSStar := fun x ↦ survivalProb x wStar SStar
  set pDiff := fun x ↦ survivalProb x wStar (symmDiff SStar S)
  have hint_sq_SStar : Integrable (fun x ↦ pSStar x ^ 2) D :=
    Integrable.of_mem_Icc 0 1 ((measurable_survivalProb wStar hSStar).pow_const 2).aemeasurable
      (ae_of_all _ fun _ ↦ ⟨sq_nonneg _, pow_le_one₀ (survivalProb_nonneg _ _ _)
        (survivalProb_le_one _ _ _)⟩)
  have hmean_pSStar : α ≤ ∫ x, pSStar x ∂Dobs := by
    have hcs := sq_integral_le_integral_sq (integrable_survivalProb D wStar hSStar) hint_sq_SStar
    rw [integral_obsFeatureMeasure_real D wStar hSStar,
      show (fun x ↦ survivalProb x wStar SStar * pSStar x) = fun x ↦ pSStar x ^ 2 from
        funext fun _ ↦ (sq _).symm]
    exact hmass.2.2.trans ((le_div_iff₀ hZ_pos).mpr
      (by simpa [sq, expectedSurvivalProb_def] using hcs))
  have hmean_pS : α - ε ≤ ∫ x, pS x ∂Dobs := by
    have hsub := integral_sub (integrable_survivalProb Dobs wStar hSStar)
      (integrable_survivalProb Dobs wStar (hSStar.symmDiff hS))
    have hint_le := integral_mono ((integrable_survivalProb Dobs wStar hSStar).sub
      (integrable_survivalProb Dobs wStar (hSStar.symmDiff hS)))
      (integrable_survivalProb Dobs wStar hS) fun x ↦ by
      have hm := (measureReal_mono (fun z hz ↦ by
        by_cases hzS : z ∈ S <;> simp [hz, hzS] : SStar ⊆ S ∪ symmDiff SStar S)
        (measure_ne_top (gaussianReal ⟪wStar, x⟫_ℝ 1) _)).trans (measureReal_union_le _ _)
      change pSStar x ≤ pS x + pDiff x at hm; change pSStar x - pDiff x ≤ pS x; linarith
    dsimp only [Pi.sub_apply] at hsub hint_le; rw [responseMarginalMass_def] at hS_close; linarith
  have hint_pS2 : Integrable (fun x ↦ pS x ^ 2) Dobs :=
    Integrable.of_mem_Icc 0 1 ((measurable_survivalProb wStar hS).pow_const 2).aemeasurable
      (ae_of_all _ fun _ ↦ ⟨sq_nonneg _, pow_le_one₀ (survivalProb_nonneg _ _ _)
        (survivalProb_le_one _ _ _)⟩)
  set A := ∫ x, pS x ^ 2 ∂Dobs
  have hA_ge : (α - ε) ^ 2 ≤ A :=
    (pow_le_pow_left₀ hαε.le hmean_pS 2).trans
      (sq_integral_le_integral_sq (integrable_survivalProb Dobs wStar hS) hint_pS2)
  have hA_pos : 0 < A := (sq_pos_of_pos hαε).trans_le hA_ge
  have hint_sq_D : Integrable (fun x ↦ ⟪w - wStar, x⟫_ℝ ^ 2) D := by
    simpa [real_inner_comm] using (hmom.2.2.1 (w - wStar)).integrable_sq
  have hint_sq_obs := integrable_obsFeatureMeasure (wStar := wStar) hSStar hint_sq_D
  have hint_qA : Integrable (fun x ↦ ⟪w - wStar, x⟫_ℝ ^ 2 * pS x ^ 2) Dobs :=
    hint_sq_obs.mono' (((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable.mul
      ((measurable_survivalProb wStar hS).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (survivalProb_nonneg _ _ _)
          (survivalProb_le_one _ _ _)))
  set B := ∫ x, ⟪w - wStar, x⟫_ℝ ^ 2 * pS x ^ 2 ∂Dobs
  have hB_le : B ≤ 144 * Λ ^ 4 / (ρ ^ 4 * α ^ 3) := by
    have h1 : B ≤ ∫ x, ⟪w - wStar, x⟫_ℝ ^ 2 ∂Dobs := integral_mono hint_qA hint_sq_obs fun _ ↦
      mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (survivalProb_nonneg _ _ _)
        (survivalProb_le_one _ _ _))
    have h2 := integral_obsFeatureMeasure_bounds hSStar hmass hint_sq_D (fun _ ↦ sq_nonneg _)
    have h3 : ∫ x, ⟪w - wStar, x⟫_ℝ ^ 2 ∂D ≤ Λ ^ 2 * ‖w - wStar‖ ^ 2 := by
      simpa [real_inner_comm] using hmom.integral_inner_sq_le (w - wStar)
    have h4 : Λ ^ 2 * ‖w - wStar‖ ^ 2 ≤ Λ ^ 2 * (12 * Λ / (ρ ^ 2 * α)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le_of_mem_projectionBall hwStar hw) 2) (sq_nonneg Λ)
    calc B ≤ (1 / α) * ∫ x, ⟪w - wStar, x⟫_ℝ ^ 2 ∂D := h1.trans (h2.2.1.trans h2.2.2)
      _ ≤ (1 / α) * (Λ ^ 2 * (12 * Λ / (ρ ^ 2 * α)) ^ 2) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) (one_div_nonneg.mpr hα.le)
      _ = 144 * Λ ^ 4 / (ρ ^ 4 * α ^ 3) := by ring
  have hint_exp : Integrable (fun x ↦ Real.exp (-⟪w - wStar, x⟫_ℝ ^ 2) * pS x ^ 2) Dobs :=
    hint_pS2.mono' ((Real.continuous_exp.comp (((continuous_const.inner continuous_id).pow
      2).neg)).aestronglyMeasurable.mul
      ((measurable_survivalProb wStar hS).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))
  have hjensen := integral_exp_neg_mul_ge_local (fun _ ↦ sq_nonneg _) hA_pos rfl rfl
    hint_pS2 hint_qA hint_exp
  have hstep1 : Real.exp (-2) * (A * Real.exp (-B / A)) ≤ ∫ x, survivalProb x w S ∂Dobs := by
    calc Real.exp (-2) * (A * Real.exp (-B / A))
        ≤ ∫ x, Real.exp (-2) * (Real.exp (-⟪w - wStar, x⟫_ℝ ^ 2) * pS x ^ 2) ∂Dobs := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hjensen (Real.exp_nonneg _)
      _ ≤ ∫ x, survivalProb x w S ∂Dobs := integral_mono (hint_exp.const_mul _)
          (integrable_survivalProb Dobs w hS) fun x ↦ by
            have hsh := survivalProb_ge_sq_mul_exp_w x w wStar hS
            rw [show Real.exp (-⟪w - wStar, x⟫_ℝ ^ 2 - 2) =
              Real.exp (-2) * Real.exp (-⟪w - wStar, x⟫_ℝ ^ 2) by
              rw [← Real.exp_add]; congr 1; ring] at hsh; linarith
  have hlogA : (α - ε) ^ 2 = Real.exp (-(2 * Real.log (1 / (α - ε)))) := by
    rw [show -(2 * Real.log (1 / (α - ε))) = ((2 : ℕ) : ℝ) * Real.log (α - ε) by
      rw [one_div, Real.log_inv]; push_cast; ring, Real.exp_nat_mul, Real.exp_log hαε]
  have hBA : B / A ≤ 144 * Λ ^ 4 / (ρ ^ 4 * α ^ 3 * (α - ε) ^ 2) := by
    have hdiv := div_le_div₀ (by positivity) hB_le (sq_pos_of_pos hαε) hA_ge
    exact hdiv.trans_eq (div_div _ _ _)
  calc Real.exp (-(2 + 2 * Real.log (1 / (α - ε)) +
          144 * Λ ^ 4 / (ρ ^ 4 * α ^ 3 * (α - ε) ^ 2)))
      = Real.exp (-2) * (Real.exp (-(2 * Real.log (1 / (α - ε)))) *
          Real.exp (-(144 * Λ ^ 4 / (ρ ^ 4 * α ^ 3 * (α - ε) ^ 2)))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ = Real.exp (-2) * ((α - ε) ^ 2 *
          Real.exp (-(144 * Λ ^ 4 / (ρ ^ 4 * α ^ 3 * (α - ε) ^ 2)))) := by rw [← hlogA]
    _ ≤ Real.exp (-2) * (A * Real.exp (-B / A)) := by
        gcongr; rw [neg_div]; exact neg_le_neg hBA
    _ ≤ ∫ x, survivalProb x w S ∂Dobs := hstep1

/-- Step 2 of `lem:survivalProbabilityLowerBound` (`main.tex` L4440–4468): sub-Gaussian Euclidean
norm concentration around $\hat{\mu} = \mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[x]$ proved via a
$\frac{1}{2}$-net on $S^{d-1}$. -/
theorem obsFeatureMeasure_norm_sub_obsMean_gt_le {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ}
    {α Λ M σ t : ℝ} (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hsg : IsSubGaussianFeature D σ) (ht : 0 ≤ t) :
    let Dobs := obsFeatureMeasure D wStar SStar
    let μHat := ∫ x, x ∂Dobs
    let K := (5 / 4 : ℝ) * (σ * Real.sqrt (1 + Real.log (1 / α)) + Λ / α)
    Dobs.real {x | 2 * K * Real.sqrt (2 * (d : ℝ) + t) < ‖x - μHat‖} ≤ 2 * Real.exp (-t) := by
  intro Dobs μHat K
  have _ := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
  have hα := hmass.1; have hα_lt := hmass.2.1; have hσ := hsg.1
  have h1α : 0 ≤ Real.log (1 / α) := Real.log_nonneg ((one_le_div hα).mpr hα_lt)
  have hK_pos : 0 < K := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + Real.log (1 / α)) := Real.le_sqrt_of_sq_le (by linarith)
    dsimp [K]; have := div_nonneg hmom.1 hα.le; nlinarith
  set R := 2 * K * Real.sqrt (2 * (d : ℝ) + t)
  obtain ⟨N, hNsub, hNcov, hNcard⟩ :=
    exists_finset_isCover_sphere_euclideanSpace d (η := (1 / 2 : ℝ≥0)) (by norm_num)
  have hsub_union : {x : Euc d | R < ‖x - μHat‖} ⊆
      ⋃ u ∈ N, {x : Euc d | R / 2 ≤ |⟪u, x - μHat⟫_ℝ|} := fun x hx ↦ by
    have hx' : R < ‖x - μHat‖ := hx
    have hpos : 0 < ‖x - μHat‖ := (by positivity : 0 ≤ R).trans_lt hx'
    set z := ‖x - μHat‖⁻¹ • (x - μHat)
    obtain ⟨u, huN, hzu⟩ := hNcov.exists_norm_sub_le (by
      simp [z, norm_smul, inv_mul_cancel₀ hpos.ne'] : z ∈ Metric.sphere (0 : Euc d) 1)
    have hinner : ⟪u, x - μHat⟫_ℝ = ‖x - μHat‖ - ⟪z - u, x - μHat⟫_ℝ := by
      have h1 : ⟪z, x - μHat⟫_ℝ = ‖x - μHat‖ := by
        simp [z, inner_smul_left, sq]; field_simp [hpos.ne']
      rw [inner_sub_left, h1]; ring
    have hcs := (abs_real_inner_le_norm (z - u) (x - μHat)).trans
      (mul_le_mul_of_nonneg_right (by simpa using hzu : ‖z - u‖ ≤ 1 / 2) hpos.le)
    exact Set.mem_biUnion huN (show R / 2 ≤ |⟪u, x - μHat⟫_ℝ| by
      linarith [(le_abs_self _).trans hcs, le_abs_self ⟪u, x - μHat⟫_ℝ])
  have hlog2_gt : (0.64 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsqrt_log2 : Real.sqrt (Real.log (2 / α) / Real.log 2) ≤
      (5 / 4 : ℝ) * Real.sqrt (1 + Real.log (1 / α)) := by
    rw [show 2 / α = 2 * (1 / α) by ring, Real.log_mul two_ne_zero (one_div_pos.mpr hα).ne',
      add_div, div_self (by linarith : Real.log 2 ≠ 0), div_eq_inv_mul]
    have hdiv : (Real.log 2)⁻¹ * Real.log (1 / α) ≤ (25 / 16 : ℝ) * Real.log (1 / α) :=
      mul_le_mul_of_nonneg_right ((inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)) h1α
    exact (Real.sqrt_le_sqrt (show 1 + (Real.log 2)⁻¹ * Real.log (1 / α) ≤
        (25 / 16 : ℝ) * (1 + Real.log (1 / α)) by linarith)).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])
  have hinv_sqrt : 1 / Real.sqrt (Real.log 2) ≤ (5 / 4 : ℝ) := by
    have hsqrt : (4 / 5 : ℝ) ≤ Real.sqrt (Real.log 2) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)).symm ▸
        Real.sqrt_le_sqrt (by linarith [Real.log_two_gt_d9])
    rw [one_div]; exact (inv_anti₀ (by norm_num : (0 : ℝ) < 4 / 5) hsqrt).trans_eq (by norm_num)
  have hunit_tail : ∀ u ∈ N, Dobs.real {x : Euc d | R / 2 ≤ |⟪u, x - μHat⟫_ℝ|} ≤
      2 * Real.exp (-(2 * (d : ℝ) + t)) := fun u huN ↦ by
    obtain ⟨hmem, hle⟩ := psiOrliczNorm_two_sub_obsMean_obsFeatureMeasure_le_unit
      hSStar hmass hmom hsg (by simpa using hNsub huN)
    have hleK : psiOrliczNorm 2 (fun x ↦ ⟪u, x - μHat⟫_ℝ) Dobs ≤ K := hle.trans (by
      have h1 := mul_le_mul_of_nonneg_left hsqrt_log2 (zero_le_one.trans hσ)
      have h2 := mul_le_mul_of_nonneg_right hinv_sqrt (div_nonneg hmom.1 hα.le)
      dsimp [K]; linarith)
    have hlux : MeasureTheory.eLuxemburgNorm (expPowerYoung 2)
        (fun x ↦ ⟪u, x - μHat⟫_ℝ) Dobs ≤ ENNReal.ofReal K := by
      rw [← eOrliczPsiNorm_eq_eLuxemburgNorm_expPowerYoung, ← ENNReal.ofReal_toReal hmem,
        ← psiOrliczNorm_def]; exact ENNReal.ofReal_le_ofReal hleK
    have htail := measureReal_abs_ge_le_of_eLuxemburgNorm_expPowerYoung (p := 2) one_le_two hK_pos
      (by positivity : 0 ≤ R / 2) ((innerSL ℝ u).continuous.comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable hlux
    rwa [show ((R / 2) / K) ^ (2 : ℝ) = 2 * (d : ℝ) + t by
      rw [Real.rpow_two]; dsimp [R]
      rw [show 2 * K * Real.sqrt (2 * (d : ℝ) + t) / 2 / K = Real.sqrt (2 * (d : ℝ) + t) by
        field_simp [hK_pos.ne']]; exact Real.sq_sqrt (by positivity)] at htail
  have hcard_le : (N.card : ℝ) ≤ Real.exp (2 * (d : ℝ)) := by
    rw [show (1 + 2 / ((1 / 2 : ℝ≥0) : ℝ)) = 5 by norm_num] at hNcard
    have h5 : (5 : ℝ) ≤ Real.exp 2 := by
      rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith [Real.exp_one_gt_d9]
    exact hNcard.trans ((pow_le_pow_left₀ (by norm_num) h5 d).trans_eq
      (by rw [← Real.exp_nat_mul]; ring_nf))
  calc Dobs.real {x | R < ‖x - μHat‖}
      ≤ Dobs.real (⋃ u ∈ N, {x | R / 2 ≤ |⟪u, x - μHat⟫_ℝ|}) :=
        measureReal_mono hsub_union (measure_ne_top _ _)
    _ ≤ ∑ u ∈ N, Dobs.real {x | R / 2 ≤ |⟪u, x - μHat⟫_ℝ|} := measureReal_biUnion_finset_le N _
    _ ≤ (N.card : ℝ) * (2 * Real.exp (-(2 * (d : ℝ) + t))) :=
        (Finset.sum_le_sum hunit_tail).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ Real.exp (2 * (d : ℝ)) * (2 * Real.exp (-(2 * (d : ℝ) + t))) := by gcongr
    _ = 2 * Real.exp (-t) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- **Lemma 3.11 (`lem:survivalProbabilityLowerBound`)**: Under Assumptions 1–4, if
$\mathbb{E}_{\mathcal{D}_{\mathrm{obs}}}[p(x, w^\star; S^\star \triangle S)] \le \varepsilon <
\alpha$, $w^\star, w \in \mathcal{P}$, and $\eta \in (0, 1)$, then with probability at least
$1 - \eta$ under $x \sim \mathcal{D}_{\mathrm{obs}}$, $p(x, w; S) \ge \exp(-E)$ with $E$
polynomial in $(1 + \|w^\star\|_2^2)$, $(1 + \Lambda^2)$, $\sigma^2$, $1/\rho$, $1/\alpha$,
$1/(\alpha - \varepsilon)$, $d$, and $\log(1/\eta)$. -/
theorem survivalProb_lower_bound_obsFeatureMeasure {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar wHat w : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ}
    {α Λ M ρ σ ε η : ℝ} (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hsg : IsSubGaussianFeature D σ)
    (hε_lt : ε < α)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε)
    (hwStar : wStar ∈ projectionBall wHat Λ ρ α) (hw : w ∈ projectionBall wHat Λ ρ α)
    (hη0 : 0 < η) (hη1 : η < 1) :
    let Dobs := obsFeatureMeasure D wStar SStar
    let q := 2 + 2 * Real.log (1 / (α - ε)) + 144 * Λ ^ 4 / (ρ ^ 4 * α ^ 3 * (α - ε) ^ 2)
    let K := (5 / 4 : ℝ) * (σ * Real.sqrt (1 + Real.log (1 / α)) + Λ / α)
    let E := 4 + 2 * q + 32 * (‖wStar‖ ^ 2 + 144 * Λ ^ 2 / (ρ ^ 4 * α ^ 2)) * K ^ 2 *
      (2 * (d : ℝ) + q + Real.log (4 / η))
    1 - η ≤ Dobs.real {x | Real.exp (-E) ≤ survivalProb x w S} := by
  intro Dobs q K E
  have _ := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
  have hα := hmass.1; have hα_lt := hmass.2.1; have hρ := hcons.1; have hσ := hsg.1
  have hαε : 0 < α - ε := sub_pos.mpr hε_lt
  have hq_nn : 0 ≤ q := by
    have hε_nn : 0 ≤ ε := (integral_nonneg fun _ ↦ survivalProb_nonneg _ _ _).trans hS_close
    have hlog_nn : 0 ≤ Real.log (1 / (α - ε)) :=
      Real.log_nonneg ((one_le_div hαε).mpr (by linarith))
    dsimp [q]; positivity
  have ht_nn : 0 ≤ q + Real.log (4 / η) :=
    add_nonneg hq_nn (Real.log_nonneg ((one_le_div hη0).mpr (by linarith)))
  set μHat := ∫ x, x ∂Dobs; set R := 2 * K * Real.sqrt (2 * (d : ℝ) + (q + Real.log (4 / η)))
  set B : Set (Euc d) := {x | ‖x - μHat‖ ≤ R}
  have hB_meas : MeasurableSet B :=
    measurableSet_le (continuous_id.sub continuous_const).norm.measurable measurable_const
  have hBc_le : Dobs.real Bᶜ ≤ (Real.exp (-q) / 2) * η := by
    rw [show Bᶜ = {x : Euc d | R < ‖x - μHat‖} by ext x; simp [B]]
    refine (obsFeatureMeasure_norm_sub_obsMean_gt_le hSStar hmass hmom hsg ht_nn).trans_eq ?_
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (4 / η)),
      Real.exp_log (div_pos (by norm_num) hη0), inv_div]; ring
  have hBc_lt_exp : Dobs.real Bᶜ < Real.exp (-q) / 2 :=
    hBc_le.trans_lt (by nlinarith [Real.exp_pos (-q)])
  have hB_ge : 1 - η ≤ Dobs.real B := by
    have hBc_le_η : Dobs.real Bᶜ ≤ η :=
      hBc_le.trans (by nlinarith [Real.exp_le_one_iff.mpr (by linarith : -q ≤ 0)])
    linarith [probReal_compl_eq_one_sub (μ := Dobs) hB_meas]
  have hmean := expected_survivalProb_obsFeatureMeasure_ge hS hSStar hmass hmom hρ hε_lt
    hS_close hwStar hw
  have hex_xStar : ∃ xStar ∈ B, Real.exp (-q) / 2 ≤ survivalProb xStar w S := by
    by_contra hnone; push Not at hnone
    have hint1 : Integrable (fun x ↦ (Real.exp (-q) / 2) * B.indicator (1 : Euc d → ℝ) x) Dobs :=
      ((integrable_const (1 : ℝ)).indicator hB_meas).const_mul _
    have hint2 : Integrable (Bᶜ.indicator (1 : Euc d → ℝ)) Dobs :=
      (integrable_const (1 : ℝ)).indicator hB_meas.compl
    have hadd := integral_add hint1 hint2
    have hle := integral_mono (integrable_survivalProb Dobs w hS) (hint1.add hint2) fun x ↦ by
      dsimp only [Pi.add_apply]
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (by simpa using hx),
          Pi.one_apply, mul_one, add_zero]
        exact (hnone x hx).le
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hx,
          Pi.one_apply, mul_zero, zero_add]
        exact survivalProb_le_one x w S
    dsimp only [Pi.add_apply] at hadd hle
    rw [hadd, integral_const_mul, integral_indicator_one hB_meas,
      integral_indicator_one hB_meas.compl] at hle
    have : (Real.exp (-q) / 2) * Dobs.real B ≤ Real.exp (-q) / 2 :=
      mul_le_of_le_one_right (by positivity) measureReal_le_one
    linarith
  obtain ⟨xStar, hxStar_B, hxStar_p⟩ := hex_xStar
  have hdist_w := norm_sub_le_of_mem_projectionBall hwStar hw
  have hw_sq : ‖w‖ ^ 2 ≤ 2 * (‖wStar‖ ^ 2 + 144 * Λ ^ 2 / (ρ ^ 4 * α ^ 2)) := by
    have h1 : ‖w‖ ≤ ‖wStar‖ + 12 * Λ / (ρ ^ 2 * α) := by
      have := norm_add_le wStar (w - wStar); rw [add_sub_cancel] at this; linarith
    have h2 := pow_le_pow_left₀ (norm_nonneg w) h1 2
    nlinarith [sq_nonneg (‖wStar‖ - 12 * Λ / (ρ ^ 2 * α)),
      show (12 * Λ / (ρ ^ 2 * α)) ^ 2 = 144 * Λ ^ 2 / (ρ ^ 4 * α ^ 2) by ring]
  have hK_nn : 0 ≤ K := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (zero_le_one.trans hσ)
    (Real.sqrt_nonneg _)) (div_nonneg hmom.1 hα.le))
  have hB_sub : B ⊆ {x : Euc d | Real.exp (-E) ≤ survivalProb x w S} := by
    intro x hx
    have hxx : ‖x - xStar‖ ≤ 2 * R := by
      linarith [norm_sub_le_norm_sub_add_norm_sub x μHat xStar, norm_sub_rev μHat xStar,
        show ‖x - μHat‖ ≤ R from hx, show ‖xStar - μHat‖ ≤ R from hxStar_B]
    have hxx_sq : ‖x - xStar‖ ^ 2 ≤ 16 * K ^ 2 * (2 * (d : ℝ) + q + Real.log (4 / η)) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hxx 2
      have hR2 : (2 * R) ^ 2 = 16 * K ^ 2 * (2 * (d : ℝ) + q + Real.log (4 / η)) := by
        dsimp [R]; rw [mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) d])]; ring
      linarith
    have hinner_sq : ⟪w, x - xStar⟫_ℝ ^ 2 ≤
        32 * (‖wStar‖ ^ 2 + 144 * Λ ^ 2 / (ρ ^ 4 * α ^ 2)) * K ^ 2 *
          (2 * (d : ℝ) + q + Real.log (4 / η)) := by
      have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w (x - xStar)) 2
      rw [sq_abs, mul_pow] at hcs
      exact hcs.trans ((mul_le_mul hw_sq hxx_sq (sq_nonneg _) (by positivity)).trans_eq (by ring))
    have hp_sq : Real.exp (-2 - 2 * q) ≤ survivalProb xStar w S ^ 2 := by
      have h4 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        nlinarith [Real.exp_one_gt_two]
      have hlog2 : Real.exp (-2) ≤ 1 / 4 := by
        rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h4
      have h1 := pow_le_pow_left₀ (by positivity) hxStar_p 2
      rw [div_pow, ← Real.exp_nat_mul] at h1
      calc Real.exp (-2 - 2 * q) = Real.exp (-2) * Real.exp (-(2 * q)) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ (1 / 4 : ℝ) * Real.exp (-(2 * q)) :=
            mul_le_mul_of_nonneg_right hlog2 (Real.exp_nonneg _)
        _ = Real.exp ((2 : ℕ) * (-q)) / 2 ^ 2 := by push_cast; ring_nf
        _ ≤ survivalProb xStar w S ^ 2 := h1
    calc Real.exp (-E)
        = Real.exp (-2 - 2 * q) * Real.exp (-(32 * (‖wStar‖ ^ 2 + 144 * Λ ^ 2 / (ρ ^ 4 * α ^ 2)) *
            K ^ 2 * (2 * (d : ℝ) + q + Real.log (4 / η))) - 2) := by
          rw [← Real.exp_add]; congr 1; dsimp [E]; ring
      _ ≤ survivalProb xStar w S ^ 2 * Real.exp (-⟪w, x - xStar⟫_ℝ ^ 2 - 2) := by gcongr
      _ ≤ survivalProb x w S := survivalProb_ge_sq_mul_exp_x x xStar w hS
  exact hB_ge.trans (measureReal_mono hB_sub (measure_ne_top _ _))

/-- **Corollary 3.12 (`cor:gradientSamplerRuntime`)**: Combining `lem:truncatedGaussianSampler`
(`dgtSamplerSteps_le_poly`) and `lem:survivalProbabilityLowerBound`
(`survivalProb_lower_bound_obsFeatureMeasure`), with probability at least $1 - \eta$ over
$x \sim \mathcal{D}_{\mathrm{obs}}$ the constructive DGT19 step count
`dgtSamplerSteps kS (survivalProb x w S) ζ` is bounded by an explicit polynomial in $k_S$,
$\|w^\star\|_2$, $\Lambda$, $\sigma$, $1/\rho$, $1/\alpha$, $d$, $\log(1/\eta)$, and
$\max(0, \log(1/\zeta))$. -/
theorem gradientSampler_steps_poly_bound_obsFeatureMeasure
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar wHat w : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {kS : ℕ} {l r : Fin kS → ℝ}
    {α Λ M ρ σ ε ζ η : ℝ} (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hsg : IsSubGaussianFeature D σ)
    (hε_lt : ε < α / 2)
    (hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin kS, Set.Icc (l i) (r i))) ≤ ε)
    (hwStar : wStar ∈ projectionBall wHat Λ ρ α) (hw : w ∈ projectionBall wHat Λ ρ α)
    (hζ : 0 < ζ) (hη0 : 0 < η) (hη1 : η < 1) :
    let S := ⋃ i : Fin kS, Set.Icc (l i) (r i)
    let Dobs := obsFeatureMeasure D wStar SStar
    let q := 2 + 2 * Real.log (2 / α) + 576 * Λ ^ 4 / (ρ ^ 4 * α ^ 5)
    let K := (5 / 4 : ℝ) * (σ * Real.sqrt (1 + Real.log (1 / α)) + Λ / α)
    let E := 4 + 2 * q + 32 * (‖wStar‖ ^ 2 + 144 * Λ ^ 2 / (ρ ^ 4 * α ^ 2)) * K ^ 2 *
      (2 * (d : ℝ) + q + Real.log (4 / η))
    1 - η ≤ Dobs.real {x | 0 < survivalProb x w S ∧
      (dgtSamplerSteps kS (survivalProb x w S) ζ : ℝ) ≤
        80 * ((kS : ℝ) ^ 2 + 1) * (1 + E + max 0 (Real.log (1 / ζ)))} := by
  intro S Dobs q K E
  have _ := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
  have hα := hmass.1; have hρ := hcons.1; have hε_lt_α : ε < α := by linarith
  have hαε_ge : α / 2 < α - ε := by linarith
  set q₀ := 2 + 2 * Real.log (1 / (α - ε)) + 144 * Λ ^ 4 / (ρ ^ 4 * α ^ 3 * (α - ε) ^ 2)
  set E₀ := 4 + 2 * q₀ + 32 * (‖wStar‖ ^ 2 + 144 * Λ ^ 2 / (ρ ^ 4 * α ^ 2)) * K ^ 2 *
    (2 * (d : ℝ) + q₀ + Real.log (4 / η))
  have hq₀_le : q₀ ≤ q := by
    have hlog := Real.log_le_log (one_div_pos.mpr (by linarith))
      ((one_div_le_one_div_of_le (by positivity) hαε_ge.le).trans_eq (by ring) :
        1 / (α - ε) ≤ 2 / α)
    have hden : ρ ^ 4 * α ^ 3 * (α / 2) ^ 2 ≤ ρ ^ 4 * α ^ 3 * (α - ε) ^ 2 := by gcongr
    have hdiv : 144 * Λ ^ 4 / (ρ ^ 4 * α ^ 3 * (α - ε) ^ 2) ≤ 576 * Λ ^ 4 / (ρ ^ 4 * α ^ 5) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq (by ring)
    dsimp [q₀, q]; linarith
  have hE₀_le : E₀ ≤ E := by
    have hfac : 0 ≤ 32 * (‖wStar‖ ^ 2 + 144 * Λ ^ 2 / (ρ ^ 4 * α ^ 2)) * K ^ 2 := by positivity
    dsimp [E₀, E]; nlinarith
  have hsurv := survivalProb_lower_bound_obsFeatureMeasure hS_meas hSStar hmass hmom hcons hsg
    hε_lt_α hS_close hwStar hw hη0 hη1
  have hsub : {x : Euc d | Real.exp (-E₀) ≤ survivalProb x w S} ⊆
      {x : Euc d | 0 < survivalProb x w S ∧
        (dgtSamplerSteps kS (survivalProb x w S) ζ : ℝ) ≤
          80 * ((kS : ℝ) ^ 2 + 1) * (1 + E + max 0 (Real.log (1 / ζ)))} := by
    intro x hx
    have hpx_pos : 0 < survivalProb x w S := (Real.exp_pos (-E₀)).trans_le hx
    refine ⟨hpx_pos, (dgtSamplerSteps_le_poly kS hpx_pos (survivalProb_le_one x w S) hζ).trans ?_⟩
    have hlog_le : Real.log (1 / survivalProb x w S) ≤ E :=
      (Real.log_le_log (one_div_pos.mpr hpx_pos)
        (one_div_le_one_div_of_le (Real.exp_pos (-E₀)) hx)).trans
        ((by simp : Real.log (1 / Real.exp (-E₀)) = E₀).le.trans hE₀_le)
    gcongr
  exact hsurv.trans (measureReal_mono hsub (measure_ne_top _ _))

end SurvivalLowerBoundAndRuntime

end Papers.arxiv_2602_12534

end
