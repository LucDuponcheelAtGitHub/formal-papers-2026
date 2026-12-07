module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "A New Look at the Classical
   Estimation Problem", arXiv:2607.24890v1, https://arxiv.org/abs/2607.24890. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.LambdaInformation.Scalar
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2607_24890.UnbiasedHilbert

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Scores, Regularity Conditions, Bartlett Identities, and Bhattacharya Bounds

Formalization in Lean with standard axioms of Section 4.1 and first-order
regularity from Section 5.1 of Paul W. Vos, *A New Look at the Classical
Estimation Problem* (`arXiv:2607.24890v2`); $k$-th-order regularity and subspace inclusions are in
`Papers.arxiv_2607_24890.OrderKScoreBounds`.

## Main declarations

- Smooth density families, higher scores, and Lecture 16 first-order regularity:
  `Papers.arxiv_2607_24890.higherScore`, `Papers.arxiv_2607_24890.densityRatio`,
  `Papers.arxiv_2607_24890.HasSmoothDensityFamily`, `Papers.arxiv_2607_24890.IsScoreDomAt`,
  `Papers.arxiv_2607_24890.IsScoreDomFamily`, `Papers.arxiv_2607_24890.HasScoreRegularity`,
  `Papers.arxiv_2607_24890.densityScoreLp`,
  `Papers.arxiv_2607_24890.tendsto_L2_densityRatio_diffQuot`,
  `Papers.arxiv_2607_24890.hasScoreAt_of_scoreDomAt`,
  `Papers.arxiv_2607_24890.likelihoodRatio_ae_eq_densityRatio`,
  `Papers.arxiv_2607_24890.isUnbiasedEstimator_iff_mem_unbiasedEstimates`,
  `Papers.arxiv_2607_24890.item12E_differentiable_and_cramer_rao`.
- Master differentiation identity, Bartlett identities, and Bhattacharya bounds:
  `Papers.arxiv_2607_24890.hasDerivAt_integral_param_eq`,
  `Papers.arxiv_2607_24890.deriv_integral_param_eq`,
  `Papers.arxiv_2607_24890.bartlett_higherScore_integral_eq_zero`,
  `Papers.arxiv_2607_24890.bartlett_second_order`,
  `Papers.arxiv_2607_24890.item13_expected_second_deriv_log`,
  `Papers.arxiv_2607_24890.scoreSpan`, `Papers.arxiv_2607_24890.scoreProj`,
  `Papers.arxiv_2607_24890.bhattacharya_bound`,
  `Papers.arxiv_2607_24890.bhattacharya_bound_mono`,
  `Papers.arxiv_2607_24890.k1_projection_eq`,
  `Papers.arxiv_2607_24890.k1_projection_norm_sq`,
  `Papers.arxiv_2607_24890.cramer_rao_unbiased`.

## Source correspondence

- `NewLookAtClassicalEstimation.tex`:
  - Section 4.1: higher scores, Fisher information additivity, master
    identity (`\eqref{eq:master}`), Item 13, Bartlett identities, finite score spans
    $W_\theta^{(k)}$, Bhattacharya bounds (Item 11), $k = 1$ projection
    (`\eqref{eq:k1-projection}`), and the information inequality (Item 12, `\eqref{eq:CR}`).
  - Section 5.1: Conditions 1–3 and Item 12E.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2607_24890

section PointwiseScores

variable {S : Type*}

/-- Higher-order relative likelihood derivative $\gamma_\theta^{(k)}(s) =
\ell_\theta^{(k)}(s) / \ell_\theta(s)$. -/
noncomputable def higherScore (ℓ : ℝ → S → ℝ) (k : ℕ) (θ : ℝ) (s : S) : ℝ :=
  iteratedDeriv k (fun δ ↦ ℓ δ s) θ / ℓ θ s

/-- Definitional unfolding of `higherScore`. -/
lemma higherScore_def (ℓ : ℝ → S → ℝ) (k : ℕ) (θ : ℝ) (s : S) :
    higherScore ℓ k θ s = iteratedDeriv k (fun δ ↦ ℓ δ s) θ / ℓ θ s := by rfl

/-- Pointwise evaluation of `higherScore`. -/
@[simp, grind =] theorem higherScore_apply (ℓ : ℝ → S → ℝ) (k : ℕ) (θ : ℝ) (s : S) :
    higherScore ℓ k θ s = iteratedDeriv k (fun δ ↦ ℓ δ s) θ / ℓ θ s := by rfl

/-- At order $k = 0$, `higherScore` equals $1$ wherever $\ell_\theta(s) \neq 0$. -/
theorem higherScore_zero {ℓ : ℝ → S → ℝ} {θ : ℝ} {s : S} (hℓ : ℓ θ s ≠ 0) :
    higherScore ℓ 0 θ s = 1 := by rw [higherScore_def, iteratedDeriv_zero, div_self hℓ]

/-- At order $k = 1$, `higherScore` is the score $\ell'_\theta(s) / \ell_\theta(s)$. -/
theorem higherScore_one (ℓ : ℝ → S → ℝ) (θ : ℝ) (s : S) :
    higherScore ℓ 1 θ s = deriv (fun δ ↦ ℓ δ s) θ / ℓ θ s := by
  rw [higherScore_def, iteratedDeriv_one]

/-- Pointwise log-likelihood derivative $(\log \ell_\theta(s))' = \gamma_\theta^{(1)}(s)$. -/
theorem deriv_log_eq_higherScore_one {ℓ : ℝ → S → ℝ} {θ : ℝ} {s : S}
    (hpos : 0 < ℓ θ s) (hd : DifferentiableAt ℝ (fun δ ↦ ℓ δ s) θ) :
    deriv (fun δ ↦ Real.log (ℓ δ s)) θ = higherScore ℓ 1 θ s := by
  rw [higherScore_one, (hd.hasDerivAt.log hpos.ne').deriv]

/-- Existence and value of the derivative of the $j$-th iterated derivative of a $C^k$
scalar function on an open set for $j < k$. -/
theorem hasDerivAt_iteratedDeriv_of_contDiffOn {Θ : Set ℝ} {f : ℝ → ℝ} {k j : ℕ} {θ : ℝ}
    (hopen : IsOpen Θ) (hθ : θ ∈ Θ) (hjk : j < k) (hck : ContDiffOn ℝ k f Θ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f θ) θ := by
  have hd_w : DifferentiableAt ℝ (iteratedDerivWithin j f Θ) θ :=
    ((hck.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hjk) hopen.uniqueDiffOn) θ
      hθ).differentiableAt (hopen.mem_nhds hθ)
  have hev : iteratedDeriv j f =ᶠ[𝓝 θ] iteratedDerivWithin j f Θ :=
    Filter.eventually_of_mem (hopen.mem_nhds hθ) fun _ hu ↦
      (iteratedDerivWithin_of_isOpen hopen hu).symm
  rw [iteratedDeriv_succ]
  exact (hd_w.congr_of_eventuallyEq hev).hasDerivAt

/-- Pointwise second log-likelihood derivative identity
$(\log \ell_\theta(s))'' = \gamma_\theta^{(2)}(s) - (\gamma_\theta^{(1)}(s))^2$. -/
theorem iteratedDeriv_two_log_eq_higherScore_two_sub_sq {ℓ : ℝ → S → ℝ} {Θ : Set ℝ} {θ : ℝ}
    {s : S} (hopen : IsOpen Θ) (hθ : θ ∈ Θ) (hpos : ∀ δ ∈ Θ, 0 < ℓ δ s)
    (hc2 : ContDiffOn ℝ 2 (fun δ ↦ ℓ δ s) Θ) :
    iteratedDeriv 2 (fun δ ↦ Real.log (ℓ δ s)) θ =
      higherScore ℓ 2 θ s - (higherScore ℓ 1 θ s) ^ 2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : (fun δ ↦ deriv (fun u ↦ Real.log (ℓ u s)) δ) =ᶠ[𝓝 θ]
      fun δ ↦ deriv (fun u ↦ ℓ u s) δ / ℓ δ s := by
    filter_upwards [hopen.mem_nhds hθ] with δ hδ
    exact ((((hc2.contDiffAt (hopen.mem_nhds hδ)).of_le one_le_two).differentiableAt
      one_ne_zero).hasDerivAt.log (hpos δ hδ).ne').deriv
  rw [hev.deriv_eq]
  have hd1 := (((hc2.contDiffAt (hopen.mem_nhds hθ)).of_le one_le_two).differentiableAt
    one_ne_zero).hasDerivAt
  have hd2 : HasDerivAt (fun δ ↦ deriv (fun u ↦ ℓ u s) δ)
      (iteratedDeriv 2 (fun u ↦ ℓ u s) θ) θ := by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_of_contDiffOn hopen hθ one_lt_two hc2
  have hq : HasDerivAt (fun δ ↦ deriv (fun u ↦ ℓ u s) δ / ℓ δ s)
      ((iteratedDeriv 2 (fun u ↦ ℓ u s) θ * ℓ θ s -
        deriv (fun u ↦ ℓ u s) θ * deriv (fun u ↦ ℓ u s) θ) / ℓ θ s ^ 2) θ :=
    hd2.div hd1 (hpos θ hθ).ne'
  rw [hq.deriv, higherScore_def, higherScore_one]
  field_simp [(hpos θ hθ).ne']

/-- Density likelihood ratio $\Omega_{\delta,\theta}(s) = \ell_\delta(s) / \ell_\theta(s)$. -/
noncomputable def densityRatio (ℓ : ℝ → S → ℝ) (δ θ : ℝ) (s : S) : ℝ := ℓ δ s / ℓ θ s

/-- Definitional unfolding of `densityRatio`. -/
lemma densityRatio_def (ℓ : ℝ → S → ℝ) (δ θ : ℝ) (s : S) :
    densityRatio ℓ δ θ s = ℓ δ s / ℓ θ s := by rfl

/-- Pointwise evaluation of `densityRatio`. -/
@[simp, grind =] theorem densityRatio_apply (ℓ : ℝ → S → ℝ) (δ θ : ℝ) (s : S) :
    densityRatio ℓ δ θ s = ℓ δ s / ℓ θ s := by rfl

/-- At $\delta = \theta$, `densityRatio` equals $1$ wherever $\ell_\theta(s) \neq 0$. -/
theorem densityRatio_self {ℓ : ℝ → S → ℝ} {θ : ℝ} {s : S} (hℓ : ℓ θ s ≠ 0) :
    densityRatio ℓ θ θ s = 1 := div_self hℓ

end PointwiseScores

section SmoothDensityAndItem12E

variable {S : Type*} [MeasurableSpace S]

/-- Smooth positive density family on an open set $\Theta \subseteq \mathbb{R}$. -/
@[expose] def HasSmoothDensityFamily (P : ℝ → Measure S) (μ : Measure S)
    (Θ : Set ℝ) (ℓ : ℝ → S → ℝ) : Prop :=
  IsOpen Θ ∧ SigmaFinite μ ∧
    (∀ θ ∈ Θ, P θ = μ.withDensity (fun s ↦ ENNReal.ofReal (ℓ θ s))) ∧
    (∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) ∧ (∀ θ ∈ Θ, Measurable (ℓ θ)) ∧
    (∀ θ ∈ Θ, ∀ s, 0 < ℓ θ s) ∧ ∀ s, ContDiffOn ℝ 1 (fun δ ↦ ℓ δ s) Θ

/-- Definitional unfolding of `HasSmoothDensityFamily`. -/
lemma hasSmoothDensityFamily_def (P : ℝ → Measure S) (μ : Measure S)
    (Θ : Set ℝ) (ℓ : ℝ → S → ℝ) : HasSmoothDensityFamily P μ Θ ℓ =
      (IsOpen Θ ∧ SigmaFinite μ ∧
        (∀ θ ∈ Θ, P θ = μ.withDensity (fun s ↦ ENNReal.ofReal (ℓ θ s))) ∧
        (∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) ∧ (∀ θ ∈ Θ, Measurable (ℓ θ)) ∧
        (∀ θ ∈ Θ, ∀ s, 0 < ℓ θ s) ∧ ∀ s, ContDiffOn ℝ 1 (fun δ ↦ ℓ δ s) Θ) := rfl

/-- Characterization of `HasSmoothDensityFamily`. -/
@[simp, grind =] theorem hasSmoothDensityFamily_iff {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} : HasSmoothDensityFamily P μ Θ ℓ ↔
      IsOpen Θ ∧ SigmaFinite μ ∧
        (∀ θ ∈ Θ, P θ = μ.withDensity (fun s ↦ ENNReal.ofReal (ℓ θ s))) ∧
        (∀ θ ∈ Θ, IsProbabilityMeasure (P θ)) ∧ (∀ θ ∈ Θ, Measurable (ℓ θ)) ∧
        (∀ θ ∈ Θ, ∀ s, 0 < ℓ θ s) ∧ ∀ s, ContDiffOn ℝ 1 (fun δ ↦ ℓ δ s) Θ := Iff.rfl

/-- Equivalence of $P_\theta$-a.e. and $\mu$-a.e. properties in a smooth positive density family. -/
theorem ae_iff_of_smoothDensity {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ)
    {p : S → Prop} : (∀ᵐ s ∂(P θ), p s) ↔ (∀ᵐ s ∂μ, p s) := by
  rw [hsm.2.2.1 θ hθ, ae_withDensity_iff (hsm.2.2.2.2.1 θ hθ).ennreal_ofReal]
  exact ⟨fun h ↦ h.mono fun s hs ↦ hs (ENNReal.ofReal_pos.mpr (hsm.2.2.2.2.2.1 θ hθ s)).ne',
    fun h ↦ h.mono fun _ hs _ ↦ hs⟩

/-- Mutual absolute continuity across $\Theta$ in a smooth positive density family. -/
theorem mutuallyAC_of_smoothDensity {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {δ θ : ℝ}
    (hδ : δ ∈ Θ) (hθ : θ ∈ Θ) : P δ ≪ P θ :=
  Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
    have hθ_ae : ∀ᵐ s ∂(P θ), s ∉ A := by
      rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using hA
    have hδ_ae : ∀ᵐ s ∂(P δ), s ∉ A :=
      (ae_iff_of_smoothDensity hsm hδ).mpr ((ae_iff_of_smoothDensity hsm hθ).mp hθ_ae)
    rw [ae_iff] at hδ_ae
    simpa only [Classical.not_not, Set.ofPred_mem_eq] using hδ_ae

/-- Integration under $P_\theta$ in terms of $\ell_\theta\,\mathrm{d}\mu$. -/
theorem integral_smoothDensity_eq {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ) (f : S → ℝ) :
    ∫ s, f s ∂(P θ) = ∫ s, ℓ θ s * f s ∂μ := by
  rw [hsm.2.2.1 θ hθ, integral_withDensity_eq_integral_toReal_smul
    (hsm.2.2.2.2.1 θ hθ).ennreal_ofReal (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all μ fun s ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hsm.2.2.2.2.2.1 θ hθ s).le, smul_eq_mul])

/-- Integrability under $P_\theta$ in terms of $\ell_\theta\,\mathrm{d}\mu$. -/
theorem integrable_smoothDensity_iff {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ) {f : S → ℝ} :
    Integrable f (P θ) ↔ Integrable (fun s ↦ ℓ θ s * f s) μ := by
  rw [hsm.2.2.1 θ hθ, integrable_withDensity_iff_integrable_smul'
    (hsm.2.2.2.2.1 θ hθ).ennreal_ofReal (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all μ fun s ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hsm.2.2.2.2.2.1 θ hθ s).le, smul_eq_mul])

/-- Family expectation identity
$\mathbb{E}_\delta[f] = \mathbb{E}_\theta[f \Omega_{\delta,\theta}]$. -/
theorem integral_densityRatio_mul {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {δ θ : ℝ}
    (hδ : δ ∈ Θ) (hθ : θ ∈ Θ) (f : S → ℝ) :
    ∫ s, f s ∂(P δ) = ∫ s, f s * densityRatio ℓ δ θ s ∂(P θ) := by
  rw [integral_smoothDensity_eq hsm hδ, integral_smoothDensity_eq hsm hθ]
  exact integral_congr_ae (ae_of_all μ fun s ↦ by
    dsimp [densityRatio]; field_simp [(hsm.2.2.2.2.2.1 θ hθ s).ne'])

private lemma tendsto_step_nhdsWithin_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ r * ((n : ℝ) + 2)⁻¹) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
    (by positivity : 0 < r * ((n : ℝ) + 2)⁻¹).ne'⟩
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  simpa only [mul_zero] using h0.const_mul r

/-- Measurability of the $j$-th parametric derivative for $j \le k$ when $\ell$ is measurable in $s$
and $C^k$ in $\theta$ on an open set. -/
theorem measurable_iteratedDeriv_of_contDiffOn {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} {k : ℕ}
    (hopen : IsOpen Θ) (hmeas : ∀ θ ∈ Θ, Measurable (ℓ θ))
    (hck : ∀ s, ContDiffOn ℝ k (fun δ ↦ ℓ δ s) Θ) :
    ∀ j ≤ k, ∀ θ ∈ Θ, Measurable (fun s ↦ iteratedDeriv j (fun δ ↦ ℓ δ s) θ) := by
  intro j; induction j with
  | zero => intro _ θ hθ; simpa only [iteratedDeriv_zero] using hmeas θ hθ
  | succ j ih =>
    intro hjk θ hθ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen θ hθ
    let step : ℕ → ℝ := fun n ↦ r * ((n : ℝ) + 2)⁻¹
    have hmem : ∀ n, θ + step n ∈ Θ := fun n ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      simpa only [step, div_eq_mul_inv] using div_lt_self hr (by linarith)
    let g : ℕ → S → ℝ := fun n s ↦ (step n)⁻¹ *
      (iteratedDeriv j (fun δ ↦ ℓ δ s) (θ + step n) - iteratedDeriv j (fun δ ↦ ℓ δ s) θ)
    have hgm : ∀ n, Measurable (g n) := fun n ↦ measurable_const.mul
      ((ih (Nat.le_of_succ_le hjk) _ (hmem n)).sub (ih (Nat.le_of_succ_le hjk) θ hθ))
    refine measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.mpr fun s ↦ ?_)
    have hd := hasDerivAt_iteratedDeriv_of_contDiffOn hopen hθ (Nat.lt_of_succ_le hjk) (hck s)
    have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ *
        (iteratedDeriv j (fun δ ↦ ℓ δ s) (θ + h) - iteratedDeriv j (fun δ ↦ ℓ δ s) θ))
        (𝓝[≠] 0) (𝓝 (iteratedDeriv (j + 1) (fun δ ↦ ℓ δ s) θ)) := by
      simpa only [smul_eq_mul] using hd.tendsto_slope_zero
    exact hsl.comp (tendsto_step_nhdsWithin_zero hr)

/-- Measurability of `higherScore ℓ k θ` when $\ell$ is measurable in $s$ and $C^k$ in $\theta$. -/
theorem measurable_higherScore {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} {k : ℕ} {θ : ℝ}
    (hopen : IsOpen Θ) (hθ : θ ∈ Θ) (hmeas : ∀ δ ∈ Θ, Measurable (ℓ δ))
    (hck : ∀ s, ContDiffOn ℝ k (fun δ ↦ ℓ δ s) Θ) : Measurable (higherScore ℓ k θ) :=
  (measurable_iteratedDeriv_of_contDiffOn hopen hmeas hck k le_rfl θ hθ).div (hmeas θ hθ)

/-- Dominated first-order likelihood-derivative condition at $\theta \in \Theta$. -/
@[expose] def IsScoreDomAt (P : ℝ → Measure S) (Θ : Set ℝ) (ℓ : ℝ → S → ℝ) (θ : ℝ) : Prop :=
  ∃ ε > 0, Metric.closedBall θ ε ⊆ Θ ∧ ∃ M : S → ℝ, Measurable M ∧ MemLp M 2 (P θ) ∧
    ∀ δ ∈ Metric.closedBall θ ε, ∀ s, |deriv (fun u ↦ ℓ u s) δ| ≤ M s * ℓ θ s

/-- Definitional unfolding of `IsScoreDomAt`. -/
lemma isScoreDomAt_def (P : ℝ → Measure S) (Θ : Set ℝ) (ℓ : ℝ → S → ℝ) (θ : ℝ) :
    IsScoreDomAt P Θ ℓ θ = (∃ ε > 0, Metric.closedBall θ ε ⊆ Θ ∧ ∃ M : S → ℝ,
      Measurable M ∧ MemLp M 2 (P θ) ∧
        ∀ δ ∈ Metric.closedBall θ ε, ∀ s, |deriv (fun u ↦ ℓ u s) δ| ≤ M s * ℓ θ s) := rfl

/-- Characterization of `IsScoreDomAt`. -/
@[simp, grind =] theorem isScoreDomAt_iff {P : ℝ → Measure S} {Θ : Set ℝ} {ℓ : ℝ → S → ℝ}
    {θ : ℝ} : IsScoreDomAt P Θ ℓ θ ↔ ∃ ε > 0, Metric.closedBall θ ε ⊆ Θ ∧ ∃ M : S → ℝ,
      Measurable M ∧ MemLp M 2 (P θ) ∧
        ∀ δ ∈ Metric.closedBall θ ε, ∀ s, |deriv (fun u ↦ ℓ u s) δ| ≤ M s * ℓ θ s := Iff.rfl

/-- Dominated smooth density family on $\Theta$. -/
@[expose] def IsScoreDomFamily (P : ℝ → Measure S) (μ : Measure S)
    (Θ : Set ℝ) (ℓ : ℝ → S → ℝ) : Prop :=
  HasSmoothDensityFamily P μ Θ ℓ ∧ ∀ θ ∈ Θ, IsScoreDomAt P Θ ℓ θ

/-- Definitional unfolding of `IsScoreDomFamily`. -/
lemma isScoreDomFamily_def (P : ℝ → Measure S) (μ : Measure S) (Θ : Set ℝ) (ℓ : ℝ → S → ℝ) :
    IsScoreDomFamily P μ Θ ℓ =
      (HasSmoothDensityFamily P μ Θ ℓ ∧ ∀ θ ∈ Θ, IsScoreDomAt P Θ ℓ θ) := rfl

/-- Characterization of `IsScoreDomFamily`. -/
@[simp, grind =] theorem isScoreDomFamily_iff {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} : IsScoreDomFamily P μ Θ ℓ ↔
      HasSmoothDensityFamily P μ Θ ℓ ∧ ∀ θ ∈ Θ, IsScoreDomAt P Θ ℓ θ := Iff.rfl

/-- First-order score regularity on $\Theta$: dominated smooth densities with $0 < I_P(\theta)$. -/
@[expose] def HasScoreRegularity (P : ℝ → Measure S) (μ : Measure S)
    (Θ : Set ℝ) (ℓ : ℝ → S → ℝ) : Prop :=
  IsScoreDomFamily P μ Θ ℓ ∧ ∀ θ ∈ Θ, 0 < (fisherInfo P θ).toReal

/-- Definitional unfolding of `HasScoreRegularity`. -/
lemma hasScoreRegularity_def (P : ℝ → Measure S) (μ : Measure S) (Θ : Set ℝ) (ℓ : ℝ → S → ℝ) :
    HasScoreRegularity P μ Θ ℓ =
      (IsScoreDomFamily P μ Θ ℓ ∧ ∀ θ ∈ Θ, 0 < (fisherInfo P θ).toReal) := rfl

/-- Characterization of `HasScoreRegularity`. -/
@[simp, grind =] theorem hasScoreRegularity_iff {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} : HasScoreRegularity P μ Θ ℓ ↔
      IsScoreDomFamily P μ Θ ℓ ∧ ∀ θ ∈ Θ, 0 < (fisherInfo P θ).toReal := Iff.rfl

/-- Square-integrability of $\gamma_\theta^{(1)}$ under $P_\theta$ from `IsScoreDomAt`. -/
theorem memLp_higherScore_one {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hdom : IsScoreDomAt P Θ ℓ θ) : MemLp (higherScore ℓ 1 θ) 2 (P θ) := by
  obtain ⟨ε, hε, _, M, _, hM_lp, hM_bd⟩ := hdom
  refine hM_lp.norm.mono'
    (measurable_higherScore hsm.1 hθ hsm.2.2.2.2.1 hsm.2.2.2.2.2.2).aestronglyMeasurable
    (ae_of_all _ fun s ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, higherScore_one, abs_div,
    abs_of_pos (hsm.2.2.2.2.2.1 θ hθ s), div_le_iff₀ (hsm.2.2.2.2.2.1 θ hθ s)]
  exact (hM_bd θ (Metric.mem_closedBall_self hε.le) s).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (hsm.2.2.2.2.2.1 θ hθ s).le)

/-- Canonical $L^2(P_\theta)$ score element representing $\gamma_\theta^{(1)}$. -/
noncomputable def densityScoreLp {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hdom : IsScoreDomAt P Θ ℓ θ) : Lp ℝ 2 (P θ) :=
  (memLp_higherScore_one hsm hθ hdom).toLp (higherScore ℓ 1 θ)

/-- Definitional unfolding of `densityScoreLp`. -/
lemma densityScoreLp_def {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hdom : IsScoreDomAt P Θ ℓ θ) : densityScoreLp hsm hθ hdom =
      (memLp_higherScore_one hsm hθ hdom).toLp (higherScore ℓ 1 θ) := by rfl

private lemma uIcc_subset_closedBall {θ δ ε : ℝ} (hδ : δ ∈ Metric.closedBall θ ε) :
    Set.uIcc θ δ ⊆ Metric.closedBall θ ε := fun u hu ↦ by
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hδ ⊢
  rcases le_total θ δ with hle | hge
  · rw [Set.uIcc_of_le hle] at hu; exact ⟨by linarith [hu.1, hδ.1], by linarith [hu.2, hδ.2]⟩
  · rw [Set.uIcc_of_ge hge] at hu; exact ⟨by linarith [hu.1, hδ.1], by linarith [hu.2, hδ.2]⟩

/-- Pointwise mean-value bound on likelihood-ratio difference quotients over a closed ball. -/
theorem diffQuot_densityRatio_le_of_closedBall {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ ε : ℝ} (hθ : θ ∈ Θ)
    (hball : Metric.closedBall θ ε ⊆ Θ) {M : S → ℝ}
    (hM_bd : ∀ δ ∈ Metric.closedBall θ ε, ∀ s, |deriv (fun u ↦ ℓ u s) δ| ≤ M s * ℓ θ s)
    {δ : ℝ} (hδ : δ ∈ Metric.closedBall θ ε) (hne : δ ≠ θ) (s : S) :
    |(densityRatio ℓ δ θ s - 1) / (δ - θ)| ≤ M s := by
  have huIcc := uIcc_subset_closedBall hδ
  have hmvt : ‖ℓ δ s - ℓ θ s‖ ≤ (M s * ℓ θ s) * ‖δ - θ‖ :=
    (convex_uIcc θ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu ↦ (((hsm.2.2.2.2.2.2 s).contDiffAt
        (hsm.1.mem_nhds (hball (huIcc hu)))).differentiableAt one_ne_zero).hasDerivAt
          |>.hasDerivWithinAt)
      (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hM_bd u (huIcc hu) s)
      Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hpos_ℓ : 0 < ℓ θ s := hsm.2.2.2.2.2.1 θ hθ s
  have hpos_d : 0 < |δ - θ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  rw [show (densityRatio ℓ δ θ s - 1) / (δ - θ) = (ℓ δ s - ℓ θ s) / (ℓ θ s * (δ - θ)) by
    dsimp [densityRatio]; field_simp [hpos_ℓ.ne', sub_ne_zero.mpr hne],
    abs_div, abs_mul, abs_of_pos hpos_ℓ, div_le_iff₀ (mul_pos hpos_ℓ hpos_d)]
  linarith

/-- Quadratic-mean convergence of likelihood-ratio difference quotients
$(\Omega_{\delta,\theta} - 1) / (\delta - \theta) \to \gamma_\theta^{(1)}$ in $L^2(P_\theta)$. -/
theorem tendsto_L2_densityRatio_diffQuot {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hdom : IsScoreDomAt P Θ ℓ θ) :
    Tendsto (fun δ ↦ ∫ s, ((densityRatio ℓ δ θ s - 1) / (δ - θ) - higherScore ℓ 1 θ s) ^ 2
      ∂(P θ)) (𝓝[≠] θ) (𝓝 0) := by
  obtain ⟨ε, hε, hball, M, _, hM_lp, hM_bd⟩ := hdom
  have hγ_meas := measurable_higherScore hsm.1 hθ hsm.2.2.2.2.1 hsm.2.2.2.2.2.2
  have hγ_le : ∀ s, |higherScore ℓ 1 θ s| ≤ M s := fun s ↦ by
    rw [higherScore_one, abs_div, abs_of_pos (hsm.2.2.2.2.2.1 θ hθ s),
      div_le_iff₀ (hsm.2.2.2.2.2.1 θ hθ s)]
    exact hM_bd θ (Metric.mem_closedBall_self hε.le) s
  have hdc := tendsto_integral_filter_of_dominated_convergence
    (F := fun δ s ↦ ((densityRatio ℓ δ θ s - 1) / (δ - θ) - higherScore ℓ 1 θ s) ^ 2)
    (f := fun _ : S ↦ (0 : ℝ)) (μ := P θ) (l := 𝓝[≠] θ) (fun s ↦ 4 * M s ^ 2) ?_ ?_
    (hM_lp.integrable_sq.const_mul 4) ?_
  · simpa only [integral_zero] using hdc
  · filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds θ hε)] with δ hδ
    exact (((((hsm.2.2.2.2.1 δ (hball hδ)).div (hsm.2.2.2.2.1 θ hθ)).sub_const 1).div_const
      (δ - θ)).sub hγ_meas).pow_const 2 |>.aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds θ hε),
      self_mem_nhdsWithin] with δ hδ hne
    refine ae_of_all _ fun s ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, show 4 * M s ^ 2 = (2 * M s) ^ 2 by ring]
    have hq := diffQuot_densityRatio_le_of_closedBall hsm hθ hball hM_bd hδ hne s
    have htot : |(densityRatio ℓ δ θ s - 1) / (δ - θ) - higherScore ℓ 1 θ s| ≤ 2 * M s := by
      linarith [abs_sub ((densityRatio ℓ δ θ s - 1) / (δ - θ)) (higherScore ℓ 1 θ s), hγ_le s]
    exact pow_le_pow_left₀ (abs_nonneg _) htot 2
  · refine ae_of_all _ fun s ↦ ?_
    have hd := (((hsm.2.2.2.2.2.2 s).contDiffAt (hsm.1.mem_nhds hθ)).differentiableAt
      one_ne_zero).hasDerivAt
    have hsl := hasDerivAt_iff_tendsto_slope.mp hd
    have hquot : Tendsto (fun δ ↦ (densityRatio ℓ δ θ s - 1) / (δ - θ))
        (𝓝[≠] θ) (𝓝 (higherScore ℓ 1 θ s)) := by
      rw [higherScore_one]
      refine (hsl.div_const (ℓ θ s)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hne
      have hne' : δ ≠ θ := hne
      rw [slope_def_field]; dsimp [densityRatio]
      field_simp [(hsm.2.2.2.2.2.1 θ hθ s).ne', sub_ne_zero.mpr hne']
    simpa only [sub_self, zero_pow two_ne_zero] using (hquot.sub_const (higherScore ℓ 1 θ s)).pow 2

/-- Dominated smooth density families satisfy `HasScoreAt` with score `densityScoreLp`. -/
theorem hasScoreAt_of_scoreDomAt {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hdom : IsScoreDomAt P Θ ℓ θ) :
    HasScoreAt P θ (densityScoreLp hsm hθ hdom) := by
  have hμ_sf : SigmaFinite μ := hsm.2.1
  have hPθ : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  set u := densityScoreLp hsm hθ hdom
  obtain ⟨ε, hε, hball, M, _, hM_lp, hM_bd⟩ := hdom
  have hshift_mem : ∀ᶠ h in 𝓝 (0 : ℝ), θ + h ∈ Metric.closedBall θ ε := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hε] with h hh
    simpa [Metric.mem_closedBall, dist_eq_norm] using hh
  refine hasScoreAt_iff.mpr ⟨hPθ, hshift_mem.mono fun h hh ↦ hsm.2.2.2.1 _ (hball hh), ?_⟩
  have hγ_meas := measurable_higherScore hsm.1 hθ hsm.2.2.2.2.1 hsm.2.2.2.2.2.2
  have hγ_le : ∀ s, |higherScore ℓ 1 θ s| ≤ M s := fun s ↦ by
    rw [higherScore_one, abs_div, abs_of_pos (hsm.2.2.2.2.2.1 θ hθ s),
      div_le_iff₀ (hsm.2.2.2.2.2.1 θ hθ s)]
    exact hM_bd θ (Metric.mem_closedBall_self hε.le) s
  let g : ℝ → S → ℝ := fun h s ↦
    ((√(densityRatio ℓ (θ + h) θ s) - 1) / h - (1 / 2) * higherScore ℓ 1 θ s) ^ 2
  have hg_lim := tendsto_integral_filter_of_dominated_convergence (F := g)
    (f := fun _ : S ↦ (0 : ℝ)) (μ := P θ) (l := 𝓝[≠] (0 : ℝ))
    (fun s ↦ (9 / 4 : ℝ) * M s ^ 2) ?_ ?_ (hM_lp.integrable_sq.const_mul (9 / 4)) ?_
  · rw [integral_zero] at hg_lim
    refine hg_lim.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hshift_mem, self_mem_nhdsWithin] with h hh hne
    have hh0 : h ≠ 0 := hne
    have : IsProbabilityMeasure (P (θ + h)) := hsm.2.2.2.1 _ (hball hh)
    have hPθ_ac : P θ ≪ μ := hsm.2.2.1 θ hθ ▸ withDensity_absolutelyContinuous μ _
    have hPh_ac : P (θ + h) ≪ μ := hsm.2.2.1 _ (hball hh) ▸ withDensity_absolutelyContinuous μ _
    have hrn_θ : (P θ).rnDeriv μ =ᵐ[μ] fun s ↦ ENNReal.ofReal (ℓ θ s) :=
      hsm.2.2.1 θ hθ ▸ Measure.rnDeriv_withDensity μ (hsm.2.2.2.2.1 θ hθ).ennreal_ofReal
    have hrn_h : (P (θ + h)).rnDeriv μ =ᵐ[μ] fun s ↦ ENNReal.ofReal (ℓ (θ + h) s) :=
      hsm.2.2.1 _ (hball hh) ▸ Measure.rnDeriv_withDensity μ
        (hsm.2.2.2.2.1 _ (hball hh)).ennreal_ofReal
    have hu_ae : (u : S → ℝ) =ᵐ[μ] higherScore ℓ 1 θ :=
      (ae_iff_of_smoothDensity hsm hθ).mp (MemLp.coeFn_toLp _)
    rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hPθ_ac hPh_ac h u,
      ← integral_const_mul, integral_smoothDensity_eq hsm hθ]
    refine integral_congr_ae ?_
    filter_upwards [hrn_θ, hrn_h, hu_ae] with s hs_θ hs_h hs_u
    rw [hs_θ, hs_h, hs_u, ENNReal.toReal_ofReal (hsm.2.2.2.2.2.1 θ hθ s).le,
      ENNReal.toReal_ofReal (hsm.2.2.2.2.2.1 _ (hball hh) s).le]
    dsimp only [g, densityRatio]
    rw [Real.sqrt_div (hsm.2.2.2.2.2.1 _ (hball hh) s).le]
    set a := √(ℓ (θ + h) s); set r := √(ℓ θ s); set g1 := higherScore ℓ 1 θ s
    have hr0 : r ≠ 0 := (Real.sqrt_pos.mpr (hsm.2.2.2.2.2.1 θ hθ s)).ne'
    have hr2 : r ^ 2 = ℓ θ s := Real.sq_sqrt (hsm.2.2.2.2.2.1 θ hθ s).le
    have hlin : r * ((a / r - 1) / h - (1 / 2) * g1) = h⁻¹ * (a - r - (h / 2) * g1 * r) := by
      field_simp [hh0, hr0]
    calc ℓ θ s * ((a / r - 1) / h - (1 / 2) * g1) ^ 2
        = (r * ((a / r - 1) / h - (1 / 2) * g1)) ^ 2 := by rw [← hr2, mul_pow]
      _ = h⁻¹ ^ 2 * (a - r - (h / 2) * g1 * r) ^ 2 := by rw [hlin, mul_pow]
  · filter_upwards [nhdsWithin_le_nhds hshift_mem] with h hh
    exact (((((Real.continuous_sqrt.measurable.comp
      ((hsm.2.2.2.2.1 _ (hball hh)).div (hsm.2.2.2.2.1 θ hθ))).sub_const 1).div_const h).sub
      (hγ_meas.const_mul (1 / 2))).pow_const 2).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds hshift_mem, self_mem_nhdsWithin] with h hh hne
    refine ae_of_all _ fun s ↦ ?_
    change ‖((√(densityRatio ℓ (θ + h) θ s) - 1) / h - (1 / 2) * higherScore ℓ 1 θ s) ^ 2‖ ≤
      (9 / 4 : ℝ) * M s ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs,
      show (9 / 4 : ℝ) * M s ^ 2 = ((3 / 2) * M s) ^ 2 by ring]
    have hΩ_nn : 0 ≤ densityRatio ℓ (θ + h) θ s :=
      div_nonneg (hsm.2.2.2.2.2.1 _ (hball hh) s).le (hsm.2.2.2.2.2.1 θ hθ s).le
    have hsq_id : (√(densityRatio ℓ (θ + h) θ s) - 1) / h =
        ((densityRatio ℓ (θ + h) θ s - 1) / h) / (√(densityRatio ℓ (θ + h) θ s) + 1) := by
      rw [eq_div_iff (by positivity : √(densityRatio ℓ (θ + h) θ s) + 1 ≠ 0)]
      calc (√(densityRatio ℓ (θ + h) θ s) - 1) / h * (√(densityRatio ℓ (θ + h) θ s) + 1)
          = ((√(densityRatio ℓ (θ + h) θ s)) ^ 2 - 1) / h := by ring
        _ = (densityRatio ℓ (θ + h) θ s - 1) / h := by rw [Real.sq_sqrt hΩ_nn]
    have hq := diffQuot_densityRatio_le_of_closedBall hsm hθ hball hM_bd hh
      (fun (heq : θ + h = θ) ↦ hne (by linarith : h = 0)) s
    rw [add_sub_cancel_left] at hq
    have hsq_le : |(√(densityRatio ℓ (θ + h) θ s) - 1) / h| ≤ M s := by
      rw [hsq_id, abs_div, abs_of_pos (by positivity : 0 < √(densityRatio ℓ (θ + h) θ s) + 1)]
      exact (div_le_self (abs_nonneg _)
        (by linarith [Real.sqrt_nonneg (densityRatio ℓ (θ + h) θ s)])).trans hq
    have hhalf : |(1 / 2 : ℝ) * higherScore ℓ 1 θ s| ≤ (1 / 2) * M s := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]; linarith [hγ_le s]
    have htot : |(√(densityRatio ℓ (θ + h) θ s) - 1) / h - (1 / 2) * higherScore ℓ 1 θ s| ≤
        (3 / 2) * M s := by
      linarith [abs_sub ((√(densityRatio ℓ (θ + h) θ s) - 1) / h)
        ((1 / 2) * higherScore ℓ 1 θ s)]
    exact pow_le_pow_left₀ (abs_nonneg _) htot 2
  · refine ae_of_all _ fun s ↦ ?_
    dsimp only [g]
    have hd_Ω : HasDerivAt (fun v ↦ densityRatio ℓ v θ s) (higherScore ℓ 1 θ s) θ := by
      rw [higherScore_one]
      exact ((((hsm.2.2.2.2.2.2 s).contDiffAt (hsm.1.mem_nhds hθ)).differentiableAt
        one_ne_zero).hasDerivAt).div_const (ℓ θ s)
    have h1 : densityRatio ℓ θ θ s = 1 := densityRatio_self (hsm.2.2.2.2.2.1 θ hθ s).ne'
    have hd : HasDerivAt (fun v ↦ √(densityRatio ℓ v θ s))
        ((1 / 2) * higherScore ℓ 1 θ s) θ := by
      have hsq := (Real.hasDerivAt_sqrt (x := densityRatio ℓ θ θ s)
        (by rw [h1]; exact one_ne_zero)).comp θ hd_Ω
      rw [h1, Real.sqrt_one] at hsq
      exact hsq.congr_deriv (by ring)
    have hsl : Tendsto (fun h : ℝ ↦ (√(densityRatio ℓ (θ + h) θ s) - 1) / h)
        (𝓝[≠] 0) (𝓝 ((1 / 2) * higherScore ℓ 1 θ s)) := by
      have h1s : √(densityRatio ℓ θ θ s) = 1 := by rw [h1, Real.sqrt_one]
      simpa only [smul_eq_mul, div_eq_inv_mul, h1s] using hd.tendsto_slope_zero
    simpa only [sub_self, zero_pow two_ne_zero] using
      (hsl.sub_const ((1 / 2) * higherScore ℓ 1 θ s)).pow 2

/-- Under `IsScoreDomAt`, `(fisherInfo P θ).toReal` equals the second moment and variance of
$\gamma_\theta^{(1)}$, with $\mathbb{E}_\theta[\gamma_\theta^{(1)}] = 0$. -/
theorem fisherInfo_eq_second_moment_and_variance {P : ℝ → Measure S} {μ : Measure S}
    {Θ : Set ℝ} {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hdom : IsScoreDomAt P Θ ℓ θ) :
    ∫ s, higherScore ℓ 1 θ s ∂(P θ) = 0 ∧
      (fisherInfo P θ).toReal = ∫ s, higherScore ℓ 1 θ s ^ 2 ∂(P θ) ∧
      (fisherInfo P θ).toReal = variance (higherScore ℓ 1 θ) (P θ) := by
  have hsc := hasScoreAt_of_scoreDomAt hsm hθ hdom
  have hae : (densityScoreLp hsm hθ hdom : S → ℝ) =ᵐ[P θ] higherScore ℓ 1 θ :=
    MemLp.coeFn_toLp _
  exact ⟨by rw [← integral_congr_ae hae]; exact hsc.integral_eq_zero,
    hsc.toReal_fisherInfo_eq_integral_sq.trans
      (integral_congr_ae (hae.mono fun _ hs ↦ by dsimp only; rw [hs])),
    hsc.toReal_fisherInfo_eq_variance.trans (variance_congr hae)⟩

/-- Additivity of real-valued Fisher information across independent experiments. -/
theorem fisherInfo_prod_eq_add {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    {P₁ : ℝ → Measure S₁} {P₂ : ℝ → Measure S₂} {θ : ℝ}
    {u₁ : Lp ℝ 2 (P₁ θ)} {u₂ : Lp ℝ 2 (P₂ θ)}
    (h₁ : HasScoreAt P₁ θ u₁) (h₂ : HasScoreAt P₂ θ u₂) :
    (fisherInfo (fun δ ↦ (P₁ δ).prod (P₂ δ)) θ).toReal =
      (fisherInfo P₁ θ).toReal + (fisherInfo P₂ θ).toReal := by
  rw [h₁.fisherInfo_prod h₂, ENNReal.toReal_add h₁.fisherInfo_ne_top h₂.fisherInfo_ne_top]

/-- Unbiased Bahadur estimator predicate ($t \in U_g$). -/
@[expose] def IsUnbiasedEstimator (P : ℝ → Measure S) (Θ : Set ℝ) (g : ℝ → ℝ)
    (t : S → ℝ) : Prop :=
  Measurable t ∧ (∀ θ ∈ Θ, MemLp t 2 (P θ)) ∧ ∀ θ ∈ Θ, ∫ s, t s ∂(P θ) = g θ

/-- Definitional unfolding of `IsUnbiasedEstimator`. -/
lemma isUnbiasedEstimator_def (P : ℝ → Measure S) (Θ : Set ℝ) (g : ℝ → ℝ) (t : S → ℝ) :
    IsUnbiasedEstimator P Θ g t =
      (Measurable t ∧ (∀ θ ∈ Θ, MemLp t 2 (P θ)) ∧ ∀ θ ∈ Θ, ∫ s, t s ∂(P θ) = g θ) := rfl

/-- Characterization of `IsUnbiasedEstimator`. -/
@[simp, grind =] theorem isUnbiasedEstimator_iff {P : ℝ → Measure S} {Θ : Set ℝ} {g : ℝ → ℝ}
    {t : S → ℝ} : IsUnbiasedEstimator P Θ g t ↔
      Measurable t ∧ (∀ θ ∈ Θ, MemLp t 2 (P θ)) ∧ ∀ θ ∈ Θ, ∫ s, t s ∂(P θ) = g θ := Iff.rfl

/-- Equivalence between `IsUnbiasedEstimator` and membership in `unbiasedEstimates`. -/
theorem isUnbiasedEstimator_iff_mem_unbiasedEstimates {P : ℝ → Measure S} {Θ : Set ℝ}
    {g : ℝ → ℝ} {t : S → ℝ} :
    IsUnbiasedEstimator P Θ g t ↔ t ∈ unbiasedEstimates P Θ g := by
  rw [isUnbiasedEstimator_iff, mem_unbiasedEstimates_iff, isBahadurEstimate_iff, and_assoc]

/-- Base measure $\mu$ is absolutely continuous with respect to each positive density law
$P_\theta$. -/
theorem mu_ac_of_smoothDensity {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ} {ℓ : ℝ → S → ℝ}
    (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ) : μ ≪ P θ :=
  Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
    have hθ_ae : ∀ᵐ s ∂(P θ), s ∉ A := by
      rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using hA
    have hμ_ae : ∀ᵐ s ∂μ, s ∉ A := (ae_iff_of_smoothDensity hsm hθ).mp hθ_ae
    rw [ae_iff] at hμ_ae
    simpa only [Classical.not_not, Set.ofPred_mem_eq] using hμ_ae

/-- In a smooth positive density family, the Radon–Nikodym likelihood ratio
`likelihoodRatio P δ θ` agrees $P_\theta$-almost everywhere with `densityRatio ℓ δ θ`. -/
theorem likelihoodRatio_ae_eq_densityRatio {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {δ θ : ℝ}
    (hδ : δ ∈ Θ) (hθ : θ ∈ Θ) :
    likelihoodRatio P δ θ =ᵐ[P θ] densityRatio ℓ δ θ := by
  have : IsProbabilityMeasure (P δ) := hsm.2.2.2.1 δ hδ
  have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  have hac : P δ ≪ P θ := mutuallyAC_of_smoothDensity hsm hδ hθ
  have hmeas_dr : Measurable (fun s ↦ ENNReal.ofReal (densityRatio ℓ δ θ s)) := by
    simp only [densityRatio_apply]
    exact ((hsm.2.2.2.2.1 δ hδ).div (hsm.2.2.2.2.1 θ hθ)).ennreal_ofReal
  have hwd : (P θ).withDensity (fun s ↦ ENNReal.ofReal (densityRatio ℓ δ θ s)) =
      (P θ).withDensity ((P δ).rnDeriv (P θ)) := by
    rw [Measure.withDensity_rnDeriv_eq (P δ) (P θ) hac, hsm.2.2.1 θ hθ, hsm.2.2.1 δ hδ,
      ← withDensity_mul _ (hsm.2.2.2.2.1 θ hθ).ennreal_ofReal hmeas_dr]
    refine withDensity_congr_ae (ae_of_all μ fun s ↦ ?_)
    have hθ_pos := hsm.2.2.2.2.2.1 θ hθ s
    dsimp only [Pi.mul_apply]
    rw [densityRatio_apply, ← ENNReal.ofReal_mul hθ_pos.le, mul_div_cancel₀ _ hθ_pos.ne']
  have hrn_ae : (fun s ↦ ENNReal.ofReal (densityRatio ℓ δ θ s)) =ᵐ[P θ]
      (P δ).rnDeriv (P θ) :=
    (withDensity_eq_iff_of_sigmaFinite hmeas_dr.aemeasurable
      (Measure.measurable_rnDeriv (P δ) (P θ)).aemeasurable).mp hwd
  refine hrn_ae.symm.mono fun s hs ↦ ?_
  dsimp only at hs
  rw [likelihoodRatio_apply, hs, densityRatio_apply,
    ENNReal.toReal_ofReal (div_nonneg (hsm.2.2.2.2.2.1 δ hδ s).le
      (hsm.2.2.2.2.2.1 θ hθ s).le)]

/-- Square-integrability of `densityRatio ℓ δ θ` under $P_\theta$ on a closed ball where
`IsScoreDomAt` holds. -/
theorem memLp_densityRatio_closedBall {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ ε : ℝ} (hθ : θ ∈ Θ)
    (hball : Metric.closedBall θ ε ⊆ Θ) {M : S → ℝ} (hM_lp : MemLp M 2 (P θ))
    (hM_bd : ∀ δ ∈ Metric.closedBall θ ε, ∀ s, |deriv (fun u ↦ ℓ u s) δ| ≤ M s * ℓ θ s)
    {δ : ℝ} (hδ : δ ∈ Metric.closedBall θ ε) :
    MemLp (densityRatio ℓ δ θ) 2 (P θ) := by
  have : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  have hmeas : Measurable (densityRatio ℓ δ θ) :=
    (hsm.2.2.2.2.1 δ (hball hδ)).div (hsm.2.2.2.2.1 θ hθ)
  by_cases hδθ : δ = θ
  · subst hδθ
    exact (memLp_const (1 : ℝ)).ae_eq (ae_of_all _ fun s ↦
      (densityRatio_self (hsm.2.2.2.2.2.1 δ hθ s).ne').symm)
  · refine ((memLp_const (1 : ℝ)).norm.add (hM_lp.norm.const_mul |δ - θ|)).mono'
      hmeas.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
    have hq := diffQuot_densityRatio_le_of_closedBall hsm hθ hball hM_bd hδ hδθ s
    rw [abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hδθ))] at hq
    have h1 := abs_sub_abs_le_abs_sub (densityRatio ℓ δ θ s) 1
    rw [abs_one] at h1
    rw [Real.norm_eq_abs]; simp only [Pi.add_apply, Real.norm_eq_abs, abs_one]
    have hM_le : M s ≤ |M s| := le_abs_self (M s)
    nlinarith [abs_nonneg (δ - θ)]

/-- Expectation differentiation for any square-integrable statistic under `IsScoreDomAt`:
$(\mathbb{E}_\theta[t])' = \mathbb{E}_\theta[\gamma_\theta^{(1)} t]$. -/
theorem hasDerivAt_expectation_of_scoreDomAt {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hdom : IsScoreDomAt P Θ ℓ θ) {t : S → ℝ} (ht_lp : MemLp t 2 (P θ)) :
    HasDerivAt (fun δ ↦ ∫ s, t s ∂(P δ)) (∫ s, higherScore ℓ 1 θ s * t s ∂(P θ)) θ := by
  have hγ_lp := memLp_higherScore_one hsm hθ hdom
  have hγ_meas := measurable_higherScore hsm.1 hθ hsm.2.2.2.2.1 hsm.2.2.2.2.2.2
  have h_l2 := tendsto_L2_densityRatio_diffQuot hsm hθ hdom
  obtain ⟨ε, hε, hball, M, _, hM_lp, hM_bd⟩ := hdom
  rw [hasDerivAt_iff_tendsto_slope]
  have hupper : Tendsto (fun δ ↦ √(∫ s, t s ^ 2 ∂(P θ)) *
      √(∫ s, ((densityRatio ℓ δ θ s - 1) / (δ - θ) - higherScore ℓ 1 θ s) ^ 2 ∂(P θ)))
      (𝓝[≠] θ) (𝓝 0) := by
    have hs : Tendsto (fun δ ↦
        √(∫ s, ((densityRatio ℓ δ θ s - 1) / (δ - θ) - higherScore ℓ 1 θ s) ^ 2 ∂(P θ)))
        (𝓝[≠] θ) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h_l2
    simpa only [mul_zero] using hs.const_mul √(∫ s, t s ^ 2 ∂(P θ))
  refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds θ hε), self_mem_nhdsWithin,
    hupper.eventually (gt_mem_nhds hη)] with δ hδ hne hlt
  have hPθ_prob : IsProbabilityMeasure (P θ) := hsm.2.2.2.1 θ hθ
  let q : S → ℝ := fun s ↦ (densityRatio ℓ δ θ s - 1) / (δ - θ) - higherScore ℓ 1 θ s
  have hq_meas : Measurable q :=
    ((((hsm.2.2.2.2.1 δ (hball hδ)).div (hsm.2.2.2.2.1 θ hθ)).sub_const 1).div_const
      (δ - θ)).sub hγ_meas
  have hq_lp : MemLp q 2 (P θ) :=
    (hM_lp.norm.add hγ_lp.norm).mono' hq_meas.aestronglyMeasurable (ae_of_all _ fun s ↦ by
      rw [Real.norm_eq_abs]; simp only [Pi.add_apply, Real.norm_eq_abs]
      linarith [diffQuot_densityRatio_le_of_closedBall hsm hθ hball hM_bd hδ hne s,
        abs_sub ((densityRatio ℓ δ θ s - 1) / (δ - θ)) (higherScore ℓ 1 θ s), le_abs_self (M s)])
  have hΩ_lp : MemLp (densityRatio ℓ δ θ) 2 (P θ) := by
    rw [show densityRatio ℓ δ θ = fun s ↦ 1 + (δ - θ) * (q s + higherScore ℓ 1 θ s) by
      ext s; dsimp [q]; field_simp [sub_ne_zero.mpr hne]; ring]
    exact (memLp_const 1).add ((hq_lp.add hγ_lp).const_mul (δ - θ))
  have hi1 : Integrable (fun s ↦ t s * densityRatio ℓ δ θ s) (P θ) := ht_lp.integrable_mul hΩ_lp
  have hi2 : Integrable t (P θ) := ht_lp.integrable one_le_two
  have hi12 : Integrable (fun s ↦ (t s * densityRatio ℓ δ θ s - t s) / (δ - θ)) (P θ) :=
    (hi1.sub hi2).div_const (δ - θ)
  have hi3 : Integrable (fun s ↦ higherScore ℓ 1 θ s * t s) (P θ) := hγ_lp.integrable_mul ht_lp
  have hsl_eq : slope (fun u ↦ ∫ s, t s ∂(P u)) θ δ - ∫ s, higherScore ℓ 1 θ s * t s ∂(P θ) =
      ∫ s, t s * q s ∂(P θ) := by
    rw [slope_def_field, integral_densityRatio_mul hsm (hball hδ) hθ t,
      ← integral_sub hi1 hi2, ← integral_div, ← integral_sub hi12 hi3]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by
      dsimp only [Pi.sub_apply, q]; field_simp [sub_ne_zero.mpr hne])
  rw [Real.dist_eq, hsl_eq]
  let tLp := ht_lp.toLp t; let qLp := hq_lp.toLp q
  have hcs : |∫ s, t s * q s ∂(P θ)| ≤ ‖tLp‖ * ‖qLp‖ := by
    rw [show ∫ s, t s * q s ∂(P θ) = ⟪tLp, qLp⟫_ℝ by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp ht_lp, MemLp.coeFn_toLp hq_lp] with s hts hqs
      dsimp only [tLp, qLp, RCLike.inner_apply]; rw [hts, hqs, conj_trivial, mul_comm]]
    exact abs_real_inner_le_norm tLp qLp
  have htn : ‖tLp‖ = √(∫ s, t s ^ 2 ∂(P θ)) := by
    rw [← Real.sqrt_sq (norm_nonneg tLp), ← Lp.integral_norm_sq_eq_norm_sq tLp]
    congr 1; simp only [Real.norm_eq_abs, sq_abs]
    exact integral_congr_ae ((MemLp.coeFn_toLp ht_lp).mono fun _ hs ↦ by dsimp [tLp]; rw [hs])
  have hqn : ‖qLp‖ = √(∫ s, q s ^ 2 ∂(P θ)) := by
    rw [← Real.sqrt_sq (norm_nonneg qLp), ← Lp.integral_norm_sq_eq_norm_sq qLp]
    congr 1; simp only [Real.norm_eq_abs, sq_abs]
    exact integral_congr_ae ((MemLp.coeFn_toLp hq_lp).mono fun _ hs ↦ by dsimp [qLp]; rw [hs])
  rw [htn, hqn] at hcs; exact lt_of_le_of_lt hcs hlt

/-- Under `HasScoreRegularity`, if $t$ is unbiased for $g$ on $\Theta$, then $g$ is differentiable
on $\Theta$, $g'(\theta) = \mathbb{E}_\theta[\gamma_\theta^{(1)} t]$, and
$\mathrm{Var}_\theta(t) \ge (g'(\theta))^2 / I_P(\theta)$ on $\Theta$. -/
theorem item12E_differentiable_and_cramer_rao {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hreg : HasScoreRegularity P μ Θ ℓ) {g : ℝ → ℝ} {t : S → ℝ}
    (ht : IsUnbiasedEstimator P Θ g t) :
    DifferentiableOn ℝ g Θ ∧
      (∀ θ ∈ Θ, deriv g θ = ∫ s, higherScore ℓ 1 θ s * t s ∂(P θ)) ∧
      ∀ θ ∈ Θ, (deriv g θ) ^ 2 / (fisherInfo P θ).toReal ≤ variance t (P θ) := by
  have hsm := hreg.1.1
  have hhd : ∀ θ ∈ Θ, HasDerivAt g (∫ s, higherScore ℓ 1 θ s * t s ∂(P θ)) θ := fun θ hθ ↦
    (hasDerivAt_expectation_of_scoreDomAt hsm hθ (hreg.1.2 θ hθ)
      (ht.2.1 θ hθ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hsm.1.mem_nhds hθ) fun δ hδ ↦ (ht.2.2 δ hδ).symm)
  refine ⟨fun θ hθ ↦ (hhd θ hθ).differentiableAt.differentiableWithinAt,
    fun θ hθ ↦ (hhd θ hθ).deriv, fun θ hθ ↦ ?_⟩
  have hsc := hasScoreAt_of_scoreDomAt hsm hθ (hreg.1.2 θ hθ)
  rw [(hhd θ hθ).deriv, div_le_iff₀ (hreg.2 θ hθ)]
  have heq_u : (densityScoreLp hsm hθ (hreg.1.2 θ hθ) : S → ℝ) =ᵐ[P θ] higherScore ℓ 1 θ :=
    MemLp.coeFn_toLp _
  have heq_int : ∫ s, higherScore ℓ 1 θ s * t s ∂(P θ) =
      ∫ s, (t s - ∫ y, t y ∂(P θ)) * densityScoreLp hsm hθ (hreg.1.2 θ hθ) s ∂(P θ) := by
    rw [← hsc.integral_mul_eq_integral_sub_integral_mul (ht.2.1 θ hθ)]
    exact integral_congr_ae (heq_u.mono fun s hs ↦ by dsimp only; rw [hs, mul_comm])
  rw [heq_int]
  exact hsc.sq_integral_sub_mul_le_variance_mul_fisherInfo (ht.2.1 θ hθ)

end SmoothDensityAndItem12E

section MasterIdentityBartlettAndBhattacharya

variable {S : Type*} [MeasurableSpace S]

private lemma measurable_deriv_on_closedBall {θ ε : ℝ} (hε : 0 < ε) {f : S → ℝ → ℝ}
    (hf_meas : ∀ δ ∈ Metric.closedBall θ ε, Measurable (fun s ↦ f s δ))
    (hf_diff : ∀ s, ∀ δ ∈ Metric.closedBall θ ε, DifferentiableAt ℝ (fun u ↦ f s u) δ) :
    Measurable (fun s ↦ deriv (fun u ↦ f s u) θ) := by
  let step : ℕ → ℝ := fun n ↦ ε * ((n : ℝ) + 2)⁻¹
  have hmem : ∀ n, θ + step n ∈ Metric.closedBall θ ε := fun n ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    simpa only [step, div_eq_mul_inv] using (div_lt_self hε (by linarith)).le
  let g : ℕ → S → ℝ := fun n s ↦ (step n)⁻¹ * (f s (θ + step n) - f s θ)
  have hgm : ∀ n, Measurable (g n) := fun n ↦ measurable_const.mul
    ((hf_meas _ (hmem n)).sub (hf_meas θ (Metric.mem_closedBall_self hε.le)))
  refine measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.mpr fun s ↦ ?_)
  have hsl : Tendsto (fun h : ℝ ↦ h⁻¹ * (f s (θ + h) - f s θ))
      (𝓝[≠] 0) (𝓝 (deriv (fun u ↦ f s u) θ)) := by
    simpa only [smul_eq_mul] using
      (hf_diff s θ (Metric.mem_closedBall_self hε.le)).hasDerivAt.tendsto_slope_zero
  exact hsl.comp (tendsto_step_nhdsWithin_zero hε)

/-- Master expectation differentiation identity:
$(\mathbb{E}_\theta[f])' = \mathbb{E}_\theta[f'] + \mathbb{E}_\theta[\gamma_\theta^{(1)} f]$. -/
theorem hasDerivAt_integral_param_eq {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ ε : ℝ} (hθ : θ ∈ Θ) (hε : 0 < ε)
    (hball : Metric.closedBall θ ε ⊆ Θ) {f : S → ℝ → ℝ}
    (hf_meas : ∀ δ ∈ Metric.closedBall θ ε, Measurable (fun s ↦ f s δ))
    (hf_int : Integrable (fun s ↦ f s θ) (P θ))
    (hf_score_int : Integrable (fun s ↦ higherScore ℓ 1 θ s * f s θ) (P θ))
    (hf_diff : ∀ s, ∀ δ ∈ Metric.closedBall θ ε, DifferentiableAt ℝ (fun u ↦ f s u) δ)
    {B : S → ℝ} (hB_int : Integrable B (P θ))
    (hB_bd : ∀ δ ∈ Metric.closedBall θ ε, ∀ s,
      |deriv (fun u ↦ f s u * ℓ u s) δ| ≤ B s * ℓ θ s) :
    HasDerivAt (fun δ ↦ ∫ s, f s δ ∂(P δ))
      (∫ s, deriv (fun u ↦ f s u) θ ∂(P θ) + ∫ s, higherScore ℓ 1 θ s * f s θ ∂(P θ)) θ := by
  have hhd : ∀ s, ∀ δ ∈ Metric.closedBall θ ε, HasDerivAt (fun u ↦ ℓ u s * f s u)
      (ℓ δ s * deriv (fun u ↦ f s u) δ + deriv (fun u ↦ ℓ u s) δ * f s δ) δ := fun s δ hδ ↦
    ((((hsm.2.2.2.2.2.2 s).contDiffAt (hsm.1.mem_nhds (hball hδ))).differentiableAt
      one_ne_zero).hasDerivAt.mul (hf_diff s δ hδ).hasDerivAt).congr_deriv (by ring)
  have hF'_meas : Measurable (fun s ↦ ℓ θ s * deriv (fun u ↦ f s u) θ +
      deriv (fun u ↦ ℓ u s) θ * f s θ) := by
    have h1 : Measurable (fun s ↦ ℓ θ s * deriv (fun u ↦ f s u) θ) :=
      (hsm.2.2.2.2.1 θ hθ).mul (measurable_deriv_on_closedBall hε hf_meas hf_diff)
    have h20 : Measurable (fun s ↦ deriv (fun u ↦ ℓ u s) θ) := by
      simpa only [iteratedDeriv_one] using
        measurable_iteratedDeriv_of_contDiffOn hsm.1 hsm.2.2.2.2.1 hsm.2.2.2.2.2.2 1 le_rfl θ hθ
    exact h1.add (h20.mul (hf_meas θ (Metric.mem_closedBall_self hε.le)))
  obtain ⟨hsum_int, hderiv_μ⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun δ s ↦ ℓ δ s * f s δ) (Metric.closedBall_mem_nhds θ hε)
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds θ hε) fun δ hδ ↦
      ((hsm.2.2.2.2.1 δ (hball hδ)).mul (hf_meas δ hδ)).aestronglyMeasurable)
    ((integrable_smoothDensity_iff hsm hθ).mp hf_int) hF'_meas.aestronglyMeasurable
    (ae_of_all μ fun s δ hδ ↦ by
      rw [Real.norm_eq_abs, ← (hhd s δ hδ).deriv,
        show (fun u ↦ ℓ u s * f s u) = fun u ↦ f s u * ℓ u s by ext; ring]
      linarith [hB_bd δ hδ s])
    ((integrable_smoothDensity_iff hsm hθ).mp hB_int) (ae_of_all μ fun s δ hδ ↦ hhd s δ hδ)
  have hev : (fun δ ↦ ∫ s, f s δ ∂(P δ)) =ᶠ[𝓝 θ] fun δ ↦ ∫ s, ℓ δ s * f s δ ∂μ :=
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds θ hε) fun δ hδ ↦
      integral_smoothDensity_eq hsm (hball hδ) _
  have h2_eq : (fun s ↦ deriv (fun u ↦ ℓ u s) θ * f s θ) =
      fun s ↦ ℓ θ s * (higherScore ℓ 1 θ s * f s θ) := by
    ext s; rw [higherScore_one]; field_simp [(hsm.2.2.2.2.2.1 θ hθ s).ne']
  have h2_int : Integrable (fun s ↦ deriv (fun u ↦ ℓ u s) θ * f s θ) μ :=
    h2_eq.symm ▸ (integrable_smoothDensity_iff hsm hθ).mp hf_score_int
  have h1_int : Integrable (fun s ↦ ℓ θ s * deriv (fun u ↦ f s u) θ) μ :=
    (hsum_int.sub h2_int).congr (ae_of_all μ fun s ↦ by dsimp only [Pi.sub_apply]; ring)
  have hsplit : ∫ s, (ℓ θ s * deriv (fun u ↦ f s u) θ + deriv (fun u ↦ ℓ u s) θ * f s θ) ∂μ =
      (∫ s, deriv (fun u ↦ f s u) θ ∂(P θ)) + ∫ s, higherScore ℓ 1 θ s * f s θ ∂(P θ) := by
    rw [integral_add h1_int h2_int, ← integral_smoothDensity_eq hsm hθ,
      h2_eq, ← integral_smoothDensity_eq hsm hθ]
  exact hsplit ▸ hderiv_μ.congr_of_eventuallyEq hev

/-- `deriv` form of the master expectation differentiation identity. -/
theorem deriv_integral_param_eq {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {θ ε : ℝ} (hθ : θ ∈ Θ) (hε : 0 < ε)
    (hball : Metric.closedBall θ ε ⊆ Θ) {f : S → ℝ → ℝ}
    (hf_meas : ∀ δ ∈ Metric.closedBall θ ε, Measurable (fun s ↦ f s δ))
    (hf_int : Integrable (fun s ↦ f s θ) (P θ))
    (hf_score_int : Integrable (fun s ↦ higherScore ℓ 1 θ s * f s θ) (P θ))
    (hf_diff : ∀ s, ∀ δ ∈ Metric.closedBall θ ε, DifferentiableAt ℝ (fun u ↦ f s u) δ)
    {B : S → ℝ} (hB_int : Integrable B (P θ))
    (hB_bd : ∀ δ ∈ Metric.closedBall θ ε, ∀ s,
      |deriv (fun u ↦ f s u * ℓ u s) δ| ≤ B s * ℓ θ s) :
    deriv (fun δ ↦ ∫ s, f s δ ∂(P δ)) θ =
      ∫ s, deriv (fun u ↦ f s u) θ ∂(P θ) + ∫ s, higherScore ℓ 1 θ s * f s θ ∂(P θ) :=
  (hasDerivAt_integral_param_eq hsm hθ hε hball hf_meas hf_int hf_score_int hf_diff
    hB_int hB_bd).deriv

/-- Bartlett identity of order $k \ge 1$: $\mathbb{E}_\theta[\gamma_\theta^{(k)}] = 0$. -/
theorem bartlett_higherScore_integral_eq_zero {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ) {k : ℕ} (hk : 1 ≤ k)
    (hck : ∀ s, ContDiffOn ℝ k (fun δ ↦ ℓ δ s) Θ) {θ ε : ℝ} (hθ : θ ∈ Θ) (hε : 0 < ε)
    (hball : Metric.closedBall θ ε ⊆ Θ) {B : S → ℝ} (hB_int : Integrable B (P θ))
    (hB_bd : ∀ j ∈ Finset.Icc 1 k, ∀ δ ∈ Metric.closedBall θ ε, ∀ s,
      |iteratedDeriv j (fun u ↦ ℓ u s) δ| ≤ B s * ℓ θ s) :
    ∫ s, higherScore ℓ k θ s ∂(P θ) = 0 := by
  have hdom_μ : Integrable (fun s ↦ ℓ θ s * B s) μ :=
    (integrable_smoothDensity_iff hsm hθ).mp hB_int
  have hstep : ∀ j < k, ∀ δ ∈ Metric.ball θ ε,
      Integrable (fun s ↦ iteratedDeriv j (fun v ↦ ℓ v s) δ) μ →
      HasDerivAt (fun u ↦ ∫ s, iteratedDeriv j (fun v ↦ ℓ v s) u ∂μ)
        (∫ s, iteratedDeriv (j + 1) (fun v ↦ ℓ v s) δ ∂μ) δ := fun j hjk δ hδ hj_int ↦ by
    have hnbhd : Metric.closedBall θ ε ∈ 𝓝 δ :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hδ) Metric.ball_subset_closedBall
    have hhd_s : ∀ s, ∀ u ∈ Metric.closedBall θ ε, HasDerivAt (iteratedDeriv j (fun v ↦ ℓ v s))
        (iteratedDeriv (j + 1) (fun v ↦ ℓ v s) u) u := fun s u hu ↦
      hasDerivAt_iteratedDeriv_of_contDiffOn hsm.1 (hball hu) hjk (hck s)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun u s ↦ iteratedDeriv j (fun v ↦ ℓ v s) u) hnbhd
      (Filter.eventually_of_mem hnbhd fun u hu ↦ (measurable_iteratedDeriv_of_contDiffOn hsm.1
        hsm.2.2.2.2.1 hck j hjk.le u (hball hu)).aestronglyMeasurable) hj_int
      (measurable_iteratedDeriv_of_contDiffOn hsm.1 hsm.2.2.2.2.1 hck (j + 1) hjk δ
        (hball (Metric.ball_subset_closedBall hδ))).aestronglyMeasurable
      (ae_of_all μ fun s u hu ↦ by
        rw [Real.norm_eq_abs]; linarith [hB_bd (j + 1) (Finset.mem_Icc.mpr ⟨by omega, hjk⟩) u hu s])
      hdom_μ (ae_of_all μ fun s u hu ↦ hhd_s s u hu)).2
  have hind : ∀ j, 1 ≤ j → j ≤ k →
      ∀ δ ∈ Metric.ball θ ε, ∫ s, iteratedDeriv j (fun u ↦ ℓ u s) δ ∂μ = 0 := by
    intro j hj1; induction j, hj1 using Nat.le_induction with
    | base =>
      intro h1k δ hδ
      have h0_eq : ∀ u ∈ Metric.ball θ ε, ∫ s, iteratedDeriv 0 (fun v ↦ ℓ v s) u ∂μ = 1 :=
        fun u hu ↦ by
          have hu_θ : u ∈ Θ := hball (Metric.ball_subset_closedBall hu)
          have : IsProbabilityMeasure (P u) := hsm.2.2.2.1 u hu_θ
          have h1 := integral_smoothDensity_eq hsm hu_θ (fun _ ↦ (1 : ℝ))
          rw [integral_const, probReal_univ, one_smul] at h1
          simpa only [iteratedDeriv_zero, mul_one] using h1.symm
      have h0_int : Integrable (fun s ↦ iteratedDeriv 0 (fun v ↦ ℓ v s) δ) μ := by
        have hδ_θ : δ ∈ Θ := hball (Metric.ball_subset_closedBall hδ)
        have : IsProbabilityMeasure (P δ) := hsm.2.2.2.1 δ hδ_θ
        simpa only [iteratedDeriv_zero, mul_one] using
          (integrable_smoothDensity_iff hsm hδ_θ).mp (integrable_const (1 : ℝ))
      exact (hstep 0 h1k δ hδ h0_int).unique ((hasDerivAt_const δ (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hδ) fun u hu ↦ h0_eq u hu))
    | succ j hj1 ih =>
      intro hjk δ hδ
      have hj_int : Integrable (fun s ↦ iteratedDeriv j (fun v ↦ ℓ v s) δ) μ :=
        hdom_μ.mono' (measurable_iteratedDeriv_of_contDiffOn hsm.1 hsm.2.2.2.2.1 hck j
          (Nat.le_of_succ_le hjk) δ (hball (Metric.ball_subset_closedBall hδ))).aestronglyMeasurable
          (ae_of_all μ fun s ↦ by
            rw [Real.norm_eq_abs]; linarith [hB_bd j
              (Finset.mem_Icc.mpr ⟨hj1, Nat.le_of_succ_le hjk⟩) δ
              (Metric.ball_subset_closedBall hδ) s])
      exact (hstep j hjk δ hδ hj_int).unique ((hasDerivAt_const δ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hδ) fun u hu ↦
          ih (Nat.le_of_succ_le hjk) u hu))
  rw [integral_smoothDensity_eq hsm hθ, show (fun s ↦ ℓ θ s * higherScore ℓ k θ s) =
      fun s ↦ iteratedDeriv k (fun u ↦ ℓ u s) θ by
    ext s; rw [higherScore_def]; field_simp [(hsm.2.2.2.2.2.1 θ hθ s).ne']]
  exact hind k hk le_rfl θ (Metric.mem_ball_self hε)

/-- Second-order Bartlett identity $\mathbb{E}_\theta[(\gamma_\theta^{(1)})^2 + L_\theta''] = 0$. -/
theorem bartlett_second_order {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ)
    (hc2 : ∀ s, ContDiffOn ℝ 2 (fun δ ↦ ℓ δ s) Θ) {θ ε : ℝ} (hθ : θ ∈ Θ) (hε : 0 < ε)
    (hball : Metric.closedBall θ ε ⊆ Θ) {B : S → ℝ} (hB_int : Integrable B (P θ))
    (hB_bd : ∀ j ∈ Finset.Icc 1 2, ∀ δ ∈ Metric.closedBall θ ε, ∀ s,
      |iteratedDeriv j (fun u ↦ ℓ u s) δ| ≤ B s * ℓ θ s) :
    ∫ s, (higherScore ℓ 1 θ s ^ 2 + iteratedDeriv 2 (fun δ ↦ Real.log (ℓ δ s)) θ) ∂(P θ) = 0 := by
  rw [show (fun s ↦ higherScore ℓ 1 θ s ^ 2 + iteratedDeriv 2 (fun δ ↦ Real.log (ℓ δ s)) θ) =
      higherScore ℓ 2 θ by
    ext s; rw [iteratedDeriv_two_log_eq_higherScore_two_sub_sq hsm.1 hθ
      (fun δ hδ ↦ hsm.2.2.2.2.2.1 δ hδ s) (hc2 s)]; ring]
  exact bartlett_higherScore_integral_eq_zero hsm one_le_two hc2 hθ hε hball hB_int hB_bd

/-- Expected second log-likelihood derivative identity: $\mathbb{E}_\theta[L_\theta''] =
-I_P(\theta)$. -/
theorem item13_expected_second_deriv_log {P : ℝ → Measure S} {μ : Measure S} {Θ : Set ℝ}
    {ℓ : ℝ → S → ℝ} (hsm : HasSmoothDensityFamily P μ Θ ℓ)
    (hc2 : ∀ s, ContDiffOn ℝ 2 (fun δ ↦ ℓ δ s) Θ) {θ ε : ℝ} (hθ : θ ∈ Θ)
    (hdom : IsScoreDomAt P Θ ℓ θ) (hε : 0 < ε) (hball : Metric.closedBall θ ε ⊆ Θ)
    {B : S → ℝ} (hB_int : Integrable B (P θ))
    (hB_bd : ∀ j ∈ Finset.Icc 1 2, ∀ δ ∈ Metric.closedBall θ ε, ∀ s,
      |iteratedDeriv j (fun u ↦ ℓ u s) δ| ≤ B s * ℓ θ s) :
    ∫ s, iteratedDeriv 2 (fun δ ↦ Real.log (ℓ δ s)) θ ∂(P θ) = -(fisherInfo P θ).toReal := by
  have hγ1_int := (memLp_higherScore_one hsm hθ hdom).integrable_sq
  have hγ2_int : Integrable (higherScore ℓ 2 θ) (P θ) :=
    hB_int.mono' (measurable_higherScore hsm.1 hθ hsm.2.2.2.2.1 hc2).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, higherScore_def, abs_div, abs_of_pos (hsm.2.2.2.2.2.1 θ hθ s),
          div_le_iff₀ (hsm.2.2.2.2.2.1 θ hθ s)]
        exact hB_bd 2 (Finset.mem_Icc.mpr ⟨one_le_two, le_rfl⟩) θ
          (Metric.mem_closedBall_self hε.le) s)
  rw [show (fun s ↦ iteratedDeriv 2 (fun δ ↦ Real.log (ℓ δ s)) θ) =
      fun s ↦ higherScore ℓ 2 θ s - higherScore ℓ 1 θ s ^ 2 by
    ext s; exact iteratedDeriv_two_log_eq_higherScore_two_sub_sq hsm.1 hθ
      (fun δ hδ ↦ hsm.2.2.2.2.2.1 δ hδ s) (hc2 s),
    integral_sub hγ2_int hγ1_int,
    bartlett_higherScore_integral_eq_zero hsm one_le_two hc2 hθ hε hball hB_int hB_bd,
    ← (fisherInfo_eq_second_moment_and_variance hsm hθ hdom).2.1, zero_sub]

/-- Finite score subspace $W_\theta^{(k)} = \mathrm{Span}\{1, \gamma_\theta^{(1)}, \ldots,
\gamma_\theta^{(k)}\} \subseteq L^2(P_\theta)$. -/
noncomputable def scoreSpan (P : ℝ → Measure S) (θ : ℝ) [IsFiniteMeasure (P θ)]
    (scores : ℕ → Lp ℝ 2 (P θ)) (k : ℕ) : Submodule ℝ (Lp ℝ 2 (P θ)) :=
  Submodule.span ℝ (insert (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (P θ) Set.univ)
    (1 : ℝ)) (scores '' Set.Icc 1 k))

/-- Definitional unfolding of `scoreSpan`. -/
lemma scoreSpan_def (P : ℝ → Measure S) (θ : ℝ) [IsFiniteMeasure (P θ)]
    (scores : ℕ → Lp ℝ 2 (P θ)) (k : ℕ) : scoreSpan P θ scores k =
      Submodule.span ℝ (insert (indicatorConstLp 2 MeasurableSet.univ
        (measure_ne_top (P θ) Set.univ) (1 : ℝ)) (scores '' Set.Icc 1 k)) := by rfl

/-- Monotonicity of `scoreSpan` in $k$. -/
theorem scoreSpan_mono {P : ℝ → Measure S} {θ : ℝ} [IsFiniteMeasure (P θ)]
    {scores : ℕ → Lp ℝ 2 (P θ)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    scoreSpan P θ scores k₁ ≤ scoreSpan P θ scores k₂ :=
  Submodule.span_mono (Set.insert_subset_insert (Set.image_mono (Set.Icc_subset_Icc_right hk)))

/-- Every finite score span $W_\theta^{(k)}$ is finite-dimensional. -/
theorem finiteDimensional_scoreSpan (P : ℝ → Measure S) (θ : ℝ) [IsFiniteMeasure (P θ)]
    (scores : ℕ → Lp ℝ 2 (P θ)) (k : ℕ) : FiniteDimensional ℝ (scoreSpan P θ scores k) :=
  FiniteDimensional.span_of_finite ℝ (((Set.finite_Icc 1 k).image scores).insert _)

/-- Complete-space instance on `scoreSpan P θ scores k`. -/
instance instCompleteSpaceScoreSpan (P : ℝ → Measure S) (θ : ℝ) [IsFiniteMeasure (P θ)]
    (scores : ℕ → Lp ℝ 2 (P θ)) (k : ℕ) : CompleteSpace (scoreSpan P θ scores k) := by
  have := finiteDimensional_scoreSpan P θ scores k
  exact FiniteDimensional.completeSpace ℝ _

/-- Orthogonal-projection instance on `scoreSpan P θ scores k`. -/
instance instHasOrthogonalProjectionScoreSpan (P : ℝ → Measure S) (θ : ℝ) [IsFiniteMeasure (P θ)]
    (scores : ℕ → Lp ℝ 2 (P θ)) (k : ℕ) : (scoreSpan P θ scores k).HasOrthogonalProjection :=
  inferInstance

/-- Orthogonal projection $t_{\theta,k}^*$ onto $W_\theta^{(k)} \subseteq L^2(P_\theta)$. -/
noncomputable def scoreProj (P : ℝ → Measure S) (θ : ℝ) [IsFiniteMeasure (P θ)]
    (scores : ℕ → Lp ℝ 2 (P θ)) (k : ℕ) (f : Lp ℝ 2 (P θ)) : Lp ℝ 2 (P θ) :=
  (scoreSpan P θ scores k).starProjection f

/-- Definitional unfolding of `scoreProj`. -/
lemma scoreProj_def (P : ℝ → Measure S) (θ : ℝ) [IsFiniteMeasure (P θ)]
    (scores : ℕ → Lp ℝ 2 (P θ)) (k : ℕ) (f : Lp ℝ 2 (P θ)) :
    scoreProj P θ scores k f = (scoreSpan P θ scores k).starProjection f := by rfl

/-- Uniqueness of `scoreProj` across estimators sharing mean and score inner products. -/
theorem scoreProj_eq_of_inner_eq {P : ℝ → Measure S} {θ : ℝ} [IsFiniteMeasure (P θ)]
    {scores : ℕ → Lp ℝ 2 (P θ)} {k : ℕ} {f₁ f₂ : Lp ℝ 2 (P θ)}
    (hmean : ∫ s, f₁ s ∂(P θ) = ∫ s, f₂ s ∂(P θ))
    (hscores : ∀ j ∈ Set.Icc 1 k, ⟪f₁, scores j⟫_ℝ = ⟪f₂, scores j⟫_ℝ) :
    scoreProj P θ scores k f₁ = scoreProj P θ scores k f₂ := by
  rw [scoreProj_def, scoreProj_def, ← sub_eq_zero, ← ContinuousLinearMap.map_sub]
  refine Submodule.eq_starProjection_of_mem_orthogonal' (K := scoreSpan P θ scores k)
    (zero_mem _) ?_ (zero_add (f₁ - f₂)).symm
  rw [Submodule.mem_orthogonal]; intro w hw; rw [scoreSpan_def] at hw
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
  rintro x (rfl | ⟨j, hj, rfl⟩)
  · rw [inner_sub_right, L2.inner_indicatorConstLp_one, L2.inner_indicatorConstLp_one,
      setIntegral_univ, setIntegral_univ, hmean, sub_self]
  · rw [inner_sub_right, real_inner_comm f₁ (scores j), real_inner_comm f₂ (scores j),
      hscores j hj, sub_self]

/-- Bhattacharya lower bound:
$\mathrm{Var}_\theta(t) \ge \mathbb{E}_\theta[(t_{\theta,k}^*)^2] - g(\theta)^2$. -/
theorem bhattacharya_bound {P : ℝ → Measure S} {θ : ℝ} [IsProbabilityMeasure (P θ)]
    (scores : ℕ → Lp ℝ 2 (P θ)) (k : ℕ) {t : S → ℝ} (ht : MemLp t 2 (P θ))
    {g : ℝ → ℝ} (hg : ∫ s, t s ∂(P θ) = g θ) :
    ∫ s, (scoreProj P θ scores k (ht.toLp t) s) ^ 2 ∂(P θ) - g θ ^ 2 ≤ variance t (P θ) := by
  set tLp := ht.toLp t
  have hle : ‖scoreProj P θ scores k tLp‖ ^ 2 ≤ ‖tLp‖ ^ 2 := by
    rw [scoreProj_def]
    exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ tLp) 2
  have h1 : ∫ s, (scoreProj P θ scores k tLp s) ^ 2 ∂(P θ) = ‖scoreProj P θ scores k tLp‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      Lp.integral_norm_sq_eq_norm_sq (scoreProj P θ scores k tLp)
  have h2 : ‖tLp‖ ^ 2 = ∫ s, t s ^ 2 ∂(P θ) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq tLp]; simp only [Real.norm_eq_abs, sq_abs]
    exact integral_congr_ae ((MemLp.coeFn_toLp ht).mono fun _ hs ↦ by dsimp [tLp]; rw [hs])
  rw [variance_eq_sub ht]
  change ∫ s, (scoreProj P θ scores k tLp s) ^ 2 ∂(P θ) - g θ ^ 2 ≤
    (∫ x, t x ^ 2 ∂(P θ)) - (∫ x, t x ∂(P θ)) ^ 2
  rw [hg, h1]; linarith

/-- Monotonicity of the Bhattacharya bounds in $k$. -/
theorem bhattacharya_bound_mono {P : ℝ → Measure S} {θ : ℝ} [IsFiniteMeasure (P θ)]
    (scores : ℕ → Lp ℝ 2 (P θ)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (f : Lp ℝ 2 (P θ)) (c : ℝ) :
    ∫ s, (scoreProj P θ scores k₁ f s) ^ 2 ∂(P θ) - c ≤
      ∫ s, (scoreProj P θ scores k₂ f s) ^ 2 ∂(P θ) - c := by
  set p₂ := scoreProj P θ scores k₂ f
  have hp₁_eq : scoreProj P θ scores k₁ f = (scoreSpan P θ scores k₁).starProjection p₂ := by
    rw [scoreProj_def, ← sub_eq_zero, ← ContinuousLinearMap.map_sub]
    refine Submodule.eq_starProjection_of_mem_orthogonal' (K := scoreSpan P θ scores k₁)
      (zero_mem _) ?_ (zero_add (f - p₂)).symm
    exact Submodule.orthogonal_le (scoreSpan_mono hk)
      (by dsimp only [p₂]; rw [scoreProj_def]; exact Submodule.sub_starProjection_mem_orthogonal f)
  have hnorm : ‖scoreProj P θ scores k₁ f‖ ^ 2 ≤ ‖p₂‖ ^ 2 := by
    rw [hp₁_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ p₂) 2
  have h1 : ∫ s, (scoreProj P θ scores k₁ f s) ^ 2 ∂(P θ) = ‖scoreProj P θ scores k₁ f‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      Lp.integral_norm_sq_eq_norm_sq (scoreProj P θ scores k₁ f)
  have h2 : ∫ s, (p₂ s) ^ 2 ∂(P θ) = ‖p₂‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using Lp.integral_norm_sq_eq_norm_sq p₂
  linarith

/-- Explicit $k = 1$ projection formula: $t_{\theta,1}^* = g(\theta) +
(g'(\theta) / I_P(\theta))\,\gamma_\theta^{(1)}$. -/
theorem k1_projection_eq {P : ℝ → Measure S} {θ : ℝ} [IsProbabilityMeasure (P θ)]
    {scores : ℕ → Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ (scores 1))
    (hI : 0 < (fisherInfo P θ).toReal) {t : S → ℝ} (ht : MemLp t 2 (P θ))
    {g : ℝ → ℝ} (hg : ∫ s, t s ∂(P θ) = g θ)
    (hg' : deriv g θ = ∫ s, scores 1 s * t s ∂(P θ)) :
    scoreProj P θ scores 1 (ht.toLp t) =
      g θ • indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (P θ) Set.univ) (1 : ℝ) +
        (deriv g θ / (fisherInfo P θ).toReal) • scores 1 := by
  set c1 := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (P θ) Set.univ) (1 : ℝ)
  set a := deriv g θ / (fisherInfo P θ).toReal
  set w := g θ • c1 + a • scores 1
  have hw_mem : w ∈ scoreSpan P θ scores 1 := by
    rw [scoreSpan_def]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, rfl⟩)))
  have horth : ht.toLp t - w ∈ (scoreSpan P θ scores 1)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv; rw [scoreSpan_def] at hv
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hv
    rintro x (rfl | ⟨j, hj, rfl⟩)
    · have hc11 : ⟪c1, c1⟫_ℝ = 1 := by
        rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
          MeasurableSet.univ MeasurableSet.univ, Set.univ_inter, probReal_univ]
      have hc1u : ⟪c1, scores 1⟫_ℝ = 0 := by
        rw [L2.inner_indicatorConstLp_one, setIntegral_univ, hP.integral_eq_zero]
      have hc1t : ⟪c1, ht.toLp t⟫_ℝ = g θ := by
        rw [L2.inner_indicatorConstLp_one, setIntegral_univ,
          integral_congr_ae (MemLp.coeFn_toLp ht), hg]
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        hc1t, hc11, hc1u]; ring
    · have hj1 : j = 1 := le_antisymm hj.2 hj.1; subst hj1
      have huc1 : ⟪scores 1, c1⟫_ℝ = 0 := by
        rw [real_inner_comm, L2.inner_indicatorConstLp_one, setIntegral_univ, hP.integral_eq_zero]
      have huu : ⟪scores 1, scores 1⟫_ℝ = (fisherInfo P θ).toReal := by
        rw [real_inner_self_eq_norm_sq, hP.toReal_fisherInfo]
      have hut : ⟪scores 1, ht.toLp t⟫_ℝ = deriv g θ := by
        rw [L2.inner_def, hg']
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp ht] with s hs
        dsimp only [RCLike.inner_apply]; rw [hs, conj_trivial, mul_comm]
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        hut, huc1, huu]
      change deriv g θ - (g θ * 0 + (deriv g θ / (fisherInfo P θ).toReal) *
        (fisherInfo P θ).toReal) = 0
      field_simp [hI.ne']; ring
  rw [scoreProj_def]
  exact Submodule.eq_starProjection_of_mem_orthogonal' (K := scoreSpan P θ scores 1)
    hw_mem horth (add_sub_cancel w (ht.toLp t)).symm

/-- Squared $L^2(P_\theta)$ norm of $t_{\theta,1}^*$:
$\|t_{\theta,1}^*\|^2 = g(\theta)^2 + (g'(\theta))^2 / I_P(\theta)$. -/
theorem k1_projection_norm_sq {P : ℝ → Measure S} {θ : ℝ} [IsProbabilityMeasure (P θ)]
    {scores : ℕ → Lp ℝ 2 (P θ)} (hP : HasScoreAt P θ (scores 1))
    (hI : 0 < (fisherInfo P θ).toReal) {t : S → ℝ} (ht : MemLp t 2 (P θ))
    {g : ℝ → ℝ} (hg : ∫ s, t s ∂(P θ) = g θ)
    (hg' : deriv g θ = ∫ s, scores 1 s * t s ∂(P θ)) :
    ‖scoreProj P θ scores 1 (ht.toLp t)‖ ^ 2 =
      g θ ^ 2 + (deriv g θ) ^ 2 / (fisherInfo P θ).toReal := by
  rw [k1_projection_eq hP hI ht hg hg']
  set c1 := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top (P θ) Set.univ) (1 : ℝ)
  set a := deriv g θ / (fisherInfo P θ).toReal
  have horth : ⟪g θ • c1, a • scores 1⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, L2.inner_indicatorConstLp_one, setIntegral_univ,
      hP.integral_eq_zero]; simp
  have hpyth : ‖g θ • c1 + a • scores 1‖ ^ 2 = ‖g θ • c1‖ ^ 2 + ‖a • scores 1‖ ^ 2 := by
    simp_rw [sq]; exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hc1_norm : ‖c1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      MeasurableSet.univ MeasurableSet.univ, Set.univ_inter, probReal_univ]
  rw [hpyth, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, hc1_norm, ← hP.toReal_fisherInfo]
  change g θ ^ 2 * 1 + (deriv g θ / (fisherInfo P θ).toReal) ^ 2 * (fisherInfo P θ).toReal = _
  field_simp [hI.ne']

/-- Fisher–Darmois–Cramér–Rao inequality derived from the $k = 1$ Bhattacharya bound:
$\mathrm{Var}_\theta(t) \ge (g'(\theta))^2 / I_P(\theta)$. -/
theorem cramer_rao_unbiased {P : ℝ → Measure S} {θ : ℝ} {u : Lp ℝ 2 (P θ)}
    (hP : HasScoreAt P θ u) (hI : 0 < (fisherInfo P θ).toReal) {t : S → ℝ}
    (ht : MemLp t 2 (P θ)) {g : ℝ → ℝ} (hg : ∫ s, t s ∂(P θ) = g θ)
    (hg' : deriv g θ = ∫ s, u s * t s ∂(P θ)) :
    (deriv g θ) ^ 2 / (fisherInfo P θ).toReal ≤ variance t (P θ) := by
  have : IsProbabilityMeasure (P θ) := hP.isProbabilityMeasure
  let scores : ℕ → Lp ℝ 2 (P θ) := fun _ ↦ u
  have hb := bhattacharya_bound scores 1 ht hg
  have hn := k1_projection_norm_sq (scores := scores) hP hI ht hg hg'
  have hint : ∫ s, (scoreProj P θ scores 1 (ht.toLp t) s) ^ 2 ∂(P θ) =
      ‖scoreProj P θ scores 1 (ht.toLp t)‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      Lp.integral_norm_sq_eq_norm_sq (scoreProj P θ scores 1 (ht.toLp t))
  linarith

end MasterIdentityBartlettAndBhattacharya

end Papers.arxiv_2607_24890
