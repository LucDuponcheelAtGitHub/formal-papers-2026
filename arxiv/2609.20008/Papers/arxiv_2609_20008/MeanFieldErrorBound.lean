module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Ying, Zhiwei Zeng, Peijie Zhou, Lei
   Zhang, "Dynamic Generalized Gromov-Wasserstein Optimal Transport", arXiv:2609.20008 (v2),
   https://arxiv.org/abs/2609.20008. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2609_20008.MarginalizationAndMeanField
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mean-Field Approximation and Wasserstein-1 Error Bound

This module formalizes Section 5.1 (mean-field approximation and Wasserstein-1 error bound,
Proposition 5.3) and Appendix A.7 of Junda Ying, Zhiwei Zeng, Peijie Zhou, and Lei Zhang,
*Dynamic Generalized Gromov-Wasserstein Optimal Transport* (`arXiv:2609.20008v2`), under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.20008».trueInteractionVelocity`,
  `Papers.«arxiv-2609.20008».meanFieldVelocity`,
  `Papers.«arxiv-2609.20008».velocityDiscrepancy`,
  `Papers.«arxiv-2609.20008».norm_integral_sub_le_wassersteinEDist`,
  `Papers.«arxiv-2609.20008».norm_velocityDiscrepancy_le`,
  `Papers.«arxiv-2609.20008».norm_meanFieldVelocity_sub_le`,
  `Papers.«arxiv-2609.20008».wassersteinEDist_one_flow_le_lintegral`:
  velocity decomposition, Kantorovich–Rubinstein Lipschitz bound in $\mathcal{W}_1$, mean-field
  drift Lipschitz bound $2L$, and coupling $\mathcal{W}_1$ bound along flow maps.
* `Papers.«arxiv-2609.20008».gronwall_trajectory_bound_of_deriv_le`,
  `Papers.«arxiv-2609.20008».gronwall_trajectory_integral_split`,
  `Papers.«arxiv-2609.20008».weightedW1Integral`,
  `Papers.«arxiv-2609.20008».weightedW1Integral_le`,
  `Papers.«arxiv-2609.20008».meanField_w1_error_bound_explicit`,
  `Papers.«arxiv-2609.20008».meanField_w1_error_bound_explicit_of_flows`,
  `Papers.«arxiv-2609.20008».meanField_w1_error_bound`,
  `Papers.«arxiv-2609.20008».meanField_w1_error_bound_twoPoint_witness`:
  two-stage Grönwall derivation of linear trajectory growth and closed-form error bound
  $\mathcal{W}_1(\rho_t, \hat{\rho}_t) \le \frac{e^{3Lt} - 1}{3} M$ from characteristic ODE flows
  with $\rho_0$-almost-everywhere flow hypotheses, $L \ge 0$, guarded finiteness
  $\mathcal{W}_1(\rho_t, \hat{\rho}_t) \ne \top$, and concrete non-degenerate two-point
  intended-domain instantiation with strictly positive $\mathcal{W}_1(\rho_t, \hat{\rho}_t) = t / 2$
  for $t \in (0, 1]$.

## Source correspondence

* Section 5.1 & Appendix A.7 (Eqs. (18)–(20), Proposition 5.3 `\label{prop:error bound}`,
  Eqs. (55)–(68)) ↔ `trueInteractionVelocity`, `meanFieldVelocity`, `velocityDiscrepancy`,
  `norm_integral_sub_le_wassersteinEDist`, `norm_velocityDiscrepancy_le`,
  `norm_meanFieldVelocity_sub_le`, `wassersteinEDist_one_flow_le_lintegral`,
  `gronwall_trajectory_bound_of_deriv_le`, `gronwall_trajectory_integral_split`,
  `weightedW1Integral_le`, `meanField_w1_error_bound_explicit`,
  `meanField_w1_error_bound_explicit_of_flows`, `meanField_w1_error_bound`,
  `meanField_w1_error_bound_twoPoint_witness`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_20008

/-! ### Section 5.1 & Appendix A.7: Mean-Field Approximation and Wasserstein-1 Error Bound -/

section MeanFieldErrorBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- True decomposed single-particle velocity field
$\bm{v}_t(\bm{x}) = \bm{b}_t(\bm{x}) + \int_{\mathcal{X}} \bm{f}_t(\bm{x}, \bm{y})
\pi_t(\mathrm{d}\bm{y} \mid \bm{x})$. -/
def trueInteractionVelocity (b : ℝ → E → E) (f : ℝ → E → E → E)
    (πCond : ℝ → E → Measure E) (t : ℝ) (x : E) : E :=
  b t x + ∫ y, f t x y ∂(πCond t x)

@[grind =]
theorem trueInteractionVelocity_def (b : ℝ → E → E) (f : ℝ → E → E → E)
    (πCond : ℝ → E → Measure E) (t : ℝ) (x : E) :
    trueInteractionVelocity b f πCond t x = b t x + ∫ y, f t x y ∂(πCond t x) := rfl

/-- Mean-field single-particle velocity field
$\hat{\bm{v}}_t(\bm{x}) = \bm{b}_t(\bm{x}) + \int_{\mathcal{X}} \bm{f}_t(\bm{x}, \bm{y})
\rho_t(\mathrm{d}\bm{y})$. -/
def meanFieldVelocity (b : ℝ → E → E) (f : ℝ → E → E → E)
    (ρ : ℝ → Measure E) (t : ℝ) (x : E) : E :=
  b t x + ∫ y, f t x y ∂(ρ t)

@[grind =]
theorem meanFieldVelocity_def (b : ℝ → E → E) (f : ℝ → E → E → E)
    (ρ : ℝ → Measure E) (t : ℝ) (x : E) :
    meanFieldVelocity b f ρ t x = b t x + ∫ y, f t x y ∂(ρ t) := rfl

/-- Under conditional independence $\pi_t(\cdot \mid \bm{x}) = \rho_t$, `trueInteractionVelocity`
coincides with `meanFieldVelocity`. -/
theorem trueInteractionVelocity_eq_meanFieldVelocity_of_indep
    (b : ℝ → E → E) (f : ℝ → E → E → E) (πCond : ℝ → E → Measure E) (ρ : ℝ → Measure E)
    (t : ℝ) (x : E) (hindep : πCond t x = ρ t) :
    trueInteractionVelocity b f πCond t x = meanFieldVelocity b f ρ t x := by
  rw [trueInteractionVelocity_def, meanFieldVelocity_def, hindep]

/-- Integrating $\bm{b}_t(\bm{x}) + \bm{f}_t(\bm{x}, \bm{y})$ against a conditional probability
measure $\pi_t(\cdot \mid \bm{x})$ yields `trueInteractionVelocity`. -/
theorem integral_add_eq_trueInteractionVelocity [CompleteSpace E]
    (b : ℝ → E → E) (f : ℝ → E → E → E)
    (πCond : ℝ → E → Measure E) (t : ℝ) (x : E) [IsProbabilityMeasure (πCond t x)]
    (hf : Integrable (f t x) (πCond t x)) :
    (∫ y, (b t x + f t x y) ∂(πCond t x)) = trueInteractionVelocity b f πCond t x := by
  rw [integral_add (integrable_const _) hf, integral_const, probReal_univ, one_smul,
    trueInteractionVelocity_def]

/-- Velocity discrepancy field $R_t(\bm{x}) = \int_{\mathcal{X}} \bm{f}_t(\bm{x}, \bm{y})
[\pi_t(\mathrm{d}\bm{y} \mid \bm{x}) - \hat{\rho}_t(\mathrm{d}\bm{y})]$. -/
def velocityDiscrepancy (f : ℝ → E → E → E)
    (πCond : ℝ → E → Measure E) (ρ_hat : ℝ → Measure E) (t : ℝ) (x : E) : E :=
  (∫ y, f t x y ∂(πCond t x)) - ∫ y, f t x y ∂(ρ_hat t)

@[grind =]
theorem velocityDiscrepancy_def (f : ℝ → E → E → E)
    (πCond : ℝ → E → Measure E) (ρ_hat : ℝ → Measure E) (t : ℝ) (x : E) :
    velocityDiscrepancy f πCond ρ_hat t x =
      (∫ y, f t x y ∂(πCond t x)) - ∫ y, f t x y ∂(ρ_hat t) := rfl

/-- The difference between `trueInteractionVelocity` and `meanFieldVelocity` is
`velocityDiscrepancy`. -/
@[simp]
theorem trueInteractionVelocity_sub_meanFieldVelocity
    (b : ℝ → E → E) (f : ℝ → E → E → E) (πCond : ℝ → E → Measure E) (ρ_hat : ℝ → Measure E)
    (t : ℝ) (x : E) :
    trueInteractionVelocity b f πCond t x - meanFieldVelocity b f ρ_hat t x =
      velocityDiscrepancy f πCond ρ_hat t x :=
  add_sub_add_left_eq_sub _ _ _

omit [NormedSpace ℝ E] in
/-- An `L`-Lipschitz map `g : E → E` is integrable against any finite measure `μ` having
integrable norm `y ↦ ‖y‖`. -/
private lemma integrable_of_lipschitz_of_integrable_norm [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsFiniteMeasure μ]
    {g : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hgL : ∀ y₁ y₂, ‖g y₁ - g y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hμ_norm : Integrable (fun y ↦ ‖y‖) μ) :
    Integrable g μ := by
  have hg_lip : LipschitzWith ⟨L, hL⟩ g := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦
    show dist (g y₁) (g y₂) ≤ L * dist y₁ y₂ by simpa only [dist_eq_norm] using hgL y₁ y₂
  refine ((hμ_norm.const_mul L).add (integrable_const ‖g 0‖)).mono'
    hg_lip.continuous.aestronglyMeasurable (.of_forall fun y ↦ ?_)
  calc ‖g y‖ = ‖(g y - g 0) + g 0‖ := by abel_nf
    _ ≤ ‖g y - g 0‖ + ‖g 0‖ := norm_add_le _ _
    _ ≤ L * ‖y - 0‖ + ‖g 0‖ := add_le_add (hgL y 0) le_rfl
    _ = L * ‖y‖ + ‖g 0‖ := by rw [sub_zero]

/-- **Kantorovich–Rubinstein Coupling Bound for Lipschitz Vector Kernels**: for any coupling
`γ ∈ Π(μ, ν)` and `L`-Lipschitz `g : E → E`, `‖∫ g dμ - ∫ g dν‖ ≤ L * ∫ ‖p.1 - p.2‖ dγ`. -/
theorem norm_integral_sub_le_of_isCoupling_lipschitz {μ ν : Measure E}
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ μ ν) {g : E → E} {L : ℝ}
    (hgL : ∀ y₁ y₂, ‖g y₁ - g y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hgμ : Integrable g μ) (hgν : Integrable g ν)
    (hdist : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖) γ) :
    ‖(∫ y, g y ∂μ) - ∫ y, g y ∂ν‖ ≤ L * ∫ p, ‖p.1 - p.2‖ ∂γ := by
  rw [← hγ.integral_comp_fst hgμ.1, ← hγ.integral_comp_snd hgν.1,
    ← integral_sub (hγ.integrable_comp_fst hgμ) (hγ.integrable_comp_snd hgν)]
  refine (norm_integral_le_of_norm_le (hdist.const_mul L)
    (.of_forall fun p ↦ hgL p.1 p.2)).trans_eq ?_
  exact integral_const_mul L _

/-- **Kantorovich–Rubinstein Wasserstein-1 Bound for Lipschitz Vector Kernels**: for probability
measures `μ`, `ν` with finite first moments and `TauCeti.wassersteinEDist 1 μ ν ≠ ⊤`, any
`L`-Lipschitz map `g : E → E` (`0 ≤ L`) satisfies
`‖∫ g dμ - ∫ g dν‖ ≤ L * (TauCeti.wassersteinEDist 1 μ ν).toReal`. -/
theorem norm_integral_sub_le_wassersteinEDist [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hgL : ∀ y₁ y₂, ‖g y₁ - g y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hμ_norm : Integrable (fun y ↦ ‖y‖) μ) (hν_norm : Integrable (fun y ↦ ‖y‖) ν)
    (hw : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) :
    ‖(∫ y, g y ∂μ) - ∫ y, g y ∂ν‖ ≤ L * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have hgμ : Integrable g μ := integrable_of_lipschitz_of_integrable_norm hL hgL hμ_norm
  have hgν : Integrable g ν := integrable_of_lipschitz_of_integrable_norm hL hgL hν_norm
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (L + 1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  have hlt_w : TauCeti.wassersteinEDist 1 μ ν <
      TauCeti.wassersteinEDist 1 μ ν + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hw (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨π, hπ, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hlt_w
  have hed_meas : Measurable fun z : E × E ↦ edist z.1 z.2 := measurable_edist
  have hel_eq : eLpNorm (fun z : E × E ↦ edist z.1 z.2) 1 π =
      ∫⁻ z, ENNReal.ofReal ‖z.1 - z.2‖ ∂π := by
    rw [eLpNorm_one_eq_lintegral_eNorm hed_meas.aestronglyMeasurable]
    refine lintegral_congr fun z ↦ ?_
    rw [eNorm_eq_self, edist_dist, dist_eq_norm]
  have hdist_cont : Continuous fun z : E × E ↦ ‖z.1 - z.2‖ :=
    (continuous_fst.sub continuous_snd).norm
  have hdist : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖) π := by
    refine ⟨hdist_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun z : E × E ↦ ‖‖z.1 - z.2‖‖ₑ) = fun z ↦ ENNReal.ofReal ‖z.1 - z.2‖ := by
      ext z; exact Real.eNorm_eq_ofReal (norm_nonneg _)
    rw [heq, ← hel_eq]
    exact lt_trans hπ_lt (ENNReal.add_lt_top.2 ⟨hw.lt_top, ENNReal.ofReal_lt_top⟩)
  have h_int_lt : ∫ z, ‖z.1 - z.2‖ ∂π < (TauCeti.wassersteinEDist 1 μ ν).toReal + ε := by
    rw [← ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε),
      ofReal_integral_eq_lintegral_ofReal hdist (.of_forall fun _ ↦ norm_nonneg _),
      ← hel_eq, ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hw]
    exact hπ_lt
  have hcoupl := norm_integral_sub_le_of_isCoupling_lipschitz hπ hgL hgμ hgν hdist
  have hLε : L * ε ≤ δ := by
    dsimp only [ε]
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < L + 1)]
    nlinarith
  linarith [hcoupl, mul_le_mul_of_nonneg_left h_int_lt.le hL]

/-- **Velocity Discrepancy Bound**: $\|R_t(\bm{x})\| \le L M + L \mathcal{W}_1(\rho_t,
\hat{\rho}_t)$. -/
theorem norm_velocityDiscrepancy_le (f : ℝ → E → E → E)
    (πCond : ℝ → E → Measure E) (ρ ρ_hat : ℝ → Measure E)
    {L M : ℝ} {w1Cond : ℝ → E → ℝ} {w1Flow : ℝ → ℝ} (t : ℝ) (x : E)
    (hL : 0 ≤ L) (hM : w1Cond t x ≤ M)
    (hCond : ‖(∫ y, f t x y ∂(πCond t x)) - ∫ y, f t x y ∂(ρ t)‖ ≤ L * w1Cond t x)
    (hFlow : ‖(∫ y, f t x y ∂(ρ t)) - ∫ y, f t x y ∂(ρ_hat t)‖ ≤ L * w1Flow t) :
    ‖velocityDiscrepancy f πCond ρ_hat t x‖ ≤ L * M + L * w1Flow t := by
  rw [velocityDiscrepancy_def]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∫ y, f t x y ∂(ρ t)) _).trans
    ((add_le_add hCond hFlow).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hM hL) _))

/-- **Lipschitz Constant of the Mean-Field Drift**: if `b t` and `x ↦ f t x y` are `L`-Lipschitz,
then `meanFieldVelocity b f ρ_hat t` is `2L`-Lipschitz for any probability measure `ρ_hat t`. -/
theorem norm_meanFieldVelocity_sub_le (b : ℝ → E → E) (f : ℝ → E → E → E)
    (ρ_hat : ℝ → Measure E) (t : ℝ) [IsProbabilityMeasure (ρ_hat t)]
    {L : ℝ} (hb : ∀ x₁ x₂, ‖b t x₁ - b t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hf : ∀ x₁ x₂ y, ‖f t x₁ y - f t x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (x₁ x₂ : E) (hf₁ : Integrable (f t x₁) (ρ_hat t)) (hf₂ : Integrable (f t x₂) (ρ_hat t)) :
    ‖meanFieldVelocity b f ρ_hat t x₁ - meanFieldVelocity b f ρ_hat t x₂‖ ≤
      2 * L * ‖x₁ - x₂‖ := by
  have hsplit : meanFieldVelocity b f ρ_hat t x₁ - meanFieldVelocity b f ρ_hat t x₂ =
      (b t x₁ - b t x₂) + ((∫ y, f t x₁ y ∂(ρ_hat t)) - ∫ y, f t x₂ y ∂(ρ_hat t)) := by
    simp only [meanFieldVelocity_def]; abel
  rw [hsplit, ← integral_sub hf₁ hf₂]
  have hint_le : ‖∫ y, (f t x₁ y - f t x₂ y) ∂(ρ_hat t)‖ ≤ L * ‖x₁ - x₂‖ := by
    have h1 := norm_integral_le_of_norm_le_const (μ := ρ_hat t) (.of_forall fun y ↦ hf x₁ x₂ y)
    rwa [probReal_univ, mul_one] at h1
  linarith [norm_add_le (b t x₁ - b t x₂) (∫ y, (f t x₁ y - f t x₂ y) ∂(ρ_hat t)), hb x₁ x₂]

omit [NormedSpace ℝ E] in
/-- **Coupling Wasserstein-1 Bound Along Common-Initial-Condition Flow Maps**:
`TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t)) ≤ ∫⁻ x, ENNReal.ofReal ‖X t x - Y t x‖
∂ρ₀`. -/
theorem wassersteinEDist_one_flow_le_lintegral [BorelSpace E] [SecondCountableTopology E]
    (ρ₀ : Measure E) {X Y : ℝ → E → E} {t : ℝ}
    (hX : Measurable (X t)) (hY : Measurable (Y t)) :
    TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t)) ≤
      ∫⁻ x, ENNReal.ofReal ‖X t x - Y t x‖ ∂ρ₀ := by
  have hcoupl := TauCeti.isCoupling_map_prodMk_of_aemeasurable
    (γ := ρ₀) hX.aemeasurable hY.aemeasurable rfl rfl
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist
    one_ne_zero ENNReal.one_ne_top hcoupl
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  refine hle.trans_eq ((lintegral_map measurable_edist (hX.prodMk hY)).trans
    (lintegral_congr fun x ↦ by rw [edist_dist, dist_eq_norm]))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
/-- **First Grönwall Step (Trajectory Separation Bound)**: if `Z` is continuous on `[0, 1]`,
`Z 0 ≤ z₀`, and $\dot{Z}_s \le L M + L w(s) + 2 L Z_s$ on `(0, 1)`, then
$Z_t \le z_0 e^{2Lt} + e^{2Lt} L \int_0^t e^{-2Ls} (M + w(s)) \, \mathrm{d}s$ for all
$t \in [0, 1]$. -/
theorem gronwall_trajectory_bound_of_deriv_le {Z Z' w : ℝ → ℝ} {L M z₀ : ℝ}
    (hw : Continuous w) (hZc : ContinuousOn Z (Set.Icc 0 1)) (hZ0 : Z 0 ≤ z₀)
    (hZ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Z (Z' s) s)
    (hZ' : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Z' s ≤ L * M + L * w s + 2 * L * Z s) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Z t ≤ z₀ * Real.exp (2 * L * t) +
        Real.exp (2 * L * t) * L * ∫ s in (0 : ℝ)..t, Real.exp (-2 * L * s) * (M + w s) := by
  intro t ht
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (-2 * L * s) * (M + w s)
  have hψc : Continuous ψ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_const.add hw)
  let g : ℝ → ℝ := fun s ↦ Real.exp (-2 * L * s) * Z s - L * ∫ u in (0 : ℝ)..s, ψ u
  let g' : ℝ → ℝ := fun s ↦ Real.exp (-2 * L * s) * (Z' s - 2 * L * Z s - L * (M + w s))
  have hint_deriv : ∀ s : ℝ, HasDerivAt (fun r ↦ ∫ u in (0 : ℝ)..r, ψ u) (ψ s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hψc.intervalIntegrable 0 s)
      (hψc.stronglyMeasurableAtFilter volume (𝓝 s)) hψc.continuousAt
  have hint_cont : Continuous fun r ↦ ∫ u in (0 : ℝ)..r, ψ u :=
    continuous_iff_continuousAt.2 fun s ↦ (hint_deriv s).continuousAt
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hZc).sub
      (continuous_const.mul hint_cont).continuousOn
  have hgd : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt g (g' s) (interior (Set.Icc (0 : ℝ) 1)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hexp := ((hasDerivAt_id s).const_mul (-2 * L)).exp
    exact (((hexp.mul (hZ s hs)).sub ((hint_deriv s).const_mul L)).congr_deriv
      (by simp only [id_eq]; dsimp only [g', ψ]; ring)).hasDerivWithinAt
  have hgle : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), g' s ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hZ' s hs])
  have hg_anti : AntitoneOn g (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hg_cont hgd hgle
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hle0 : g t ≤ g 0 := hg_anti h0_mem ht ht.1
  have hg0_le : g 0 ≤ z₀ := by
    simpa [g] using hZ0
  have hle1 : Real.exp (-2 * L * t) * Z t ≤ z₀ + L * ∫ u in (0 : ℝ)..t, ψ u := by
    have : g t ≤ z₀ := hle0.trans hg0_le
    dsimp only [g] at this
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (2 * L * t)).le
  have hexp_cancel : Real.exp (2 * L * t) * (Real.exp (-2 * L * t) * Z t) = Z t := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  rw [hexp_cancel] at hmul
  linarith [hmul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
/-- **Evaluation of the Constant Term in the First Grönwall Integral**:
$e^{2Lt} L \int_0^t e^{-2Ls} (M + w(s)) \, \mathrm{d}s =
\frac{e^{2Lt} - 1}{2} M + e^{2Lt} L \int_0^t e^{-2Ls} w(s) \, \mathrm{d}s$. -/
theorem gronwall_trajectory_integral_split {w : ℝ → ℝ} {L M : ℝ} (hL : L ≠ 0)
    (hw : Continuous w) (t : ℝ) :
    Real.exp (2 * L * t) * L * (∫ s in (0 : ℝ)..t, Real.exp (-2 * L * s) * (M + w s)) =
      (Real.exp (2 * L * t) - 1) / 2 * M +
        Real.exp (2 * L * t) * L * ∫ s in (0 : ℝ)..t, Real.exp (-2 * L * s) * w s := by
  have hc1 : Continuous fun s : ℝ ↦ Real.exp (-2 * L * s) * M :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
  have hc2 : Continuous fun s : ℝ ↦ Real.exp (-2 * L * s) * w s :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hw
  have hsplit : (fun s : ℝ ↦ Real.exp (-2 * L * s) * (M + w s)) =
      fun s ↦ Real.exp (-2 * L * s) * M + Real.exp (-2 * L * s) * w s := by ext s; ring
  rw [hsplit, intervalIntegral.integral_add (hc1.intervalIntegrable 0 t)
    (hc2.intervalIntegrable 0 t)]
  let A : ℝ → ℝ := fun s ↦ -(M / (2 * L)) * Real.exp (-2 * L * s)
  have hAd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt A (Real.exp (-2 * L * s) * M) s := fun s _ ↦ by
    refine (((hasDerivAt_id s).const_mul (-2 * L)).exp.const_mul (-(M / (2 * L)))).congr_deriv ?_
    have h2L : 2 * L ≠ 0 := mul_ne_zero two_ne_zero hL
    simp only [id_eq]; field_simp [h2L]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hAd (hc1.intervalIntegrable 0 t)]
  dsimp only [A]
  have hexp_cancel : Real.exp (2 * L * t) * Real.exp (-2 * L * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h1 : Real.exp (2 * L * t) * L *
      (-(M / (2 * L)) * Real.exp (-2 * L * t) - -(M / (2 * L)) * Real.exp (-2 * L * 0)) =
      (Real.exp (2 * L * t) - 1) / 2 * M := by
    rw [mul_zero, Real.exp_zero]
    calc Real.exp (2 * L * t) * L * (-(M / (2 * L)) * Real.exp (-2 * L * t) - -(M / (2 * L)) * 1)
        = (L * (M / (2 * L))) * (Real.exp (2 * L * t) -
            Real.exp (2 * L * t) * Real.exp (-2 * L * t)) := by ring
      _ = (Real.exp (2 * L * t) - 1) / 2 * M := by rw [hexp_cancel]; field_simp [hL]
  linarith [h1]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
/-- Exponentially weighted Wasserstein-1 integral
$F(t) = \int_0^t e^{-2Ls} w(s) \, \mathrm{d}s$. -/
def weightedW1Integral (L : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-2 * L * s) * w s

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
@[grind =]
theorem weightedW1Integral_def (L : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    weightedW1Integral L w t = ∫ s in (0 : ℝ)..t, Real.exp (-2 * L * s) * w s := rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
@[simp]
theorem weightedW1Integral_zero (L : ℝ) (w : ℝ → ℝ) :
    weightedW1Integral L w 0 = 0 := intervalIntegral.integral_same

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
/-- For continuous `w`, `weightedW1Integral L w` has derivative `Real.exp (-2 * L * t) * w t`. -/
theorem hasDerivAt_weightedW1Integral (L : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (t : ℝ) :
    HasDerivAt (weightedW1Integral L w) (Real.exp (-2 * L * t) * w t) t := by
  have hc : Continuous fun s : ℝ ↦ Real.exp (-2 * L * s) * w s :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hw
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
/-- **Differential Inequality for $F(t)$**:
$F'(t) = e^{-2Lt} w(t) \le \frac{1 - e^{-2Lt}}{2} M + L F(t)$. -/
theorem weightedW1Integral_deriv_le {L M : ℝ} {w : ℝ → ℝ} {t : ℝ}
    (h : w t ≤ (Real.exp (2 * L * t) - 1) / 2 * M +
      Real.exp (2 * L * t) * L * weightedW1Integral L w t) :
    Real.exp (-2 * L * t) * w t ≤
      (1 - Real.exp (-2 * L * t)) / 2 * M + L * weightedW1Integral L w t := by
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-2 * L * t)).le
  have hexp_cancel : Real.exp (-2 * L * t) * Real.exp (2 * L * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hrhs : Real.exp (-2 * L * t) * ((Real.exp (2 * L * t) - 1) / 2 * M +
        Real.exp (2 * L * t) * L * weightedW1Integral L w t) =
      (1 - Real.exp (-2 * L * t)) / 2 * M + L * weightedW1Integral L w t := by
    calc Real.exp (-2 * L * t) * ((Real.exp (2 * L * t) - 1) / 2 * M +
          Real.exp (2 * L * t) * L * weightedW1Integral L w t)
        = ((Real.exp (-2 * L * t) * Real.exp (2 * L * t) - Real.exp (-2 * L * t)) / 2) * M +
            (Real.exp (-2 * L * t) * Real.exp (2 * L * t)) *
              (L * weightedW1Integral L w t) := by ring
      _ = (1 - Real.exp (-2 * L * t)) / 2 * M + L * weightedW1Integral L w t := by
          rw [hexp_cancel]; ring
  rwa [hrhs] at hmul

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
/-- **Second Grönwall Step (Upper Bound on $F(t)$)**:
$F(t) \le \frac{M}{6L} (2 e^{Lt} - 3 + e^{-2Lt})$ for all $t \in [0, 1]$. -/
theorem weightedW1Integral_le {L M : ℝ} (hL : 0 < L) {w : ℝ → ℝ} (hw : Continuous w)
    (hw_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      w t ≤ (Real.exp (2 * L * t) - 1) / 2 * M +
        Real.exp (2 * L * t) * L * weightedW1Integral L w t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    weightedW1Integral L w t ≤
      (M / (6 * L)) * (2 * Real.exp (L * t) - 3 + Real.exp (-2 * L * t)) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-L * s) * weightedW1Integral L w s -
    (M / (6 * L)) * (2 - 3 * Real.exp (-L * s) + Real.exp (-3 * L * s))
  let g' : ℝ → ℝ := fun s ↦ Real.exp (-L * s) * (Real.exp (-2 * L * s) * w s -
    ((1 - Real.exp (-2 * L * s)) / 2 * M + L * weightedW1Integral L w s))
  have hFc : Continuous (weightedW1Integral L w) :=
    continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_weightedW1Integral L hw s).continuousAt
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hFc).sub
      (continuous_const.mul (((continuous_const.sub
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)))).add
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))))).continuousOn
  have hg0 : g 0 ≤ 0 := by
    simp only [g, weightedW1Integral_zero, mul_zero, Real.exp_zero, mul_one]; ring_nf; exact le_rfl
  have hgd : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt g (g' s) (interior (Set.Icc (0 : ℝ) 1)) s := by
    intro s _
    have hexp1 := ((hasDerivAt_id s).const_mul (-L)).exp
    have hexp3 := ((hasDerivAt_id s).const_mul (-3 * L)).exp
    have hF := hasDerivAt_weightedW1Integral L hw s
    have hpoly := (((hasDerivAt_const s (2 : ℝ)).sub (hexp1.const_mul 3)).add hexp3).const_mul
      (M / (6 * L))
    refine (((hexp1.mul hF).sub hpoly).congr_deriv ?_).hasDerivWithinAt
    have hexp_prod : Real.exp (-3 * L * s) = Real.exp (-L * s) * Real.exp (-2 * L * s) := by
      rw [← Real.exp_add]; ring_nf
    simp only [id_eq]; dsimp only [g']; rw [hexp_prod]; have hLne := hL.ne'; field_simp [hLne]; ring
  have hgle : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), g' s ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith [weightedW1Integral_deriv_le (hw_bound s (Set.Ioo_subset_Icc_self hs))])
  have hg_anti : AntitoneOn g (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hg_cont hgd hgle
  have hgt : g t ≤ 0 := (hg_anti ⟨le_rfl, zero_le_one⟩ ht ht.1).trans hg0
  have hle1 : Real.exp (-L * t) * weightedW1Integral L w t ≤
      (M / (6 * L)) * (2 - 3 * Real.exp (-L * t) + Real.exp (-3 * L * t)) := sub_nonpos.1 hgt
  have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (L * t)).le
  have hcancel1 : Real.exp (L * t) * (Real.exp (-L * t) * weightedW1Integral L w t) =
      weightedW1Integral L w t := by rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  have hcancel2 : Real.exp (L * t) * Real.exp (-L * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hcancel3 : Real.exp (L * t) * Real.exp (-3 * L * t) = Real.exp (-2 * L * t) := by
    rw [← Real.exp_add]; ring_nf
  have hrhs : Real.exp (L * t) *
      ((M / (6 * L)) * (2 - 3 * Real.exp (-L * t) + Real.exp (-3 * L * t))) =
      (M / (6 * L)) * (2 * Real.exp (L * t) - 3 + Real.exp (-2 * L * t)) := by
    calc Real.exp (L * t) * ((M / (6 * L)) * (2 - 3 * Real.exp (-L * t) + Real.exp (-3 * L * t)))
        = (M / (6 * L)) * (2 * Real.exp (L * t) - 3 * (Real.exp (L * t) * Real.exp (-L * t)) +
            Real.exp (L * t) * Real.exp (-3 * L * t)) := by ring
      _ = (M / (6 * L)) * (2 * Real.exp (L * t) - 3 + Real.exp (-2 * L * t)) := by
          rw [hcancel2, hcancel3]; ring
  rwa [hcancel1, hrhs] at hmul

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] in
/-- **Explicit Mean-Field Grönwall Lemma**: $w(t) \le \frac{e^{3Lt} - 1}{3} M$ for all
$t \in [0, 1]$ from the integral inequality on $w$, for any $L \ge 0$. -/
theorem meanField_w1_error_bound_explicit {L M : ℝ} (hL : 0 ≤ L) {w : ℝ → ℝ} (hw : Continuous w)
    (hw_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      w t ≤ (Real.exp (2 * L * t) - 1) / 2 * M +
        Real.exp (2 * L * t) * L * weightedW1Integral L w t)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    w t ≤ (Real.exp (3 * L * t) - 1) / 3 * M := by
  rcases hL.eq_or_lt with rfl | hLpos
  · simpa using hw_bound t ht
  · have hF := weightedW1Integral_le hLpos hw hw_bound ht
    have h1 := hw_bound t ht
    have h2 := mul_le_mul_of_nonneg_left hF (mul_nonneg (Real.exp_pos (2 * L * t)).le hLpos.le)
    have hexp3 : Real.exp (2 * L * t) * Real.exp (L * t) = Real.exp (3 * L * t) := by
      rw [← Real.exp_add]; ring_nf
    have hexp0 : Real.exp (2 * L * t) * Real.exp (-2 * L * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have halg : (Real.exp (2 * L * t) - 1) / 2 * M + Real.exp (2 * L * t) * L *
          ((M / (6 * L)) * (2 * Real.exp (L * t) - 3 + Real.exp (-2 * L * t))) =
        (Real.exp (3 * L * t) - 1) / 3 * M := by
      have hLne : L ≠ 0 := hLpos.ne'
      calc (Real.exp (2 * L * t) - 1) / 2 * M + Real.exp (2 * L * t) * L *
              ((M / (6 * L)) * (2 * Real.exp (L * t) - 3 + Real.exp (-2 * L * t)))
          = (Real.exp (2 * L * t) - 1) / 2 * M +
              (L * (M / (6 * L))) * (2 * (Real.exp (2 * L * t) * Real.exp (L * t)) -
                3 * Real.exp (2 * L * t) + Real.exp (2 * L * t) * Real.exp (-2 * L * t)) := by ring
        _ = (Real.exp (3 * L * t) - 1) / 3 * M := by rw [hexp3, hexp0]; field_simp [hLne]; ring
    linarith [h1, h2, halg]

end MeanFieldErrorBound

/-! ### Section 5.1 & Appendix A.7: End-to-End ODE Flow Proof & Intended-Domain Non-Vacuity -/

section MeanFieldFlowTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

omit [InnerProductSpace ℝ E] in
/-- Pushforward of `ρ₀` by an almost-everywhere norm-dominated measurable map has integrable
norm. -/
private lemma integrable_norm_map_of_ae_bound [BorelSpace E] [SecondCountableTopology E]
    {ρ₀ : Measure E} {F : E → ℝ} (hF : Integrable F ρ₀) {f : E → E}
    (hf : Measurable f) (hbdd : ∀ᵐ x ∂ρ₀, ‖f x‖ ≤ F x) :
    Integrable (fun y ↦ ‖y‖) (ρ₀.map f) := by
  refine (integrable_map_measure continuous_norm.aestronglyMeasurable hf.aemeasurable).2 ?_
  refine hF.mono' (continuous_norm.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  filter_upwards [hbdd] with x hx
  simpa using hx

omit [InnerProductSpace ℝ E] in
/-- Two almost-everywhere norm-dominated pushforwards of `ρ₀` lie at finite $\mathcal{W}_1$
distance. -/
private lemma wassersteinEDist_one_map_ne_top_ae [BorelSpace E] [SecondCountableTopology E]
    {ρ₀ : Measure E} {F : E → ℝ} (hF : Integrable F ρ₀) {f g : E → E}
    (hf : Measurable f) (hg : Measurable g)
    (hf_bdd : ∀ᵐ x ∂ρ₀, ‖f x‖ ≤ F x) (hg_bdd : ∀ᵐ x ∂ρ₀, ‖g x‖ ≤ F x) :
    TauCeti.wassersteinEDist 1 (ρ₀.map f) (ρ₀.map g) ≠ ⊤ := by
  have hle : TauCeti.wassersteinEDist 1 (ρ₀.map f) (ρ₀.map g) ≤
      ∫⁻ x, ENNReal.ofReal ‖f x - g x‖ ∂ρ₀ :=
    wassersteinEDist_one_flow_le_lintegral ρ₀ (X := fun _ ↦ f) (Y := fun _ ↦ g) (t := 0) hf hg
  have hdiff : Integrable (fun x ↦ ‖f x - g x‖) ρ₀ := by
    refine (hF.const_mul 2).mono' ((hf.sub hg).norm.aestronglyMeasurable) ?_
    filter_upwards [hf_bdd, hg_bdd] with x hfx hgx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le (f x) (g x)).trans (by linarith)
  have hfin : ∫⁻ x, ENNReal.ofReal ‖f x - g x‖ ∂ρ₀ < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hdiff (.of_forall fun _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_lt_top
  exact (hle.trans_lt hfin).ne

omit [InnerProductSpace ℝ E] in
/-- Dominated convergence gives $\mathcal{W}_1((U_t)_{\#} \rho_0, (U_{t_0})_{\#} \rho_0) \to 0$
as $t \to t_0$ inside `[0, 1]` under $\rho_0$-a.e. continuity and domination. -/
private lemma tendsto_wassersteinEDist_one_map_toReal_ae [BorelSpace E] [SecondCountableTopology E]
    {ρ₀ : Measure E} {F : E → ℝ} (hF : Integrable F ρ₀) {U : ℝ → E → E}
    (hU_cont : ∀ᵐ x ∂ρ₀, ContinuousOn (fun t ↦ U t x) (Set.Icc 0 1))
    (hU_meas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (U t))
    (hU_bdd : ∀ᵐ x ∂ρ₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖U t x‖ ≤ F x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun t ↦ (TauCeti.wassersteinEDist 1 (ρ₀.map (U t)) (ρ₀.map (U t₀))).toReal)
      (𝓝[Set.Icc (0 : ℝ) 1] t₀) (𝓝 0) := by
  have hint_zero : Tendsto (fun t ↦ ∫ x, ‖U t x - U t₀ x‖ ∂ρ₀)
      (𝓝[Set.Icc (0 : ℝ) 1] t₀) (𝓝 (∫ x, (0 : ℝ) ∂ρ₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * F x) ?_ ?_
      (hF.const_mul 2) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((hU_meas t ht).sub (hU_meas t₀ ht₀)).norm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hU_bdd] with x hx
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le (U t x) (U t₀ x)).trans (by linarith [hx t ht, hx t₀ ht₀])
    · filter_upwards [hU_cont] with x hx
      have htx : Tendsto (fun t ↦ U t x) (𝓝[Set.Icc (0 : ℝ) 1] t₀) (𝓝 (U t₀ x)) :=
        hx.continuousWithinAt ht₀
      simpa only [sub_self, norm_zero] using (htx.sub (tendsto_const_nhds (x := U t₀ x))).norm
  rw [integral_zero] at hint_zero
  refine squeeze_zero' (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hint_zero
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hle : TauCeti.wassersteinEDist 1 (ρ₀.map (U t)) (ρ₀.map (U t₀)) ≤
      ∫⁻ x, ENNReal.ofReal ‖U t x - U t₀ x‖ ∂ρ₀ :=
    wassersteinEDist_one_flow_le_lintegral ρ₀ (X := U) (Y := fun _ ↦ U t₀) (t := t)
      (hU_meas t ht) (hU_meas t₀ ht₀)
  have hdiff : Integrable (fun x ↦ ‖U t x - U t₀ x‖) ρ₀ := by
    refine (hF.const_mul 2).mono' ((hU_meas t ht).sub (hU_meas t₀ ht₀)).norm.aestronglyMeasurable
      ?_
    filter_upwards [hU_bdd] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le (U t x) (U t₀ x)).trans (by linarith [hx t ht, hx t₀ ht₀])
  rw [← ofReal_integral_eq_lintegral_ofReal hdiff (.of_forall fun _ ↦ norm_nonneg _)] at hle
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ norm_nonneg _) hle

/-- Continuity of $t \mapsto \mathcal{W}_1((X_t)_{\#} \rho_0, (Y_t)_{\#} \rho_0)$ on
`[0, 1]` under $\rho_0$-a.e. trajectory continuity and domination. -/
private lemma continuousOn_wassersteinEDist_toReal_flows_ae [FiniteDimensional ℝ E] [BorelSpace E]
    (ρ₀ : Measure E) [IsProbabilityMeasure ρ₀] {X Y : ℝ → E → E}
    (hcont : ∀ᵐ x ∂ρ₀, ContinuousOn (fun t ↦ X t x) (Set.Icc 0 1) ∧
      ContinuousOn (fun t ↦ Y t x) (Set.Icc 0 1))
    (hmeas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (X t) ∧ Measurable (Y t))
    (henv : ∃ F : E → ℝ, Integrable F ρ₀ ∧
      ∀ᵐ x ∂ρ₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖X t x‖ ≤ F x ∧ ‖Y t x‖ ≤ F x) :
    ContinuousOn (fun t ↦ (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t))).toReal)
      (Set.Icc 0 1) := by
  obtain ⟨F, hF, hF_bdd⟩ := henv
  intro t₀ ht₀
  have hXt_tend := tendsto_wassersteinEDist_one_map_toReal_ae hF (hcont.mono fun _ h ↦ h.1)
    (fun t ht ↦ (hmeas t ht).1) (hF_bdd.mono fun _ h t ht ↦ (h t ht).1) ht₀
  have hYt_tend := tendsto_wassersteinEDist_one_map_toReal_ae hF (hcont.mono fun _ h ↦ h.2)
    (fun t ht ↦ (hmeas t ht).2) (hF_bdd.mono fun _ h t ht ↦ (h t ht).2) ht₀
  have hsum : Tendsto (fun t ↦
      (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (X t₀))).toReal +
        (TauCeti.wassersteinEDist 1 (ρ₀.map (Y t)) (ρ₀.map (Y t₀))).toReal)
      (𝓝[Set.Icc (0 : ℝ) 1] t₀) (𝓝 0) := by
    simpa using hXt_tend.add hYt_tend
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hBall⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsum ε hε
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have hXt_prob : IsProbabilityMeasure (ρ₀.map (X t)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas t ht).1.aemeasurable).2 inferInstance
  have hXt₀_prob : IsProbabilityMeasure (ρ₀.map (X t₀)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas t₀ ht₀).1.aemeasurable).2 inferInstance
  have hYt_prob : IsProbabilityMeasure (ρ₀.map (Y t)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas t ht).2.aemeasurable).2 inferInstance
  have hYt₀_prob : IsProbabilityMeasure (ρ₀.map (Y t₀)) :=
    (Measure.isProbabilityMeasure_map_iff (hmeas t₀ ht₀).2.aemeasurable).2 inferInstance
  have hXX_ne : TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (X t₀)) ≠ ⊤ :=
    wassersteinEDist_one_map_ne_top_ae hF (hmeas t ht).1 (hmeas t₀ ht₀).1
      (hF_bdd.mono fun _ h ↦ (h t ht).1) (hF_bdd.mono fun _ h ↦ (h t₀ ht₀).1)
  have hYY_ne : TauCeti.wassersteinEDist 1 (ρ₀.map (Y t)) (ρ₀.map (Y t₀)) ≠ ⊤ :=
    wassersteinEDist_one_map_ne_top_ae hF (hmeas t ht).2 (hmeas t₀ ht₀).2
      (hF_bdd.mono fun _ h ↦ (h t ht).2) (hF_bdd.mono fun _ h ↦ (h t₀ ht₀).2)
  have hXYt_ne : TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t)) ≠ ⊤ :=
    wassersteinEDist_one_map_ne_top_ae hF (hmeas t ht).1 (hmeas t ht).2
      (hF_bdd.mono fun _ h ↦ (h t ht).1) (hF_bdd.mono fun _ h ↦ (h t ht).2)
  have hXYt₀_ne : TauCeti.wassersteinEDist 1 (ρ₀.map (X t₀)) (ρ₀.map (Y t₀)) ≠ ⊤ :=
    wassersteinEDist_one_map_ne_top_ae hF (hmeas t₀ ht₀).1 (hmeas t₀ ht₀).2
      (hF_bdd.mono fun _ h ↦ (h t₀ ht₀).1) (hF_bdd.mono fun _ h ↦ (h t₀ ht₀).2)
  have htri1 : (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t))).toReal ≤
      (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (X t₀))).toReal +
        (TauCeti.wassersteinEDist 1 (ρ₀.map (X t₀)) (ρ₀.map (Y t₀))).toReal +
        (TauCeti.wassersteinEDist 1 (ρ₀.map (Y t)) (ρ₀.map (Y t₀))).toReal := by
    have htri := (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
      (ρ₀.map (X t)) (ρ₀.map (X t₀)) (ρ₀.map (Y t))).trans
      (add_le_add le_rfl (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
        (ρ₀.map (X t₀)) (ρ₀.map (Y t₀)) (ρ₀.map (Y t))))
    rw [TauCeti.wassersteinEDist_comm measurable_edist 1 (ρ₀.map (Y t₀)) (ρ₀.map (Y t))] at htri
    have hsum_ne : TauCeti.wassersteinEDist 1 (ρ₀.map (X t₀)) (ρ₀.map (Y t₀)) +
        TauCeti.wassersteinEDist 1 (ρ₀.map (Y t)) (ρ₀.map (Y t₀)) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hXYt₀_ne, hYY_ne⟩
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hXX_ne, hsum_ne⟩) htri
    rwa [ENNReal.toReal_add hXX_ne hsum_ne, ENNReal.toReal_add hXYt₀_ne hYY_ne,
      ← add_assoc] at htr
  have htri2 : (TauCeti.wassersteinEDist 1 (ρ₀.map (X t₀)) (ρ₀.map (Y t₀))).toReal ≤
      (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (X t₀))).toReal +
        (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t))).toReal +
        (TauCeti.wassersteinEDist 1 (ρ₀.map (Y t)) (ρ₀.map (Y t₀))).toReal := by
    have htri := (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
      (ρ₀.map (X t₀)) (ρ₀.map (X t)) (ρ₀.map (Y t₀))).trans
      (add_le_add le_rfl (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl
        (ρ₀.map (X t)) (ρ₀.map (Y t)) (ρ₀.map (Y t₀))))
    rw [TauCeti.wassersteinEDist_comm measurable_edist 1 (ρ₀.map (X t₀)) (ρ₀.map (X t))] at htri
    have hsum_ne : TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t)) +
        TauCeti.wassersteinEDist 1 (ρ₀.map (Y t)) (ρ₀.map (Y t₀)) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨hXYt_ne, hYY_ne⟩
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hXX_ne, hsum_ne⟩) htri
    rwa [ENNReal.toReal_add hXX_ne hsum_ne, ENNReal.toReal_add hXYt_ne hYY_ne,
      ← add_assoc] at htr
  have hbound : |(TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t))).toReal -
      (TauCeti.wassersteinEDist 1 (ρ₀.map (X t₀)) (ρ₀.map (Y t₀))).toReal| ≤
      (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (X t₀))).toReal +
        (TauCeti.wassersteinEDist 1 (ρ₀.map (Y t)) (ρ₀.map (Y t₀))).toReal :=
    abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hball := hBall ht hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg)] at hball
  rw [Real.dist_eq]
  exact hbound.trans_lt hball

omit [MeasurableSpace E] in
/-- Regularized-norm Grönwall lemma deriving a linear bound on any curve `γ : ℝ → E` satisfying
`‖γ' s‖ ≤ K₀ + K₁ * ‖γ s‖` on `(0, 1)`. -/
private lemma norm_curve_le_of_deriv_le {γ γ' : ℝ → E} {K₀ K₁ : ℝ}
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hcont : ContinuousOn γ (Set.Icc 0 1))
    (hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt γ (γ' s) s)
    (hbound : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖γ' s‖ ≤ K₀ + K₁ * ‖γ s‖) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ (‖γ 0‖ + 1 + K₀) * Real.exp (K₁ * t) := by
  intro t ht
  let Z : ℝ → ℝ := fun s ↦ Real.sqrt (‖γ s‖ ^ 2 + 1)
  let Z' : ℝ → ℝ := fun s ↦ inner ℝ (γ s) (γ' s) / Z s
  have hZc : ContinuousOn Z (Set.Icc 0 1) :=
    ((hcont.norm.pow 2).add continuousOn_const).sqrt
  have hZ0 : Z 0 ≤ ‖γ 0‖ + 1 := by
    have hsq : ‖γ 0‖ ^ 2 + 1 ≤ (‖γ 0‖ + 1) ^ 2 := by nlinarith [norm_nonneg (γ 0)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hZd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Z (Z' s) s := by
    intro s hs
    have hd_sq := (hderiv s hs).norm_sq.add_const (1 : ℝ)
    have hpos : ‖γ s‖ ^ 2 + 1 ≠ 0 := by positivity
    have hZ_ne : Real.sqrt (‖γ s‖ ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    refine (hd_sq.sqrt hpos).congr_deriv ?_
    dsimp only [Z', Z]
    field_simp [hZ_ne]
  let g : ℝ → ℝ := fun s ↦ Real.exp (-K₁ * s) * Z s - K₀ * s
  let g' : ℝ → ℝ := fun s ↦ Real.exp (-K₁ * s) * (Z' s - K₁ * Z s) - K₀
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hZc).sub
      (continuous_const.mul continuous_id).continuousOn
  have hgd : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt g (g' s) (interior (Set.Icc (0 : ℝ) 1)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hexp := ((hasDerivAt_id s).const_mul (-K₁)).exp
    exact (((hexp.mul (hZd s hs)).sub ((hasDerivAt_id s).const_mul K₀)).congr_deriv
      (by simp only [id_eq]; dsimp only [g']; ring)).hasDerivWithinAt
  have hgle : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), g' s ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hZ_pos : 0 < Z s := Real.sqrt_pos.2 (by positivity)
    have hnorm_le_Z : ‖γ s‖ ≤ Z s := by
      rw [← Real.sqrt_sq (norm_nonneg (γ s))]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
    have hZ'_le : Z' s ≤ ‖γ' s‖ := by
      calc Z' s = inner ℝ (γ s) (γ' s) / Z s := rfl
        _ ≤ (‖γ s‖ * ‖γ' s‖) / Z s :=
            div_le_div_of_nonneg_right (real_inner_le_norm _ _) hZ_pos.le
        _ ≤ (Z s * ‖γ' s‖) / Z s :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm_le_Z (norm_nonneg _))
              hZ_pos.le
        _ = ‖γ' s‖ := mul_div_cancel_left₀ _ hZ_pos.ne'
    have hstep : Z' s - K₁ * Z s ≤ K₀ := by
      linarith [hZ'_le, hbound s hs, mul_le_mul_of_nonneg_left hnorm_le_Z hK₁]
    have hexp_le : Real.exp (-K₁ * s) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [hs.1])
    have hprod : Real.exp (-K₁ * s) * (Z' s - K₁ * Z s) ≤ K₀ := by
      calc Real.exp (-K₁ * s) * (Z' s - K₁ * Z s)
          ≤ Real.exp (-K₁ * s) * K₀ := mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
        _ ≤ 1 * K₀ := mul_le_mul_of_nonneg_right hexp_le hK₀
        _ = K₀ := one_mul K₀
    dsimp only [g']
    linarith
  have hg_anti : AntitoneOn g (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1) hg_cont hgd hgle
  have hgt : g t ≤ g 0 := hg_anti ⟨le_rfl, zero_le_one⟩ ht ht.1
  have hg0 : g 0 ≤ ‖γ 0‖ + 1 := by simpa [g] using hZ0
  have hle1 : Real.exp (-K₁ * t) * Z t ≤ ‖γ 0‖ + 1 + K₀ := by
    have ht1 : K₀ * t ≤ K₀ := by nlinarith [ht.1, ht.2]
    dsimp only [g] at hgt
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (K₁ * t)).le
  have hexp_cancel : Real.exp (K₁ * t) * (Real.exp (-K₁ * t) * Z t) = Z t := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  rw [hexp_cancel, mul_comm] at hmul
  have hnorm_le_Z : ‖γ t‖ ≤ Z t := by
    rw [← Real.sqrt_sq (norm_nonneg (γ t))]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
  exact hnorm_le_Z.trans hmul

/-- Uniform `2L`-Lipschitz bound on `meanFieldVelocity b f ρ s` without requiring prior first-moment
integrability of `ρ s` (when `f s u` is non-integrable for one `u`, it is non-integrable for every
`u` because `f s u₁ - f s u₂` is bounded by `L * ‖u₁ - u₂‖`). -/
private lemma norm_meanFieldVelocity_sub_le_of_lipschitz [BorelSpace E]
    [SecondCountableTopology E] (b : ℝ → E → E) (f : ℝ → E → E → E)
    (ρ : ℝ → Measure E) (s : ℝ) [IsProbabilityMeasure (ρ s)] {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x₁ x₂, ‖b s x₁ - b s x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hf₁ : ∀ x₁ x₂ y, ‖f s x₁ y - f s x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hf₂ : ∀ x y₁ y₂, ‖f s x y₁ - f s x y₂‖ ≤ L * ‖y₁ - y₂‖)
    (x₁ x₂ : E) :
    ‖meanFieldVelocity b f ρ s x₁ - meanFieldVelocity b f ρ s x₂‖ ≤ 2 * L * ‖x₁ - x₂‖ := by
  have hdiff_int : Integrable (fun y ↦ f s x₁ y - f s x₂ y) (ρ s) := by
    have hcont₁ : Continuous (f s x₁) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun y₁ y₂ ↦ by
        rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm]
        exact hf₂ x₁ y₁ y₂).continuous
    have hcont₂ : Continuous (f s x₂) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun y₁ y₂ ↦ by
        rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm]
        exact hf₂ x₂ y₁ y₂).continuous
    exact (integrable_const (L * ‖x₁ - x₂‖)).mono' (hcont₁.sub hcont₂).aestronglyMeasurable
      (.of_forall fun y ↦ hf₁ x₁ x₂ y)
  by_cases hi₁ : Integrable (f s x₁) (ρ s)
  · have hi₂ : Integrable (f s x₂) (ρ s) :=
      (hi₁.sub hdiff_int).congr (.of_forall fun y ↦ sub_sub_self (f s x₁ y) (f s x₂ y))
    exact norm_meanFieldVelocity_sub_le b f ρ s hb hf₁ x₁ x₂ hi₁ hi₂
  · have hi₂ : ¬ Integrable (f s x₂) (ρ s) := fun h ↦
      hi₁ ((hdiff_int.add h).congr (.of_forall fun y ↦ sub_add_cancel (f s x₁ y) (f s x₂ y)))
    rw [meanFieldVelocity_def, meanFieldVelocity_def, integral_undef hi₁, integral_undef hi₂,
      add_zero, add_zero]
    exact (hb x₁ x₂).trans (by nlinarith [norm_nonneg (x₁ - x₂)])

/-- Derives a uniform $\rho_0$-integrable trajectory envelope for `(X, Y)` directly from
`Integrable (fun x ↦ ‖x‖) ρ₀`, the Lipschitz and conditional-discrepancy hypotheses, and the ODE
characterization, eliminating any external trajectory-envelope assumption. -/
private lemma exists_integrable_envelope_of_ODE [FiniteDimensional ℝ E] [BorelSpace E]
    (ρ₀ : Measure E) [IsProbabilityMeasure ρ₀] (b : ℝ → E → E) (f : ℝ → E → E → E)
    (πCond : ℝ → E → Measure E) [∀ t x, IsProbabilityMeasure (πCond t x)]
    (X Y : ℝ → E → E) {L M : ℝ} (hL : 0 ≤ L) (hM0 : 0 ≤ M)
    (hρ₀_mom : Integrable (fun x ↦ ‖x‖) ρ₀)
    (h0 : ∀ᵐ x ∂ρ₀, X 0 x = x ∧ Y 0 x = x)
    (hcont : ∀ᵐ x ∂ρ₀, ContinuousOn (fun t ↦ X t x) (Set.Icc 0 1) ∧
      ContinuousOn (fun t ↦ Y t x) (Set.Icc 0 1))
    (hmeas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (X t) ∧ Measurable (Y t))
    (hODE : ∀ᵐ x ∂ρ₀, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ X s x) (trueInteractionVelocity b f πCond t (X t x)) t ∧
      HasDerivAt (fun s ↦ Y s x) (meanFieldVelocity b f (fun s ↦ ρ₀.map (Y s)) t (Y t x)) t)
    (hπ_mom : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x, Integrable (fun y ↦ ‖y‖) (πCond t x))
    (hb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x₁ x₂, ‖b t x₁ - b t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hf₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x₁ x₂ y, ‖f t x₁ y - f t x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hf₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x y₁ y₂, ‖f t x y₁ - f t x y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hM : ∀ᵐ x ∂ρ₀, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (πCond t (X t x)) ≤ ENNReal.ofReal M) :
    ∃ F : E → ℝ, Integrable F ρ₀ ∧
      ∀ᵐ x ∂ρ₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖X t x‖ ≤ F x ∧ ‖Y t x‖ ≤ F x := by
  have hall : ∀ᵐ x ∂ρ₀, (X 0 x = x ∧ Y 0 x = x) ∧
      (ContinuousOn (fun t ↦ X t x) (Set.Icc 0 1) ∧ ContinuousOn (fun t ↦ Y t x) (Set.Icc 0 1)) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s ↦ X s x) (trueInteractionVelocity b f πCond t (X t x)) t ∧
        HasDerivAt (fun s ↦ Y s x) (meanFieldVelocity b f (fun s ↦ ρ₀.map (Y s)) t (Y t x)) t) ∧
      (∀ t ∈ Set.Ioc (0 : ℝ) 1,
        TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (πCond t (X t x)) ≤ ENNReal.ofReal M) := by
    filter_upwards [h0, hcont, hODE, hM] with x hx0 hxc hxo hxm using ⟨hx0, hxc, hxo, hxm⟩
  obtain ⟨x₀, hx₀0, hx₀c, hx₀o, hx₀m⟩ := hall.exists
  obtain ⟨CX, hCX⟩ := isCompact_Icc.exists_bound_of_continuousOn hx₀c.1
  obtain ⟨CY, hCY⟩ := isCompact_Icc.exists_bound_of_continuousOn hx₀c.2
  let C : ℝ := max (max CX CY) 0
  have hCX_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖X t x₀‖ ≤ C := fun t ht ↦
    (hCX t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCY_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Y t x₀‖ ≤ C := fun t ht ↦
    (hCY t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  let F : E → ℝ := fun x ↦
    C + (‖x‖ + ‖x₀‖ + 1 + 2 * L * M) * Real.exp (2 * L)
  have hF_int : Integrable F ρ₀ :=
    (integrable_const C).add
      ((((hρ₀_mom.add (integrable_const ‖x₀‖)).add (integrable_const 1)).add
        (integrable_const (2 * L * M))).mul_const (Real.exp (2 * L)))
  refine ⟨F, hF_int, ?_⟩
  filter_upwards [hall] with x ⟨hx0, hxc, hxo, hxm⟩ t ht
  have hexp_le : Real.exp (2 * L * t) ≤ Real.exp (2 * L) :=
    Real.exp_le_exp.2 (by nlinarith [ht.2])
  have hX_diff : ‖X t x - X t x₀‖ ≤ (‖x - x₀‖ + 1 + 2 * L * M) * Real.exp (2 * L * t) := by
    have hderiv_diff : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun r ↦ X r x - X r x₀)
          (trueInteractionVelocity b f πCond s (X s x) -
            trueInteractionVelocity b f πCond s (X s x₀)) s := fun s hs ↦
      (hxo s hs).1.sub (hx₀o s hs).1
    have hbound_diff : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ‖trueInteractionVelocity b f πCond s (X s x) -
            trueInteractionVelocity b f πCond s (X s x₀)‖ ≤
          2 * L * M + 2 * L * ‖X s x - X s x₀‖ := by
      intro s hs
      have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
      have hs_oc : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
      have hXs_prob : IsProbabilityMeasure (ρ₀.map (X s)) :=
        (Measure.isProbabilityMeasure_map_iff (hmeas s hs_cc).1.aemeasurable).2 inferInstance
      have hW_tri : TauCeti.wassersteinEDist 1 (πCond s (X s x)) (πCond s (X s x₀)) ≤
          ENNReal.ofReal (2 * M) := by
        have h1 : TauCeti.wassersteinEDist 1 (πCond s (X s x)) (ρ₀.map (X s)) ≤
            ENNReal.ofReal M := by
          rw [TauCeti.wassersteinEDist_comm measurable_edist]
          exact hxm s hs_oc
        have h2 : TauCeti.wassersteinEDist 1 (ρ₀.map (X s)) (πCond s (X s x₀)) ≤
            ENNReal.ofReal M := hx₀m s hs_oc
        calc TauCeti.wassersteinEDist 1 (πCond s (X s x)) (πCond s (X s x₀))
            ≤ TauCeti.wassersteinEDist 1 (πCond s (X s x)) (ρ₀.map (X s)) +
                TauCeti.wassersteinEDist 1 (ρ₀.map (X s)) (πCond s (X s x₀)) :=
              TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _
          _ ≤ ENNReal.ofReal M + ENNReal.ofReal M := add_le_add h1 h2
          _ = ENNReal.ofReal (2 * M) := by rw [← ENNReal.ofReal_add hM0 hM0, two_mul]
      have hW_ne : TauCeti.wassersteinEDist 1 (πCond s (X s x)) (πCond s (X s x₀)) ≠ ⊤ :=
        (hW_tri.trans_lt ENNReal.ofReal_lt_top).ne
      have hfi₁ : Integrable (f s (X s x)) (πCond s (X s x)) :=
        integrable_of_lipschitz_of_integrable_norm hL (hf₂ s hs (X s x)) (hπ_mom s hs (X s x))
      have hfi₂ : Integrable (f s (X s x₀)) (πCond s (X s x)) :=
        integrable_of_lipschitz_of_integrable_norm hL (hf₂ s hs (X s x₀)) (hπ_mom s hs (X s x))
      have hpart1 : ‖(∫ y, f s (X s x) y ∂(πCond s (X s x))) -
            ∫ y, f s (X s x₀) y ∂(πCond s (X s x))‖ ≤ L * ‖X s x - X s x₀‖ := by
        rw [← integral_sub hfi₁ hfi₂]
        have h := norm_integral_le_of_norm_le_const (μ := πCond s (X s x))
          (.of_forall fun y ↦ hf₁ s hs (X s x) (X s x₀) y)
        rwa [probReal_univ, mul_one] at h
      have hpart2 : ‖(∫ y, f s (X s x₀) y ∂(πCond s (X s x))) -
            ∫ y, f s (X s x₀) y ∂(πCond s (X s x₀))‖ ≤ 2 * L * M := by
        have hkr := norm_integral_sub_le_wassersteinEDist hL (hf₂ s hs (X s x₀))
          (hπ_mom s hs (X s x)) (hπ_mom s hs (X s x₀)) hW_ne
        have htoReal : (TauCeti.wassersteinEDist 1 (πCond s (X s x)) (πCond s (X s x₀))).toReal ≤
            2 * M := ENNReal.toReal_le_of_le_ofReal (by positivity) hW_tri
        calc ‖(∫ y, f s (X s x₀) y ∂(πCond s (X s x))) -
                ∫ y, f s (X s x₀) y ∂(πCond s (X s x₀))‖
            ≤ L * (TauCeti.wassersteinEDist 1 (πCond s (X s x)) (πCond s (X s x₀))).toReal := hkr
          _ ≤ L * (2 * M) := mul_le_mul_of_nonneg_left htoReal hL
          _ = 2 * L * M := by ring
      let d₁ : E := b s (X s x) - b s (X s x₀)
      let d₂ : E := (∫ y, f s (X s x) y ∂(πCond s (X s x))) -
        ∫ y, f s (X s x₀) y ∂(πCond s (X s x))
      let d₃ : E := (∫ y, f s (X s x₀) y ∂(πCond s (X s x))) -
        ∫ y, f s (X s x₀) y ∂(πCond s (X s x₀))
      have hsplit : trueInteractionVelocity b f πCond s (X s x) -
            trueInteractionVelocity b f πCond s (X s x₀) = d₁ + d₂ + d₃ := by
        simp only [trueInteractionVelocity_def, d₁, d₂, d₃]; abel
      rw [hsplit]
      have htri : ‖d₁ + d₂ + d₃‖ ≤ ‖d₁‖ + ‖d₂‖ + ‖d₃‖ :=
        (norm_add_le (d₁ + d₂) d₃).trans (add_le_add (norm_add_le d₁ d₂) le_rfl)
      linarith [htri, hb s hs (X s x) (X s x₀), hpart1, hpart2]
    have hcurve := norm_curve_le_of_deriv_le (by positivity : 0 ≤ 2 * L * M)
      (by positivity : 0 ≤ 2 * L) (hxc.1.sub hx₀c.1) hderiv_diff hbound_diff t ht
    simpa [hx0.1, hx₀0.1] using hcurve
  have hY_diff : ‖Y t x - Y t x₀‖ ≤ (‖x - x₀‖ + 1 + 0) * Real.exp (2 * L * t) := by
    have hderiv_diff : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun r ↦ Y r x - Y r x₀)
          (meanFieldVelocity b f (fun r ↦ ρ₀.map (Y r)) s (Y s x) -
            meanFieldVelocity b f (fun r ↦ ρ₀.map (Y r)) s (Y s x₀)) s := fun s hs ↦
      (hxo s hs).2.sub (hx₀o s hs).2
    have hbound_diff : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ‖meanFieldVelocity b f (fun r ↦ ρ₀.map (Y r)) s (Y s x) -
            meanFieldVelocity b f (fun r ↦ ρ₀.map (Y r)) s (Y s x₀)‖ ≤
          0 + 2 * L * ‖Y s x - Y s x₀‖ := fun s hs ↦ by
      have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
      have : IsProbabilityMeasure (ρ₀.map (Y s)) :=
        (Measure.isProbabilityMeasure_map_iff (hmeas s hs_cc).2.aemeasurable).2 inferInstance
      simpa using norm_meanFieldVelocity_sub_le_of_lipschitz b f (fun r ↦ ρ₀.map (Y r)) s hL
        (hb s hs) (hf₁ s hs) (hf₂ s hs) (Y s x) (Y s x₀)
    have hcurve := norm_curve_le_of_deriv_le le_rfl (by positivity : 0 ≤ 2 * L)
      (hxc.2.sub hx₀c.2) hderiv_diff hbound_diff t ht
    simpa [hx0.2, hx₀0.2] using hcurve
  have hsub_le : ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
  constructor
  · calc ‖X t x‖ = ‖(X t x - X t x₀) + X t x₀‖ := by abel_nf
      _ ≤ ‖X t x - X t x₀‖ + ‖X t x₀‖ := norm_add_le _ _
      _ ≤ (‖x - x₀‖ + 1 + 2 * L * M) * Real.exp (2 * L * t) + C :=
          add_le_add hX_diff (hCX_le t ht)
      _ ≤ (‖x‖ + ‖x₀‖ + 1 + 2 * L * M) * Real.exp (2 * L) + C := by
          gcongr
      _ = F x := by dsimp only [F]; ring
  · calc ‖Y t x‖ = ‖(Y t x - Y t x₀) + Y t x₀‖ := by abel_nf
      _ ≤ ‖Y t x - Y t x₀‖ + ‖Y t x₀‖ := norm_add_le _ _
      _ ≤ (‖x - x₀‖ + 1 + 0) * Real.exp (2 * L * t) + C :=
          add_le_add hY_diff (hCY_le t ht)
      _ ≤ (‖x‖ + ‖x₀‖ + 1 + 2 * L * M) * Real.exp (2 * L) + C := by
          have h2LM : 0 ≤ 2 * L * M := by positivity
          gcongr
      _ = F x := by dsimp only [F]; ring

/-- Regularized-norm Grönwall estimate on `‖X t x - Y t x‖` along characteristic ODE flows. -/
private lemma norm_sub_flow_le_of_ODE [FiniteDimensional ℝ E] [BorelSpace E]
    (ρ₀ : Measure E) [IsProbabilityMeasure ρ₀] (b : ℝ → E → E) (f : ℝ → E → E → E)
    (πCond : ℝ → E → Measure E) [∀ t x, IsProbabilityMeasure (πCond t x)]
    (X Y : ℝ → E → E) {L M : ℝ} (hL : 0 ≤ L) (hM0 : 0 ≤ M)
    (hmeas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (X t) ∧ Measurable (Y t))
    (hF : ∃ F : E → ℝ, Integrable F ρ₀ ∧
      ∀ᵐ x ∂ρ₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖X t x‖ ≤ F x ∧ ‖Y t x‖ ≤ F x)
    (hπ_mom : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x, Integrable (fun y ↦ ‖y‖) (πCond t x))
    (hb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x₁ x₂, ‖b t x₁ - b t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hf₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x₁ x₂ y, ‖f t x₁ y - f t x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hf₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x y₁ y₂, ‖f t x y₁ - f t x y₂‖ ≤ L * ‖y₁ - y₂‖)
    {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      w t = (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t))).toReal)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : E}
    (hx0 : X 0 x = x ∧ Y 0 x = x)
    (hxcont : ContinuousOn (fun s ↦ X s x) (Set.Icc 0 1) ∧
      ContinuousOn (fun s ↦ Y s x) (Set.Icc 0 1))
    (hxODE : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun r ↦ X r x) (trueInteractionVelocity b f πCond s (X s x)) s ∧
      HasDerivAt (fun r ↦ Y r x) (meanFieldVelocity b f (fun r ↦ ρ₀.map (Y r)) s (Y s x)) s)
    (hxM : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      TauCeti.wassersteinEDist 1 (ρ₀.map (X s)) (πCond s (X s x)) ≤ ENNReal.ofReal M) :
    ‖X t x - Y t x‖ ≤
      Real.exp (2 * L * t) * L * ∫ s in (0 : ℝ)..t, Real.exp (-2 * L * s) * (M + w s) := by
  obtain ⟨F, hF_int, hF_bdd⟩ := hF
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / Real.exp (2 * L * t)
  have hε : 0 < ε := div_pos hδ (Real.exp_pos _)
  let Z : ℝ → ℝ := fun s ↦ Real.sqrt (‖X s x - Y s x‖ ^ 2 + ε ^ 2)
  let D : ℝ → E := fun s ↦
    trueInteractionVelocity b f πCond s (X s x) -
      meanFieldVelocity b f (fun r ↦ ρ₀.map (Y r)) s (Y s x)
  let Z' : ℝ → ℝ := fun s ↦ inner ℝ (X s x - Y s x) (D s) / Z s
  have hZc : ContinuousOn Z (Set.Icc 0 1) :=
    (((hxcont.1.sub hxcont.2).norm.pow 2).add continuousOn_const).sqrt
  have hZ0 : Z 0 ≤ ε := by
    simp only [Z, hx0.1, hx0.2, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, Real.sqrt_sq hε.le, le_rfl]
  have hZd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Z (Z' s) s := by
    intro s hs
    have hd_diff := (hxODE s hs).1.sub (hxODE s hs).2
    have hd_sq := hd_diff.norm_sq.add_const (ε ^ 2)
    have hpos : ‖X s x - Y s x‖ ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hZ_ne : Real.sqrt (‖X s x - Y s x‖ ^ 2 + ε ^ 2) ≠ 0 :=
      (Real.sqrt_pos.2 (by positivity)).ne'
    refine (hd_sq.sqrt hpos).congr_deriv ?_
    dsimp only [Z', Z, D]
    simp only [Pi.sub_apply]
    field_simp [hZ_ne]
  have hZ' : ∀ s ∈ Set.Ioo (0 : ℝ) 1, Z' s ≤ L * M + L * w s + 2 * L * Z s := by
    intro s hs
    have hs_cc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
    have hZ_pos : 0 < Z s := Real.sqrt_pos.2 (by positivity)
    have hnorm_le_Z : ‖X s x - Y s x‖ ≤ Z s := by
      rw [← Real.sqrt_sq (norm_nonneg (X s x - Y s x))]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
    have hZ'_le : Z' s ≤ ‖D s‖ := by
      have hcs : inner ℝ (X s x - Y s x) (D s) ≤ ‖X s x - Y s x‖ * ‖D s‖ :=
        real_inner_le_norm _ _
      calc Z' s = inner ℝ (X s x - Y s x) (D s) / Z s := rfl
        _ ≤ (‖X s x - Y s x‖ * ‖D s‖) / Z s := div_le_div_of_nonneg_right hcs hZ_pos.le
        _ ≤ (Z s * ‖D s‖) / Z s :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm_le_Z (norm_nonneg _))
              hZ_pos.le
        _ = ‖D s‖ := mul_div_cancel_left₀ _ hZ_pos.ne'
    have hXs_prob : IsProbabilityMeasure (ρ₀.map (X s)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas s hs_cc).1.aemeasurable).2 inferInstance
    have hYs_prob : IsProbabilityMeasure (ρ₀.map (Y s)) :=
      (Measure.isProbabilityMeasure_map_iff (hmeas s hs_cc).2.aemeasurable).2 inferInstance
    have hXs_norm : Integrable (fun y ↦ ‖y‖) (ρ₀.map (X s)) :=
      integrable_norm_map_of_ae_bound hF_int (hmeas s hs_cc).1
        (hF_bdd.mono fun _ h ↦ (h s hs_cc).1)
    have hYs_norm : Integrable (fun y ↦ ‖y‖) (ρ₀.map (Y s)) :=
      integrable_norm_map_of_ae_bound hF_int (hmeas s hs_cc).2
        (hF_bdd.mono fun _ h ↦ (h s hs_cc).2)
    have hM_s : TauCeti.wassersteinEDist 1 (ρ₀.map (X s)) (πCond s (X s x)) ≤
        ENNReal.ofReal M := hxM s ⟨hs.1, hs.2.le⟩
    have hCond_ne : TauCeti.wassersteinEDist 1 (ρ₀.map (X s)) (πCond s (X s x)) ≠ ⊤ :=
      (hM_s.trans_lt ENNReal.ofReal_lt_top).ne
    have hFlow_ne : TauCeti.wassersteinEDist 1 (ρ₀.map (X s)) (ρ₀.map (Y s)) ≠ ⊤ :=
      wassersteinEDist_one_map_ne_top_ae hF_int (hmeas s hs_cc).1 (hmeas s hs_cc).2
        (hF_bdd.mono fun _ h ↦ (h s hs_cc).1) (hF_bdd.mono fun _ h ↦ (h s hs_cc).2)
    have hCond_int :
        ‖(∫ y, f s (X s x) y ∂(πCond s (X s x))) - ∫ y, f s (X s x) y ∂(ρ₀.map (X s))‖ ≤
          L * (TauCeti.wassersteinEDist 1 (ρ₀.map (X s)) (πCond s (X s x))).toReal := by
      rw [norm_sub_rev]
      exact norm_integral_sub_le_wassersteinEDist hL (hf₂ s hs (X s x))
        hXs_norm (hπ_mom s hs (X s x)) hCond_ne
    have hFlow_int :
        ‖(∫ y, f s (X s x) y ∂(ρ₀.map (X s))) - ∫ y, f s (X s x) y ∂(ρ₀.map (Y s))‖ ≤
          L * w s := by
      rw [hw_eq s hs_cc]
      exact norm_integral_sub_le_wassersteinEDist hL (hf₂ s hs (X s x))
        hXs_norm hYs_norm hFlow_ne
    have hDisc : ‖velocityDiscrepancy f πCond (fun r ↦ ρ₀.map (Y r)) s (X s x)‖ ≤
        L * M + L * w s :=
      norm_velocityDiscrepancy_le f πCond (fun r ↦ ρ₀.map (X r)) (fun r ↦ ρ₀.map (Y r))
        (w1Cond := fun r z ↦ (TauCeti.wassersteinEDist 1 (ρ₀.map (X r)) (πCond r z)).toReal)
        (w1Flow := w) s (X s x) hL (ENNReal.toReal_le_of_le_ofReal hM0 hM_s)
        hCond_int hFlow_int
    have hf_Xs_int : Integrable (f s (X s x)) (ρ₀.map (Y s)) :=
      integrable_of_lipschitz_of_integrable_norm hL (hf₂ s hs (X s x)) hYs_norm
    have hf_Ys_int : Integrable (f s (Y s x)) (ρ₀.map (Y s)) :=
      integrable_of_lipschitz_of_integrable_norm hL (hf₂ s hs (Y s x)) hYs_norm
    have hMF_lip : ‖meanFieldVelocity b f (fun r ↦ ρ₀.map (Y r)) s (X s x) -
          meanFieldVelocity b f (fun r ↦ ρ₀.map (Y r)) s (Y s x)‖ ≤
        2 * L * ‖X s x - Y s x‖ :=
      norm_meanFieldVelocity_sub_le b f (fun r ↦ ρ₀.map (Y r)) s (hb s hs) (hf₁ s hs)
        (X s x) (Y s x) hf_Xs_int hf_Ys_int
    have hD_split : ‖D s‖ ≤
        ‖velocityDiscrepancy f πCond (fun r ↦ ρ₀.map (Y r)) s (X s x)‖ +
          ‖meanFieldVelocity b f (fun r ↦ ρ₀.map (Y r)) s (X s x) -
            meanFieldVelocity b f (fun r ↦ ρ₀.map (Y r)) s (Y s x)‖ := by
      rw [← trueInteractionVelocity_sub_meanFieldVelocity b f πCond (fun r ↦ ρ₀.map (Y r)) s
        (X s x)]
      exact norm_sub_le_norm_sub_add_norm_sub _
        (meanFieldVelocity b f (fun r ↦ ρ₀.map (Y r)) s (X s x)) _
    have h2LZ : 2 * L * ‖X s x - Y s x‖ ≤ 2 * L * Z s :=
      mul_le_mul_of_nonneg_left hnorm_le_Z (by positivity)
    linarith [hZ'_le, hD_split, hDisc, hMF_lip, h2LZ]
  have hgron := gronwall_trajectory_bound_of_deriv_le hw_cont hZc hZ0 hZd hZ' t ht
  have hnorm_le_Z : ‖X t x - Y t x‖ ≤ Z t := by
    rw [← Real.sqrt_sq (norm_nonneg (X t x - Y t x))]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have hε_cancel : ε * Real.exp (2 * L * t) = δ := div_mul_cancel₀ δ (Real.exp_pos _).ne'
  linarith [hnorm_le_Z, hgron, hε_cancel]

/-- **Explicit Mean-Field Wasserstein-1 Error Bound from Characteristic ODE Flows**:
under `L`-Lipschitz (`0 ≤ L`) drift and interaction fields `(b, f)`, finite first moment of `ρ₀`,
and uniform conditional discrepancy `M` along `ρ₀`-a.e. characteristic trajectories, the true
pushforward flow `(X t)_# ρ₀` and mean-field pushforward flow `(Y t)_# ρ₀` satisfy
$\mathcal{W}_1(\rho_t, \hat{\rho}_t) \le \frac{e^{3Lt} - 1}{3} M$ for all $t \in [0, 1]$. -/
theorem meanField_w1_error_bound_explicit_of_flows [FiniteDimensional ℝ E] [BorelSpace E]
    (ρ₀ : Measure E) [IsProbabilityMeasure ρ₀] (b : ℝ → E → E) (f : ℝ → E → E → E)
    (πCond : ℝ → E → Measure E) [∀ t x, IsProbabilityMeasure (πCond t x)]
    (X Y : ℝ → E → E) {L M : ℝ} (hL : 0 ≤ L) (hM0 : 0 ≤ M)
    (hρ₀_mom : Integrable (fun x ↦ ‖x‖) ρ₀)
    (h0 : ∀ᵐ x ∂ρ₀, X 0 x = x ∧ Y 0 x = x)
    (hcont : ∀ᵐ x ∂ρ₀, ContinuousOn (fun t ↦ X t x) (Set.Icc 0 1) ∧
      ContinuousOn (fun t ↦ Y t x) (Set.Icc 0 1))
    (hmeas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (X t) ∧ Measurable (Y t))
    (hODE : ∀ᵐ x ∂ρ₀, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ X s x) (trueInteractionVelocity b f πCond t (X t x)) t ∧
      HasDerivAt (fun s ↦ Y s x) (meanFieldVelocity b f (fun s ↦ ρ₀.map (Y s)) t (Y t x)) t)
    (hπ_mom : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x, Integrable (fun y ↦ ‖y‖) (πCond t x))
    (hb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x₁ x₂, ‖b t x₁ - b t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hf₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x₁ x₂ y, ‖f t x₁ y - f t x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hf₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x y₁ y₂, ‖f t x y₁ - f t x y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hM : ∀ᵐ x ∂ρ₀, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (πCond t (X t x)) ≤ ENNReal.ofReal M) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t)) ≤
        ENNReal.ofReal ((Real.exp (3 * L * t) - 1) / 3 * M) := by
  have hF := exists_integrable_envelope_of_ODE ρ₀ b f πCond X Y hL hM0 hρ₀_mom h0 hcont hmeas
    hODE hπ_mom hb hf₁ hf₂ hM
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, clamp t = t := fun t ht ↦ by
    simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let w : ℝ → ℝ := fun t ↦
    (TauCeti.wassersteinEDist 1 (ρ₀.map (X (clamp t))) (ρ₀.map (Y (clamp t)))).toReal
  have hw_on : ContinuousOn
      (fun t ↦ (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t))).toReal)
      (Set.Icc 0 1) :=
    continuousOn_wassersteinEDist_toReal_flows_ae ρ₀ hcont hmeas hF
  have hw_cont : Continuous w := hw_on.comp_continuous hclamp_cont hclamp_mem
  have hw_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      w t = (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t))).toReal := fun t ht ↦ by
    simp only [w, hclamp_eq t ht]
  have hw_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      w t ≤ (Real.exp (2 * L * t) - 1) / 2 * M +
        Real.exp (2 * L * t) * L * weightedW1Integral L w t := by
    intro t ht
    let B : ℝ := (Real.exp (2 * L * t) - 1) / 2 * M +
      Real.exp (2 * L * t) * L * weightedW1Integral L w t
    have hpt : ∀ᵐ x ∂ρ₀, ‖X t x - Y t x‖ ≤ B := by
      filter_upwards [h0, hcont, hODE, hM] with x hx0 hxc hxo hxm
      have h1 := norm_sub_flow_le_of_ODE ρ₀ b f πCond X Y hL hM0 hmeas hF hπ_mom
        hb hf₁ hf₂ hw_cont hw_eq ht hx0 hxc hxo hxm
      rcases hL.eq_or_lt with rfl | hLpos
      · simpa [B] using h1
      · rwa [gronwall_trajectory_integral_split hLpos.ne' hw_cont t] at h1
    have hB0 : 0 ≤ B := by
      obtain ⟨x, hx⟩ := hpt.exists
      exact (norm_nonneg (X t x - Y t x)).trans hx
    have hW_le : TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t)) ≤
        ENNReal.ofReal B := by
      refine (wassersteinEDist_one_flow_le_lintegral ρ₀ (hmeas t ht).1 (hmeas t ht).2).trans ?_
      calc ∫⁻ x, ENNReal.ofReal ‖X t x - Y t x‖ ∂ρ₀
          ≤ ∫⁻ _, ENNReal.ofReal B ∂ρ₀ :=
            lintegral_mono_ae (hpt.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)
        _ = ENNReal.ofReal B := by simp [measure_univ]
    rw [hw_eq t ht]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hW_le
  intro t ht
  obtain ⟨F_env, hF_int, hF_bdd⟩ := hF
  have hne : TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t)) ≠ ⊤ :=
    wassersteinEDist_one_map_ne_top_ae hF_int (hmeas t ht).1 (hmeas t ht).2
      (hF_bdd.mono fun _ h ↦ (h t ht).1) (hF_bdd.mono fun _ h ↦ (h t ht).2)
  have h_real : (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t))).toReal ≤
      (Real.exp (3 * L * t) - 1) / 3 * M := by
    rw [← hw_eq t ht]
    exact meanField_w1_error_bound_explicit hL hw_cont hw_bound ht
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal h_real

/-- **Mean-Field Wasserstein-1 Error Bound**: under `L`-Lipschitz (`0 ≤ L`) drift and interaction
fields `(b, f)`, finite first moment of `ρ₀`, and uniform conditional discrepancy `M` along
`ρ₀`-a.e. trajectories, for every $0 < t \le 1$, there exists $C_t > 0$ such that
$\mathcal{W}_1(\rho_t, \hat{\rho}_t) \ne \top$ and
$\mathcal{W}_1(\rho_t, \hat{\rho}_t).\mathrm{toReal} \le C_t M$. -/
theorem meanField_w1_error_bound [FiniteDimensional ℝ E] [BorelSpace E]
    (ρ₀ : Measure E) [IsProbabilityMeasure ρ₀] (b : ℝ → E → E) (f : ℝ → E → E → E)
    (πCond : ℝ → E → Measure E) [∀ t x, IsProbabilityMeasure (πCond t x)]
    (X Y : ℝ → E → E) {L M : ℝ} (hL : 0 ≤ L) (hM0 : 0 ≤ M)
    (hρ₀_mom : Integrable (fun x ↦ ‖x‖) ρ₀)
    (h0 : ∀ᵐ x ∂ρ₀, X 0 x = x ∧ Y 0 x = x)
    (hcont : ∀ᵐ x ∂ρ₀, ContinuousOn (fun t ↦ X t x) (Set.Icc 0 1) ∧
      ContinuousOn (fun t ↦ Y t x) (Set.Icc 0 1))
    (hmeas : ∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (X t) ∧ Measurable (Y t))
    (hODE : ∀ᵐ x ∂ρ₀, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ X s x) (trueInteractionVelocity b f πCond t (X t x)) t ∧
      HasDerivAt (fun s ↦ Y s x) (meanFieldVelocity b f (fun s ↦ ρ₀.map (Y s)) t (Y t x)) t)
    (hπ_mom : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x, Integrable (fun y ↦ ‖y‖) (πCond t x))
    (hb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x₁ x₂, ‖b t x₁ - b t x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hf₁ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x₁ x₂ y, ‖f t x₁ y - f t x₂ y‖ ≤ L * ‖x₁ - x₂‖)
    (hf₂ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x y₁ y₂, ‖f t x y₁ - f t x y₂‖ ≤ L * ‖y₁ - y₂‖)
    (hM : ∀ᵐ x ∂ρ₀, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (πCond t (X t x)) ≤ ENNReal.ofReal M) :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ C_t > 0,
      TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t)) ≠ ⊤ ∧
      (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t))).toReal ≤ C_t * M := by
  intro t ht
  have ht_cc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hbound := meanField_w1_error_bound_explicit_of_flows ρ₀ b f πCond X Y hL hM0 hρ₀_mom h0
    hcont hmeas hODE hπ_mom hb hf₁ hf₂ hM t ht_cc
  have hne : TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t)) ≠ ⊤ :=
    (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  rcases hL.eq_or_lt with rfl | hLpos
  · simp only [mul_zero, zero_mul, Real.exp_zero, sub_self, zero_div] at hbound
    refine ⟨1, zero_lt_one, hne, ?_⟩
    have h0' : (TauCeti.wassersteinEDist 1 (ρ₀.map (X t)) (ρ₀.map (Y t))).toReal ≤ 0 :=
      ENNReal.toReal_le_of_le_ofReal le_rfl hbound
    linarith
  · have h3Lt : 0 < 3 * L * t := by linarith [mul_pos hLpos ht.1]
    have hCpos : 0 < (Real.exp (3 * L * t) - 1) / 3 := by
      linarith [Real.one_lt_exp_iff.2 h3Lt]
    have hnonneg : 0 ≤ (Real.exp (3 * L * t) - 1) / 3 * M := mul_nonneg hCpos.le hM0
    exact ⟨(Real.exp (3 * L * t) - 1) / 3, hCpos, hne,
      ENNReal.toReal_le_of_le_ofReal hnonneg hbound⟩

end MeanFieldFlowTheorem

/-! ### Intended-Domain Non-Vacuity Instantiation -/

section NonVacuityWitness

/-- Symmetric two-point initial probability measure $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$ on
`ℝ`. -/
def twoPointHalfMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

instance instIsProbabilityMeasureTwoPointHalfMeasure :
    IsProbabilityMeasure twoPointHalfMeasure := by
  constructor
  rw [twoPointHalfMeasure, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private lemma integral_twoPointHalfMeasure (g : ℝ → ℝ) :
    ∫ y, g y ∂twoPointHalfMeasure = (1 / 2 : ℝ) * g 0 + (1 / 2 : ℝ) * g 1 := by
  have hi0 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hi1 : Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [twoPointHalfMeasure, integral_add_measure hi0 hi1, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp

private lemma wassersteinEDist_one_twoPoint_dirac (x : ℝ) (hx : x = 0 ∨ x = 1) :
    TauCeti.wassersteinEDist 1 twoPointHalfMeasure (Measure.dirac x) ≤
      ENNReal.ofReal (1 / 2 : ℝ) := by
  have hcoupl : TauCeti.IsCoupling (twoPointHalfMeasure.prod (Measure.dirac x))
      twoPointHalfMeasure (Measure.dirac x) :=
    TauCeti.isCoupling_prod twoPointHalfMeasure (Measure.dirac x)
  have hle := TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist
    one_ne_zero ENNReal.one_ne_top hcoupl
  simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hle
  refine hle.trans_eq ?_
  rw [lintegral_prod _ measurable_edist.aemeasurable]
  simp only [lintegral_dirac, twoPointHalfMeasure, lintegral_add_measure, lintegral_smul_measure]
  rcases hx with rfl | rfl
  · simp [edist_dist]
  · simp [edist_dist]

private lemma wassersteinEDist_one_twoPoint_shift {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 1 twoPointHalfMeasure
        (twoPointHalfMeasure.map (fun x : ℝ ↦ x + t / 2)) =
      ENNReal.ofReal (t / 2) := by
  let ρ₁ := twoPointHalfMeasure.map (fun x : ℝ ↦ x + t / 2)
  have hmeas : Measurable (fun x : ℝ ↦ x + t / 2) := measurable_id.add_const _
  have : IsProbabilityMeasure ρ₁ :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have hlint : ∫⁻ x : ℝ, ENNReal.ofReal ‖id x - (x + t / 2)‖ ∂twoPointHalfMeasure =
      ENNReal.ofReal (t / 2) := by
    have hpt (x : ℝ) : ENNReal.ofReal ‖id x - (x + t / 2)‖ = ENNReal.ofReal (t / 2) := by
      have hsub : id x - (x + t / 2) = -(t / 2) := by simp only [id_eq]; ring
      have hnn : 0 ≤ t / 2 := div_nonneg ht zero_le_two
      rw [hsub, norm_neg, Real.norm_of_nonneg hnn]
    simp_rw [hpt]
    simp [measure_univ]
  apply le_antisymm
  · have hle := wassersteinEDist_one_flow_le_lintegral twoPointHalfMeasure
      (X := fun _ ↦ id) (Y := fun _ x ↦ x + t / 2) (t := 0) measurable_id hmeas
    rwa [Measure.map_id, hlint] at hle
  · have hne : TauCeti.wassersteinEDist 1 twoPointHalfMeasure ρ₁ ≠ ⊤ := by
      have hle := wassersteinEDist_one_flow_le_lintegral twoPointHalfMeasure
        (X := fun _ ↦ id) (Y := fun _ x ↦ x + t / 2) (t := 0) measurable_id hmeas
      rw [Measure.map_id, hlint] at hle
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have hnorm0 : Integrable (fun y : ℝ ↦ ‖y‖) twoPointHalfMeasure := by
      refine (integrable_dirac (by simp)).smul_measure (by simp) |>.add_measure ?_
      exact (integrable_dirac (by simp)).smul_measure (by simp)
    have hnorm1 : Integrable (fun y : ℝ ↦ ‖y‖) ρ₁ := by
      refine (integrable_map_measure continuous_norm.aestronglyMeasurable hmeas.aemeasurable).2 ?_
      exact (hnorm0.add (integrable_const (t / 2))).mono'
        (continuous_norm.comp (continuous_id.add continuous_const)).aestronglyMeasurable
        (.of_forall fun x ↦ by
          dsimp only [Function.comp_apply, Pi.add_apply]
          have hnn : 0 ≤ t / 2 := div_nonneg ht zero_le_two
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_add_le x (t / 2)).trans (by rw [Real.norm_of_nonneg hnn]))
    have hkr := norm_integral_sub_le_wassersteinEDist (E := ℝ) (μ := twoPointHalfMeasure) (ν := ρ₁)
      (g := id) (L := 1) zero_le_one (fun y₁ y₂ ↦ by simp) hnorm0 hnorm1 hne
    have hint0 : ∫ y : ℝ, y ∂twoPointHalfMeasure = 1 / 2 := by
      rw [integral_twoPointHalfMeasure]; ring
    have hint1 : ∫ y : ℝ, y ∂ρ₁ = 1 / 2 + t / 2 := by
      change ∫ y : ℝ, id y ∂(twoPointHalfMeasure.map (fun x : ℝ ↦ x + t / 2)) = 1 / 2 + t / 2
      rw [integral_map hmeas.aemeasurable continuous_id.aestronglyMeasurable,
        integral_twoPointHalfMeasure]
      simp only [id_eq]
      ring
    simp only [id_eq, one_mul, hint0, hint1] at hkr
    have hsub : ‖(1 / 2 : ℝ) - (1 / 2 + t / 2)‖ = t / 2 := by
      have hnn : 0 ≤ t / 2 := div_nonneg ht zero_le_two
      rw [show (1 / 2 : ℝ) - (1 / 2 + t / 2) = -(t / 2) by ring, norm_neg,
        Real.norm_of_nonneg hnn]
    rw [hsub] at hkr
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal hkr

/-- **Intended-Domain Non-Vacuity Witness for the Mean-Field Error Bound**: on `E = ℝ` with
non-Dirac initial distribution $\rho_0 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$, nonzero
$1$-Lipschitz interaction $f(x, y) = |x - y|$, conditional kernel $\pi_t(\cdot \mid x) = \delta_x$
(giving exact discrepancy $M = 1/2 > 0$), true flow $X_t(x) = x$, and mean-field flow
$Y_t(x) = x + t / 2$, every hypothesis of `meanField_w1_error_bound_explicit_of_flows` and
`meanField_w1_error_bound` holds jointly, and for every $t \in (0, 1]$ the Wasserstein-1 error is
strictly positive:
$0 < \mathcal{W}_1(\rho_t, \hat{\rho}_t) = \mathrm{ofReal}(t / 2) \le
\mathrm{ofReal}(\frac{e^{3t} - 1}{3} \cdot \frac{1}{2})$. -/
theorem meanField_w1_error_bound_twoPoint_witness :
    let b : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let f : ℝ → ℝ → ℝ → ℝ := fun _ x y ↦ |x - y|
    let πCond : ℝ → ℝ → Measure ℝ := fun _ x ↦ Measure.dirac x
    let X : ℝ → ℝ → ℝ := fun _ x ↦ x
    let Y : ℝ → ℝ → ℝ := fun t x ↦ x + t / 2
    (∀ᵐ x ∂twoPointHalfMeasure, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun r ↦ X r x) (trueInteractionVelocity b f πCond s (X s x)) s ∧
      HasDerivAt (fun r ↦ Y r x)
        (meanFieldVelocity b f (fun r ↦ twoPointHalfMeasure.map (Y r)) s (Y s x)) s) ∧
    (∀ᵐ x ∂twoPointHalfMeasure, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      TauCeti.wassersteinEDist 1 (twoPointHalfMeasure.map (X s)) (πCond s (X s x)) ≤
        ENNReal.ofReal (1 / 2 : ℝ)) ∧
    ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      0 < TauCeti.wassersteinEDist 1 (twoPointHalfMeasure.map (X t))
          (twoPointHalfMeasure.map (Y t)) ∧
      TauCeti.wassersteinEDist 1 (twoPointHalfMeasure.map (X t))
          (twoPointHalfMeasure.map (Y t)) = ENNReal.ofReal (t / 2) ∧
      TauCeti.wassersteinEDist 1 (twoPointHalfMeasure.map (X t))
          (twoPointHalfMeasure.map (Y t)) ≤
        ENNReal.ofReal ((Real.exp (3 * 1 * t) - 1) / 3 * (1 / 2)) := by
  intro b f πCond X Y
  have hsupp : ∀ᵐ x ∂twoPointHalfMeasure, x = 0 ∨ x = 1 := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬ (x = 0 ∨ x = 1)} ⊆ ({0, 1} : Set ℝ)ᶜ := fun x hx hmem ↦ hx hmem
    refine measure_mono_null hset ?_
    simp [twoPointHalfMeasure, Measure.dirac_apply']
  have hρ₀_mom : Integrable (fun x : ℝ ↦ ‖x‖) twoPointHalfMeasure :=
    ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  have h0 : ∀ᵐ x ∂twoPointHalfMeasure, X 0 x = x ∧ Y 0 x = x :=
    .of_forall fun x ↦ by simp [X, Y]
  have hcont : ∀ᵐ x ∂twoPointHalfMeasure,
      ContinuousOn (fun s ↦ X s x) (Set.Icc 0 1) ∧ ContinuousOn (fun s ↦ Y s x) (Set.Icc 0 1) :=
    .of_forall fun x ↦
      ⟨continuousOn_const, (continuous_const.add (continuous_id.div_const 2)).continuousOn⟩
  have hmeas : ∀ s ∈ Set.Icc (0 : ℝ) 1, Measurable (X s) ∧ Measurable (Y s) := fun s _ ↦
    ⟨measurable_id, measurable_id.add_const _⟩
  have hODE : ∀ᵐ x ∂twoPointHalfMeasure, ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun r ↦ X r x) (trueInteractionVelocity b f πCond s (X s x)) s ∧
      HasDerivAt (fun r ↦ Y r x)
        (meanFieldVelocity b f (fun r ↦ twoPointHalfMeasure.map (Y r)) s (Y s x)) s := by
    filter_upwards [hsupp] with x hx s _
    constructor
    · have htv : trueInteractionVelocity b f πCond s (X s x) = 0 := by
        simp [trueInteractionVelocity_def, b, f, πCond, X]
      rw [htv]
      exact hasDerivAt_const s x
    · have hmv :
          meanFieldVelocity b f (fun r ↦ twoPointHalfMeasure.map (Y r)) s (Y s x) = 1 / 2 := by
        rw [meanFieldVelocity_def]
        dsimp only [b, f, Y]
        have hg_cont : Continuous fun y : ℝ ↦ |x + s / 2 - y| :=
          (continuous_const.sub continuous_id).abs
        have hYs_meas : Measurable (fun z : ℝ ↦ z + s / 2) := measurable_id.add_const _
        rw [zero_add, integral_map hYs_meas.aemeasurable hg_cont.aestronglyMeasurable,
          integral_twoPointHalfMeasure]
        rcases hx with rfl | rfl
        · norm_num
        · norm_num
      rw [hmv]
      exact ((hasDerivAt_const s x).add ((hasDerivAt_id s).div_const 2)).congr_deriv (by norm_num)
  have hπ_mom : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x, Integrable (fun y : ℝ ↦ ‖y‖) (πCond s x) :=
    fun _ _ x ↦ integrable_dirac (by simp)
  have hb : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x₁ x₂ : ℝ, ‖b s x₁ - b s x₂‖ ≤ 1 * ‖x₁ - x₂‖ :=
    fun _ _ x₁ x₂ ↦ by simp [b]
  have hf₁ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x₁ x₂ y : ℝ, ‖f s x₁ y - f s x₂ y‖ ≤ 1 * ‖x₁ - x₂‖ :=
    fun _ _ x₁ x₂ y ↦ by
      simp only [f, one_mul, Real.norm_eq_abs]
      simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x₁ - y) (x₂ - y)
  have hf₂ : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ x y₁ y₂ : ℝ, ‖f s x y₁ - f s x y₂‖ ≤ 1 * ‖y₁ - y₂‖ :=
    fun _ _ x y₁ y₂ ↦ by
      simp only [f, one_mul, Real.norm_eq_abs]
      have h := abs_abs_sub_abs_le_abs_sub (x - y₁) (x - y₂)
      simpa [sub_sub_sub_cancel_left, abs_sub_comm] using h
  have hM : ∀ᵐ x ∂twoPointHalfMeasure, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      TauCeti.wassersteinEDist 1 (twoPointHalfMeasure.map (X s)) (πCond s (X s x)) ≤
        ENNReal.ofReal (1 / 2 : ℝ) := by
    filter_upwards [hsupp] with x hx s _
    have hmap : twoPointHalfMeasure.map (X s) = twoPointHalfMeasure := Measure.map_id
    rw [hmap]
    exact wassersteinEDist_one_twoPoint_dirac x hx
  refine ⟨hODE, hM, fun t ht ↦ ?_⟩
  have hbound := meanField_w1_error_bound_explicit_of_flows twoPointHalfMeasure b f πCond X Y
    (L := 1) (M := 1 / 2) zero_le_one (by norm_num) hρ₀_mom h0 hcont hmeas hODE hπ_mom hb hf₁ hf₂
    hM t ⟨ht.1.le, ht.2⟩
  have heq : TauCeti.wassersteinEDist 1 (twoPointHalfMeasure.map (X t))
      (twoPointHalfMeasure.map (Y t)) = ENNReal.ofReal (t / 2) := by
    have hmap : twoPointHalfMeasure.map (X t) = twoPointHalfMeasure := Measure.map_id
    rw [hmap]
    exact wassersteinEDist_one_twoPoint_shift ht.1.le
  refine ⟨?_, heq, hbound⟩
  rw [heq]
  exact ENNReal.ofReal_pos.2 (half_pos ht.1)

end NonVacuityWitness

end Papers.arxiv_2609_20008
