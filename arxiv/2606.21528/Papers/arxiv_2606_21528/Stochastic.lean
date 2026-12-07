module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motahareh Sohrabi, Jianxin You, Simon
   Lacoste-Julien, Eduard Gorbunov, Gauthier Gidel, "Accelerated and Stable Convergence with
   Anchored Generalized Optimistic Method", arXiv:2606.21528v2, https://arxiv.org/abs/2606.21528.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_21528.SimplifiedDeterministic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Single-Query GOMA under State-Dependent Noise ($\kappa \ge 1$)

Formalization of Section 5.2 and Appendix B.1, B.3, and B.4 from Sohrabi, You, Lacoste-Julien,
Gorbunov, and Gidel (`arXiv:2606.21528v2`):

- Unbiasedness and state-dependent second-moment oracle assumption (`ass:bounded_v`), together with
  the variance decomposition, boundedness of `‖G(x)‖^2` when `\kappa < 1`, and monotonicity in
  `\kappa` (`\kappa \ge 1` without loss of generality).
- Natural filtration `\mathcal{F}_k = \sigma(\xi_0, \dots, \xi_{k-1})` and conditional expectation
  disintegration against independent oracle noise `\xi_k`.
- Stochastic stability bound (`lem:stoch-stability`, `eq:lemB_precise`):
  $$\mathbb{E}\|x_N - \bar{x}_N\|^2 \le \frac{1}{\sqrt{N + 1}}
    \left(\frac{4\sigma^2}{L^2 \kappa} + 752\,\kappa\,\|x_0 - x^\star\|^2\right).$$
- Last-iterate convergence rate (`thm:last_iter_stoch_rho0`):
  $$\mathbb{E}\|G(x_N)\|^2 \le \frac{1570\,L^2 \kappa\,\|x_0 - x^\star\|^2}{\sqrt{N + 1}}
    + \frac{8\,\sigma^2}{\kappa\sqrt{N + 1}}.$$

## Main declarations

- `Papers.arxiv_2606_21528.IsStochasticOracle`: unbiasedness and state-dependent second-moment
  bound (`\mathbb{E}_\xi[\|\widehat{G}(x, \xi)\|^2] \le \sigma^2 + \kappa \|G(x)\|^2`).
- `Papers.arxiv_2606_21528.stochasticOracle_variance_decomp`,
  `Papers.arxiv_2606_21528.stochasticOracle_norm_sq_le_of_lt_one`,
  `Papers.arxiv_2606_21528.stochasticOracle_mono_kappa`: consequences of the oracle second-moment
  bound (variance decomposition, residual bound for `\kappa < 1`, reduction to `\kappa \ge 1`).
- `Papers.arxiv_2606_21528.stochasticGomaX`, `Papers.arxiv_2606_21528.stochasticGomaY`,
  `Papers.arxiv_2606_21528.stochasticFiltration`: single-query stochastic GOMA iterates
  (`eq:sto_updates`) and natural noise filtration.
- `Papers.arxiv_2606_21528.stochasticGoma_stability_bound`: `\mathcal{O}(1/\sqrt{N+1})`
  mean-square deviation bound between stochastic iterates and the deterministic reference
  trajectory (`lem:stoch-stability`).
- `Papers.arxiv_2606_21528.stochasticGoma_last_iterate_bound`,
  `Papers.arxiv_2606_21528.stochasticGoma_last_iterate_bound_of_pos`: `\mathcal{O}(1/\sqrt{N+1})`
  last-iterate convergence bound on `\mathbb{E}\|G(x_N)\|^2` for `\kappa \ge 1` and general
  `\kappa_0 > 0` (`thm:last_iter_stoch_rho0`, Section 5.2 Footnote 1).

## Source correspondence

Anchored to the compiled LaTeX source of `arXiv:2606.21528v2`:

- Assumption 1 and Section 5.2 footnote (`\kappa \ge 1` without loss of
  generality).
- Stochastic updates and reference trajectory.
- Lemma 4 (`\label{lem:stoch-stability}`, Appendix B.3
  `\label{appx:lem_stoch_stability}`).
- Theorem 3 (`\label{thm:last_iter_stoch_rho0}`, Appendix B.1 `\label{appx:stoch_setup}`,
  Appendix B.4 `\label{appx:last_iter_stoch_rho0}`).

## Formalization Notes

None in Section 5.2 or Appendix B.1–B.4.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2606_21528

/-! ### Stochastic Oracle Assumption and Variance Decomposition -/

section StochasticOracle

variable {Ξ E : Type*} [MeasurableSpace Ξ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- Unbiased stochastic oracle predicate with state-dependent second-moment bound:
`GHat : E → Ξ → E` is an unbiased stochastic oracle for `G : E → E` under noise distribution `ν`
with second moment bounded by `\sigma^2 + \kappa ‖G(x)‖^2`, `\sigma \ge 0`, and `\kappa > 0`. -/
def IsStochasticOracle (ν : Measure Ξ) (G : E → E) (GHat : E → Ξ → E) (σ κ : ℝ) : Prop :=
  0 ≤ σ ∧ 0 < κ ∧ Measurable (Function.uncurry GHat) ∧
    (∀ x : E, Integrable (fun ζ ↦ ‖GHat x ζ‖ ^ 2) ν) ∧
    (∀ x : E, ∫ ζ, GHat x ζ ∂ν = G x) ∧
    (∀ x : E, ∫ ζ, ‖GHat x ζ‖ ^ 2 ∂ν ≤ σ ^ 2 + κ * ‖G x‖ ^ 2)

/-- Definitional unfolding of `IsStochasticOracle`. -/
theorem isStochasticOracle_def (ν : Measure Ξ) (G : E → E) (GHat : E → Ξ → E) (σ κ : ℝ) :
    IsStochasticOracle ν G GHat σ κ =
      (0 ≤ σ ∧ 0 < κ ∧ Measurable (Function.uncurry GHat) ∧
        (∀ x : E, Integrable (fun ζ ↦ ‖GHat x ζ‖ ^ 2) ν) ∧
        (∀ x : E, ∫ ζ, GHat x ζ ∂ν = G x) ∧
        (∀ x : E, ∫ ζ, ‖GHat x ζ‖ ^ 2 ∂ν ≤ σ ^ 2 + κ * ‖G x‖ ^ 2)) :=
  rfl

/-- Logical equivalence unfolding `IsStochasticOracle`. -/
theorem isStochasticOracle_iff {ν : Measure Ξ} {G : E → E} {GHat : E → Ξ → E} {σ κ : ℝ} :
    IsStochasticOracle ν G GHat σ κ ↔
      (0 ≤ σ ∧ 0 < κ ∧ Measurable (Function.uncurry GHat) ∧
        (∀ x : E, Integrable (fun ζ ↦ ‖GHat x ζ‖ ^ 2) ν) ∧
        (∀ x : E, ∫ ζ, GHat x ζ ∂ν = G x) ∧
        (∀ x : E, ∫ ζ, ‖GHat x ζ‖ ^ 2 ∂ν ≤ σ ^ 2 + κ * ‖G x‖ ^ 2)) :=
  Iff.rfl

/-- Under `IsStochasticOracle`, the additive variance parameter `σ` is nonnegative. -/
theorem IsStochasticOracle.sigma_nonneg {ν : Measure Ξ} {G : E → E} {GHat : E → Ξ → E}
    {σ κ : ℝ} (h : IsStochasticOracle ν G GHat σ κ) : 0 ≤ σ :=
  h.1

/-- Under `IsStochasticOracle`, the multiplicative noise parameter `κ` is strictly positive. -/
theorem IsStochasticOracle.kappa_pos {ν : Measure Ξ} {G : E → E} {GHat : E → Ξ → E}
    {σ κ : ℝ} (h : IsStochasticOracle ν G GHat σ κ) : 0 < κ :=
  h.2.1

/-- Under `IsStochasticOracle`, `(x, ζ) ↦ GHat x ζ` is jointly measurable. -/
theorem IsStochasticOracle.measurable_uncurry {ν : Measure Ξ} {G : E → E} {GHat : E → Ξ → E}
    {σ κ : ℝ} (h : IsStochasticOracle ν G GHat σ κ) : Measurable (Function.uncurry GHat) :=
  h.2.2.1

/-- Under `IsStochasticOracle`, `ζ ↦ ‖GHat x ζ‖^2` is integrable for every `x`. -/
theorem IsStochasticOracle.integrable_sq_norm {ν : Measure Ξ} {G : E → E} {GHat : E → Ξ → E}
    {σ κ : ℝ} (h : IsStochasticOracle ν G GHat σ κ) (x : E) :
    Integrable (fun ζ ↦ ‖GHat x ζ‖ ^ 2) ν :=
  h.2.2.2.1 x

/-- Under `IsStochasticOracle`, the stochastic oracle is unbiased: `∫ ζ, GHat x ζ ∂ν = G x`. -/
theorem IsStochasticOracle.unbiased {ν : Measure Ξ} {G : E → E} {GHat : E → Ξ → E}
    {σ κ : ℝ} (h : IsStochasticOracle ν G GHat σ κ) (x : E) :
    ∫ ζ, GHat x ζ ∂ν = G x :=
  h.2.2.2.2.1 x

/-- Under `IsStochasticOracle`, `∫ ζ, ‖GHat x ζ‖^2 ∂ν ≤ σ^2 + κ ‖G x‖^2`. -/
theorem IsStochasticOracle.second_moment_bound {ν : Measure Ξ} {G : E → E} {GHat : E → Ξ → E}
    {σ κ : ℝ} (h : IsStochasticOracle ν G GHat σ κ) (x : E) :
    ∫ ζ, ‖GHat x ζ‖ ^ 2 ∂ν ≤ σ ^ 2 + κ * ‖G x‖ ^ 2 :=
  h.2.2.2.2.2 x

/-- Under `IsStochasticOracle` on a probability space with `[BorelSpace E]`, the oracle map
`ζ ↦ GHat x ζ` is Bochner integrable for every `x`. -/
theorem IsStochasticOracle.integrable [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {G : E → E} {GHat : E → Ξ → E} {σ κ : ℝ}
    (h : IsStochasticOracle ν G GHat σ κ) (x : E) :
    Integrable (GHat x) ν := by
  have hmeas : Measurable (GHat x) := h.measurable_uncurry.comp measurable_prodMk_left
  have hdom : Integrable (fun ζ ↦ (1 : ℝ) + ‖GHat x ζ‖ ^ 2) ν :=
    (integrable_const (1 : ℝ)).add (h.integrable_sq_norm x)
  refine Integrable.mono hdom hmeas.aestronglyMeasurable (Eventually.of_forall fun ζ ↦ ?_)
  have hpos : (0 : ℝ) ≤ (1 : ℝ) + ‖GHat x ζ‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  nlinarith [sq_nonneg (‖GHat x ζ‖ - 1)]

/-- **Variance decomposition for an unbiased stochastic oracle**: under a probability measure `ν`,
$$\mathbb{E}_\xi[\|\widehat{G}(x, \xi) - G(x)\|^2]
  = \mathbb{E}_\xi[\|\widehat{G}(x, \xi)\|^2] - \|G(x)\|^2 \le \sigma^2 + (\kappa - 1)\|G(x)\|^2,$$
and in particular `0 ≤ ∫ ζ, ‖GHat x ζ - G x‖^2 ∂ν`. -/
theorem stochasticOracle_variance_decomp [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {G : E → E} {GHat : E → Ξ → E} {σ κ : ℝ}
    (h : IsStochasticOracle ν G GHat σ κ) (x : E) :
    Integrable (fun ζ ↦ ‖GHat x ζ - G x‖ ^ 2) ν ∧
      ∫ ζ, ‖GHat x ζ - G x‖ ^ 2 ∂ν = (∫ ζ, ‖GHat x ζ‖ ^ 2 ∂ν) - ‖G x‖ ^ 2 ∧
      0 ≤ ∫ ζ, ‖GHat x ζ - G x‖ ^ 2 ∂ν ∧
      ∫ ζ, ‖GHat x ζ - G x‖ ^ 2 ∂ν ≤ σ ^ 2 + (κ - 1) * ‖G x‖ ^ 2 := by
  have hsq_int := h.integrable_sq_norm x
  have horacle_int := h.integrable x
  let phi : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E (G x)
  have hinner_int : Integrable (fun ζ ↦ 2 * ⟪GHat x ζ, G x⟫_ℝ) ν := by
    have h1 : Integrable (fun ζ ↦ phi (GHat x ζ)) ν := phi.integrable_comp horacle_int
    have h2 : (fun ζ ↦ 2 * ⟪GHat x ζ, G x⟫_ℝ) = fun ζ ↦ (2 : ℝ) * phi (GHat x ζ) := by
      ext ζ
      simp only [phi, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [h2]
    exact h1.const_mul 2
  have hconst_int : Integrable (fun _ : Ξ ↦ ‖G x‖ ^ 2) ν := integrable_const _
  have hexpand : (fun ζ ↦ ‖GHat x ζ - G x‖ ^ 2) =
      fun ζ ↦ ‖GHat x ζ‖ ^ 2 - 2 * ⟪GHat x ζ, G x⟫_ℝ + ‖G x‖ ^ 2 := by
    ext ζ
    exact norm_sub_sq_real (GHat x ζ) (G x)
  have hdiff_int : Integrable (fun ζ ↦ ‖GHat x ζ - G x‖ ^ 2) ν := by
    rw [hexpand]
    exact (hsq_int.sub hinner_int).add hconst_int
  have hinner_val : ∫ ζ, 2 * ⟪GHat x ζ, G x⟫_ℝ ∂ν = 2 * ‖G x‖ ^ 2 := by
    have hcomm : ∫ ζ, phi (GHat x ζ) ∂ν = phi (∫ ζ, GHat x ζ ∂ν) :=
      phi.integral_comp_comm horacle_int
    have h2 : (fun ζ ↦ 2 * ⟪GHat x ζ, G x⟫_ℝ) = fun ζ ↦ (2 : ℝ) * phi (GHat x ζ) := by
      ext ζ
      simp only [phi, InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [h2, integral_const_mul, hcomm, h.unbiased x]
    simp only [phi, InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq]
  have hconst_val : ∫ _ : Ξ, ‖G x‖ ^ 2 ∂ν = ‖G x‖ ^ 2 := by
    simp [Measure.real]
  have hsub_int : Integrable (fun ζ ↦ ‖GHat x ζ‖ ^ 2 - 2 * ⟪GHat x ζ, G x⟫_ℝ) ν :=
    hsq_int.sub hinner_int
  have hval : ∫ ζ, ‖GHat x ζ - G x‖ ^ 2 ∂ν = (∫ ζ, ‖GHat x ζ‖ ^ 2 ∂ν) - ‖G x‖ ^ 2 := by
    rw [hexpand, integral_add hsub_int hconst_int,
      integral_sub hsq_int hinner_int, hinner_val, hconst_val]
    ring
  have hnonneg : 0 ≤ ∫ ζ, ‖GHat x ζ - G x‖ ^ 2 ∂ν :=
    integral_nonneg fun ζ ↦ sq_nonneg _
  have hbound : ∫ ζ, ‖GHat x ζ - G x‖ ^ 2 ∂ν ≤ σ ^ 2 + (κ - 1) * ‖G x‖ ^ 2 := by
    linarith [h.second_moment_bound x]
  exact ⟨hdiff_int, hval, hnonneg, hbound⟩

/-- **Global residual bound when `\kappa < 1`**: if `IsStochasticOracle ν G GHat σ κ` holds with
`\kappa < 1`, then `‖G(x)‖^2 \le \frac{\sigma^2}{1 - \kappa}` for every `x`. -/
theorem stochasticOracle_norm_sq_le_of_lt_one [CompleteSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {G : E → E} {GHat : E → Ξ → E} {σ κ : ℝ}
    (h : IsStochasticOracle ν G GHat σ κ) (hκ : κ < 1) (x : E) :
    ‖G x‖ ^ 2 ≤ σ ^ 2 / (1 - κ) := by
  obtain ⟨_, _, hnonneg, hbound⟩ := stochasticOracle_variance_decomp h x
  have h1m : 0 < 1 - κ := sub_pos.mpr hκ
  rw [le_div_iff₀ h1m]
  linarith

/-- **Monotonicity of `IsStochasticOracle` in `\kappa`**: if `IsStochasticOracle ν G GHat σ κ₀`
holds and `\kappa₀ \le \kappa`, then `IsStochasticOracle ν G GHat σ κ` holds as well; in
particular any `\kappa₀ \le 1` implies `IsStochasticOracle ν G GHat σ 1`. -/
theorem stochasticOracle_mono_kappa {ν : Measure Ξ} {G : E → E} {GHat : E → Ξ → E}
    {σ κ₀ κ : ℝ} (h : IsStochasticOracle ν G GHat σ κ₀) (hκ : κ₀ ≤ κ) :
    IsStochasticOracle ν G GHat σ κ := by
  refine ⟨h.sigma_nonneg, h.kappa_pos.trans_le hκ, h.measurable_uncurry,
    h.integrable_sq_norm, h.unbiased, fun x ↦ ?_⟩
  have hmul : κ₀ * ‖G x‖ ^ 2 ≤ κ * ‖G x‖ ^ 2 := mul_le_mul_of_nonneg_right hκ (sq_nonneg _)
  linarith [h.second_moment_bound x]

end StochasticOracle

/-! ### Stochastic GOMA Iterates and Natural Filtration -/

section StochasticIterates

variable {Ω Ξ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Primary iterate `x_k` of the stochastic single-query GOMA scheme. -/
noncomputable def stochasticGomaX (GHat : E → Ξ → E) (x₀ : E) (β η : ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) : ℕ → Ω → E
  | 0, _ => x₀
  | k + 1, ω =>
    let yk := β k • x₀ + (1 - β k) • stochasticGomaX GHat x₀ β η ξ k ω
    yk - η k • GHat yk (ξ k ω)

/-- Anchored query iterate `y_k = \beta_k x_0 + (1 - \beta_k) x_k` of stochastic GOMA. -/
noncomputable def stochasticGomaY (GHat : E → Ξ → E) (x₀ : E) (β η : ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) : E :=
  β k • x₀ + (1 - β k) • stochasticGomaX GHat x₀ β η ξ k ω

/-- Definitional unfolding of `stochasticGomaX` at `0`. -/
@[simp]
theorem stochasticGomaX_zero (GHat : E → Ξ → E) (x₀ : E) (β η : ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    stochasticGomaX GHat x₀ β η ξ 0 ω = x₀ :=
  rfl

/-- Definitional unfolding of `stochasticGomaX` at `k + 1`. -/
@[simp]
theorem stochasticGomaX_succ (GHat : E → Ξ → E) (x₀ : E) (β η : ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    stochasticGomaX GHat x₀ β η ξ (k + 1) ω =
      stochasticGomaY GHat x₀ β η ξ k ω -
        η k • GHat (stochasticGomaY GHat x₀ β η ξ k ω) (ξ k ω) :=
  rfl

/-- Definitional unfolding of `stochasticGomaY`. -/
theorem stochasticGomaY_def (GHat : E → Ξ → E) (x₀ : E) (β η : ℕ → ℝ)
    (ξ : ℕ → Ω → Ξ) (k : ℕ) (ω : Ω) :
    stochasticGomaY GHat x₀ β η ξ k ω =
      β k • x₀ + (1 - β k) • stochasticGomaX GHat x₀ β η ξ k ω :=
  rfl

/-- Natural filtration `\mathcal{F}_k = \sigma(\xi_0, \dots, \xi_{k-1})` of the noise sequence. -/
@[instance_reducible]
def stochasticFiltration [mΞ : MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    MeasurableSpace Ω :=
  ⨆ i ∈ Finset.range k, MeasurableSpace.comap (ξ i) mΞ

private lemma stochasticFiltration_le [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i)) (k : ℕ) :
    stochasticFiltration ξ k ≤ mΩ :=
  iSup₂_le (α := MeasurableSpace Ω) fun i _ ↦ (hξ i).comap_le

private lemma stochasticFiltration_mono [mΞ : MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ)
    {j k : ℕ} (hjk : j ≤ k) :
    stochasticFiltration ξ j ≤ stochasticFiltration ξ k :=
  biSup_mono (Finset.range_mono hjk)

private lemma measurable_stochasticFiltration_xi [mΞ : MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ)
    {i k : ℕ} (hik : i < k) :
    Measurable[stochasticFiltration ξ k] (ξ i) := by
  refine measurable_iff_comap_le.mpr ?_
  exact (le_iSup (fun _ : i ∈ Finset.range k ↦ MeasurableSpace.comap (ξ i) mΞ)
    (Finset.mem_range.mpr hik)).trans
    (le_iSup (fun j ↦ ⨆ (_ : j ∈ Finset.range k), MeasurableSpace.comap (ξ j) mΞ) i)

private lemma stochasticGoma_measurable [mΞ : MeasurableSpace Ξ]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {GHat : E → Ξ → E} (hGHat : Measurable (Function.uncurry GHat))
    (x₀ : E) (β η : ℕ → ℝ) (ξ : ℕ → Ω → Ξ) (k : ℕ) :
    Measurable[stochasticFiltration ξ k] (stochasticGomaX GHat x₀ β η ξ k) ∧
      Measurable[stochasticFiltration ξ k] (stochasticGomaY GHat x₀ β η ξ k) := by
  induction k with
  | zero =>
    refine ⟨measurable_const, ?_⟩
    change Measurable[stochasticFiltration ξ 0] (fun _ : Ω ↦ β 0 • x₀ + (1 - β 0) • x₀)
    exact measurable_const
  | succ j ih =>
    have hm_le : stochasticFiltration ξ j ≤ stochasticFiltration ξ (j + 1) :=
      stochasticFiltration_mono ξ (Nat.le_succ j)
    have hyj : Measurable[stochasticFiltration ξ (j + 1)] (stochasticGomaY GHat x₀ β η ξ j) :=
      ih.2.mono hm_le le_rfl
    have hξj : Measurable[stochasticFiltration ξ (j + 1)] (ξ j) :=
      measurable_stochasticFiltration_xi ξ (Nat.lt_succ_self j)
    have hG_step : Measurable[stochasticFiltration ξ (j + 1)]
        (fun ω ↦ GHat (stochasticGomaY GHat x₀ β η ξ j ω) (ξ j ω)) :=
      hGHat.comp (hyj.prodMk hξj)
    have hxj1 : Measurable[stochasticFiltration ξ (j + 1)]
        (stochasticGomaX GHat x₀ β η ξ (j + 1)) := by
      have hfun : stochasticGomaX GHat x₀ β η ξ (j + 1) =
          fun ω ↦ stochasticGomaY GHat x₀ β η ξ j ω -
            η j • GHat (stochasticGomaY GHat x₀ β η ξ j ω) (ξ j ω) :=
        rfl
      rw [hfun]
      exact hyj.sub (hG_step.const_smul (η j))
    refine ⟨hxj1, ?_⟩
    have hyfun : stochasticGomaY GHat x₀ β η ξ (j + 1) =
        fun ω ↦ β (j + 1) • x₀ + (1 - β (j + 1)) • stochasticGomaX GHat x₀ β η ξ (j + 1) ω :=
      rfl
    rw [hyfun]
    exact measurable_const.add (hxj1.const_smul (1 - β (j + 1)))

end StochasticIterates

/-! ### Conditional Expectation Disintegration and $L^2$ Integrability -/

section ConditionalDisintegration

private lemma indep_stochasticFiltration_xi {Ω Ξ : Type*} [MeasurableSpace Ω]
    [mΞ : MeasurableSpace Ξ] (μ : Measure Ω) {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i))
    (hIndep : ProbabilityTheory.iIndepFun ξ μ) (k : ℕ) :
    ProbabilityTheory.Indep (stochasticFiltration ξ k) (mΞ.comap (ξ k)) μ := by
  let πk : Ω → (Finset.range k → Ξ) := fun ω i ↦ ξ i ω
  have hcomap : MeasurableSpace.comap πk MeasurableSpace.pi = stochasticFiltration ξ k := by
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp_rw [MeasurableSpace.comap_comp]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨i, hi⟩ ↦ ?_
      exact (le_iSup (fun _ : i ∈ Finset.range k ↦ MeasurableSpace.comap (ξ i) mΞ) hi).trans
        (le_iSup (fun j ↦ ⨆ (_ : j ∈ Finset.range k), MeasurableSpace.comap (ξ j) mΞ) i)
    · refine iSup₂_le (α := MeasurableSpace Ω) fun i hi ↦ ?_
      exact le_iSup (fun x : Finset.range k ↦ MeasurableSpace.comap (ξ x) mΞ) ⟨i, hi⟩
  have hdisj : Disjoint (Finset.range k) {k} :=
    Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
  have hind := hIndep.indepFun_finset (Finset.range k) {k} hdisj hξ
  have hind' : ProbabilityTheory.IndepFun πk (ξ k) μ := by
    convert hind.comp measurable_id (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩) <;> rfl
  change ProbabilityTheory.Indep (MeasurableSpace.comap πk MeasurableSpace.pi)
    (mΞ.comap (ξ k)) μ at hind'
  rwa [hcomap] at hind'

private lemma isProbabilityMeasure_map_of_measurable {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → Ξ}
    (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma condExp_comp_indep {Ω Ξ α : Type*} [MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    [MeasurableSpace α] (μ : Measure Ω) [IsProbabilityMeasure μ] {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ i, Measurable (ξ i)) (hIndep : ProbabilityTheory.iIndepFun ξ μ) (k : ℕ)
    {Z : Ω → α} (hZ : Measurable[stochasticFiltration ξ k] Z)
    {f : α → Ξ → ℝ} (hf : Measurable (Function.uncurry f))
    (hInt : Integrable (fun ω ↦ f (Z ω) (ξ k ω)) μ) :
    μ[fun ω ↦ f (Z ω) (ξ k ω) | stochasticFiltration ξ k] =ᵐ[μ]
      fun ω ↦ ∫ ζ, f (Z ω) ζ ∂(μ.map (ξ k)) := by
  have hm : stochasticFiltration ξ k ≤ ‹MeasurableSpace Ω› := stochasticFiltration_le hξ k
  have hZ_amb : Measurable Z := hZ.mono hm le_rfl
  have hind_alg := indep_stochasticFiltration_xi μ hξ hIndep k
  have hind_fun : ProbabilityTheory.IndepFun Z (ξ k) μ :=
    ProbabilityTheory.indep_of_indep_of_le_left hind_alg (measurable_iff_comap_le.mp hZ)
  let ν : Measure Ξ := μ.map (ξ k)
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_map_of_measurable μ (hξ k)
  have hprod_law : μ.map (fun ω ↦ (Z ω, ξ k ω)) = (μ.map Z).prod ν :=
    hind_fun.map_prod_eq_prod_map_map hZ_amb.aemeasurable (hξ k).aemeasurable
  have hF_int : Integrable (Function.uncurry f) ((μ.map Z).prod ν) := by
    rw [← hprod_law]
    exact (integrable_map_measure hf.stronglyMeasurable.aestronglyMeasurable
      (hZ_amb.prodMk (hξ k)).aemeasurable).mpr hInt
  let g : α → ℝ := fun z ↦ ∫ ζ, f z ζ ∂ν
  have hg_smeas : StronglyMeasurable g := hf.stronglyMeasurable.integral_prod_right
  have hg_meas : Measurable g := hg_smeas.measurable
  have hg_int_map : Integrable g (μ.map Z) := hF_int.integral_prod_left
  have hgZ_int : Integrable (fun ω ↦ g (Z ω)) μ :=
    (integrable_map_measure hg_smeas.aestronglyMeasurable hZ_amb.aemeasurable).mp hg_int_map
  have hgZ_smeas : StronglyMeasurable[stochasticFiltration ξ k] (fun ω ↦ g (Z ω)) :=
    (hg_meas.comp hZ).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hInt
    (fun s _ _ ↦ hgZ_int.integrableOn) ?_ hgZ_smeas.aestronglyMeasurable).symm
  intro s hs _
  have hprod_s : (μ.restrict s).map (fun ω ↦ (Z ω, ξ k ω)) = ((μ.restrict s).map Z).prod ν := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    have hpre_meas : MeasurableSet ((fun ω ↦ (Z ω, ξ k ω)) ⁻¹' (A ×ˢ B)) :=
      (hZ_amb.prodMk (hξ k)) (hA.prod hB)
    have hZA_meas : MeasurableSet (Z ⁻¹' A) := hZ_amb hA
    rw [Measure.map_apply (hZ_amb.prodMk (hξ k)) (hA.prod hB),
      Measure.map_apply hZ_amb hA, Measure.map_apply (hξ k) hB,
      Measure.restrict_apply hpre_meas, Measure.restrict_apply hZA_meas]
    have hset_eq : (fun ω ↦ (Z ω, ξ k ω)) ⁻¹' (A ×ˢ B) ∩ s = (Z ⁻¹' A ∩ s) ∩ ξ k ⁻¹' B := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
      tauto
    rw [hset_eq]
    have h1 : MeasurableSet[stochasticFiltration ξ k] (Z ⁻¹' A ∩ s) := (hZ hA).inter hs
    have h2 : MeasurableSet[mΞ.comap (ξ k)] (ξ k ⁻¹' B) := ⟨B, hB, rfl⟩
    simpa using hind_alg (Z ⁻¹' A ∩ s) (ξ k ⁻¹' B) h1 h2
  have hmono_prod : ((μ.restrict s).map Z).prod ν ≤ (μ.map Z).prod ν :=
    Measure.prod_mono (Measure.map_mono Measure.restrict_le_self hZ_amb) le_rfl
  have hF_int_s : Integrable (Function.uncurry f) (((μ.restrict s).map Z).prod ν) :=
    hF_int.mono_measure hmono_prod
  calc ∫ ω in s, g (Z ω) ∂μ
      = ∫ ω, g (Z ω) ∂(μ.restrict s) := rfl
    _ = ∫ z, g z ∂((μ.restrict s).map Z) :=
        (integral_map hZ_amb.aemeasurable hg_smeas.aestronglyMeasurable).symm
    _ = ∫ p, Function.uncurry f p ∂(((μ.restrict s).map Z).prod ν) :=
        (integral_prod (Function.uncurry f) hF_int_s).symm
    _ = ∫ p, Function.uncurry f p ∂((μ.restrict s).map (fun ω ↦ (Z ω, ξ k ω))) := by
        rw [hprod_s]
    _ = ∫ ω, f (Z ω) (ξ k ω) ∂(μ.restrict s) :=
        integral_map (hZ_amb.prodMk (hξ k)).aemeasurable
          hf.stronglyMeasurable.aestronglyMeasurable
    _ = ∫ ω in s, f (Z ω) (ξ k ω) ∂μ := rfl

private lemma integrable_inner_of_integrable_sq_norm {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {u v : Ω → E}
    (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ)
    (hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
  have hmeas : Measurable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) :=
    continuous_inner.measurable.comp (hu_meas.prodMk hv_meas)
  refine Integrable.mono (hu_sq.add hv_sq) hmeas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hdom : (0 : ℝ) ≤ ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2 := by positivity
  change |⟪u ω, v ω⟫_ℝ| ≤ |‖u ω‖ ^ 2 + ‖v ω‖ ^ 2|
  rw [abs_of_nonneg hdom]
  have hcs : |⟪u ω, v ω⟫_ℝ| ≤ ‖u ω‖ * ‖v ω‖ := abs_real_inner_le_norm (u ω) (v ω)
  have ham : ‖u ω‖ * ‖v ω‖ ≤ ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]
  exact hcs.trans ham

private lemma stochasticGoma_sq_norm_integrable {Ω Ξ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {G : E → E} {GHat : E → Ξ → E} {L σ κ : ℝ}
    (hLip : IsLipschitzOperator L G) (hL : 0 < L)
    (hOracle : IsStochasticOracle ν G GHat σ κ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i))
    (hIndep : ProbabilityTheory.iIndepFun ξ μ)
    (hLaw : ∀ i, Measure.map (ξ i) μ = ν)
    (x₀ xStar : E) (hxStar : G xStar = 0) (β η : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ‖stochasticGomaX GHat x₀ β η ξ k ω‖ ^ 2) μ ∧
      Integrable (fun ω ↦ ‖stochasticGomaY GHat x₀ β η ξ k ω‖ ^ 2) μ := by
  induction k with
  | zero =>
    simp only [stochasticGomaX_zero, stochasticGomaY_def]
    exact ⟨integrable_const _, integrable_const _⟩
  | succ j ih =>
    let x := stochasticGomaX GHat x₀ β η ξ
    let y := stochasticGomaY GHat x₀ β η ξ
    have hm_le : stochasticFiltration ξ j ≤ ‹MeasurableSpace Ω› := stochasticFiltration_le hξ j
    have hy_fmeas : Measurable[stochasticFiltration ξ j] (y j) :=
      (stochasticGoma_measurable hOracle.measurable_uncurry x₀ β η ξ j).2
    have hy_meas : Measurable (y j) := hy_fmeas.mono hm_le le_rfl
    have hind_alg := indep_stochasticFiltration_xi μ hξ hIndep j
    have hind_fun : ProbabilityTheory.IndepFun (y j) (ξ j) μ :=
      ProbabilityTheory.indep_of_indep_of_le_left hind_alg (measurable_iff_comap_le.mp hy_fmeas)
    have hprod_law : μ.map (fun ω ↦ (y j ω, ξ j ω)) = (μ.map (y j)).prod ν := by
      rw [← hLaw j]
      exact hind_fun.map_prod_eq_prod_map_map hy_meas.aemeasurable (hξ j).aemeasurable
    have hF_meas : Measurable (fun p : E × Ξ ↦ ‖GHat p.1 p.2‖ ^ 2) :=
      (continuous_norm.pow 2).measurable.comp hOracle.measurable_uncurry
    have hF_int_prod : Integrable (fun p : E × Ξ ↦ ‖GHat p.1 p.2‖ ^ 2)
        ((μ.map (y j)).prod ν) := by
      rw [integrable_prod_iff hF_meas.stronglyMeasurable.aestronglyMeasurable]
      refine ⟨Eventually.of_forall fun z ↦ hOracle.integrable_sq_norm z, ?_⟩
      have hdom_int : Integrable (fun z : E ↦
          σ ^ 2 + 2 * κ * L ^ 2 * ‖z‖ ^ 2 + 2 * κ * L ^ 2 * ‖xStar‖ ^ 2) (μ.map (y j)) := by
        have hmap_prob : IsProbabilityMeasure (μ.map (y j)) :=
          isProbabilityMeasure_map_of_measurable μ hy_meas
        have hy_sq_map : Integrable (fun z : E ↦ ‖z‖ ^ 2) (μ.map (y j)) :=
          (integrable_map_measure (continuous_norm.pow 2).measurable.aestronglyMeasurable
            hy_meas.aemeasurable).mpr ih.2
        exact ((integrable_const _).add (hy_sq_map.const_mul _)).add (integrable_const _)
      have hF_norm_eq : (fun z : E ↦ ∫ ζ : Ξ, ‖‖GHat (z, ζ).1 (z, ζ).2‖ ^ 2‖ ∂ν) =
          fun z : E ↦ ∫ ζ : Ξ, ‖GHat z ζ‖ ^ 2 ∂ν := by
        ext z
        refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [hF_norm_eq]
      have hint_aesm : AEStronglyMeasurable
          (fun z : E ↦ ∫ ζ : Ξ, ‖GHat z ζ‖ ^ 2 ∂ν) (μ.map (y j)) :=
        hF_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      refine Integrable.mono hdom_int hint_aesm (Eventually.of_forall fun z ↦ ?_)
      have hdom_nonneg : 0 ≤ σ ^ 2 + 2 * κ * L ^ 2 * ‖z‖ ^ 2 + 2 * κ * L ^ 2 * ‖xStar‖ ^ 2 := by
        have h1 : 0 ≤ σ ^ 2 := sq_nonneg σ
        have h2 : 0 ≤ κ := hOracle.kappa_pos.le
        positivity
      change |∫ ζ : Ξ, ‖GHat z ζ‖ ^ 2 ∂ν| ≤
        |σ ^ 2 + 2 * κ * L ^ 2 * ‖z‖ ^ 2 + 2 * κ * L ^ 2 * ‖xStar‖ ^ 2|
      have hint_nonneg : 0 ≤ ∫ ζ : Ξ, ‖GHat z ζ‖ ^ 2 ∂ν :=
        integral_nonneg fun ζ ↦ sq_nonneg _
      rw [abs_of_nonneg hint_nonneg, abs_of_nonneg hdom_nonneg]
      have hGz : ‖G z‖ ^ 2 ≤ 2 * L ^ 2 * ‖z‖ ^ 2 + 2 * L ^ 2 * ‖xStar‖ ^ 2 := by
        have h1 := hLip z xStar
        rw [hxStar, sub_zero] at h1
        have h2 : ‖G z‖ ^ 2 ≤ (L * ‖z - xStar‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
        have h3 : ‖z - xStar‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖xStar‖ ^ 2 :=
          norm_sub_sq_le_two_mul_sq z xStar
        nlinarith
      have hsec := hOracle.second_moment_bound z
      have hκ : 0 ≤ κ := hOracle.kappa_pos.le
      nlinarith
    have hGHat_sq_int : Integrable (fun ω ↦ ‖GHat (y j ω) (ξ j ω)‖ ^ 2) μ := by
      rw [← hprod_law] at hF_int_prod
      exact (integrable_map_measure hF_meas.stronglyMeasurable.aestronglyMeasurable
        (hy_meas.prodMk (hξ j)).aemeasurable).mp hF_int_prod
    have hx_meas : Measurable (x (j + 1)) :=
      (stochasticGoma_measurable hOracle.measurable_uncurry x₀ β η ξ (j + 1)).1.mono
        (stochasticFiltration_le hξ (j + 1)) le_rfl
    have hx_sq_int : Integrable (fun ω ↦ ‖x (j + 1) ω‖ ^ 2) μ := by
      have hdom : Integrable (fun ω ↦ 2 * ‖y j ω‖ ^ 2 + 2 * η j ^ 2 * ‖GHat (y j ω) (ξ j ω)‖ ^ 2)
          μ :=
        (ih.2.const_mul 2).add (hGHat_sq_int.const_mul (2 * η j ^ 2))
      refine Integrable.mono hdom
        ((continuous_norm.pow 2).measurable.comp hx_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hpos1 : (0 : ℝ) ≤ ‖x (j + 1) ω‖ ^ 2 := sq_nonneg _
      have hpos2 : (0 : ℝ) ≤ 2 * ‖y j ω‖ ^ 2 + 2 * η j ^ 2 * ‖GHat (y j ω) (ξ j ω)‖ ^ 2 := by
        positivity
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
      have hstep : x (j + 1) ω = y j ω - η j • GHat (y j ω) (ξ j ω) := rfl
      rw [hstep]
      have h1 := norm_sub_sq_le_two_mul_sq (y j ω) (η j • GHat (y j ω) (ξ j ω))
      have h2 : ‖η j • GHat (y j ω) (ξ j ω)‖ ^ 2 = η j ^ 2 * ‖GHat (y j ω) (ξ j ω)‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      linarith
    have hy_meas_next : Measurable (y (j + 1)) :=
      (stochasticGoma_measurable hOracle.measurable_uncurry x₀ β η ξ (j + 1)).2.mono
        (stochasticFiltration_le hξ (j + 1)) le_rfl
    have hy_sq_int : Integrable (fun ω ↦ ‖y (j + 1) ω‖ ^ 2) μ := by
      have hdom : Integrable
          (fun ω ↦ 2 * β (j + 1) ^ 2 * ‖x₀‖ ^ 2 + 2 * (1 - β (j + 1)) ^ 2 * ‖x (j + 1) ω‖ ^ 2)
          μ :=
        (integrable_const _).add (hx_sq_int.const_mul _)
      refine Integrable.mono hdom
        ((continuous_norm.pow 2).measurable.comp hy_meas_next).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hpos1 : (0 : ℝ) ≤ ‖y (j + 1) ω‖ ^ 2 := sq_nonneg _
      have hpos2 : (0 : ℝ) ≤
          2 * β (j + 1) ^ 2 * ‖x₀‖ ^ 2 + 2 * (1 - β (j + 1)) ^ 2 * ‖x (j + 1) ω‖ ^ 2 := by
        positivity
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
      have hstep : y (j + 1) ω = β (j + 1) • x₀ + (1 - β (j + 1)) • x (j + 1) ω := rfl
      rw [hstep]
      have h1 := norm_add_sq_le_two_mul_sq (β (j + 1) • x₀) ((1 - β (j + 1)) • x (j + 1) ω)
      have h2 : ‖β (j + 1) • x₀‖ ^ 2 = β (j + 1) ^ 2 * ‖x₀‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h3 : ‖(1 - β (j + 1)) • x (j + 1) ω‖ ^ 2 =
          (1 - β (j + 1)) ^ 2 * ‖x (j + 1) ω‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      linarith
    exact ⟨hx_sq_int, hy_sq_int⟩

/-- The squared tracking error `ω ↦ ‖x_k(ω) - \bar{x}_k‖^2` of stochastic GOMA is integrable. -/
theorem stochasticGoma_error_sq_integrable {Ω Ξ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {G : E → E} {GHat : E → Ξ → E} {L σ κ : ℝ}
    (hLip : IsLipschitzOperator L G) (hL : 0 < L)
    (hOracle : IsStochasticOracle ν G GHat σ κ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i))
    (hIndep : ProbabilityTheory.iIndepFun ξ μ)
    (hLaw : ∀ i, Measure.map (ξ i) μ = ν)
    (x₀ xStar : E) (hxStar : G xStar = 0) (β η : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦
      ‖stochasticGomaX GHat x₀ β η ξ k ω - simplifiedGomaX G x₀ β η k‖ ^ 2) μ := by
  have hx_sq := (stochasticGoma_sq_norm_integrable μ hLip hL hOracle hξ hIndep hLaw
    x₀ xStar hxStar β η k).1
  have hx_meas : Measurable (fun ω ↦
      stochasticGomaX GHat x₀ β η ξ k ω - simplifiedGomaX G x₀ β η k) :=
    ((stochasticGoma_measurable hOracle.measurable_uncurry x₀ β η ξ k).1.mono
      (stochasticFiltration_le hξ k) le_rfl).sub measurable_const
  have hdom : Integrable (fun ω ↦
      2 * ‖stochasticGomaX GHat x₀ β η ξ k ω‖ ^ 2 + 2 * ‖simplifiedGomaX G x₀ β η k‖ ^ 2) μ :=
    (hx_sq.const_mul 2).add (integrable_const _)
  refine Integrable.mono hdom
    ((continuous_norm.pow 2).measurable.comp hx_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hpos1 : (0 : ℝ) ≤
      ‖stochasticGomaX GHat x₀ β η ξ k ω - simplifiedGomaX G x₀ β η k‖ ^ 2 := sq_nonneg _
  have hpos2 : (0 : ℝ) ≤
      2 * ‖stochasticGomaX GHat x₀ β η ξ k ω‖ ^ 2 + 2 * ‖simplifiedGomaX G x₀ β η k‖ ^ 2 := by
    positivity
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
  exact norm_sub_sq_le_two_mul_sq _ _

/-- The squared operator residual `ω ↦ ‖G(x_k(ω))‖^2` of stochastic GOMA is integrable. -/
theorem stochasticGoma_residual_sq_integrable {Ω Ξ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {G : E → E} {GHat : E → Ξ → E} {L σ κ : ℝ}
    (hLip : IsLipschitzOperator L G) (hL : 0 < L)
    (hOracle : IsStochasticOracle ν G GHat σ κ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i))
    (hIndep : ProbabilityTheory.iIndepFun ξ μ)
    (hLaw : ∀ i, Measure.map (ξ i) μ = ν)
    (x₀ xStar : E) (hxStar : G xStar = 0) (β η : ℕ → ℝ) (k : ℕ) :
    Integrable (fun ω ↦ ‖G (stochasticGomaX GHat x₀ β η ξ k ω)‖ ^ 2) μ := by
  have hx_sq := (stochasticGoma_sq_norm_integrable μ hLip hL hOracle hξ hIndep hLaw
    x₀ xStar hxStar β η k).1
  have hx_meas : Measurable (stochasticGomaX GHat x₀ β η ξ k) :=
    (stochasticGoma_measurable hOracle.measurable_uncurry x₀ β η ξ k).1.mono
      (stochasticFiltration_le hξ k) le_rfl
  have hG_meas : Measurable (fun ω ↦ G (stochasticGomaX GHat x₀ β η ξ k ω)) :=
    hLip.continuous.measurable.comp hx_meas
  have hdom : Integrable (fun ω ↦
      2 * L ^ 2 * ‖stochasticGomaX GHat x₀ β η ξ k ω‖ ^ 2 + 2 * L ^ 2 * ‖xStar‖ ^ 2) μ :=
    (hx_sq.const_mul _).add (integrable_const _)
  refine Integrable.mono hdom
    ((continuous_norm.pow 2).measurable.comp hG_meas).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have hpos1 : (0 : ℝ) ≤ ‖G (stochasticGomaX GHat x₀ β η ξ k ω)‖ ^ 2 := sq_nonneg _
  have hpos2 : (0 : ℝ) ≤
      2 * L ^ 2 * ‖stochasticGomaX GHat x₀ β η ξ k ω‖ ^ 2 + 2 * L ^ 2 * ‖xStar‖ ^ 2 := by
    positivity
  simp only [Real.norm_eq_abs]
  rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
  have h1 := hLip (stochasticGomaX GHat x₀ β η ξ k ω) xStar
  rw [hxStar, sub_zero] at h1
  have h2 : ‖G (stochasticGomaX GHat x₀ β η ξ k ω)‖ ^ 2 ≤
      (L * ‖stochasticGomaX GHat x₀ β η ξ k ω - xStar‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 := norm_sub_sq_le_two_mul_sq (stochasticGomaX GHat x₀ β η ξ k ω) xStar
  nlinarith

end ConditionalDisintegration

/-! ### Stochastic Stability and Last-Iterate Convergence (Lemma 4 & Theorem 3) -/

section StochasticConvergence

private lemma contraction_factor_le (m : ℝ) (hm : 2 ≤ m) :
    (1 - 1 / m) ^ 2 * (1 + 3 / (m * Real.sqrt m)) ≤ 1 - 3 / (4 * m) := by
  have hm_pos : 0 < m := by linarith
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsm_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
  have ht : 0 ≤ m - 2 := sub_nonneg.mpr hm
  have hpoly : m ^ 3 * (5 * m - 4) ^ 2 - 144 * (m - 1) ^ 4 =
      144 + 336 * (m - 2) + 272 * (m - 2) ^ 2 + 120 * (m - 2) ^ 3 +
        66 * (m - 2) ^ 4 + 25 * (m - 2) ^ 5 := by
    ring
  have hpoly_nonneg : 0 ≤ m ^ 3 * (5 * m - 4) ^ 2 - 144 * (m - 1) ^ 4 := by
    rw [hpoly]
    positivity
  have hsq_le : (12 * (m - 1) ^ 2) ^ 2 ≤ (m * (5 * m - 4) * Real.sqrt m) ^ 2 := by
    calc (12 * (m - 1) ^ 2) ^ 2
        = 144 * (m - 1) ^ 4 := by ring
      _ ≤ m ^ 3 * (5 * m - 4) ^ 2 := by linarith
      _ = m ^ 2 * (5 * m - 4) ^ 2 * Real.sqrt m ^ 2 := by rw [hsm_sq]; ring
      _ = (m * (5 * m - 4) * Real.sqrt m) ^ 2 := by ring
  have h5m_nonneg : 0 ≤ m * (5 * m - 4) * Real.sqrt m := by
    have h5m : 0 ≤ 5 * m - 4 := by linarith
    positivity
  have hcore : 12 * (m - 1) ^ 2 ≤ m * (5 * m - 4) * Real.sqrt m :=
    le_of_pow_le_pow_left₀ (by norm_num) h5m_nonneg hsq_le
  have hdiff : (1 - 3 / (4 * m)) - (1 - 1 / m) ^ 2 * (1 + 3 / (m * Real.sqrt m)) =
      (m * (5 * m - 4) * Real.sqrt m - 12 * (m - 1) ^ 2) / (4 * m ^ 3 * Real.sqrt m) := by
    field_simp
    ring
  have hdiff_nonneg : 0 ≤ (1 - 3 / (4 * m)) - (1 - 1 / m) ^ 2 * (1 + 3 / (m * Real.sqrt m)) := by
    rw [hdiff]
    exact div_nonneg (sub_nonneg.mpr hcore) (by positivity)
  linarith

private lemma inv_sqrt_succ_step {m S : ℝ} (hm : 0 < m) (hS : 0 ≤ S) :
    (1 - 3 / (4 * m)) * (4 * S / Real.sqrt m) + S / (m * Real.sqrt m) ≤
      4 * S / Real.sqrt (m + 1) := by
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsm1_pos : 0 < Real.sqrt (m + 1) := Real.sqrt_pos.mpr (by linarith)
  have hsm_sq : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm.le
  have hsm1_sq : Real.sqrt (m + 1) * Real.sqrt (m + 1) = m + 1 :=
    Real.mul_self_sqrt (by linarith)
  have hsm_le : Real.sqrt m ≤ Real.sqrt (m + 1) := Real.sqrt_le_sqrt (by linarith)
  have hdiff_id : 1 / Real.sqrt m - 1 / Real.sqrt (m + 1) =
      1 / (Real.sqrt m * Real.sqrt (m + 1) * (Real.sqrt m + Real.sqrt (m + 1))) := by
    field_simp
    nlinarith [hsm_sq, hsm1_sq]
  have hden_le : 2 * (m * Real.sqrt m) ≤
      Real.sqrt m * Real.sqrt (m + 1) * (Real.sqrt m + Real.sqrt (m + 1)) := by
    calc 2 * (m * Real.sqrt m)
        = Real.sqrt m * Real.sqrt m * (Real.sqrt m + Real.sqrt m) := by rw [hsm_sq]; ring
      _ ≤ Real.sqrt m * Real.sqrt (m + 1) * (Real.sqrt m + Real.sqrt (m + 1)) := by gcongr
  have hinv_diff : 1 / Real.sqrt m - 1 / Real.sqrt (m + 1) ≤ 1 / (2 * (m * Real.sqrt m)) := by
    rw [hdiff_id]
    exact one_div_le_one_div_of_le (by positivity) hden_le
  have hid : (1 - 3 / (4 * m)) * (4 * S / Real.sqrt m) + S / (m * Real.sqrt m) =
      4 * S * (1 / Real.sqrt m - 1 / (2 * (m * Real.sqrt m))) := by
    field_simp
    ring
  rw [hid]
  calc 4 * S * (1 / Real.sqrt m - 1 / (2 * (m * Real.sqrt m)))
      ≤ 4 * S * (1 / Real.sqrt (m + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = 4 * S / Real.sqrt (m + 1) := by ring

private lemma eta_stoch_sq_eq {L κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    (1 / (L * Real.sqrt κ * ((k : ℝ) + 2) ^ ((3 : ℝ) / 4))) ^ 2 =
      1 / (L ^ 2 * κ * (((k : ℝ) + 2) * Real.sqrt ((k : ℝ) + 2))) := by
  set m : ℝ := (k : ℝ) + 2
  have hm : 0 < m := by positivity
  have h34 : ((m ^ ((3 : ℝ) / 4)) ^ 2) = m * Real.sqrt m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    have hmul : ((3 : ℝ) / 4) * ((2 : ℕ) : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hmul, Real.rpow_add hm, Real.rpow_one, Real.sqrt_eq_rpow]
  have hsk : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ.le
  calc (1 / (L * Real.sqrt κ * m ^ ((3 : ℝ) / 4))) ^ 2
      = 1 / (L ^ 2 * Real.sqrt κ ^ 2 * (m ^ ((3 : ℝ) / 4)) ^ 2) := by ring
    _ = 1 / (L ^ 2 * κ * (m * Real.sqrt m)) := by rw [hsk, h34]

private lemma stochasticGoma_one_step_expectation {Ω Ξ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {G : E → E} {GHat : E → Ξ → E} {L σ κ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hOracle : IsStochasticOracle ν G GHat σ κ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i))
    (hIndep : ProbabilityTheory.iIndepFun ξ μ)
    (hLaw : ∀ i, Measure.map (ξ i) μ = ν)
    (x₀ xStar : E) (hxStar : G xStar = 0) (k : ℕ) :
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ 1 / (L * Real.sqrt κ * ((j : ℝ) + 2) ^ ((3 : ℝ) / 4))
    let x := stochasticGomaX GHat x₀ β η ξ
    let xBar := simplifiedGomaX G x₀ β η
    let yBar := simplifiedGomaY G x₀ β η
    let q : ℝ := (1 - β k) ^ 2 * (1 + (1 + 2 * κ) * L ^ 2 * η k ^ 2)
    ∫ ω, ‖x (k + 1) ω - xBar (k + 1)‖ ^ 2 ∂μ ≤
      q * (∫ ω, ‖x k ω - xBar k‖ ^ 2 ∂μ) +
        η k ^ 2 * σ ^ 2 + 2 * κ * η k ^ 2 * ‖G (yBar k)‖ ^ 2 := by
  intro β η x xBar yBar q
  let y := stochasticGomaY GHat x₀ β η ξ
  let e : ℕ → Ω → E := fun j ω ↦ x j ω - xBar j
  let drift : Ω → E := fun ω ↦ (1 - β k) • e k ω - η k • (G (y k ω) - G (yBar k))
  let noise : Ω → E := fun ω ↦ GHat (y k ω) (ξ k ω) - G (y k ω)
  have hm : stochasticFiltration ξ k ≤ ‹MeasurableSpace Ω› := stochasticFiltration_le hξ k
  have hx_fmeas : Measurable[stochasticFiltration ξ k] (x k) :=
    (stochasticGoma_measurable hOracle.measurable_uncurry x₀ β η ξ k).1
  have hy_fmeas : Measurable[stochasticFiltration ξ k] (y k) :=
    (stochasticGoma_measurable hOracle.measurable_uncurry x₀ β η ξ k).2
  have hy_meas : Measurable (y k) := hy_fmeas.mono hm le_rfl
  have he_fmeas : Measurable[stochasticFiltration ξ k] (e k) := hx_fmeas.sub measurable_const
  have hGy_fmeas : Measurable[stochasticFiltration ξ k] (fun ω ↦ G (y k ω)) :=
    hLip.continuous.measurable.comp hy_fmeas
  have hdrift_fmeas : Measurable[stochasticFiltration ξ k] drift :=
    (he_fmeas.const_smul (1 - β k)).sub ((hGy_fmeas.sub measurable_const).const_smul (η k))
  have hdrift_meas : Measurable drift := hdrift_fmeas.mono hm le_rfl
  have hnoise_meas : Measurable noise :=
    (hOracle.measurable_uncurry.comp (hy_meas.prodMk (hξ k))).sub
      (hLip.continuous.measurable.comp hy_meas)
  have he_sq_int : Integrable (fun ω ↦ ‖e k ω‖ ^ 2) μ :=
    stochasticGoma_error_sq_integrable μ hLip hL hOracle hξ hIndep hLaw x₀ xStar hxStar β η k
  have he1_sq_int : Integrable (fun ω ↦ ‖e (k + 1) ω‖ ^ 2) μ :=
    stochasticGoma_error_sq_integrable μ hLip hL hOracle hξ hIndep hLaw x₀ xStar hxStar β η (k + 1)
  have hdrift_sq_int : Integrable (fun ω ↦ ‖drift ω‖ ^ 2) μ := by
    have hterm2_int : Integrable (fun ω ↦ 2 * η k ^ 2 * L ^ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2) μ :=
      he_sq_int.const_mul (2 * η k ^ 2 * L ^ 2 * (1 - β k) ^ 2)
    have hdom : Integrable
        (fun ω ↦ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2 +
          2 * η k ^ 2 * L ^ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2) μ :=
      (he_sq_int.const_mul (2 * (1 - β k) ^ 2)).add hterm2_int
    refine Integrable.mono hdom
      ((continuous_norm.pow 2).measurable.comp hdrift_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hpos1 : (0 : ℝ) ≤ ‖drift ω‖ ^ 2 := sq_nonneg _
    have hpos2 : (0 : ℝ) ≤ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2 +
        2 * η k ^ 2 * L ^ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2 := by
      positivity
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
    have h1 := norm_sub_sq_le_two_mul_sq ((1 - β k) • e k ω) (η k • (G (y k ω) - G (yBar k)))
    have h2 : ‖(1 - β k) • e k ω‖ ^ 2 = (1 - β k) ^ 2 * ‖e k ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hy_diff : y k ω - yBar k = (1 - β k) • e k ω := by
      dsimp only [y, yBar, e]
      rw [stochasticGomaY_def, simplifiedGomaY_def]
      module
    have h3 : ‖η k • (G (y k ω) - G (yBar k))‖ ^ 2 ≤
        η k ^ 2 * (L ^ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hLip_y : ‖G (y k ω) - G (yBar k)‖ ^ 2 ≤ L ^ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2 := by
        have hL1 := hLip (y k ω) (yBar k)
        have hnorm_y : ‖y k ω - yBar k‖ = |1 - β k| * ‖e k ω‖ := by
          rw [hy_diff, norm_smul, Real.norm_eq_abs]
        have hsq1 : ‖G (y k ω) - G (yBar k)‖ ^ 2 ≤ (L * ‖y k ω - yBar k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hL1 2
        rw [hnorm_y] at hsq1
        calc ‖G (y k ω) - G (yBar k)‖ ^ 2
            ≤ (L * (|1 - β k| * ‖e k ω‖)) ^ 2 := hsq1
          _ = L ^ 2 * (|1 - β k| ^ 2) * ‖e k ω‖ ^ 2 := by ring
          _ = L ^ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2 := by rw [sq_abs]
      exact mul_le_mul_of_nonneg_left hLip_y (sq_nonneg _)
    linarith
  have hnoise_sq_int : Integrable (fun ω ↦ ‖noise ω‖ ^ 2) μ := by
    have hη_ne : η k ≠ 0 := by
      have hκ_pos : 0 < κ := hOracle.kappa_pos
      dsimp only [η]
      positivity
    have hsplit : (fun ω ↦ ‖noise ω‖ ^ 2) =
        fun ω ↦ (1 / η k ^ 2) * ‖drift ω - e (k + 1) ω‖ ^ 2 := by
      ext ω
      have he_eq : e (k + 1) ω = drift ω - η k • noise ω := by
        dsimp only [e, drift, noise, x, xBar, y, yBar]
        rw [stochasticGomaX_succ, simplifiedGomaX_succ, stochasticGomaY_def, simplifiedGomaY_def]
        module
      have hsub : drift ω - e (k + 1) ω = η k • noise ω := by rw [he_eq]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
    rw [hsplit]
    have hx1_meas : Measurable (x (k + 1)) :=
      (stochasticGoma_measurable hOracle.measurable_uncurry x₀ β η ξ (k + 1)).1.mono
        (stochasticFiltration_le hξ (k + 1)) le_rfl
    have hdiff_meas : Measurable (fun ω ↦ drift ω - e (k + 1) ω) :=
      hdrift_meas.sub (hx1_meas.sub measurable_const)
    have hdiff_int : Integrable (fun ω ↦ ‖drift ω - e (k + 1) ω‖ ^ 2) μ := by
      refine Integrable.mono ((hdrift_sq_int.const_mul 2).add (he1_sq_int.const_mul 2))
        ((continuous_norm.pow 2).measurable.comp hdiff_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have hpos1 : (0 : ℝ) ≤ ‖drift ω - e (k + 1) ω‖ ^ 2 := sq_nonneg _
      have hpos2 : (0 : ℝ) ≤ 2 * ‖drift ω‖ ^ 2 + 2 * ‖e (k + 1) ω‖ ^ 2 := by positivity
      change |‖drift ω - e (k + 1) ω‖ ^ 2| ≤ |2 * ‖drift ω‖ ^ 2 + 2 * ‖e (k + 1) ω‖ ^ 2|
      rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]
      exact norm_sub_sq_le_two_mul_sq (drift ω) (e (k + 1) ω)
    exact hdiff_int.const_mul _
  have hcross_int : Integrable (fun ω ↦ ⟪drift ω, noise ω⟫_ℝ) μ :=
    integrable_inner_of_integrable_sq_norm hdrift_meas hnoise_meas hdrift_sq_int hnoise_sq_int
  have hcross_cond : μ[fun ω ↦ ⟪drift ω, noise ω⟫_ℝ | stochasticFiltration ξ k] =ᵐ[μ] 0 := by
    let Z : Ω → E × E := fun ω ↦ (drift ω, y k ω)
    have hZ_fmeas : Measurable[stochasticFiltration ξ k] Z := hdrift_fmeas.prodMk hy_fmeas
    let f : (E × E) → Ξ → ℝ := fun p ζ ↦ ⟪p.1, GHat p.2 ζ - G p.2⟫_ℝ
    have hf_meas : Measurable (Function.uncurry f) := by
      have h1 : Measurable (fun q : (E × E) × Ξ ↦ q.1.1) := measurable_fst.comp measurable_fst
      have h2 : Measurable (fun q : (E × E) × Ξ ↦ GHat q.1.2 q.2) :=
        hOracle.measurable_uncurry.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have h3 : Measurable (fun q : (E × E) × Ξ ↦ G q.1.2) :=
        hLip.continuous.measurable.comp (measurable_snd.comp measurable_fst)
      exact continuous_inner.measurable.comp (h1.prodMk (h2.sub h3))
    have hcomp := condExp_comp_indep μ hξ hIndep k hZ_fmeas hf_meas hcross_int
    refine hcomp.trans (Eventually.of_forall fun ω ↦ ?_)
    rw [hLaw k]
    let phi : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E (drift ω)
    have hint_diff : Integrable (fun ζ ↦ GHat (y k ω) ζ - G (y k ω)) ν :=
      (hOracle.integrable (y k ω)).sub (integrable_const _)
    have hcomm : ∫ ζ, phi (GHat (y k ω) ζ - G (y k ω)) ∂ν =
        phi (∫ ζ, (GHat (y k ω) ζ - G (y k ω)) ∂ν) :=
      phi.integral_comp_comm hint_diff
    have hsub_val : ∫ ζ, (GHat (y k ω) ζ - G (y k ω)) ∂ν = 0 := by
      rw [integral_sub (hOracle.integrable (y k ω)) (integrable_const _)]
      have hconst : ∫ _ : Ξ, G (y k ω) ∂ν = G (y k ω) := by
        simp [Measure.real]
      rw [hconst, hOracle.unbiased (y k ω), sub_self]
    have hid : (fun ζ ↦ f (Z ω) ζ) = fun ζ ↦ phi (GHat (y k ω) ζ - G (y k ω)) := by
      ext ζ
      simp only [f, Z, phi, InnerProductSpace.toDual_apply_apply]
    change (∫ ζ, f (Z ω) ζ ∂ν) = 0
    rw [hid, hcomm, hsub_val, map_zero]
  have hnoise_cond : μ[fun ω ↦ ‖noise ω‖ ^ 2 | stochasticFiltration ξ k] ≤ᵐ[μ]
      fun ω ↦ σ ^ 2 + κ * ‖G (y k ω)‖ ^ 2 := by
    let f : E → Ξ → ℝ := fun z ζ ↦ ‖GHat z ζ - G z‖ ^ 2
    have hf_meas : Measurable (Function.uncurry f) := by
      have h1 : Measurable (fun q : E × Ξ ↦ GHat q.1 q.2) := hOracle.measurable_uncurry
      have h2 : Measurable (fun q : E × Ξ ↦ G q.1) :=
        hLip.continuous.measurable.comp measurable_fst
      exact (continuous_norm.pow 2).measurable.comp (h1.sub h2)
    have hcomp := condExp_comp_indep μ hξ hIndep k hy_fmeas hf_meas hnoise_sq_int
    refine EventuallyEq.trans_le hcomp (Eventually.of_forall fun ω ↦ ?_)
    rw [hLaw k]
    obtain ⟨_, _, _, hbound⟩ := stochasticOracle_variance_decomp hOracle (y k ω)
    have hle : σ ^ 2 + (κ - 1) * ‖G (y k ω)‖ ^ 2 ≤ σ ^ 2 + κ * ‖G (y k ω)‖ ^ 2 := by
      nlinarith [sq_nonneg ‖G (y k ω)‖]
    exact hbound.trans hle
  have hdrift_cond : μ[fun ω ↦ ‖drift ω‖ ^ 2 | stochasticFiltration ξ k] =
      fun ω ↦ ‖drift ω‖ ^ 2 := by
    exact condExp_of_stronglyMeasurable hm
      ((continuous_norm.pow 2).measurable.comp hdrift_fmeas).stronglyMeasurable hdrift_sq_int
  have hexpand : (fun ω ↦ ‖e (k + 1) ω‖ ^ 2) =
      (fun ω ↦ ‖drift ω‖ ^ 2) - ((2 * η k) • (fun ω ↦ ⟪drift ω, noise ω⟫_ℝ)) +
        ((η k ^ 2) • (fun ω ↦ ‖noise ω‖ ^ 2)) := by
    ext ω
    have he_eq : e (k + 1) ω = drift ω - η k • noise ω := by
      dsimp only [e, drift, noise, x, xBar, y, yBar]
      rw [stochasticGomaX_succ, simplifiedGomaX_succ, stochasticGomaY_def, simplifiedGomaY_def]
      module
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [he_eq, norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hlin : μ[fun ω ↦ ‖e (k + 1) ω‖ ^ 2 | stochasticFiltration ξ k] =ᵐ[μ]
      μ[fun ω ↦ ‖drift ω‖ ^ 2 | stochasticFiltration ξ k] -
        (2 * η k) • μ[fun ω ↦ ⟪drift ω, noise ω⟫_ℝ | stochasticFiltration ξ k] +
        (η k ^ 2) • μ[fun ω ↦ ‖noise ω‖ ^ 2 | stochasticFiltration ξ k] := by
    rw [hexpand]
    have h1 := condExp_add ((hdrift_sq_int).sub (hcross_int.smul (2 * η k)))
      (hnoise_sq_int.smul (η k ^ 2)) (stochasticFiltration ξ k)
    have h2 := condExp_sub hdrift_sq_int (hcross_int.smul (2 * η k))
      (stochasticFiltration ξ k)
    have h3 := condExp_smul (μ := μ) (2 * η k) (fun ω ↦ ⟪drift ω, noise ω⟫_ℝ)
      (stochasticFiltration ξ k)
    have h4 := condExp_smul (μ := μ) (η k ^ 2) (fun ω ↦ ‖noise ω‖ ^ 2)
      (stochasticFiltration ξ k)
    filter_upwards [h1, h2, h3, h4] with ω ha hb hc hd
    simp only [Pi.add_apply, Pi.sub_apply] at ha hb ⊢
    rw [ha, hb, hc, hd]
  have hpointwise : ∀ ω, ‖drift ω‖ ^ 2 + η k ^ 2 * (σ ^ 2 + κ * ‖G (y k ω)‖ ^ 2) ≤
      q * ‖e k ω‖ ^ 2 + η k ^ 2 * σ ^ 2 + 2 * κ * η k ^ 2 * ‖G (yBar k)‖ ^ 2 := by
    intro ω
    have hβ_pos : 0 < β k := by dsimp only [β]; positivity
    have hβ_lt : β k < 1 := by dsimp only [β]; rw [div_lt_one (by positivity)]; linarith
    have h1mβ : 0 < 1 - β k := sub_pos.mpr hβ_lt
    have hy_diff : y k ω - yBar k = (1 - β k) • e k ω := by
      dsimp only [y, yBar, e]
      rw [stochasticGomaY_def, simplifiedGomaY_def]
      module
    have hmono_y : 0 ≤ ⟪G (y k ω) - G (yBar k), y k ω - yBar k⟫_ℝ :=
      hmono (y k ω) (yBar k)
    rw [hy_diff, inner_smul_right] at hmono_y
    have hmono_e : 0 ≤ ⟪G (y k ω) - G (yBar k), e k ω⟫_ℝ :=
      nonneg_of_mul_nonneg_right hmono_y h1mβ
    have hLip_y : ‖G (y k ω) - G (yBar k)‖ ^ 2 ≤ L ^ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2 := by
      have hL1 := hLip (y k ω) (yBar k)
      have hnorm_y : ‖y k ω - yBar k‖ = (1 - β k) * ‖e k ω‖ := by
        rw [hy_diff, norm_smul, Real.norm_eq_abs, abs_of_pos h1mβ]
      have hsq1 : ‖G (y k ω) - G (yBar k)‖ ^ 2 ≤ (L * ‖y k ω - yBar k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hL1 2
      rw [hnorm_y] at hsq1
      calc ‖G (y k ω) - G (yBar k)‖ ^ 2
          ≤ (L * ((1 - β k) * ‖e k ω‖)) ^ 2 := hsq1
        _ = L ^ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2 := by ring
    have hdrift_bound : ‖drift ω‖ ^ 2 ≤ (1 - β k) ^ 2 * (1 + L ^ 2 * η k ^ 2) * ‖e k ω‖ ^ 2 := by
      dsimp only [drift]
      rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1mβ, conj_trivial]
      have hη_nonneg : 0 ≤ η k := by
        have hκ_pos : 0 < κ := hOracle.kappa_pos
        dsimp only [η]
        positivity
      have hcross_ge : 0 ≤ 2 * (1 - β k) * η k * ⟪e k ω, G (y k ω) - G (yBar k)⟫_ℝ := by
        rw [real_inner_comm]
        positivity
      have hterm2 : (|η k| * ‖G (y k ω) - G (yBar k)‖) ^ 2 ≤
          (1 - β k) ^ 2 * L ^ 2 * η k ^ 2 * ‖e k ω‖ ^ 2 := by
        rw [mul_pow, sq_abs]
        calc η k ^ 2 * ‖G (y k ω) - G (yBar k)‖ ^ 2
            ≤ η k ^ 2 * (L ^ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hLip_y (sq_nonneg _)
          _ = (1 - β k) ^ 2 * L ^ 2 * η k ^ 2 * ‖e k ω‖ ^ 2 := by ring
      nlinarith
    have hGy_bound : ‖G (y k ω)‖ ^ 2 ≤
        2 * ‖G (yBar k)‖ ^ 2 + 2 * L ^ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2 := by
      have hsplit : G (y k ω) = G (yBar k) + (G (y k ω) - G (yBar k)) := by abel
      have h1 := norm_add_sq_le_two_mul_sq (G (yBar k)) (G (y k ω) - G (yBar k))
      rw [← hsplit] at h1
      linarith
    have hκ_pos : 0 ≤ κ := hOracle.kappa_pos.le
    have hη_sq : 0 ≤ η k ^ 2 := sq_nonneg _
    have hmul_Gy : η k ^ 2 * (κ * ‖G (y k ω)‖ ^ 2) ≤
        2 * κ * η k ^ 2 * ‖G (yBar k)‖ ^ 2 +
          2 * κ * (1 - β k) ^ 2 * L ^ 2 * η k ^ 2 * ‖e k ω‖ ^ 2 := by
      have h1 : η k ^ 2 * (κ * ‖G (y k ω)‖ ^ 2) ≤
          η k ^ 2 * (κ * (2 * ‖G (yBar k)‖ ^ 2 + 2 * L ^ 2 * (1 - β k) ^ 2 * ‖e k ω‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGy_bound hκ_pos) hη_sq
      linarith
    have hq_eq : (1 - β k) ^ 2 * (1 + L ^ 2 * η k ^ 2) + 2 * κ * (1 - β k) ^ 2 * L ^ 2 * η k ^ 2 =
        q := by
      dsimp only [q]
      ring
    linarith
  have hae_le : μ[fun ω ↦ ‖e (k + 1) ω‖ ^ 2 | stochasticFiltration ξ k] ≤ᵐ[μ]
      fun ω ↦ q * ‖e k ω‖ ^ 2 + η k ^ 2 * σ ^ 2 + 2 * κ * η k ^ 2 * ‖G (yBar k)‖ ^ 2 := by
    filter_upwards [hlin, hcross_cond, hnoise_cond] with ω h1 h2 h3
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 h3 ⊢
    rw [h1, hdrift_cond, h2, mul_zero, sub_zero]
    have hmul3 : η k ^ 2 * (μ[fun ω ↦ ‖noise ω‖ ^ 2 | stochasticFiltration ξ k] ω) ≤
        η k ^ 2 * (σ ^ 2 + κ * ‖G (y k ω)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
    linarith [hpointwise ω]
  have hrhs_int : Integrable
      (fun ω ↦ q * ‖e k ω‖ ^ 2 + η k ^ 2 * σ ^ 2 + 2 * κ * η k ^ 2 * ‖G (yBar k)‖ ^ 2) μ :=
    ((he_sq_int.const_mul q).add (integrable_const _)).add (integrable_const _)
  have hint_le : ∫ ω, μ[fun ω ↦ ‖e (k + 1) ω‖ ^ 2 | stochasticFiltration ξ k] ω ∂μ ≤
      ∫ ω, (q * ‖e k ω‖ ^ 2 + η k ^ 2 * σ ^ 2 + 2 * κ * η k ^ 2 * ‖G (yBar k)‖ ^ 2) ∂μ :=
    integral_mono_ae integrable_condExp hrhs_int hae_le
  rw [integral_condExp hm] at hint_le
  have hrhs_eq :
      ∫ ω, (q * ‖e k ω‖ ^ 2 + η k ^ 2 * σ ^ 2 + 2 * κ * η k ^ 2 * ‖G (yBar k)‖ ^ 2) ∂μ =
        q * (∫ ω, ‖e k ω‖ ^ 2 ∂μ) + η k ^ 2 * σ ^ 2 + 2 * κ * η k ^ 2 * ‖G (yBar k)‖ ^ 2 := by
    have h1_int : Integrable (fun ω ↦ q * ‖e k ω‖ ^ 2 + η k ^ 2 * σ ^ 2) μ :=
      (he_sq_int.const_mul q).add (integrable_const _)
    rw [integral_add h1_int (integrable_const _),
      integral_add (he_sq_int.const_mul q) (integrable_const _),
      integral_const_mul]
    simp [Measure.real]
  rw [hrhs_eq] at hint_le
  exact hint_le

/-- **Mean-square stability bound for stochastic single-query GOMA**:
For monotone $L$-Lipschitz $G$ with $G(x^\star) = 0$, a stochastic oracle $\widehat{G}$
satisfying `IsStochasticOracle ν G GHat σ κ` with $\kappa \ge 1$, and schedules
$\beta_k = \frac{1}{k+2}$ and $\eta_k = \frac{1}{L\sqrt{\kappa}(k+2)^{3/4}}$, the deviation
$e_N = x_N - \bar{x}_N$ satisfies for all $N \ge 0$:
$$\mathbb{E}\,\|x_N - \bar{x}_N\|^2 \le \frac{1}{\sqrt{N + 1}}
  \left(\frac{4\,\sigma^2}{L^2 \kappa} + 752\,\kappa\,\|x_0 - x^\star\|^2\right).$$ -/
theorem stochasticGoma_stability_bound {Ω Ξ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {G : E → E} {GHat : E → Ξ → E} {L σ κ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hOracle : IsStochasticOracle ν G GHat σ κ) (hκ : 1 ≤ κ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i))
    (hIndep : ProbabilityTheory.iIndepFun ξ μ)
    (hLaw : ∀ i, Measure.map (ξ i) μ = ν)
    (x₀ xStar : E) (hxStar : G xStar = 0) (N : ℕ) :
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ 1 / (L * Real.sqrt κ * ((j : ℝ) + 2) ^ ((3 : ℝ) / 4))
    let x := stochasticGomaX GHat x₀ β η ξ
    let xBar := simplifiedGomaX G x₀ β η
    ∫ ω, ‖x N ω - xBar N‖ ^ 2 ∂μ ≤
      (4 * σ ^ 2 / (L ^ 2 * κ) + 752 * κ * ‖x₀ - xStar‖ ^ 2) / Real.sqrt ((N : ℝ) + 1) := by
  intro β η x xBar
  let yBar := simplifiedGomaY G x₀ β η
  let S : ℝ := σ ^ 2 / (L ^ 2 * κ) + 188 * κ * ‖x₀ - xStar‖ ^ 2
  have hS_nonneg : 0 ≤ S := by
    have hσ : 0 ≤ σ := hOracle.sigma_nonneg
    positivity
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hrec : ∀ k : ℕ,
      ∫ ω, ‖x k ω - xBar k‖ ^ 2 ∂μ ≤ 4 * S / Real.sqrt ((k : ℝ) + 2) := by
    intro k
    induction k with
    | zero =>
      simp only [x, xBar, stochasticGomaX_zero, simplifiedGomaX_zero, sub_self, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
      positivity
    | succ j ih =>
      set m : ℝ := (j : ℝ) + 2
      have hm_ge : 2 ≤ m := by dsimp only [m]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have hm_pos : 0 < m := by linarith
      have hstep := stochasticGoma_one_step_expectation μ hmono hLip hL hOracle hξ hIndep
        hLaw x₀ xStar hxStar j
      dsimp only [β, η] at hstep ⊢
      have hη_sq : (1 / (L * Real.sqrt κ * m ^ ((3 : ℝ) / 4))) ^ 2 =
          1 / (L ^ 2 * κ * (m * Real.sqrt m)) :=
        eta_stoch_sq_eq hκ_pos j
      have hq_le : (1 - 1 / m) ^ 2 *
          (1 + (1 + 2 * κ) * L ^ 2 * (1 / (L * Real.sqrt κ * m ^ ((3 : ℝ) / 4))) ^ 2) ≤
          1 - 3 / (4 * m) := by
        have h1 : (1 + 2 * κ) * L ^ 2 * (1 / (L * Real.sqrt κ * m ^ ((3 : ℝ) / 4))) ^ 2 ≤
            3 / (m * Real.sqrt m) := by
          rw [hη_sq]
          have hL2 : L ^ 2 ≠ 0 := by positivity
          have hid : (1 + 2 * κ) * L ^ 2 * (1 / (L ^ 2 * κ * (m * Real.sqrt m))) =
              ((1 + 2 * κ) / κ) / (m * Real.sqrt m) := by
            field_simp
          rw [hid]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [div_le_iff₀ hκ_pos]
          linarith
        have h2 : (1 - 1 / m) ^ 2 *
            (1 + (1 + 2 * κ) * L ^ 2 * (1 / (L * Real.sqrt κ * m ^ ((3 : ℝ) / 4))) ^ 2) ≤
            (1 - 1 / m) ^ 2 * (1 + 3 / (m * Real.sqrt m)) := by
          gcongr
        exact h2.trans (contraction_factor_le m hm_ge)
      have hnoise_term1 :
          (1 / (L * Real.sqrt κ * m ^ ((3 : ℝ) / 4))) ^ 2 * σ ^ 2 =
            (σ ^ 2 / (L ^ 2 * κ)) / (m * Real.sqrt m) := by
        rw [hη_sq]
        field_simp
      have hnoise_term2 :
          2 * κ * (1 / (L * Real.sqrt κ * m ^ ((3 : ℝ) / 4))) ^ 2 * ‖G (yBar j)‖ ^ 2 ≤
            (188 * κ * ‖x₀ - xStar‖ ^ 2) / (m * Real.sqrt m) := by
        have hy_bound := simplifiedGoma_ref_y_bound hmono hLip hL hκ x₀ xStar hxStar j
        have hsqrt_ge : 1 ≤ Real.sqrt ((j : ℝ) + 1) :=
          Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
        have hy_le : ‖G (yBar j)‖ ^ 2 ≤ 94 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 := by
          calc ‖G (yBar j)‖ ^ 2
              ≤ 94 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt ((j : ℝ) + 1) := hy_bound
            _ ≤ 94 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / 1 :=
                div_le_div_of_nonneg_left (by positivity) zero_lt_one hsqrt_ge
            _ = 94 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 := div_one _
        have hpref : 2 * κ * (1 / (L * Real.sqrt κ * m ^ ((3 : ℝ) / 4))) ^ 2 =
            2 / (L ^ 2 * (m * Real.sqrt m)) := by
          rw [hη_sq]
          have hκ_ne : κ ≠ 0 := hκ_pos.ne'
          field_simp
        rw [hpref]
        calc (2 / (L ^ 2 * (m * Real.sqrt m))) * ‖G (yBar j)‖ ^ 2
            ≤ (2 / (L ^ 2 * (m * Real.sqrt m))) * (94 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2) := by
              gcongr
          _ = (188 * κ * ‖x₀ - xStar‖ ^ 2) / (m * Real.sqrt m) := by
              have hL2 : L ^ 2 ≠ 0 := by positivity
              field_simp
              ring
      have hr_nonneg : 0 ≤ ∫ ω, ‖x j ω - xBar j‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
      have hq_nonneg : 0 ≤ 1 - 3 / (4 * m) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hquad_le :
          (1 - 1 / m) ^ 2 *
              (1 + (1 + 2 * κ) * L ^ 2 * (1 / (L * Real.sqrt κ * m ^ ((3 : ℝ) / 4))) ^ 2) *
              (∫ ω, ‖x j ω - xBar j‖ ^ 2 ∂μ) ≤
            (1 - 3 / (4 * m)) * (4 * S / Real.sqrt m) :=
        mul_le_mul hq_le ih hr_nonneg hq_nonneg
      have hsum_noise :
          (1 / (L * Real.sqrt κ * m ^ ((3 : ℝ) / 4))) ^ 2 * σ ^ 2 +
              2 * κ * (1 / (L * Real.sqrt κ * m ^ ((3 : ℝ) / 4))) ^ 2 * ‖G (yBar j)‖ ^ 2 ≤
            S / (m * Real.sqrt m) := by
        rw [hnoise_term1]
        have hS_split : (σ ^ 2 / (L ^ 2 * κ)) / (m * Real.sqrt m) +
              (188 * κ * ‖x₀ - xStar‖ ^ 2) / (m * Real.sqrt m) =
            S / (m * Real.sqrt m) := by
          dsimp only [S]
          ring
        linarith
      have hj1 : (((j + 1 : ℕ) : ℝ) + 2) = m + 1 := by
        dsimp only [m]
        push_cast
        ring
      rw [hj1]
      exact (hstep.trans (by linarith)).trans (inv_sqrt_succ_step hm_pos hS_nonneg)
  have hsqrt_le : Real.sqrt ((N : ℝ) + 1) ≤ Real.sqrt ((N : ℝ) + 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) + 1) := by positivity
  have hS4 : 4 * S = 4 * σ ^ 2 / (L ^ 2 * κ) + 752 * κ * ‖x₀ - xStar‖ ^ 2 := by
    dsimp only [S]
    ring
  calc ∫ ω, ‖x N ω - xBar N‖ ^ 2 ∂μ
      ≤ 4 * S / Real.sqrt ((N : ℝ) + 2) := hrec N
    _ ≤ 4 * S / Real.sqrt ((N : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le
    _ = (4 * σ ^ 2 / (L ^ 2 * κ) + 752 * κ * ‖x₀ - xStar‖ ^ 2) / Real.sqrt ((N : ℝ) + 1) := by
        rw [hS4]

/-- **Last-iterate convergence bound for stochastic single-query GOMA ($\kappa \ge 1$)**:
Let $G : E \to E$ be monotone and $L$-Lipschitz with $G(x^\star) = 0$, and let $\widehat{G}$
be an unbiased stochastic oracle satisfying `IsStochasticOracle ν G GHat σ κ` with
$\kappa \ge 1$. Under the schedules $\beta_k = \frac{1}{k+2}$ and
$\eta_k = \frac{1}{L\sqrt{\kappa}(k+2)^{3/4}}$, for all $N \ge 0$,
$$\mathbb{E}\,\|G(x_N)\|^2 \le \frac{1570\,L^2 \kappa\,\|x_0 - x^\star\|^2}{\sqrt{N + 1}}
  + \frac{8\,\sigma^2}{\kappa\sqrt{N + 1}}.$$ -/
theorem stochasticGoma_last_iterate_bound {Ω Ξ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {G : E → E} {GHat : E → Ξ → E} {L σ κ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hOracle : IsStochasticOracle ν G GHat σ κ) (hκ : 1 ≤ κ)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i))
    (hIndep : ProbabilityTheory.iIndepFun ξ μ)
    (hLaw : ∀ i, Measure.map (ξ i) μ = ν)
    (x₀ xStar : E) (hxStar : G xStar = 0) (N : ℕ) :
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ 1 / (L * Real.sqrt κ * ((j : ℝ) + 2) ^ ((3 : ℝ) / 4))
    let x := stochasticGomaX GHat x₀ β η ξ
    ∫ ω, ‖G (x N ω)‖ ^ 2 ∂μ ≤
      1570 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt ((N : ℝ) + 1) +
        8 * σ ^ 2 / (κ * Real.sqrt ((N : ℝ) + 1)) := by
  intro β η x
  cases N with
  | zero =>
    simp only [x, stochasticGomaX_zero, Nat.cast_zero, zero_add, Real.sqrt_one, div_one, mul_one]
    have hint_eq : ∫ _ : Ω, ‖G x₀‖ ^ 2 ∂μ = ‖G x₀‖ ^ 2 := by
      simp [Measure.real]
    rw [hint_eq]
    have hGx0 : ‖G x₀‖ ^ 2 ≤ L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      have h := hLip x₀ xStar
      rw [hxStar, sub_zero] at h
      calc ‖G x₀‖ ^ 2 ≤ (L * ‖x₀ - xStar‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by ring
    have h1 : L ^ 2 * ‖x₀ - xStar‖ ^ 2 ≤ 1570 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 := by
      have h1570 : 1 ≤ 1570 * κ := by linarith
      calc L ^ 2 * ‖x₀ - xStar‖ ^ 2
          = 1 * (L ^ 2 * ‖x₀ - xStar‖ ^ 2) := (one_mul _).symm
        _ ≤ (1570 * κ) * (L ^ 2 * ‖x₀ - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h1570 (by positivity)
        _ = 1570 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 := by ring
    have h2 : 0 ≤ 8 * σ ^ 2 / κ := by
      have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
      positivity
    linarith
  | succ m =>
    let xBar := simplifiedGomaX G x₀ β η
    have hx_det := simplifiedGoma_ref_x_bound hmono hLip hL hκ x₀ xStar hxStar
      (by omega : 1 ≤ m + 1)
    have herr_int := stochasticGoma_error_sq_integrable μ hLip hL hOracle hξ hIndep hLaw
      x₀ xStar hxStar β η (m + 1)
    have herr_bound := stochasticGoma_stability_bound μ hmono hLip hL hOracle hκ hξ hIndep
      hLaw x₀ xStar hxStar (m + 1)
    have hpoint : ∀ ω, ‖G (x (m + 1) ω)‖ ^ 2 ≤
        2 * ‖G (xBar (m + 1))‖ ^ 2 + 2 * L ^ 2 * ‖x (m + 1) ω - xBar (m + 1)‖ ^ 2 := by
      intro ω
      have hsplit : G (x (m + 1) ω) =
          G (xBar (m + 1)) + (G (x (m + 1) ω) - G (xBar (m + 1))) := by
        abel
      have h1 := norm_add_sq_le_two_mul_sq (G (xBar (m + 1)))
        (G (x (m + 1) ω) - G (xBar (m + 1)))
      rw [← hsplit] at h1
      have h2 : ‖G (x (m + 1) ω) - G (xBar (m + 1))‖ ^ 2 ≤
          L ^ 2 * ‖x (m + 1) ω - xBar (m + 1)‖ ^ 2 := by
        calc ‖G (x (m + 1) ω) - G (xBar (m + 1))‖ ^ 2
            ≤ (L * ‖x (m + 1) ω - xBar (m + 1)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hLip (x (m + 1) ω) (xBar (m + 1))) 2
          _ = L ^ 2 * ‖x (m + 1) ω - xBar (m + 1)‖ ^ 2 := by ring
      linarith
    have hrhs_int : Integrable (fun ω ↦
        2 * ‖G (xBar (m + 1))‖ ^ 2 + 2 * L ^ 2 * ‖x (m + 1) ω - xBar (m + 1)‖ ^ 2) μ :=
      (integrable_const _).add (herr_int.const_mul (2 * L ^ 2))
    have hres_int := stochasticGoma_residual_sq_integrable μ hLip hL hOracle hξ hIndep hLaw
      x₀ xStar hxStar β η (m + 1)
    have hint_le : ∫ ω, ‖G (x (m + 1) ω)‖ ^ 2 ∂μ ≤
        2 * ‖G (xBar (m + 1))‖ ^ 2 + 2 * L ^ 2 * (∫ ω, ‖x (m + 1) ω - xBar (m + 1)‖ ^ 2 ∂μ) := by
      have h1 := integral_mono hres_int hrhs_int hpoint
      rw [integral_add (integrable_const _) (herr_int.const_mul (2 * L ^ 2))] at h1
      have hconst : (∫ _ : Ω, 2 * ‖G (xBar (m + 1))‖ ^ 2 ∂μ) = 2 * ‖G (xBar (m + 1))‖ ^ 2 := by
        simp [Measure.real]
      have hcm : (∫ a : Ω, 2 * L ^ 2 * ‖x (m + 1) a - xBar (m + 1)‖ ^ 2 ∂μ) =
          (2 * L ^ 2) * ∫ a : Ω, ‖x (m + 1) a - xBar (m + 1)‖ ^ 2 ∂μ :=
        integral_const_mul (2 * L ^ 2) _
      rw [hconst, hcm] at h1
      exact h1
    have hterm1 : 2 * ‖G (xBar (m + 1))‖ ^ 2 ≤
        66 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by
      calc 2 * ‖G (xBar (m + 1))‖ ^ 2
          ≤ 2 * (33 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 /
              Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) := by
            gcongr
        _ = 66 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) := by
            ring
    have hterm2 : 2 * L ^ 2 * (∫ ω, ‖x (m + 1) ω - xBar (m + 1)‖ ^ 2 ∂μ) ≤
        1504 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) +
          8 * σ ^ 2 / (κ * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) := by
      have hL_ne : L ^ 2 ≠ 0 := by positivity
      have hid : 2 * L ^ 2 * ((4 * σ ^ 2 / (L ^ 2 * κ) + 752 * κ * ‖x₀ - xStar‖ ^ 2) /
            Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) =
          1504 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) +
            8 * σ ^ 2 / (κ * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) := by
        field_simp
        ring
      calc 2 * L ^ 2 * (∫ ω, ‖x (m + 1) ω - xBar (m + 1)‖ ^ 2 ∂μ)
          ≤ 2 * L ^ 2 * ((4 * σ ^ 2 / (L ^ 2 * κ) + 752 * κ * ‖x₀ - xStar‖ ^ 2) /
              Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) := by
            gcongr
        _ = 1504 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) +
              8 * σ ^ 2 / (κ * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) :=
            hid
    have hsum_id :
        66 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) +
            (1504 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) +
              8 * σ ^ 2 / (κ * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1))) =
          1570 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1) +
            8 * σ ^ 2 / (κ * Real.sqrt (((m + 1 : ℕ) : ℝ) + 1)) := by
      ring
    linarith

/-- **Last-iterate convergence bound for stochastic single-query GOMA ($\kappa_0 > 0$)**:
For any stochastic oracle satisfying `IsStochasticOracle ν G GHat σ κ₀` with `\kappa_0 > 0`,
replacing `\kappa_0` by `\kappa = \max(\kappa_0, 1) \ge 1` preserves `IsStochasticOracle` and
yields the last-iterate rate with effective variance factor `\kappa = \max(\kappa_0, 1)`. -/
theorem stochasticGoma_last_iterate_bound_of_pos {Ω Ξ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] (μ : Measure Ω) [IsProbabilityMeasure μ] {ν : Measure Ξ}
    [IsProbabilityMeasure ν] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {G : E → E} {GHat : E → Ξ → E} {L σ κ₀ : ℝ}
    (hmono : IsMonotoneOperator G) (hLip : IsLipschitzOperator L G)
    (hL : 0 < L) (hOracle : IsStochasticOracle ν G GHat σ κ₀)
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ i, Measurable (ξ i))
    (hIndep : ProbabilityTheory.iIndepFun ξ μ)
    (hLaw : ∀ i, Measure.map (ξ i) μ = ν)
    (x₀ xStar : E) (hxStar : G xStar = 0) (N : ℕ) :
    let κ : ℝ := max κ₀ 1
    let β : ℕ → ℝ := fun j ↦ 1 / ((j : ℝ) + 2)
    let η : ℕ → ℝ := fun j ↦ 1 / (L * Real.sqrt κ * ((j : ℝ) + 2) ^ ((3 : ℝ) / 4))
    let x := stochasticGomaX GHat x₀ β η ξ
    ∫ ω, ‖G (x N ω)‖ ^ 2 ∂μ ≤
      1570 * L ^ 2 * κ * ‖x₀ - xStar‖ ^ 2 / Real.sqrt ((N : ℝ) + 1) +
        8 * σ ^ 2 / (κ * Real.sqrt ((N : ℝ) + 1)) := by
  intro κ β η x
  exact stochasticGoma_last_iterate_bound μ hmono hLip hL
    (stochasticOracle_mono_kappa hOracle (le_max_left κ₀ 1))
    (le_max_right κ₀ 1) hξ hIndep hLaw x₀ xStar hxStar N

end StochasticConvergence

end Papers.arxiv_2606_21528
