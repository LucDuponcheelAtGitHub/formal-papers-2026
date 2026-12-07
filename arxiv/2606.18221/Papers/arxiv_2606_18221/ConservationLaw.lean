module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Wang, Chi-Wang Shu, Qi Tang,
   "LGNO: A Local-Global Neural Operator for Hyperbolic Conservation Laws",
   arXiv:2606.18221 (v1), https://arxiv.org/abs/2606.18221. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.FiniteVolume.WeakConservation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conservation Laws, Control-Volume Identities, and Neural Operator Flow Maps

Mathematical formalization of Section 2 (Sections 2.1 and 2.2) of Hao Wang, Chi-Wang Shu, and Qi
Tang, *LGNO: A Local--Global Neural Operator for Hyperbolic Conservation Laws*
(`arXiv:2606.18221v2`):

1. **Classical multidimensional conservation laws (§2.1)**: `IsClassicalConservationSolution` for
   $m$-component systems in $d$ spatial dimensions, constant-state solutions, and temporal/initial
   non-solution witnesses.
2. **Control-volume integral conservation (§2.1)**: 1D compact-interval integral conservation
   (`integral_deriv_time_add_flux_sub_eq_zero`, `deriv_integral_add_flux_sub_eq_zero`) and
   multidimensional polytopal control-volume conservation via `HasCellGaussGreen`
   (`integral_deriv_time_add_cellGaussGreen_flux_eq_zero`, `hasDerivAt_setIntegral_component`,
   `deriv_integral_add_cellGaussGreen_flux_eq_zero`) instantiated on arbitrary $(n + 1)$-dimensional
   affine parallelepipeds (`deriv_integral_affineParallelepiped_add_flux_eq_zero`).
3. **Finite-volume cell averages and periodic semi-discrete flux updates (§2.1)**: exact 1D
   cell-average evolution (`deriv_cellAverageInt_eq_neg_flux_diff_div`) and periodic discrete flux
   divergences (`periodicFluxDiv`, `semiDiscreteConservativeRHS`,
   `sum_semiDiscreteConservativeRHS`).
4. **Neural operator layers and residual discrete flow maps (§2.2)**: lift--layer--project operator
   composition (`composeOperatorLayers`), Bochner integral kernel layers (`kernelIntegralOp`,
   `kernelOperatorLayer`), residual one-step flow maps (`flowMap`) bridged to
   `NumericalAnalysis.FiniteVolume.conservativeUpdate`, and empirical dataset losses
   (`empiricalFlowLoss`).

## Main declarations

- `Papers.arxiv_2606_18221.IsClassicalConservationSolution`,
  `Papers.arxiv_2606_18221.isClassicalConservationSolution_const`,
  `Papers.arxiv_2606_18221.not_isClassicalConservationSolution_const_mismatch`,
  `Papers.arxiv_2606_18221.not_isClassicalConservationSolution_linear_time`,
  `Papers.arxiv_2606_18221.deriv_integral_add_flux_sub_eq_zero`,
  `Papers.arxiv_2606_18221.deriv_integral_add_cellGaussGreen_flux_eq_zero`,
  `Papers.arxiv_2606_18221.deriv_integral_affineParallelepiped_add_flux_eq_zero`,
  `Papers.arxiv_2606_18221.deriv_cellAverageInt_eq_neg_flux_diff_div`.
- `Papers.arxiv_2606_18221.periodicFluxDiv`,
  `Papers.arxiv_2606_18221.semiDiscreteConservativeRHS`,
  `Papers.arxiv_2606_18221.sum_periodicFluxDiv`,
  `Papers.arxiv_2606_18221.sum_semiDiscreteConservativeRHS`.
- `Papers.arxiv_2606_18221.composeOperatorLayers`,
  `Papers.arxiv_2606_18221.kernelIntegralOp`,
  `Papers.arxiv_2606_18221.kernelOperatorLayer`,
  `Papers.arxiv_2606_18221.flowMap`,
  `Papers.arxiv_2606_18221.flowMap_semiDiscreteConservativeRHS_eq_conservativeUpdate`,
  `Papers.arxiv_2606_18221.empiricalFlowLoss`,
  `Papers.arxiv_2606_18221.empiricalFlowLoss_nonneg`,
  `Papers.arxiv_2606_18221.empiricalFlowLoss_eq_zero_iff`,
  `Papers.arxiv_2606_18221.empiricalFlowLoss_eq_zero_iff_eq`.

## Source correspondence

- `secs/background.tex`:
  - Section 2.1 (`\label{subsec:background_conservation}`, lines 6–59):
    `IsClassicalConservationSolution`, `deriv_integral_add_flux_sub_eq_zero`,
    `deriv_integral_add_cellGaussGreen_flux_eq_zero`,
    `deriv_integral_affineParallelepiped_add_flux_eq_zero`,
    `deriv_cellAverageInt_eq_neg_flux_diff_div`, `periodicFluxDiv`, `semiDiscreteConservativeRHS`,
    `sum_semiDiscreteConservativeRHS`.
  - Section 2.2 (`\label{sec:neural_operator_background}`, lines 70–179):
    `composeOperatorLayers`, `kernelIntegralOp`, `kernelOperatorLayer`, `flowMap`,
    `flowMap_semiDiscreteConservativeRHS_eq_conservativeUpdate`, `empiricalFlowLoss`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_18221

open MeasureTheory Set Filter Topology
open scoped Matrix
open NumericalAnalysis.FiniteVolume

section ClassicalConservationLaw

variable {d m : ℕ}

/-- Classical solution of an $m$-component system of hyperbolic conservation laws on a spatial
domain $\Omega \subseteq \mathbb{R}^d$:
$$\frac{\partial u}{\partial t}(x, t)
  + \sum_{\alpha = 1}^d \frac{\partial (f_\alpha(u))}{\partial x_\alpha}(x, t) = 0,
  \qquad x \in \Omega,\; t > 0,$$
with initial condition $u(x, 0) = u_0(x)$ for $x \in \Omega$, genuine temporal differentiability of
$s \mapsto u(x, s)$ at $t > 0$, and genuine spatial Fréchet differentiability of
$y \mapsto f_\alpha(u(y, t))$ at $x \in \Omega$ for every coordinate direction $\alpha$. -/
def IsClassicalConservationSolution
    (f : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (Ω : Set (Fin d → ℝ))
    (u₀ : (Fin d → ℝ) → (Fin m → ℝ))
    (u : (Fin d → ℝ) → ℝ → (Fin m → ℝ)) : Prop :=
  (∀ x ∈ Ω, u x 0 = u₀ x) ∧
  (∀ x ∈ Ω, ∀ t > 0,
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    ∀ α : Fin d, DifferentiableAt ℝ (fun y ↦ f α (u y t)) x) ∧
  (∀ x ∈ Ω, ∀ t > 0, ∀ c : Fin m,
    deriv (fun s ↦ u x s c) t +
      ∑ α : Fin d, fderiv ℝ (fun y ↦ f α (u y t) c) x (Pi.single α 1) = 0)

theorem isClassicalConservationSolution_def
    (f : Fin d → (Fin m → ℝ) → (Fin m → ℝ))
    (Ω : Set (Fin d → ℝ))
    (u₀ : (Fin d → ℝ) → (Fin m → ℝ))
    (u : (Fin d → ℝ) → ℝ → (Fin m → ℝ)) :
    IsClassicalConservationSolution f Ω u₀ u =
      ((∀ x ∈ Ω, u x 0 = u₀ x) ∧
      (∀ x ∈ Ω, ∀ t > 0,
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        ∀ α : Fin d, DifferentiableAt ℝ (fun y ↦ f α (u y t)) x) ∧
      (∀ x ∈ Ω, ∀ t > 0, ∀ c : Fin m,
        deriv (fun s ↦ u x s c) t +
          ∑ α : Fin d, fderiv ℝ (fun y ↦ f α (u y t) c) x (Pi.single α 1) = 0)) := by
  rfl

/-- Characterization of `IsClassicalConservationSolution` by its initial condition,
differentiability, and componentwise conservation PDE clauses on `Ω`. -/
@[simp, grind =]
theorem isClassicalConservationSolution_iff
    {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {Ω : Set (Fin d → ℝ)}
    {u₀ : (Fin d → ℝ) → (Fin m → ℝ)}
    {u : (Fin d → ℝ) → ℝ → (Fin m → ℝ)} :
    IsClassicalConservationSolution f Ω u₀ u ↔
      (∀ x ∈ Ω, u x 0 = u₀ x) ∧
      (∀ x ∈ Ω, ∀ t > 0,
        DifferentiableAt ℝ (fun s ↦ u x s) t ∧
        ∀ α : Fin d, DifferentiableAt ℝ (fun y ↦ f α (u y t)) x) ∧
      (∀ x ∈ Ω, ∀ t > 0, ∀ c : Fin m,
        deriv (fun s ↦ u x s c) t +
          ∑ α : Fin d, fderiv ℝ (fun y ↦ f α (u y t) c) x (Pi.single α 1) = 0) := by
  rfl

/-- Domain monotonicity of `IsClassicalConservationSolution`: restricting a classical solution from
`Ω₂` to `Ω₁ ⊆ Ω₂` preserves `IsClassicalConservationSolution`. -/
theorem IsClassicalConservationSolution.mono
    {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)} {Ω₁ Ω₂ : Set (Fin d → ℝ)} (hΩ : Ω₁ ⊆ Ω₂)
    {u₀ : (Fin d → ℝ) → (Fin m → ℝ)} {u : (Fin d → ℝ) → ℝ → (Fin m → ℝ)}
    (h : IsClassicalConservationSolution f Ω₂ u₀ u) :
    IsClassicalConservationSolution f Ω₁ u₀ u :=
  ⟨fun x hx ↦ h.1 x (hΩ hx), fun x hx ↦ h.2.1 x (hΩ hx), fun x hx ↦ h.2.2 x (hΩ hx)⟩

/-- Every spatially and temporally constant state $u(x, t) = u_0$ is a classical solution of the
multidimensional conservation law on any spatial domain $\Omega$ for any flux family $f$. -/
theorem isClassicalConservationSolution_const
    (f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)) (Ω : Set (Fin d → ℝ)) (c₀ : Fin m → ℝ) :
    IsClassicalConservationSolution f Ω (fun _ ↦ c₀) (fun _ _ ↦ c₀) := by
  refine ⟨fun _ _ ↦ rfl,
    fun _ _ _ _ ↦ ⟨differentiableAt_const _, fun _ ↦ differentiableAt_const _⟩,
    fun _ _ _ _ _ ↦ ?_⟩
  simp

/-- Non-tautology witness: on any nonempty spatial domain $\Omega$, distinct constant initial and
evolutionary states $c_0 \neq c_1$ do not satisfy `IsClassicalConservationSolution`. -/
theorem not_isClassicalConservationSolution_const_mismatch
    (f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)) {Ω : Set (Fin d → ℝ)} (hΩ : Ω.Nonempty)
    {c₀ c₁ : Fin m → ℝ} (hne : c₀ ≠ c₁) :
    ¬ IsClassicalConservationSolution f Ω (fun _ ↦ c₀) (fun _ _ ↦ c₁) := by
  rcases hΩ with ⟨x₀, hx₀⟩
  intro h; exact hne (h.1 x₀ hx₀).symm

/-- Non-tautology witness for the PDE clause: on any nonempty spatial domain $\Omega$ with $m > 0$,
the linearly growing uniform state $u(x, t) = (t, \dots, t)$ with zero initial datum fails
`IsClassicalConservationSolution` despite satisfying the initial condition and full smoothness. -/
theorem not_isClassicalConservationSolution_linear_time
    (f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)) {Ω : Set (Fin d → ℝ)} (hΩ : Ω.Nonempty)
    (hm : 0 < m) :
    ¬ IsClassicalConservationSolution f Ω (fun _ ↦ 0) (fun _ t _ ↦ t) := by
  rcases hΩ with ⟨x₀, hx₀⟩
  intro h
  have hpde := h.2.2 x₀ hx₀ 1 one_pos ⟨0, hm⟩
  have hdt : deriv (fun s : ℝ ↦ s) 1 = 1 := deriv_id 1
  have hfx : ∀ α : Fin d,
      fderiv ℝ (fun _ : Fin d → ℝ ↦ f α (fun _ ↦ (1 : ℝ)) ⟨0, hm⟩) x₀ (Pi.single α 1) = 0 :=
    fun α ↦ by simp
  simp only [hdt, hfx, Finset.sum_const_zero, add_zero, one_ne_zero] at hpde

end ClassicalConservationLaw

section IntegralConservation

/-- One-dimensional integral conservation identity on a compact interval $[a, b]$ ($a \le b$). -/
theorem integral_deriv_time_add_flux_sub_eq_zero {m : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {u : ℝ → ℝ → (Fin m → ℝ)}
    {a b : ℝ} (hab : a ≤ b) (t : ℝ) (c : Fin m)
    (hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (fun y ↦ f (u y t) c) x)
    (hcont_u : ContinuousOn (fun x ↦ deriv (fun s ↦ u x s c) t) (Set.Icc a b))
    (hcont_f : ContinuousOn (fun x ↦ deriv (fun y ↦ f (u y t) c) x) (Set.Icc a b))
    (hpde : ∀ x ∈ Set.Icc a b,
      deriv (fun s ↦ u x s c) t + deriv (fun y ↦ f (u y t) c) x = 0) :
    (∫ x in a..b, deriv (fun s ↦ u x s c) t) + (f (u b t) c - f (u a t) c) = 0 := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hint_u : IntervalIntegrable (fun x ↦ deriv (fun s ↦ u x s c) t) volume a b :=
    (huIcc ▸ hcont_u).intervalIntegrable
  have hint_f : IntervalIntegrable (fun x ↦ deriv (fun y ↦ f (u y t) c) x) volume a b :=
    (huIcc ▸ hcont_f).intervalIntegrable
  have hftc : ∫ x in a..b, deriv (fun y ↦ f (u y t) c) x = f (u b t) c - f (u a t) c :=
    intervalIntegral.integral_deriv_eq_sub (huIcc ▸ hdiff) hint_f
  rw [← hftc, ← intervalIntegral.integral_add hint_u hint_f]
  have hzero : ∫ x in a..b,
      (deriv (fun s ↦ u x s c) t + deriv (fun y ↦ f (u y t) c) x) = ∫ _ in a..b, (0 : ℝ) :=
    intervalIntegral.integral_congr fun x hx ↦ hpde x (huIcc ▸ hx)
  rw [hzero, intervalIntegral.integral_zero]

/-- Differentiating under the spatial integral sign on $[a, b]$ for a jointly $C^1$ field $u$. -/
theorem hasDerivAt_intervalIntegral_component {m : ℕ}
    {u : ℝ → ℝ → (Fin m → ℝ)} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (a b t : ℝ) (c : Fin m) :
    HasDerivAt (fun s ↦ ∫ x in a..b, u x s c)
      (∫ x in a..b, deriv (fun s ↦ u x s c) t) t := by
  let F : ℝ → ℝ → ℝ := fun s x ↦ u x s c
  let F' : ℝ → ℝ → ℝ := fun s x ↦ deriv (fun τ ↦ u x τ c) s
  have hFu : ContDiff ℝ 1 (Function.uncurry F) :=
    (contDiff_pi.mp hu c).comp (contDiff_snd.prodMk contDiff_fst)
  have hF'_eq : ∀ p : ℝ × ℝ, F' p.1 p.2 = fderiv ℝ (Function.uncurry F) p (1, 0) := fun p ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ, p.2)) (1, (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (((hFu.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.1 h1).deriv
  have hF'_cont : Continuous (Function.uncurry F') := by
    have heq : Function.uncurry F' = fun p ↦ fderiv ℝ (Function.uncurry F) p (1, 0) :=
      funext hF'_eq
    rw [heq]; exact (hFu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let K : Set (ℝ × ℝ) := Metric.closedBall t 1 ×ˢ Set.uIcc a b
  have hK : IsCompact K := (ProperSpace.isCompact_closedBall t 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_norm.comp hF'_cont).continuousOn
  have hs : Metric.closedBall t 1 ∈ 𝓝 t := Metric.closedBall_mem_nhds t one_pos
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (F s) (volume.restrict (Set.uIoc a b)) :=
    Eventually.of_forall fun s ↦
      (hFu.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F t) volume a b :=
    (hFu.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict (Set.uIoc a b)) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → ∀ s ∈ Metric.closedBall t 1,
      ‖F' s x‖ ≤ M :=
    Eventually.of_forall fun x hx s hs_mem ↦
      hM ⟨(s, x), ⟨hs_mem, Set.uIoc_subset_uIcc hx⟩, rfl⟩
  have h_diff : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → ∀ s ∈ Metric.closedBall t 1,
      HasDerivAt (fun τ ↦ F τ x) (F' s x) s :=
    Eventually.of_forall fun x _ s _ ↦
      ((hFu.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero s).hasDerivAt
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound intervalIntegrable_const h_diff).2

/-- Exact 1D control-volume conservation law with time derivative outside the integral:
$$\frac{\mathrm{d}}{\mathrm{d}t} \int_a^b u_c(x, t)\,\mathrm{d}x
  + \bigl(f_c(u(b, t)) - f_c(u(a, t))\bigr) = 0.$$ -/
theorem deriv_integral_add_flux_sub_eq_zero {m : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {u : ℝ → ℝ → (Fin m → ℝ)}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 (Function.uncurry u))
    {a b : ℝ} (hab : a ≤ b) (t : ℝ) (c : Fin m)
    (hpde : ∀ x ∈ Set.Icc a b,
      deriv (fun s ↦ u x s c) t + deriv (fun y ↦ f (u y t) c) x = 0) :
    deriv (fun s ↦ ∫ x in a..b, u x s c) t + (f (u b t) c - f (u a t) c) = 0 := by
  rw [(hasDerivAt_intervalIntegral_component hu a b t c).deriv]
  have hfu : ContDiff ℝ 1 (fun y : ℝ ↦ f (u y t) c) :=
    (contDiff_pi.mp hf c).comp (hu.comp (contDiff_id.prodMk contDiff_const))
  have hFu : ContDiff ℝ 1 (Function.uncurry fun s x ↦ u x s c) :=
    (contDiff_pi.mp hu c).comp (contDiff_snd.prodMk contDiff_fst)
  have hcont_u : Continuous (fun x : ℝ ↦ deriv (fun s ↦ u x s c) t) := by
    have heq : (fun x : ℝ ↦ deriv (fun s ↦ u x s c) t) =
        fun x ↦ fderiv ℝ (Function.uncurry fun s y ↦ u y s c) (t, x) (1, 0) := funext fun x ↦ by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (τ, x)) (1, (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact (((hFu.differentiable one_ne_zero (t, x)).hasFDerivAt).comp_hasDerivAt t h1).deriv
    rw [heq]
    exact ((hFu.continuous_fderiv one_ne_zero).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  exact integral_deriv_time_add_flux_sub_eq_zero hab t c
    (fun x _ ↦ hfu.differentiable one_ne_zero x) hcont_u.continuousOn
    (hfu.continuous_deriv le_rfl).continuousOn hpde

/-- Multidimensional integral conservation identity on any compact polytopal control volume
$K \subseteq \Omega \subseteq \mathbb{R}^d$ satisfying `HasCellGaussGreen`. -/
theorem integral_deriv_time_add_cellGaussGreen_flux_eq_zero {d m : ℕ}
    {Ω K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {E : Type*} [Fintype E]
    {faceInt : E → ((Fin d → ℝ) → ℝ) → ℝ} {ν : E → (Fin d → ℝ)}
    (hGG : HasCellGaussGreen K faceInt ν)
    {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : (Fin d → ℝ) → (Fin m → ℝ)}
    {u : (Fin d → ℝ) → ℝ → (Fin m → ℝ)}
    (hf : ∀ α : Fin d, ContDiff ℝ 1 (f α))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hsol : IsClassicalConservationSolution f Ω u₀ u)
    {t : ℝ} (ht : t > 0) (c : Fin m) :
    (∫ x in K, deriv (fun s ↦ u x s c) t) +
      ∑ α : Fin d, ∑ e : E, faceInt e (fun x ↦ ν e α * f α (u x t) c) = 0 := by
  have hψ : ∀ α : Fin d, ContDiff ℝ 1 (fun y : Fin d → ℝ ↦ f α (u y t) c) := fun α ↦
    (contDiff_pi.mp (hf α) c).comp (hu.comp (contDiff_id.prodMk contDiff_const))
  have hface : ∀ α : Fin d,
      ∑ e : E, faceInt e (fun x ↦ ν e α * f α (u x t) c) =
        ∫ x in K, fderiv ℝ (fun y ↦ f α (u y t) c) x (Pi.single α 1) := fun α ↦ by
    have h1 := hasCellGaussGreen_iff.mp hGG (Pi.single α 1) (fun y ↦ f α (u y t) c) (hψ α)
    simpa [Pi.single_apply, mul_comm] using h1
  simp_rw [hface]
  have hint_f : ∀ α : Fin d,
      IntegrableOn (fun x ↦ fderiv ℝ (fun y ↦ f α (u y t) c) x (Pi.single α 1)) K volume :=
    fun α ↦ (((hψ α).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).continuousOn.integrableOn_compact hK
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun α _ ↦ hint_f α]
  have huc : ContDiff ℝ 1 (Function.uncurry fun x s ↦ u x s c) := contDiff_pi.mp hu c
  have hcont_dt : Continuous (fun x : Fin d → ℝ ↦ deriv (fun s ↦ u x s c) t) := by
    have heq : (fun x : Fin d → ℝ ↦ deriv (fun s ↦ u x s c) t) =
        fun x ↦ fderiv ℝ (Function.uncurry fun y s ↦ u y s c) (x, t) (0, 1) := funext fun x ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : Fin d → ℝ), (1 : ℝ)) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact (((huc.differentiable one_ne_zero (x, t)).hasFDerivAt).comp_hasDerivAt t h1).deriv
    rw [heq]
    exact ((huc.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  have hint_dt : IntegrableOn (fun x ↦ deriv (fun s ↦ u x s c) t) K volume :=
    hcont_dt.continuousOn.integrableOn_compact hK
  have hint_sum : IntegrableOn
      (fun x ↦ ∑ α : Fin d, fderiv ℝ (fun y ↦ f α (u y t) c) x (Pi.single α 1)) K volume :=
    MeasureTheory.integrable_finsetSum Finset.univ fun α _ ↦ hint_f α
  rw [← integral_add hint_dt hint_sum]
  have hpde := (isClassicalConservationSolution_iff.mp hsol).2.2
  have hcongr : ∫ x in K,
      (deriv (fun s ↦ u x s c) t +
        ∑ α : Fin d, fderiv ℝ (fun y ↦ f α (u y t) c) x (Pi.single α 1)) =
      ∫ _ in K, (0 : ℝ) :=
    MeasureTheory.setIntegral_congr_fun hK.measurableSet fun x hx ↦ hpde x (hKΩ hx) t ht c
  rw [hcongr, integral_zero]

/-- Differentiating under the spatial set-integral sign on a compact set $K \subseteq \mathbb{R}^d$.
-/
theorem hasDerivAt_setIntegral_component {d m : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {u : (Fin d → ℝ) → ℝ → (Fin m → ℝ)} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (t : ℝ) (c : Fin m) :
    HasDerivAt (fun s ↦ ∫ x in K, u x s c)
      (∫ x in K, deriv (fun s ↦ u x s c) t) t := by
  let F : ℝ → (Fin d → ℝ) → ℝ := fun s x ↦ u x s c
  let F' : ℝ → (Fin d → ℝ) → ℝ := fun s x ↦ deriv (fun τ ↦ u x τ c) s
  have huc : ContDiff ℝ 1 (Function.uncurry fun x s ↦ u x s c) := contDiff_pi.mp hu c
  have hF'_eq : ∀ p : (Fin d → ℝ) × ℝ,
      F' p.2 p.1 = fderiv ℝ (Function.uncurry fun x s ↦ u x s c) p (0, 1) := fun p ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ (p.1, τ)) ((0 : Fin d → ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (((huc.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.2 h1).deriv
  have hF'_cont : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ F' p.2 p.1) := by
    have heq : (fun p : (Fin d → ℝ) × ℝ ↦ F' p.2 p.1) =
        fun p ↦ fderiv ℝ (Function.uncurry fun x s ↦ u x s c) p (0, 1) := funext hF'_eq
    rw [heq]; exact (huc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let Kprod : Set ((Fin d → ℝ) × ℝ) := K ×ˢ Metric.closedBall t 1
  have hKprod : IsCompact Kprod := hK.prod (ProperSpace.isCompact_closedBall t 1)
  obtain ⟨M, hM⟩ := hKprod.bddAbove_image (continuous_norm.comp hF'_cont).continuousOn
  have hs : Metric.closedBall t 1 ∈ 𝓝 t := Metric.closedBall_mem_nhds t one_pos
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) (volume.restrict K) :=
    Eventually.of_forall fun s ↦
      (huc.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (F t) (volume.restrict K) :=
    (huc.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact hK
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict K) :=
    (hF'_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂volume.restrict K, ∀ s ∈ Metric.closedBall t 1, ‖F' s x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx s hs_mem
    exact hM ⟨(x, s), ⟨hx, hs_mem⟩, rfl⟩
  have hM_int : Integrable (fun _ : Fin d → ℝ ↦ M) (volume.restrict K) :=
    integrableOn_const hK.measure_lt_top.ne
  have h_diff : ∀ᵐ x ∂volume.restrict K, ∀ s ∈ Metric.closedBall t 1,
      HasDerivAt (fun τ ↦ F τ x) (F' s x) s :=
    Eventually.of_forall fun x s _ ↦
      ((huc.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero s).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound hM_int h_diff).2

/-- Exact multidimensional control-volume conservation law with the time derivative outside the
spatial integral on any compact polytopal control volume $K \subseteq \Omega \subseteq \mathbb{R}^d$
satisfying `HasCellGaussGreen`. -/
theorem deriv_integral_add_cellGaussGreen_flux_eq_zero {d m : ℕ}
    {Ω K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {E : Type*} [Fintype E]
    {faceInt : E → ((Fin d → ℝ) → ℝ) → ℝ} {ν : E → (Fin d → ℝ)}
    (hGG : HasCellGaussGreen K faceInt ν)
    {f : Fin d → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : (Fin d → ℝ) → (Fin m → ℝ)}
    {u : (Fin d → ℝ) → ℝ → (Fin m → ℝ)}
    (hf : ∀ α : Fin d, ContDiff ℝ 1 (f α))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hsol : IsClassicalConservationSolution f Ω u₀ u)
    {t : ℝ} (ht : t > 0) (c : Fin m) :
    deriv (fun s ↦ ∫ x in K, u x s c) t +
      ∑ α : Fin d, ∑ e : E, faceInt e (fun x ↦ ν e α * f α (u x t) c) = 0 := by
  rw [(hasDerivAt_setIntegral_component hK hu t c).deriv]
  exact integral_deriv_time_add_cellGaussGreen_flux_eq_zero hK hKΩ hGG hf hu hsol ht c

/-- Concrete multidimensional control-volume conservation law on every nondegenerate
$(n + 1)$-dimensional affine parallelepiped $p + L([0, 1]^{n + 1}) \subseteq \Omega$. -/
theorem deriv_integral_affineParallelepiped_add_flux_eq_zero {n m : ℕ}
    (L : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (p : Fin (n + 1) → ℝ)
    {Ω : Set (Fin (n + 1) → ℝ)}
    (hKΩ : (fun y ↦ p + L y) '' Set.Icc (0 : Fin (n + 1) → ℝ) 1 ⊆ Ω)
    {f : Fin (n + 1) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : (Fin (n + 1) → ℝ) → (Fin m → ℝ)}
    {u : (Fin (n + 1) → ℝ) → ℝ → (Fin m → ℝ)}
    (hf : ∀ α : Fin (n + 1), ContDiff ℝ 1 (f α))
    (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hsol : IsClassicalConservationSolution f Ω u₀ u)
    {t : ℝ} (ht : t > 0) (c : Fin m) :
    deriv (fun s ↦ ∫ x in (fun y ↦ p + L y) '' Set.Icc (0 : Fin (n + 1) → ℝ) 1, u x s c) t +
      ∑ α : Fin (n + 1), ∑ e : Fin (n + 1) × Bool,
        parallelepipedFaceInt L p e
          (fun x ↦ parallelepipedFaceNormal L e α * f α (u x t) c) = 0 :=
  deriv_integral_add_cellGaussGreen_flux_eq_zero
    (isCompact_Icc.image (continuous_const.add L.continuous)) hKΩ
    (hasCellGaussGreen_affineParallelepiped L p)
    hf hu hsol ht c

/-- Exact semi-discrete evolution of 1D cell averages `cellAverageInt` on cell
$I_j = [x_{j - 1/2}, x_{j + 1/2}]$ of positive width $\Delta x > 0$. -/
theorem deriv_cellAverageInt_eq_neg_flux_diff_div {m : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {u : ℝ → ℝ → (Fin m → ℝ)}
    (hf : ContDiff ℝ 1 f) (hu : ContDiff ℝ 1 (Function.uncurry u))
    {dx : ℝ} (hdx : 0 < dx) (j : ℤ) (t : ℝ) (c : Fin m)
    (hpde : ∀ x ∈ Set.Icc (cellLeftEdge dx j) (cellRightEdge dx j),
      deriv (fun s ↦ u x s c) t + deriv (fun y ↦ f (u y t) c) x = 0) :
    deriv (fun s ↦ cellAverageInt dx (fun x ↦ u x s c) j) t =
      -((f (u (cellRightEdge dx j) t) c - f (u (cellLeftEdge dx j) t) c) / dx) := by
  have hfun : (fun s ↦ cellAverageInt dx (fun x ↦ u x s c) j) =
      fun s ↦ dx⁻¹ * ∫ x in cellLeftEdge dx j..cellRightEdge dx j, u x s c :=
    funext fun s ↦ by rw [cellAverageInt_def, smul_eq_mul]
  rw [hfun]
  have hd_int := hasDerivAt_intervalIntegral_component hu (cellLeftEdge dx j) (cellRightEdge dx j)
    t c
  rw [(hd_int.const_mul dx⁻¹).deriv]
  have hcons := deriv_integral_add_flux_sub_eq_zero hf hu
    (cellLeftEdge_lt_cellRightEdge hdx j).le t c hpde
  rw [hd_int.deriv] at hcons
  have heq : ∫ x in cellLeftEdge dx j..cellRightEdge dx j, deriv (fun s ↦ u x s c) t =
      -(f (u (cellRightEdge dx j) t) c - f (u (cellLeftEdge dx j) t) c) := by linarith
  rw [heq]; ring

end IntegralConservation

section PeriodicSemiDiscrete

/-- Periodic discrete flux divergence $(\widehat{f}_{j + 1, c} - \widehat{f}_{j, c}) / \Delta x$ on
a uniform periodic grid indexed by `ZMod N`, where `fHat j` is the numerical flux at $x_{j-1/2}$
and `fHat (j + 1)` is the numerical flux at $x_{j+1/2}$. -/
noncomputable def periodicFluxDiv {N m : ℕ} (dx : ℝ)
    (fHat : ZMod N → Fin m → ℝ) (j : ZMod N) (c : Fin m) : ℝ :=
  (fHat (j + 1) c - fHat j c) / dx

theorem periodicFluxDiv_def {N m : ℕ} (dx : ℝ)
    (fHat : ZMod N → Fin m → ℝ) (j : ZMod N) (c : Fin m) :
    periodicFluxDiv dx fHat j c = (fHat (j + 1) c - fHat j c) / dx := by rfl

@[simp, grind =]
theorem periodicFluxDiv_zero_flux {N m : ℕ} (dx : ℝ) (j : ZMod N) (c : Fin m) :
    periodicFluxDiv dx (0 : ZMod N → Fin m → ℝ) j c = 0 := by simp [periodicFluxDiv_def]

@[simp]
theorem periodicFluxDiv_const {N m : ℕ} (dx : ℝ) (a : Fin m → ℝ) (j : ZMod N) (c : Fin m) :
    periodicFluxDiv dx (fun _ : ZMod N ↦ a) j c = 0 := by simp [periodicFluxDiv_def]

/-- Semi-discrete conservative right-hand side
$-\frac{1}{\Delta x}(\widehat{f}_{j + 1, c} - \widehat{f}_{j, c})$ on a periodic 1D grid `ZMod N`.
-/
noncomputable def semiDiscreteConservativeRHS {N m : ℕ} (dx : ℝ)
    (fHat : ZMod N → Fin m → ℝ) (j : ZMod N) (c : Fin m) : ℝ :=
  -periodicFluxDiv dx fHat j c

theorem semiDiscreteConservativeRHS_def {N m : ℕ} (dx : ℝ)
    (fHat : ZMod N → Fin m → ℝ) (j : ZMod N) (c : Fin m) :
    semiDiscreteConservativeRHS dx fHat j c = -periodicFluxDiv dx fHat j c := by rfl

@[simp]
theorem semiDiscreteConservativeRHS_const {N m : ℕ} (dx : ℝ) (a : Fin m → ℝ)
    (j : ZMod N) (c : Fin m) :
    semiDiscreteConservativeRHS dx (fun _ : ZMod N ↦ a) j c = 0 := by
  simp [semiDiscreteConservativeRHS_def]

/-- Exact periodic telescoping sum for `periodicFluxDiv` over `ZMod N`. -/
@[simp]
theorem sum_periodicFluxDiv {N m : ℕ} [NeZero N] (dx : ℝ)
    (fHat : ZMod N → Fin m → ℝ) (c : Fin m) :
    ∑ j : ZMod N, periodicFluxDiv dx fHat j c = 0 := by
  simp_rw [periodicFluxDiv_def, ← Finset.sum_div, Finset.sum_sub_distrib]
  have hshift : (∑ j : ZMod N, fHat (j + 1) c) = ∑ j : ZMod N, fHat j c :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun j ↦ fHat j c)
  rw [hshift, sub_self, zero_div]

/-- Exact periodic telescoping conservation for `semiDiscreteConservativeRHS` over `ZMod N`. -/
@[simp]
theorem sum_semiDiscreteConservativeRHS {N m : ℕ} [NeZero N] (dx : ℝ)
    (fHat : ZMod N → Fin m → ℝ) (c : Fin m) :
    ∑ j : ZMod N, semiDiscreteConservativeRHS dx fHat j c = 0 := by
  simp_rw [semiDiscreteConservativeRHS_def, Finset.sum_neg_distrib, sum_periodicFluxDiv, neg_zero]

end PeriodicSemiDiscrete

/-! ### 4. Neural Operator Architecture, Kernel Integral Layer, and Residual Flow Map (§2.2) -/

section OperatorArchitecture

/-- Lift--layer--project neural operator architecture
$\mathcal{G}(a) = (Q \circ \mathcal{L}_{L - 1} \circ \cdots \circ \mathcal{L}_0 \circ P)(a)$. -/
def composeOperatorLayers {X Z Y : Type*}
    (P : X → Z) (layers : List (Z → Z)) (Q : Z → Y) (a : X) : Y :=
  Q (layers.foldl (fun z L ↦ L z) (P a))

theorem composeOperatorLayers_def {X Z Y : Type*}
    (P : X → Z) (layers : List (Z → Z)) (Q : Z → Y) (a : X) :
    composeOperatorLayers P layers Q a = Q (layers.foldl (fun z L ↦ L z) (P a)) := by rfl

@[simp, grind =]
theorem composeOperatorLayers_nil {X Z Y : Type*} (P : X → Z) (Q : Z → Y) (a : X) :
    composeOperatorLayers P [] Q a = Q (P a) := by rfl

@[simp, grind =]
theorem composeOperatorLayers_cons {X Z Y : Type*}
    (P : X → Z) (L : Z → Z) (Ls : List (Z → Z)) (Q : Z → Y) (a : X) :
    composeOperatorLayers P (L :: Ls) Q a = composeOperatorLayers L Ls Q (P a) := by rfl

/-- Concatenation law for `composeOperatorLayers`. -/
theorem composeOperatorLayers_append {X Z Y : Type*}
    (P : X → Z) (Ls₁ Ls₂ : List (Z → Z)) (Q : Z → Y) (a : X) :
    composeOperatorLayers P (Ls₁ ++ Ls₂) Q a =
      composeOperatorLayers (composeOperatorLayers P Ls₁ id) Ls₂ Q a := by
  simp [composeOperatorLayers_def, List.foldl_append]

end OperatorArchitecture

section KernelOperatorLayer

variable {Ω : Type*} [MeasurableSpace Ω] {dOut dIn : ℕ}

/-- Matrix-valued Bochner integral kernel operator
$(\mathcal{K} v)(x)_i = \int_\Omega (\kappa(x, y)\,v(y))_i\,\mathrm{d}\mu(y)$. -/
noncomputable def kernelIntegralOp
    (μ : Measure Ω) (κ : Ω → Ω → Matrix (Fin dOut) (Fin dIn) ℝ)
    (v : Ω → Fin dIn → ℝ) (x : Ω) : Fin dOut → ℝ :=
  fun i ↦ ∫ y, (κ x y *ᵥ v y) i ∂μ

theorem kernelIntegralOp_def
    (μ : Measure Ω) (κ : Ω → Ω → Matrix (Fin dOut) (Fin dIn) ℝ)
    (v : Ω → Fin dIn → ℝ) (x : Ω) :
    kernelIntegralOp μ κ v x = fun i ↦ ∫ y, (κ x y *ᵥ v y) i ∂μ := by rfl

@[simp, grind =]
theorem kernelIntegralOp_apply
    (μ : Measure Ω) (κ : Ω → Ω → Matrix (Fin dOut) (Fin dIn) ℝ)
    (v : Ω → Fin dIn → ℝ) (x : Ω) (i : Fin dOut) :
    kernelIntegralOp μ κ v x i = ∫ y, (κ x y *ᵥ v y) i ∂μ := by rfl

@[simp, grind =]
theorem kernelIntegralOp_zero_right
    (μ : Measure Ω) (κ : Ω → Ω → Matrix (Fin dOut) (Fin dIn) ℝ) (x : Ω) :
    kernelIntegralOp μ κ 0 x = 0 := by ext i; simp

@[simp, grind =]
theorem kernelIntegralOp_zero_kernel
    (μ : Measure Ω) (v : Ω → Fin dIn → ℝ) (x : Ω) :
    kernelIntegralOp μ (0 : Ω → Ω → Matrix (Fin dOut) (Fin dIn) ℝ) v x = 0 := by ext i; simp

/-- Scalar homogeneity of `kernelIntegralOp`. -/
theorem kernelIntegralOp_smul
    (μ : Measure Ω) (κ : Ω → Ω → Matrix (Fin dOut) (Fin dIn) ℝ)
    (r : ℝ) (v : Ω → Fin dIn → ℝ) (x : Ω) :
    kernelIntegralOp μ κ (r • v) x = r • kernelIntegralOp μ κ v x := by
  ext i
  simp only [kernelIntegralOp_apply, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul,
    integral_const_mul]

/-- Additivity of `kernelIntegralOp` under channelwise Bochner integrability. -/
theorem kernelIntegralOp_add
    (μ : Measure Ω) (κ : Ω → Ω → Matrix (Fin dOut) (Fin dIn) ℝ)
    {v₁ v₂ : Ω → Fin dIn → ℝ} {x : Ω}
    (hv₁ : ∀ i : Fin dOut, Integrable (fun y ↦ (κ x y *ᵥ v₁ y) i) μ)
    (hv₂ : ∀ i : Fin dOut, Integrable (fun y ↦ (κ x y *ᵥ v₂ y) i) μ) :
    kernelIntegralOp μ κ (v₁ + v₂) x =
      kernelIntegralOp μ κ v₁ x + kernelIntegralOp μ κ v₂ x := by
  ext i
  simp only [kernelIntegralOp_apply, Pi.add_apply, Matrix.mulVec_add]
  exact integral_add (hv₁ i) (hv₂ i)

/-- Full real linearity of `kernelIntegralOp` under channelwise Bochner integrability. -/
theorem kernelIntegralOp_linear_comb
    (μ : Measure Ω) (κ : Ω → Ω → Matrix (Fin dOut) (Fin dIn) ℝ)
    (r₁ r₂ : ℝ) {v₁ v₂ : Ω → Fin dIn → ℝ} {x : Ω}
    (hv₁ : ∀ i : Fin dOut, Integrable (fun y ↦ (κ x y *ᵥ v₁ y) i) μ)
    (hv₂ : ∀ i : Fin dOut, Integrable (fun y ↦ (κ x y *ᵥ v₂ y) i) μ) :
    kernelIntegralOp μ κ (r₁ • v₁ + r₂ • v₂) x =
      r₁ • kernelIntegralOp μ κ v₁ x + r₂ • kernelIntegralOp μ κ v₂ x := by
  have hr₁ : ∀ i : Fin dOut, Integrable (fun y ↦ (κ x y *ᵥ (r₁ • v₁) y) i) μ := fun i ↦ by
    simpa [Matrix.mulVec_smul] using (hv₁ i).const_mul r₁
  have hr₂ : ∀ i : Fin dOut, Integrable (fun y ↦ (κ x y *ᵥ (r₂ • v₂) y) i) μ := fun i ↦ by
    simpa [Matrix.mulVec_smul] using (hv₂ i).const_mul r₂
  rw [kernelIntegralOp_add μ κ hr₁ hr₂, kernelIntegralOp_smul, kernelIntegralOp_smul]

/-- Standard neural operator hidden layer
$(\mathcal{L} v)(x)_i = \sigma\bigl((W\,v(x) + (\mathcal{K} v)(x))_i\bigr)$. -/
noncomputable def kernelOperatorLayer
    (σ : ℝ → ℝ) (W : Matrix (Fin dOut) (Fin dIn) ℝ) (μ : Measure Ω)
    (κ : Ω → Ω → Matrix (Fin dOut) (Fin dIn) ℝ)
    (v : Ω → Fin dIn → ℝ) (x : Ω) : Fin dOut → ℝ :=
  fun i ↦ σ ((W *ᵥ v x + kernelIntegralOp μ κ v x) i)

theorem kernelOperatorLayer_def
    (σ : ℝ → ℝ) (W : Matrix (Fin dOut) (Fin dIn) ℝ) (μ : Measure Ω)
    (κ : Ω → Ω → Matrix (Fin dOut) (Fin dIn) ℝ)
    (v : Ω → Fin dIn → ℝ) (x : Ω) :
    kernelOperatorLayer σ W μ κ v x =
      fun i ↦ σ ((W *ᵥ v x + kernelIntegralOp μ κ v x) i) := by rfl

@[simp, grind =]
theorem kernelOperatorLayer_apply
    (σ : ℝ → ℝ) (W : Matrix (Fin dOut) (Fin dIn) ℝ) (μ : Measure Ω)
    (κ : Ω → Ω → Matrix (Fin dOut) (Fin dIn) ℝ)
    (v : Ω → Fin dIn → ℝ) (x : Ω) (i : Fin dOut) :
    kernelOperatorLayer σ W μ κ v x i =
      σ ((W *ᵥ v x) i + ∫ y, (κ x y *ᵥ v y) i ∂μ) := by rfl

end KernelOperatorLayer

section ResidualFlowMap

/-- Residual discrete one-step flow map $\mathcal{G}(u) = u + \Delta t \cdot \Phi(u)$. -/
def flowMap {α : Type*} [Add α] [SMul ℝ α] (dt : ℝ) (Φ : α → α) (u : α) : α :=
  u + dt • Φ u

theorem flowMap_def {α : Type*} [Add α] [SMul ℝ α] (dt : ℝ) (Φ : α → α) (u : α) :
    flowMap dt Φ u = u + dt • Φ u := by rfl

@[simp, grind =]
theorem flowMap_zero_dt {α : Type*} [AddCommMonoid α] [Module ℝ α] (Φ : α → α) (u : α) :
    flowMap 0 Φ u = u := by simp [flowMap_def]

@[simp, grind =]
theorem flowMap_zero_increment {α : Type*} [AddCommMonoid α] [Module ℝ α] (dt : ℝ) (u : α) :
    flowMap dt (fun _ ↦ (0 : α)) u = u := by simp [flowMap_def]

@[simp, grind =]
theorem iterate_flowMap_zero_dt {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (Φ : α → α) (n : ℕ) (u : α) :
    (flowMap 0 Φ)^[n] u = u := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, flowMap_zero_dt]

/-- Exact $n$-step rollout of `flowMap` for a constant increment $\Phi(u) = c$. -/
theorem iterate_flowMap_const_increment {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (dt : ℝ) (c : α) (n : ℕ) (u : α) :
    (flowMap dt (fun _ ↦ c))^[n] u = u + ((n : ℝ) * dt) • c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, flowMap_def, add_assoc, ← add_smul, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]

/-- Explicit forward-Euler step of `semiDiscreteConservativeRHS` via `flowMap` agrees on every
integer index $k \in \mathbb{Z}$ with `NumericalAnalysis.FiniteVolume.conservativeUpdate`. -/
theorem flowMap_semiDiscreteConservativeRHS_eq_conservativeUpdate {N m : ℕ}
    (dt dx : ℝ) (u fHat : ZMod N → Fin m → ℝ) (k : ℤ) :
    flowMap dt (fun _ ↦ semiDiscreteConservativeRHS dx fHat) u (k : ZMod N) =
      conservativeUpdate dt dx (fun i : ℤ ↦ u (i : ZMod N))
        (fun i : ℤ ↦ fHat ((i : ZMod N) + 1)) k := by
  ext c
  have hidx : (((k - 1 : ℤ) : ZMod N) + 1) = (k : ZMod N) := by
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel]
  simp only [flowMap_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    semiDiscreteConservativeRHS_def, periodicFluxDiv_def, conservativeUpdate_def, Pi.sub_apply,
    hidx]
  ring

/-- Empirical one-step flow-map training loss
$\mathcal{L}(G) = \frac{1}{N} \sum_{i = 1}^N d_X(G(u_i), v_i)$. -/
noncomputable def empiricalFlowLoss {α : Type*} (dX : α → α → ℝ) {N : ℕ}
    (G : α → α) (uData vData : Fin N → α) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, dX (G (uData i)) (vData i)

theorem empiricalFlowLoss_def {α : Type*} (dX : α → α → ℝ) {N : ℕ}
    (G : α → α) (uData vData : Fin N → α) :
    empiricalFlowLoss dX G uData vData =
      (N : ℝ)⁻¹ * ∑ i : Fin N, dX (G (uData i)) (vData i) := by rfl

@[simp, grind =]
theorem empiricalFlowLoss_zero_samples {α : Type*} (dX : α → α → ℝ)
    (G : α → α) (uData vData : Fin 0 → α) :
    empiricalFlowLoss dX G uData vData = 0 := by simp [empiricalFlowLoss_def]

/-- Nonnegativity of `empiricalFlowLoss` whenever $d_X \ge 0$. -/
theorem empiricalFlowLoss_nonneg {α : Type*} {dX : α → α → ℝ}
    (hdX : ∀ x y, 0 ≤ dX x y) {N : ℕ} (G : α → α) (uData vData : Fin N → α) :
    0 ≤ empiricalFlowLoss dX G uData vData :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ hdX (G (uData i)) (vData i))

/-- For $N \neq 0$ and $d_X \ge 0$, `empiricalFlowLoss` vanishes iff every sample error vanishes. -/
theorem empiricalFlowLoss_eq_zero_iff {α : Type*} {dX : α → α → ℝ}
    (hdX : ∀ x y, 0 ≤ dX x y) {N : ℕ} [NeZero N]
    (G : α → α) (uData vData : Fin N → α) :
    empiricalFlowLoss dX G uData vData = 0 ↔
      ∀ i : Fin N, dX (G (uData i)) (vData i) = 0 := by
  rw [empiricalFlowLoss_def, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero,
    or_iff_right (NeZero.ne N),
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hdX (G (uData i)) (vData i)]
  simp

/-- When $d_X \ge 0$ separates points and $N \neq 0$, `empiricalFlowLoss = 0` iff $G(u_i) = v_i$. -/
theorem empiricalFlowLoss_eq_zero_iff_eq {α : Type*} {dX : α → α → ℝ}
    (hdX : ∀ x y, 0 ≤ dX x y) (hsep : ∀ x y, dX x y = 0 ↔ x = y)
    {N : ℕ} [NeZero N] (G : α → α) (uData vData : Fin N → α) :
    empiricalFlowLoss dX G uData vData = 0 ↔ ∀ i : Fin N, G (uData i) = vData i := by
  simp_rw [empiricalFlowLoss_eq_zero_iff hdX, hsep]

end ResidualFlowMap

end Papers.arxiv_2606_18221
