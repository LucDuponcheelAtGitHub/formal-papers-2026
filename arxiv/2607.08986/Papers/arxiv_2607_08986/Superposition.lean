module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph K. Miller, "A Formalization of the
   Mean-Field Derivation of the Vlasov Equation", arXiv:2607.08986 (v2),
   https://arxiv.org/abs/2607.08986. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08986.VariationalEquation

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-!
# The Short-Window Superposition Principle for Weak Vlasov Solutions

This module formalizes the weak-to-Lagrangian superposition principle for the Vlasov equation
on phase space $\mathbb{R}^d \times \mathbb{R}^d$ under the $C^2$ interaction potential class
`AssW2`, proved in Lean under standard Lean axioms, together with a concrete two-particle
harmonic oscillator non-vacuity witness (`weak_isLagrangianVlasovSolutionOn_nonvacuous`) from
Joseph K. Miller, *A Formalization of the Mean-Field Derivation of the Vlasov Equation*
(`arXiv:2607.08986v2`).

## Main declarations

* `Papers.arxiv_2607_08986.transportedTestFunction`: the backward-transported test function
  $\psi(s, z) = \varphi_0(\Phi_{s \to t}(z))$, with `transportedTestFunction_def`,
  `transportedTestFunction_self`, `contDiff_transportedTestFunction`,
  `hasFDerivAt_transportedTestFunction`, `hasCompactSupport_transportedTestFunction`, and
  `hasDerivAt_transportedTestFunction_time`.
* `Papers.arxiv_2607_08986.transport_identity`: the dual Liouville transport cancellation
  identity along `twoParamFlow` on $[0, T]$.
* `Papers.arxiv_2607_08986.weakEvolutionEqOn_of_contDiff_one`: extension of `WeakEvolutionEqOn`
  from $C^\infty_c$ to $C^1_c$ test functions via Friedrichs mollification.
* `Papers.arxiv_2607_08986.exists_uniform_closedBall_tsupport_transportedTestFunction` and
  `Papers.arxiv_2607_08986.diagonal_chain_rule`: uniform compact support enclosure and vanishing
  of the diagonal time derivative $\frac{d}{ds} \int \psi(s, z)\,df_s(z) = 0$.
* `Papers.arxiv_2607_08986.dual_transport_uniqueness` and
  `Papers.arxiv_2607_08986.weak_isLagrangianVlasovSolutionOn`: equality of integrals against
  $C^\infty_c$ test functions and the short-window superposition principle under `AssW2` and
  $L T^2 < 1$.
* `Papers.arxiv_2607_08986.weak_isLagrangianVlasovSolutionOn_nonvacuous`: concrete non-vacuity
  witness on the two-particle symmetric harmonic oscillator ($W(x) = \frac{1}{2}\|x\|^2$, $L = 1$,
  $T = 1/2$).

## Source correspondence

* Section 1.3, Theorem 1.7 (`\label{thm:superposition}`), Section 3.4
  (`\label{ssec:superposition}`), lines 951–1000, and Appendix A lines 1316–1338 ->
  `transportedTestFunction`, `transport_identity`, `weakEvolutionEqOn_of_contDiff_one`,
  `diagonal_chain_rule`, `dual_transport_uniqueness`, `weak_isLagrangianVlasovSolutionOn`
-/

public section

open MeasureTheory Filter Topology Set Function intervalIntegral ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Topology Convolution Pointwise CompactlySupported
open BoundedContinuousFunction

noncomputable section

namespace Papers.arxiv_2607_08986

/-! ### Backward-Transported Test Function and Liouville Cancellation -/

private theorem fderiv_phaseSpace_apply_eq_inner_gradient {d : ℕ}
    {φ : PhaseSpace d → ℝ} {z : PhaseSpace d} (hφ : DifferentiableAt ℝ φ z)
    (w : PhaseSpace d) :
    fderiv ℝ φ z w =
      inner ℝ w.1 (gradient (fun x ↦ φ (x, z.2)) z.1) +
      inner ℝ w.2 (gradient (fun v ↦ φ (z.1, v)) z.2) := by
  have hx : HasFDerivAt (fun x : PhysSpace d ↦ φ (x, z.2))
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (PhysSpace d) (PhysSpace d))) z.1 :=
    hφ.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  have hv : HasFDerivAt (fun v : PhysSpace d ↦ φ (z.1, v))
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ (PhysSpace d) (PhysSpace d))) z.2 :=
    hφ.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have hgx : inner ℝ w.1 (gradient (fun x ↦ φ (x, z.2)) z.1) = fderiv ℝ φ z (w.1, 0) := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hx.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  have hgv : inner ℝ w.2 (gradient (fun v ↦ φ (z.1, v)) z.2) = fderiv ℝ φ z (0, w.2) := by
    rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply, hv.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [hgx, hgv, ← map_add]
  congr 1; ext <;> simp

/-- **Backward-transported test function $\psi(s, z) := \varphi_0(\Phi_{s \to t}(z))$.** -/
def transportedTestFunction {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (φ₀ : PhaseSpace d → ℝ)
    (t s : ℝ) (z : PhaseSpace d) : ℝ :=
  φ₀ (twoParamFlow gradW f T s t z)

/-- Definitional unfolding of `transportedTestFunction`. -/
theorem transportedTestFunction_def {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (φ₀ : PhaseSpace d → ℝ)
    (t s : ℝ) (z : PhaseSpace d) :
    transportedTestFunction gradW f T φ₀ t s z = φ₀ (twoParamFlow gradW f T s t z) := by rfl

/-- At $s = t$, `transportedTestFunction` evaluates to $\varphi_0(z)$. -/
@[simp, grind =]
theorem transportedTestFunction_self {d : ℕ} (gradW : PhysSpace d → PhysSpace d)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (φ₀ : PhaseSpace d → ℝ)
    (t : ℝ) (z : PhaseSpace d) :
    transportedTestFunction gradW f T φ₀ t t z = φ₀ z := by
  rw [transportedTestFunction_def, twoParamFlow_self]

section TransportedTestFunction

variable {d : ℕ} (W : PhysSpace d → ℝ) [AssW2 W]
  {gradW : PhysSpace d → PhysSpace d} (hgradW : ∀ x, gradW x = gradient W x)
  {L : NNReal} (hL : LipschitzWith L gradW)
  {f : ℝ → Measure (PhaseSpace d)} {T : ℝ} (hT : 0 ≤ T)
  (hf_mom : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t))
  (hf_cont : ∀ x, Continuous (fun t ↦ convolveFunctionMeasure gradW (spatialMarginal (f t)) x))
  (hf_cont_deriv : ContinuousOn
    (fun p : ℝ × PhysSpace d ↦
      ∫ y, fderiv ℝ gradW (p.2 - y) ∂(spatialMarginal (f p.1)))
    (Set.Icc 0 T ×ˢ (Set.univ : Set (PhysSpace d))))

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
/-- For each time $s$, $z \mapsto \psi(s, z)$ is $C^1$ on `PhaseSpace d` whenever $\varphi_0$ is
$C^1$. -/
theorem contDiff_transportedTestFunction {φ₀ : PhaseSpace d → ℝ} (hφ₀ : ContDiff ℝ 1 φ₀)
    (t s : ℝ) :
    ContDiff ℝ 1 (transportedTestFunction gradW f T φ₀ t s) :=
  hφ₀.comp (contDiff_twoParamFlow W hgradW hL hT hf_mom hf_cont hf_cont_deriv s t)

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
/-- Spatial-velocity Fréchet derivative of `transportedTestFunction`. -/
theorem hasFDerivAt_transportedTestFunction {φ₀ : PhaseSpace d → ℝ} (hφ₀ : ContDiff ℝ 1 φ₀)
    (t s : ℝ) (z : PhaseSpace d) :
    HasFDerivAt (transportedTestFunction gradW f T φ₀ t s)
      ((fderiv ℝ φ₀ (twoParamFlow gradW f T s t z)).comp
        (fundamentalMatrix gradW f T s t z)) z :=
  ((hφ₀.differentiable one_ne_zero) (twoParamFlow gradW f T s t z)).hasFDerivAt.comp z
    (charFlow_hasFDerivAt_in_initialPoint W hgradW hL hT hf_mom hf_cont hf_cont_deriv s t z)

include hL hT hf_mom hf_cont in
/-- For each time $s$, $z \mapsto \psi(s, z)$ has compact support whenever $\varphi_0$ has compact
support. -/
theorem hasCompactSupport_transportedTestFunction {φ₀ : PhaseSpace d → ℝ}
    (hsupp : HasCompactSupport φ₀) (t s : ℝ) :
    HasCompactSupport (transportedTestFunction gradW f T φ₀ t s) := by
  have heq : transportedTestFunction gradW f T φ₀ t s =
      φ₀ ∘ (twoParamFlowHomeomorph hL hT hf_mom hf_cont s t) := by
    funext z
    rw [Function.comp_apply, twoParamFlowHomeomorph_apply, transportedTestFunction_def]
  rw [heq]
  exact hsupp.comp_homeomorph (twoParamFlowHomeomorph hL hT hf_mom hf_cont s t)

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
/-- Time derivative of `transportedTestFunction` with respect to $s$. -/
theorem hasDerivAt_transportedTestFunction_time {φ₀ : PhaseSpace d → ℝ} (hφ₀ : ContDiff ℝ 1 φ₀)
    (t s : ℝ) (z : PhaseSpace d) :
    HasDerivAt (fun s' ↦ transportedTestFunction gradW f T φ₀ t s' z)
      (-fderiv ℝ (transportedTestFunction gradW f T φ₀ t s) z
        (clampedVlasovField gradW f T s z)) s := by
  have h1 := ((hφ₀.differentiable one_ne_zero) (twoParamFlow gradW f T s t z)).hasFDerivAt
  have h2 := charFlow_hasDerivAt_in_initialTime W hgradW hL hT hf_mom hf_cont hf_cont_deriv s t z
  refine (h1.comp_hasDerivAt s h2).congr_deriv ?_
  rw [(hasFDerivAt_transportedTestFunction W hgradW hL hT hf_mom hf_cont hf_cont_deriv
    hφ₀ t s z).fderiv, map_neg, ContinuousLinearMap.comp_apply]

include W hgradW hL hT hf_mom hf_cont hf_cont_deriv in
/-- **Dual Liouville transport identity for `transportedTestFunction` on $[0, T]$.** -/
theorem transport_identity {φ₀ : PhaseSpace d → ℝ} (hφ₀ : ContDiff ℝ 1 φ₀)
    (t : ℝ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) (z : PhaseSpace d) :
    HasDerivAt (fun s' ↦ transportedTestFunction gradW f T φ₀ t s' z)
      (-(inner ℝ z.2 (gradient (fun x ↦ transportedTestFunction gradW f T φ₀ t s (x, z.2)) z.1) -
        inner ℝ (convolveFunctionMeasure gradW (spatialMarginal (f s)) z.1)
          (gradient (fun v ↦ transportedTestFunction gradW f T φ₀ t s (z.1, v)) z.2))) s ∧
    deriv (fun s' ↦ transportedTestFunction gradW f T φ₀ t s' z) s +
      inner ℝ z.2 (gradient (fun x ↦ transportedTestFunction gradW f T φ₀ t s (x, z.2)) z.1) -
      inner ℝ (convolveFunctionMeasure gradW (spatialMarginal (f s)) z.1)
        (gradient (fun v ↦ transportedTestFunction gradW f T φ₀ t s (z.1, v)) z.2) = 0 := by
  have hd_time := hasDerivAt_transportedTestFunction_time W hgradW hL hT hf_mom hf_cont
    hf_cont_deriv hφ₀ t s z
  have hψ_diff : DifferentiableAt ℝ (transportedTestFunction gradW f T φ₀ t s) z :=
    ((contDiff_transportedTestFunction W hgradW hL hT hf_mom hf_cont hf_cont_deriv hφ₀
      t s).differentiable one_ne_zero) z
  have hinner := fderiv_phaseSpace_apply_eq_inner_gradient hψ_diff
    (clampedVlasovField gradW f T s z)
  rw [clampedVlasovField_fst, clampedVlasovField_snd, clampedTime_eq_self hs,
    inner_neg_left, ← sub_eq_add_neg] at hinner
  have hd : HasDerivAt (fun s' ↦ transportedTestFunction gradW f T φ₀ t s' z)
      (-(inner ℝ z.2 (gradient (fun x ↦ transportedTestFunction gradW f T φ₀ t s (x, z.2)) z.1) -
        inner ℝ (convolveFunctionMeasure gradW (spatialMarginal (f s)) z.1)
          (gradient (fun v ↦ transportedTestFunction gradW f T φ₀ t s (z.1, v)) z.2))) s := by
    rwa [hinner] at hd_time
  exact ⟨hd, by rw [hd.deriv]; ring⟩

end TransportedTestFunction

/-! ### Mollification Extension to $C^1_c$ and Diagonal Chain Rule -/

private theorem dist_integral_le_of_forall_dist_le {d : ℕ}
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ]
    {g₁ g₂ : PhaseSpace d → ℝ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (c : ℝ) (hpt : ∀ z, dist (g₁ z) (g₂ z) ≤ c) :
    dist (∫ z, g₁ z ∂μ) (∫ z, g₂ z ∂μ) ≤ c := by
  rw [dist_eq_norm, ← integral_sub hg₁ hg₂]
  have hle := MeasureTheory.norm_integral_le_of_norm_le (integrable_const (μ := μ) c)
    (ae_of_all _ fun z ↦ by simpa only [dist_eq_norm] using hpt z)
  exact hle.trans_eq (by simp [Measure.real])

private theorem tendsto_integral_of_tendstoUniformly {d : ℕ}
    {μ : Measure (PhaseSpace d)} [IsProbabilityMeasure μ]
    {gn : ℕ → PhaseSpace d → ℝ} {g : PhaseSpace d → ℝ}
    (hgn : ∀ n, Integrable (gn n) μ) (hg : Integrable g μ)
    (hunif : TendstoUniformly gn g atTop) :
    Tendsto (fun n ↦ ∫ z, gn n z ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
  exact (dist_integral_le_of_forall_dist_le (hgn n) hg (ε / 2) fun z ↦
    by rw [dist_comm]; exact (hn z).le).trans_lt (half_lt_self hε)

private theorem continuousOn_integral_of_narrow {d : ℕ}
    {f : ℝ → Measure (PhaseSpace d)} {T : ℝ}
    (hf_mom : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t))
    (hf_narrow : ∀ g : PhaseSpace d → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun s ↦ ∫ z, g z ∂(f s)) (Set.Icc 0 T))
    {g : ℝ → PhaseSpace d → ℝ} (hg_cont : Continuous (uncurry g))
    {K : Set (PhaseSpace d)} (hK : IsCompact K)
    (hg_supp : ∀ s ∈ Set.Icc (0 : ℝ) T, tsupport (g s) ⊆ K) :
    ContinuousOn (fun s ↦ ∫ z, g s z ∂(f s)) (Set.Icc 0 T) := by
  intro s₀ hs₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hg_s₀_cont : Continuous (g s₀) := hg_cont.comp (continuous_const.prodMk continuous_id)
  have hg_s₀_supp : HasCompactSupport (g s₀) :=
    HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport (g s₀)).trans (hg_supp s₀ hs₀))
  obtain ⟨δ₁, hδ₁, h_narrow_close⟩ :=
    Metric.continuousWithinAt_iff.mp (hf_narrow (g s₀) hg_s₀_cont hg_s₀_supp s₀ hs₀)
      (ε / 2) (half_pos hε)
  have hK_prod : IsCompact (Set.Icc (0 : ℝ) T ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨δ₂, hδ₂, h_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_prod.uniformContinuousOn_of_continuous hg_cont.continuousOn)
    (ε / 3) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist ↦ ?_⟩
  have hs₁ : dist s s₀ < δ₁ := hdist.trans_le (min_le_left _ _)
  have hs₂ : dist s s₀ < δ₂ := hdist.trans_le (min_le_right _ _)
  have hmom_s := hf_mom s hs
  have : IsProbabilityMeasure (f s) := hmom_s.isProbabilityMeasure
  have hg_s_cont : Continuous (g s) := hg_cont.comp (continuous_const.prodMk continuous_id)
  have hg_s_supp : HasCompactSupport (g s) :=
    HasCompactSupport.of_support_subset_isCompact hK
      ((subset_tsupport (g s)).trans (hg_supp s hs))
  have hdiff₁ : dist (∫ z, g s z ∂(f s)) (∫ z, g s₀ z ∂(f s)) < ε / 2 := by
    refine (dist_integral_le_of_forall_dist_le
      (hg_s_cont.integrable_of_hasCompactSupport hg_s_supp)
      (hg_s₀_cont.integrable_of_hasCompactSupport hg_s₀_supp) (ε / 3) fun z ↦ ?_).trans_lt
      (by linarith)
    by_cases hz : z ∈ K
    · have hd : dist (s, z) (s₀, z) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hs₂
      exact (h_unif (s, z) ⟨hs, hz⟩ (s₀, z) ⟨hs₀, hz⟩ hd).le
    · rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hz (hg_supp s hs hmem)),
        image_eq_zero_of_notMem_tsupport (fun hmem ↦ hz (hg_supp s₀ hs₀ hmem)), dist_self]
      positivity
  exact (dist_triangle _ (∫ z, g s₀ z ∂(f s)) _).trans_lt
    ((add_lt_add hdiff₁ (h_narrow_close hs hs₁)).trans_eq (add_halves ε))

/-- **Extension of `WeakEvolutionEqOn` from $C^\infty_c$ to $C^1_c$ test functions via
mollification.** -/
theorem weakEvolutionEqOn_of_contDiff_one {d : ℕ}
    {gradW : PhysSpace d → PhysSpace d} {L : NNReal} (hL : LipschitzWith L gradW)
    {f : ℝ → Measure (PhaseSpace d)} {T : ℝ} (hT : 0 ≤ T)
    (hf_weak : IsVlasovSolutionOn gradW f T)
    (hf_mom : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t))
    (hf_narrow : ∀ g : PhaseSpace d → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun s ↦ ∫ z, g z ∂(f s)) (Set.Icc 0 T))
    (hf_cont : ∀ x, Continuous (fun t ↦ convolveFunctionMeasure gradW (spatialMarginal (f t)) x))
    {ψ : PhaseSpace d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ∫ z, ψ z ∂(f s))
      (∫ z, fderiv ℝ ψ z (clampedVlasovField gradW f T t z) ∂(f t))
      (Set.Icc 0 T) t := by
  let ρ : ℕ → ContDiffBump (0 : PhaseSpace d) := ContDiffBump.shrinking one_pos
  have hrOut : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  let ψn : ℕ → PhaseSpace d → ℝ := fun n ↦
    (ρ n).normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] ψ
  have hψn_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (ρ n).contDiff_normed hψ.continuous.locallyIntegrable
  have hψn_supp (n : ℕ) : HasCompactSupport (ψn n) :=
    (ρ n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) hsupp
  let K₁ : Set (PhaseSpace d) := Metric.closedBall (0 : PhaseSpace d) 1 + tsupport ψ
  have hK₁ : IsCompact K₁ := (isCompact_closedBall 0 1).add hsupp.isCompact
  have hψ_tsupp : tsupport ψ ⊆ K₁ := fun z hz ↦
    ⟨0, Metric.mem_closedBall_self zero_le_one, z, hz, zero_add z⟩
  have hψn_tsupp (n : ℕ) : tsupport (ψn n) ⊆ K₁ := by
    refine (ContDiffBump.tsupport_normed_convolution_subset (ρ n)).trans ?_
    refine Set.add_subset_add (Metric.closedBall_subset_closedBall ?_) Subset.rfl
    rw [ContDiffBump.rOut_shrinking]
    exact div_le_self zero_le_one (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hψn_unif : TendstoUniformly ψn ψ atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution hrOut
      (hsupp.uniformContinuous_of_continuous hψ.continuous)
  have hDψn_eq (n : ℕ) : fderiv ℝ (ψn n) =
      (ρ n).normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] (fderiv ℝ ψ) := by
    funext z
    have hloc : LocallyIntegrable ((ρ n).normed Measure.addHaar) Measure.addHaar :=
      (ρ n).continuous_normed.locallyIntegrable
    have hd := hsupp.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hloc hψ z
    have hL_eq : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR (PhaseSpace d) =
        (lsmul ℝ ℝ : ℝ →L[ℝ] (PhaseSpace d →L[ℝ] ℝ) →L[ℝ] (PhaseSpace d →L[ℝ] ℝ)) := by
      apply ContinuousLinearMap.ext; intro c
      apply ContinuousLinearMap.ext; intro A
      apply ContinuousLinearMap.ext; intro v
      rfl
    rw [hd.fderiv, hL_eq]
  have hDψn_unif : TendstoUniformly (fun n ↦ fderiv ℝ (ψn n)) (fderiv ℝ ψ) atTop := by
    simp_rw [hDψn_eq]
    exact ContDiffBump.tendstoUniformly_normed_convolution hrOut
      ((hsupp.fderiv ℝ).uniformContinuous_of_continuous (hψ.continuous_fderiv one_ne_zero))
  let D_op : (PhaseSpace d → ℝ) → ℝ → ℝ := fun φ s ↦
    ∫ z, fderiv ℝ φ z (clampedVlasovField gradW f T s z) ∂(f s)
  have hD_supp_sub (φ : PhaseSpace d → ℝ) (hφ_tsupp : tsupport φ ⊆ K₁) (s : ℝ) :
      Function.support (fun z ↦ fderiv ℝ φ z (clampedVlasovField gradW f T s z)) ⊆ K₁ := by
    intro z hz
    by_contra hnot
    have hf0 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport ℝ fun hm ↦ hnot (hφ_tsupp hm)
    exact hz (by simp [hf0])
  have hD_supp (φ : PhaseSpace d → ℝ) (hφ_tsupp : tsupport φ ⊆ K₁) (s : ℝ) :
      HasCompactSupport (fun z ↦ fderiv ℝ φ z (clampedVlasovField gradW f T s z)) :=
    HasCompactSupport.of_support_subset_isCompact hK₁ (hD_supp_sub φ hφ_tsupp s)
  have hD_cont (φ : PhaseSpace d → ℝ) (hφ : ContDiff ℝ 1 φ) (hφ_tsupp : tsupport φ ⊆ K₁) :
      ContinuousOn (D_op φ) (Set.Icc 0 T) :=
    continuousOn_integral_of_narrow hf_mom hf_narrow
      (((hφ.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply
        (continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont))
      hK₁ fun s _ ↦ closure_minimal (hD_supp_sub φ hφ_tsupp s) hK₁.isClosed
  have hFn_deriv (n : ℕ) (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      HasDerivWithinAt (fun r ↦ ∫ z, ψn n z ∂(f r)) (D_op (ψn n) s) (Set.Icc 0 T) s := by
    have hw := (weakEvolutionEqOn_def gradW f T (ψn n)
        (fun z ↦ gradient (fun x ↦ ψn n (x, z.2)) z.1)
        (fun z ↦ gradient (fun v ↦ ψn n (z.1, v)) z.2) (fun _ ↦ 0)).mp
      ((isVlasovSolutionOn_def gradW f T).mp hf_weak (ψn n) (hψn_smooth n) (hψn_supp n)
        (fun z ↦ gradient (fun x ↦ ψn n (x, z.2)) z.1)
        (fun z ↦ gradient (fun v ↦ ψn n (z.1, v)) z.2)
        (fun _ ↦ rfl) (fun _ ↦ rfl)) s hs
    rw [add_zero] at hw
    refine hw.congr_deriv (integral_congr_ae (ae_of_all _ fun z ↦ ?_))
    have hdiff_z : DifferentiableAt ℝ (ψn n) z :=
      (((hψn_smooth n).of_le (by simp)).differentiable one_ne_zero) z
    have hinner := fderiv_phaseSpace_apply_eq_inner_gradient hdiff_z
      (clampedVlasovField gradW f T s z)
    rw [clampedVlasovField_fst, clampedVlasovField_snd, clampedTime_eq_self hs,
      inner_neg_left, ← sub_eq_add_neg] at hinner
    exact hinner.symm
  have hFn_ftc (n : ℕ) (r : ℝ) (hr : r ∈ Set.Icc 0 T) :
      (∫ z, ψn n z ∂(f r)) - (∫ z, ψn n z ∂(f 0)) = ∫ s in (0 : ℝ)..r, D_op (ψn n) s := by
    have hFn_cont : ContinuousOn (fun s ↦ ∫ z, ψn n z ∂(f s)) (Set.Icc 0 r) :=
      (hf_narrow (ψn n) (hψn_smooth n).continuous (hψn_supp n)).mono
        (Icc_subset_Icc_right hr.2)
    have hDn_cont : ContinuousOn (D_op (ψn n)) (Set.Icc 0 T) :=
      hD_cont (ψn n) ((hψn_smooth n).of_le (by simp)) (hψn_tsupp n)
    refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (a := 0) (b := r) (f := fun s ↦ ∫ z, ψn n z ∂(f s)) (f' := D_op (ψn n))
      (by rwa [uIcc_of_le hr.1])
      (fun s hs ↦ by
        rw [min_eq_left hr.1, max_eq_right hr.1] at hs
        exact ((hFn_deriv n s ⟨hs.1.le, hs.2.le.trans hr.2⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le hr.2))).hasDerivWithinAt)
      ((hDn_cont.mono
        (by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2)).intervalIntegrable)).symm
  obtain ⟨M_V, hM_V⟩ :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hK₁).exists_bound_of_continuousOn
      (continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont).continuousOn
  set B_V : ℝ := max M_V 0
  have hB_V_nn : 0 ≤ B_V := le_max_right M_V 0
  have hFn_lim (r : ℝ) (hr : r ∈ Set.Icc 0 T) :
      Tendsto (fun n ↦ ∫ z, ψn n z ∂(f r)) atTop (𝓝 (∫ z, ψ z ∂(f r))) := by
    have hmom := hf_mom r hr
    have : IsProbabilityMeasure (f r) := hmom.isProbabilityMeasure
    exact tendsto_integral_of_tendstoUniformly
      (fun n ↦ (hψn_smooth n).continuous.integrable_of_hasCompactSupport (hψn_supp n))
      (hψ.continuous.integrable_of_hasCompactSupport hsupp) hψn_unif
  have hDn_unif : TendstoUniformlyOn (fun n ↦ D_op (ψn n)) (D_op ψ) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set η : ℝ := (ε / 2) / (B_V + 1)
    have hη : 0 < η := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.mp hDψn_unif η hη] with n hn s hs
    have hmom := hf_mom s hs
    have : IsProbabilityMeasure (f s) := hmom.isProbabilityMeasure
    have hcont_n : Continuous (fun z ↦ fderiv ℝ (ψn n) z (clampedVlasovField gradW f T s z)) :=
      (((hψn_smooth n).of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply
        ((continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont).comp
          (continuous_const.prodMk continuous_id))
    have hcont_ψ : Continuous (fun z ↦ fderiv ℝ ψ z (clampedVlasovField gradW f T s z)) :=
      (hψ.continuous_fderiv one_ne_zero).clm_apply
        ((continuous_uncurry_clampedVlasovField hL hT hf_mom hf_cont).comp
          (continuous_const.prodMk continuous_id))
    rw [dist_comm]
    refine (dist_integral_le_of_forall_dist_le
      (hcont_n.integrable_of_hasCompactSupport (hD_supp (ψn n) (hψn_tsupp n) s))
      (hcont_ψ.integrable_of_hasCompactSupport (hD_supp ψ hψ_tsupp s))
      (η * B_V) fun z ↦ ?_).trans_lt ?_
    · rw [dist_eq_norm]
      by_cases hz : z ∈ K₁
      · have hV : ‖clampedVlasovField gradW f T s z‖ ≤ B_V :=
          (hM_V (s, z) ⟨hs, hz⟩).trans (le_max_left M_V 0)
        have hD : ‖fderiv ℝ (ψn n) z - fderiv ℝ ψ z‖ ≤ η := by
          rw [← dist_eq_norm, dist_comm]; exact (hn z).le
        rw [← sub_apply]
        exact ((fderiv ℝ (ψn n) z - fderiv ℝ ψ z).le_opNorm _).trans
          (mul_le_mul hD hV (norm_nonneg _) hη.le)
      · have h1 : fderiv ℝ (ψn n) z = 0 :=
          fderiv_of_notMem_tsupport ℝ fun hmem ↦ hz (hψn_tsupp n hmem)
        have h2 : fderiv ℝ ψ z = 0 :=
          fderiv_of_notMem_tsupport ℝ fun hmem ↦ hz (hψ_tsupp hmem)
        rw [h1, h2, zero_apply, sub_self, norm_zero]; positivity
    · calc η * B_V = (B_V / (B_V + 1)) * (ε / 2) := by simp only [η]; ring
        _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right
            ((div_lt_one (by positivity)).mpr (by linarith)) (half_pos hε)
        _ = ε / 2 := one_mul _
        _ < ε := half_lt_self hε
  have hF_ftc (r : ℝ) (hr : r ∈ Set.Icc 0 T) :
      (∫ z, ψ z ∂(f r)) = (∫ z, ψ z ∂(f 0)) + ∫ s in (0 : ℝ)..r, D_op ψ s := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have h_lhs_lim := (hFn_lim r hr).sub (hFn_lim 0 h0_mem)
    obtain ⟨C_D, hC_D⟩ := isCompact_Icc.exists_bound_of_continuousOn (hD_cont ψ hψ hψ_tsupp)
    have h_rhs_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..r, D_op (ψn n) s) atTop
        (𝓝 (∫ s in (0 : ℝ)..r, D_op ψ s)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ C_D + 1)
        (Eventually.of_forall fun n ↦
          ((hD_cont (ψn n) ((hψn_smooth n).of_le (by simp)) (hψn_tsupp n)).mono
            (uIoc_subset_uIcc.trans (uIcc_subset_Icc h0_mem hr))).aestronglyMeasurable
            measurableSet_uIoc)
        (by
          filter_upwards [Metric.tendstoUniformlyOn_iff.mp hDn_unif 1 one_pos] with n hn
          refine ae_of_all _ fun s hs ↦ ?_
          have hs_mem : s ∈ Set.Icc 0 T := uIcc_subset_Icc h0_mem hr (uIoc_subset_uIcc hs)
          have h2 : |D_op ψ s| ≤ C_D := by simpa only [Real.norm_eq_abs] using hC_D s hs_mem
          have h3 : |D_op (ψn n) s| - |D_op ψ s| ≤ |D_op (ψn n) s - D_op ψ s| :=
            abs_sub_abs_le_abs_sub _ _
          have h4 : |D_op (ψn n) s - D_op ψ s| ≤ 1 := by
            simpa only [Real.dist_eq, abs_sub_comm] using (hn s hs_mem).le
          rw [Real.norm_eq_abs]; linarith)
        intervalIntegrable_const
        (ae_of_all _ fun s hs ↦
          hDn_unif.tendsto_at (uIcc_subset_Icc h0_mem hr (uIoc_subset_uIcc hs)))
    have heq := tendsto_nhds_unique (h_lhs_lim.congr (fun n ↦ hFn_ftc n r hr)) h_rhs_lim
    linarith
  let D_ext : ℝ → ℝ := fun s ↦ D_op ψ (projIcc 0 T hT s)
  have hD_ext_cont : Continuous D_ext :=
    (hD_cont ψ hψ hψ_tsupp).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
      fun s ↦ (projIcc 0 T hT s).2
  have hprim : HasDerivAt (fun r ↦ (∫ z, ψ z ∂(f 0)) + ∫ s in (0 : ℝ)..r, D_ext s)
      (D_op ψ t) t := by
    simpa only [D_ext, projIcc_of_mem hT ht] using
      (hD_ext_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (∫ z, ψ z ∂(f 0))
  have hEq : ∀ r ∈ Set.Icc 0 T,
      (∫ z, ψ z ∂(f r)) = (∫ z, ψ z ∂(f 0)) + ∫ s in (0 : ℝ)..r, D_ext s := fun r hr ↦ by
    rw [hF_ftc r hr]
    exact congrArg ((∫ z, ψ z ∂(f 0)) + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      have hs_mem : s ∈ Set.Icc 0 T := uIcc_subset_Icc ⟨le_rfl, hT⟩ hr hs
      simp only [D_ext, projIcc_of_mem hT hs_mem])
  exact hprim.hasDerivWithinAt.congr hEq (hEq t ht)

section SuperpositionWindow

variable {d : ℕ} (W : PhysSpace d → ℝ) [AssW2 W]
  (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
  (L : NNReal) (hL : LipschitzWith L gradW)
  (f : ℝ → Measure (PhaseSpace d)) {T : ℝ} (hT : 0 < T)
  (hf_weak : IsVlasovSolutionOn gradW f T)
  (hf_mom : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t))
  (hf_narrow : ∀ (g : PhaseSpace d → ℝ), Continuous g → HasCompactSupport g →
    ContinuousOn (fun s ↦ ∫ z, g z ∂(f s)) (Set.Icc 0 T))
  (hf_cont : ∀ x, Continuous (fun t ↦ convolveFunctionMeasure gradW (spatialMarginal (f t)) x))
  (hf_cont_deriv : ContinuousOn
    (fun p : ℝ × PhysSpace d ↦
      ∫ y, fderiv ℝ gradW (p.2 - y) ∂(spatialMarginal (f p.1)))
    (Set.Icc 0 T ×ˢ (Set.univ : Set (PhysSpace d))))
  (M_ρ : ℝ) (hM_ρ_nn : 0 ≤ M_ρ)
  (hM_ρ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∫ y, ‖y‖ ∂(spatialMarginal (f t)) ≤ M_ρ)
  (hTL_PL : LocalSmallness_PL_buffer L T)

include W hgradW hL hT hf_mom hf_cont hM_ρ_nn hM_ρ hTL_PL in
/-- **Uniform closed-ball support enclosure for `transportedTestFunction` on $[0, T]$.** -/
theorem exists_uniform_closedBall_tsupport_transportedTestFunction
    {φ₀ : PhaseSpace d → ℝ} (hsupp : HasCompactSupport φ₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∃ R_unif : ℝ, 0 ≤ R_unif ∧
      ∀ s ∈ Set.Icc 0 T,
        tsupport (transportedTestFunction gradW f T φ₀ t s) ⊆
          Metric.closedBall (0 : PhaseSpace d) R_unif := by
  obtain ⟨R₀, hR₀⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : PhaseSpace d)
  set R : ℝ := max R₀ 0
  have hR_nn : 0 ≤ R := le_max_right R₀ 0
  have h1_sub_pos : 0 < 1 - (L : ℝ) * T ^ 2 :=
    sub_pos.mpr (localSmallness_PL_buffer_iff.mp hTL_PL)
  set R_X : ℝ := (R + T * R + (L : ℝ) * T ^ 2 * M_ρ) / (1 - (L : ℝ) * T ^ 2)
  set R_unif : ℝ := R_X + (R + T * (L : ℝ) * (R_X + M_ρ))
  refine ⟨R_unif, by positivity, fun s hs z hz ↦ ?_⟩
  have htsupp_sub : tsupport (transportedTestFunction gradW f T φ₀ t s) ⊆
      (twoParamFlow gradW f T s t) ⁻¹' (tsupport φ₀) :=
    tsupport_comp_subset_preimage φ₀
      (lipschitzWith_twoParamFlow hL hT.le hf_mom hf_cont s t).continuous
  set w : PhaseSpace d := twoParamFlow gradW f T s t z
  have hw_mem : w ∈ Metric.closedBall (0 : PhaseSpace d) R :=
    Metric.closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ (htsupp_sub hz))
  have hw_norm : ‖w‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw_mem
  have hw1 : ‖w.1‖ ≤ R := (norm_fst_le w).trans hw_norm
  have hw2 : ‖w.2‖ ≤ R := (norm_snd_le w).trans hw_norm
  have hz_eq : z = twoParamFlow gradW f T t s w :=
    (twoParamFlow_inv hL hT.le hf_mom hf_cont s t z).symm
  rw [Metric.mem_closedBall, dist_zero_right, hz_eq]
  refine (norm_twoParamFlow_le_of_localSmallness W gradW hgradW L hL f hT hf_mom hf_cont
    M_ρ hM_ρ_nn hM_ρ hTL_PL ht hs w).trans ?_
  have hRX_le : (‖w.1‖ + T * ‖w.2‖ + (L : ℝ) * T ^ 2 * M_ρ) / (1 - (L : ℝ) * T ^ 2) ≤ R_X := by
    dsimp only [R_X]; gcongr
  dsimp only [R_unif]; gcongr

include W hgradW hL hT hf_weak hf_mom hf_narrow hf_cont hf_cont_deriv hM_ρ_nn hM_ρ hTL_PL in
/-- **Diagonal chain rule for `transportedTestFunction`.** -/
theorem diagonal_chain_rule
    {φ₀ : PhaseSpace d → ℝ} (hφ₀ : ContDiff ℝ (⊤ : ℕ∞) φ₀) (hsupp : HasCompactSupport φ₀)
    {t s₀ : ℝ} (ht : t ∈ Set.Icc 0 T) (hs₀ : s₀ ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ ∫ z, transportedTestFunction gradW f T φ₀ t s z ∂(f s))
      0 (Set.Icc 0 T) s₀ := by
  let ψ := transportedTestFunction gradW f T φ₀ t
  have hφ₀_one : ContDiff ℝ 1 φ₀ := hφ₀.of_le (by simp)
  obtain ⟨R_unif, _, hR_unif⟩ :=
    exists_uniform_closedBall_tsupport_transportedTestFunction W gradW hgradW L hL f hT
      hf_mom hf_cont M_ρ hM_ρ_nn hM_ρ hTL_PL hsupp ht
  let K_unif : Set (PhaseSpace d) := Metric.closedBall (0 : PhaseSpace d) R_unif
  have hK_unif : IsCompact K_unif := isCompact_closedBall 0 R_unif
  let ψ_dot : ℝ → PhaseSpace d → ℝ := fun r z ↦
    -fderiv ℝ φ₀ (twoParamFlow gradW f T r t z)
      (fundamentalMatrix gradW f T r t z (clampedVlasovField gradW f T r z))
  have hψ_dot_eq (r : ℝ) (z : PhaseSpace d) :
      ψ_dot r z = -fderiv ℝ (ψ r) z (clampedVlasovField gradW f T r z) := by
    simp only [ψ_dot, ψ,
      (hasFDerivAt_transportedTestFunction W hgradW hL hT.le hf_mom hf_cont hf_cont_deriv
        hφ₀_one t r z).fderiv,
      ContinuousLinearMap.comp_apply]
  have hψ_dot_deriv (r : ℝ) (z : PhaseSpace d) :
      HasDerivAt (fun s' ↦ ψ s' z) (ψ_dot r z) r := by
    rw [hψ_dot_eq]
    exact hasDerivAt_transportedTestFunction_time W hgradW hL hT.le hf_mom hf_cont
      hf_cont_deriv hφ₀_one t r z
  have hψ_dot_cont : Continuous (uncurry ψ_dot) := by
    have hflow_t : Continuous (fun p : ℝ × PhaseSpace d ↦ twoParamFlow gradW f T p.1 t p.2) :=
      (continuous_twoParamFlow hL hT.le hf_mom hf_cont).comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    have hM_t : Continuous (fun p : ℝ × PhaseSpace d ↦ fundamentalMatrix gradW f T p.1 t p.2) :=
      (continuous_fundamentalMatrix hL hT.le hf_mom hf_cont hf_cont_deriv).comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
    have hDφ₀ : Continuous (fun p : ℝ × PhaseSpace d ↦
        fderiv ℝ φ₀ (twoParamFlow gradW f T p.1 t p.2)) :=
      (hφ₀_one.continuous_fderiv one_ne_zero).comp hflow_t
    have hM : Continuous (fun p : ℝ × PhaseSpace d ↦
        fundamentalMatrix gradW f T p.1 t p.2 (clampedVlasovField gradW f T p.1 p.2)) :=
      hM_t.clm_apply (continuous_uncurry_clampedVlasovField hL hT.le hf_mom hf_cont)
    exact (hDφ₀.clm_apply hM).neg
  have hψ_dot_zero (r : ℝ) (hr : r ∈ Set.Icc 0 T) (z : PhaseSpace d) (hz : z ∉ K_unif) :
      ψ_dot r z = 0 := by
    rw [hψ_dot_eq]
    have hf0 : fderiv ℝ (ψ r) z = 0 :=
      fderiv_of_notMem_tsupport ℝ fun hmem ↦ hz (hR_unif r hr hmem)
    simp [hf0]
  have hψ_dot_s₀_cont : Continuous (ψ_dot s₀) :=
    hψ_dot_cont.comp (continuous_const.prodMk continuous_id)
  have hψ_dot_s₀_supp : HasCompactSupport (ψ_dot s₀) :=
    HasCompactSupport.of_support_subset_isCompact hK_unif fun z hz ↦ by
      by_contra hnot; exact hz (hψ_dot_zero s₀ hs₀ z hnot)
  set D₀ : ℝ := ∫ z, fderiv ℝ (ψ s₀) z (clampedVlasovField gradW f T s₀ z) ∂(f s₀)
  have h_piece1 : HasDerivWithinAt (fun s ↦ ∫ z, ψ s₀ z ∂(f s)) D₀ (Set.Icc 0 T) s₀ :=
    weakEvolutionEqOn_of_contDiff_one hL hT.le hf_weak hf_mom hf_narrow hf_cont
      (contDiff_transportedTestFunction W hgradW hL hT.le hf_mom hf_cont hf_cont_deriv
        hφ₀_one t s₀)
      (hasCompactSupport_transportedTestFunction hL hT.le hf_mom hf_cont hsupp t s₀) hs₀
  have h_piece2 : HasDerivWithinAt
      (fun s ↦ (∫ z, ψ s z ∂(f s)) - (∫ z, ψ s₀ z ∂(f s))) (-D₀) (Set.Icc 0 T) s₀ := by
    have hD₀_eq : -D₀ = ∫ z, ψ_dot s₀ z ∂(f s₀) := by
      dsimp only [D₀]
      rw [← MeasureTheory.integral_neg]
      exact integral_congr_ae (ae_of_all _ fun z ↦ (hψ_dot_eq s₀ z).symm)
    rw [hD₀_eq, hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hK_prod : IsCompact (Set.Icc (0 : ℝ) T ×ˢ K_unif) := isCompact_Icc.prod hK_unif
    obtain ⟨δ₁, hδ₁, h_unif⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_prod.uniformContinuousOn_of_continuous hψ_dot_cont.continuousOn)
      (c / 2) (half_pos hc)
    obtain ⟨δ₂, hδ₂, h_narrow⟩ := Metric.continuousWithinAt_iff.mp
      (hf_narrow (ψ_dot s₀) hψ_dot_s₀_cont hψ_dot_s₀_supp s₀ hs₀)
      (c / 2) (half_pos hc)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds s₀ (lt_min hδ₁ hδ₂))] with s hs hball
    have hs₁ : dist s s₀ < δ₁ := (Metric.mem_ball.mp hball).trans_le (min_le_left _ _)
    have hs₂ : dist s s₀ < δ₂ := (Metric.mem_ball.mp hball).trans_le (min_le_right _ _)
    have hmom_s := hf_mom s hs
    have : IsProbabilityMeasure (f s) := hmom_s.isProbabilityMeasure
    have hint_ψs : Integrable (ψ s) (f s) :=
      (contDiff_transportedTestFunction W hgradW hL hT.le hf_mom hf_cont hf_cont_deriv
        hφ₀_one t s).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_transportedTestFunction hL hT.le hf_mom hf_cont hsupp t s)
    have hint_ψs₀ : Integrable (ψ s₀) (f s) :=
      (contDiff_transportedTestFunction W hgradW hL hT.le hf_mom hf_cont hf_cont_deriv
        hφ₀_one t s₀).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_transportedTestFunction hL hT.le hf_mom hf_cont hsupp t s₀)
    have hint_dot : Integrable (ψ_dot s₀) (f s) :=
      hψ_dot_s₀_cont.integrable_of_hasCompactSupport hψ_dot_s₀_supp
    have hmvt_pt (z : PhaseSpace d) :
        ‖ψ s z - ψ s₀ z - (s - s₀) * ψ_dot s₀ z‖ ≤ (c / 2) * |s - s₀| := by
      let g : ℝ → ℝ := fun r ↦ ψ r z - (r - s₀) * ψ_dot s₀ z
      have hg_deriv (r : ℝ) : HasDerivAt g (ψ_dot r z - ψ_dot s₀ z) r := by
        have h1 := hψ_dot_deriv r z
        have h2 : HasDerivAt (fun r' : ℝ ↦ (r' - s₀) * ψ_dot s₀ z) ((1 : ℝ) * ψ_dot s₀ z) r :=
          ((hasDerivAt_id r).sub_const s₀).mul_const (ψ_dot s₀ z)
        rw [one_mul] at h2; exact h1.sub h2
      have hseg_bound : ∀ r ∈ segment ℝ s₀ s, ‖ψ_dot r z - ψ_dot s₀ z‖ ≤ c / 2 := by
        intro r hr
        have hr_uIcc : r ∈ uIcc s₀ s := segment_subset_uIcc s₀ s hr
        have hr_Icc : r ∈ Set.Icc 0 T := uIcc_subset_Icc hs₀ hs hr_uIcc
        by_cases hz : z ∈ K_unif
        · have hr_dist : dist r s₀ < δ₁ := by
            have hle : dist r s₀ ≤ dist s s₀ := by
              rw [dist_comm s s₀]; exact Real.dist_le_of_mem_uIcc hr_uIcc left_mem_uIcc
            exact hle.trans_lt hs₁
          have hpair : dist (r, z) (s₀, z) < δ₁ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hr_dist
          rw [← dist_eq_norm]
          exact (h_unif (r, z) ⟨hr_Icc, hz⟩ (s₀, z) ⟨hs₀, hz⟩ hpair).le
        · rw [hψ_dot_zero r hr_Icc z hz, hψ_dot_zero s₀ hs₀ z hz, sub_self, norm_zero]
          positivity
      have hmvt := (convex_segment s₀ s).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (hg_deriv r).hasDerivWithinAt) hseg_bound
        (left_mem_segment ℝ s₀ s) (right_mem_segment ℝ s₀ s)
      have heq_g : g s - g s₀ = ψ s z - ψ s₀ z - (s - s₀) * ψ_dot s₀ z := by
        simp only [g, sub_self, zero_mul, sub_zero]; ring
      rwa [heq_g, Real.norm_eq_abs] at hmvt
    have hint1 : (∫ z, ψ s z ∂(f s)) - (∫ z, ψ s₀ z ∂(f s)) =
        ∫ z, (ψ s z - ψ s₀ z) ∂(f s) :=
      (integral_sub hint_ψs hint_ψs₀).symm
    have hint2 : (∫ z, (ψ s z - ψ s₀ z) ∂(f s)) - (s - s₀) * (∫ z, ψ_dot s₀ z ∂(f s)) =
        ∫ z, (ψ s z - ψ s₀ z - (s - s₀) * ψ_dot s₀ z) ∂(f s) := by
      rw [← MeasureTheory.integral_const_mul]
      exact (integral_sub (hint_ψs.sub hint_ψs₀) (hint_dot.const_mul (s - s₀))).symm
    have hsplit : ((∫ z, ψ s z ∂(f s)) - (∫ z, ψ s₀ z ∂(f s))) -
        ((∫ z, ψ s₀ z ∂(f s₀)) - (∫ z, ψ s₀ z ∂(f s₀))) -
        (s - s₀) • ∫ z, ψ_dot s₀ z ∂(f s₀) =
        (∫ z, (ψ s z - ψ s₀ z - (s - s₀) * ψ_dot s₀ z) ∂(f s)) +
        (s - s₀) * ((∫ z, ψ_dot s₀ z ∂(f s)) - (∫ z, ψ_dot s₀ z ∂(f s₀))) := by
      rw [smul_eq_mul]; linarith [hint1, hint2]
    rw [hsplit]
    have hterm1 : ‖∫ z, (ψ s z - ψ s₀ z - (s - s₀) * ψ_dot s₀ z) ∂(f s)‖ ≤
        (c / 2) * |s - s₀| := by
      have hle := MeasureTheory.norm_integral_le_of_norm_le
        (integrable_const (μ := f s) ((c / 2) * |s - s₀|)) (ae_of_all _ hmvt_pt)
      exact hle.trans_eq (by simp [Measure.real])
    have hterm2 : ‖(s - s₀) * ((∫ z, ψ_dot s₀ z ∂(f s)) - (∫ z, ψ_dot s₀ z ∂(f s₀)))‖ ≤
        (c / 2) * |s - s₀| := by
      rw [norm_mul, Real.norm_eq_abs, ← dist_eq_norm, mul_comm]
      exact mul_le_mul_of_nonneg_right (h_narrow hs hs₂).le (abs_nonneg _)
    calc ‖(∫ z, (ψ s z - ψ s₀ z - (s - s₀) * ψ_dot s₀ z) ∂(f s)) +
          (s - s₀) * ((∫ z, ψ_dot s₀ z ∂(f s)) - (∫ z, ψ_dot s₀ z ∂(f s₀)))‖
        ≤ (c / 2) * |s - s₀| + (c / 2) * |s - s₀| :=
          (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ = c * ‖s - s₀‖ := by rw [Real.norm_eq_abs]; ring
  have h_sum := (h_piece1.add h_piece2).congr_deriv (add_neg_cancel D₀)
  exact h_sum.congr (fun s _ ↦ by dsimp only [Pi.add_apply, ψ]; ring)
    (by dsimp only [Pi.add_apply, ψ]; ring)

/-! ### Dual Transport Uniqueness and the Superposition Theorem -/

include W hgradW hL hT hf_weak hf_mom hf_narrow hf_cont hf_cont_deriv hM_ρ_nn hM_ρ hTL_PL in
/-- **Dual transport uniqueness against smooth compactly supported test functions.** -/
theorem dual_transport_uniqueness
    {φ₀ : PhaseSpace d → ℝ} (hφ₀ : ContDiff ℝ (⊤ : ℕ∞) φ₀) (hsupp : HasCompactSupport φ₀)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ z, φ₀ z ∂(f t) = ∫ z, φ₀ z ∂(Measure.map (twoParamFlow gradW f T 0 t) (f 0)) := by
  let F : ℝ → ℝ := fun s ↦ ∫ z, transportedTestFunction gradW f T φ₀ t s z ∂(f s)
  have hF_deriv (s : ℝ) (hs : s ∈ Set.Icc 0 T) : HasDerivWithinAt F 0 (Set.Icc 0 T) s :=
    diagonal_chain_rule W gradW hgradW L hL f hT hf_weak hf_mom hf_narrow hf_cont
      hf_cont_deriv M_ρ hM_ρ_nn hM_ρ hTL_PL hφ₀ hsupp ht hs
  have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
    (show ContinuousOn F (Set.Icc 0 T) from fun s hs ↦
      (hF_deriv s hs).continuousWithinAt).mono (Icc_subset_Icc_right ht.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (a := 0) (b := t) (f := F) (f' := fun _ ↦ (0 : ℝ))
    (by rwa [uIcc_of_le ht.1])
    (fun s hs ↦ by
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      exact ((hF_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).hasDerivWithinAt)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hFt_eq_F0 : F t = F 0 := sub_eq_zero.mp hftc.symm
  have hFt : F t = ∫ z, φ₀ z ∂(f t) := by
    dsimp only [F]; simp only [transportedTestFunction_self]
  have hF0 : F 0 = ∫ z, φ₀ z ∂(Measure.map (twoParamFlow gradW f T 0 t) (f 0)) := by
    dsimp only [F, transportedTestFunction]
    rw [integral_map
      (lipschitzWith_twoParamFlow hL hT.le hf_mom hf_cont 0 t).continuous.aemeasurable
      hφ₀.continuous.aestronglyMeasurable]
  rw [← hFt, ← hF0, hFt_eq_F0]

end SuperpositionWindow

private noncomputable def cutoffCompactlySupported {d : ℕ}
    (χ : ContDiffBump (0 : PhaseSpace d)) (n : ℕ) (ψ : PhaseSpace d →ᵇ ℝ) :
    C_c(PhaseSpace d, ℝ) where
  toFun x := χ (((n : ℝ) + 1)⁻¹ • x) * ψ x
  continuous_toFun :=
    (χ.continuous.comp (continuous_const_smul (((n : ℝ) + 1)⁻¹))).mul ψ.continuous
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : PhaseSpace d) (χ.rOut * ((n : ℝ) + 1))) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    have hχ_ne : χ (((n : ℝ) + 1)⁻¹ • x) ≠ 0 := left_ne_zero_of_mul hx
    have hmem : ((n : ℝ) + 1)⁻¹ • x ∈ Metric.ball (0 : PhaseSpace d) χ.rOut := by
      rw [← χ.support_eq, Function.mem_support]
      exact hχ_ne
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul : ‖x‖ < χ.rOut * ((n : ℝ) + 1) := by
      have h1 := mul_lt_mul_of_pos_left hmem hpos
      have hinv : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
      calc ‖x‖ = (((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) * ‖x‖ := by rw [hinv, one_mul]
        _ = ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ‖x‖) := by ring
        _ < ((n : ℝ) + 1) * χ.rOut := h1
        _ = χ.rOut * ((n : ℝ) + 1) := by ring
    exact hmul.le

private theorem measure_eq_of_forall_integral_smooth_compactSupport_eq {d : ℕ}
    (μ₁ μ₂ : Measure (PhaseSpace d)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h_smooth : ∀ φ : PhaseSpace d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ z, φ z ∂μ₁ = ∫ z, φ z ∂μ₂) :
    μ₁ = μ₂ := by
  have h_cc (g : C_c(PhaseSpace d, ℝ)) : ∫ z, g z ∂μ₁ = ∫ z, g z ∂μ₂ := by
    let ρ : ℕ → ContDiffBump (0 : PhaseSpace d) := ContDiffBump.shrinking one_pos
    let gn : ℕ → PhaseSpace d → ℝ := fun n ↦
      (ρ n).normed Measure.addHaar ⋆[lsmul ℝ ℝ, Measure.addHaar] g
    have hgn_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (gn n) :=
      (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (ρ n).contDiff_normed g.continuous.locallyIntegrable
    have hgn_supp (n : ℕ) : HasCompactSupport (gn n) :=
      (ρ n).hasCompactSupport_normed.convolution (lsmul ℝ ℝ) g.hasCompactSupport
    have hunif : TendstoUniformly gn g atTop :=
      ContDiffBump.tendstoUniformly_normed_convolution
        (ContDiffBump.tendsto_rOut_shrinking one_pos)
        (g.hasCompactSupport.uniformContinuous_of_continuous g.continuous)
    have hlim₁ := tendsto_integral_of_tendstoUniformly (μ := μ₁)
      (fun n ↦ (hgn_smooth n).continuous.integrable_of_hasCompactSupport (hgn_supp n))
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport) hunif
    have hlim₂ := tendsto_integral_of_tendstoUniformly (μ := μ₂)
      (fun n ↦ (hgn_smooth n).continuous.integrable_of_hasCompactSupport (hgn_supp n))
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport) hunif
    exact tendsto_nhds_unique
      (hlim₁.congr fun n ↦ h_smooth (gn n) (hgn_smooth n) (hgn_supp n)) hlim₂
  have h_bcf (ψ : PhaseSpace d →ᵇ ℝ) : ∫ z, ψ z ∂μ₁ = ∫ z, ψ z ∂μ₂ := by
    let χ : ContDiffBump (0 : PhaseSpace d) := ⟨1, 2, one_pos, one_lt_two⟩
    let scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
    have hscale : Tendsto scale atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
    let ψc (n : ℕ) : C_c(PhaseSpace d, ℝ) := cutoffCompactlySupported χ n ψ
    have hlim (ν : Measure (PhaseSpace d)) [IsProbabilityMeasure ν] :
        Tendsto (fun n ↦ ∫ z, (ψc n) z ∂ν) atTop (𝓝 (∫ z, ψ z ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ ‖ψ‖)
        (fun n ↦ (ψc n).continuous.aestronglyMeasurable) (integrable_const ‖ψ‖)
        (fun n ↦ ae_of_all _ fun z ↦ by
          change ‖χ (scale n • z) * ψ z‖ ≤ ‖ψ‖
          rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
          exact (mul_le_mul χ.le_one (ψ.norm_coe_le_norm z)
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        (ae_of_all _ fun z ↦ by
          change Tendsto (fun n ↦ χ (scale n • z) * ψ z) atTop (𝓝 (ψ z))
          have hsz : Tendsto (fun n ↦ scale n • z) atTop (𝓝 (0 : PhaseSpace d)) := by
            simpa only [zero_smul] using hscale.smul_const z
          have hc0 : Tendsto (fun n ↦ χ (scale n • z)) atTop (𝓝 1) := by
            rw [← χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
            exact (χ.continuous.tendsto 0).comp hsz
          simpa only [one_mul] using hc0.mul_const (ψ z))
    exact tendsto_nhds_unique ((hlim μ₁).congr fun n ↦ h_cc (ψc n)) (hlim μ₂)
  exact congrArg (fun ν : FiniteMeasure (PhaseSpace d) ↦ (ν : Measure (PhaseSpace d)))
    (FiniteMeasure.ext_of_forall_integral_eq (μ := ⟨μ₁, inferInstance⟩)
      (ν := ⟨μ₂, inferInstance⟩) h_bcf)

/-- **Short-window superposition principle for the Vlasov equation.** Under `AssW2 W` and the
short-window buffer `LocalSmallness_PL_buffer L T`, any weak Vlasov solution
`hf_weak : IsVlasovSolutionOn gradW f T` on $[0, T]$ ($0 < T$) with uniformly bounded spatial
first moments and continuous convolved force and spatial derivative is a Lagrangian Vlasov
solution on $[0, T]$, transported along the two-parameter characteristic flow from time $0$. -/
theorem weak_isLagrangianVlasovSolutionOn {d : ℕ}
    (W : PhysSpace d → ℝ) [AssW2 W]
    (gradW : PhysSpace d → PhysSpace d) (hgradW : ∀ x, gradW x = gradient W x)
    (L : NNReal) (hL : LipschitzWith L gradW)
    (f : ℝ → Measure (PhaseSpace d)) (T : ℝ) (hT : 0 < T)
    (hf_weak : IsVlasovSolutionOn gradW f T)
    (hf_mom : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t))
    (hf_narrow : ∀ (g : PhaseSpace d → ℝ), Continuous g → HasCompactSupport g →
      ContinuousOn (fun s ↦ ∫ z, g z ∂(f s)) (Set.Icc 0 T))
    (hf_cont : ∀ x, Continuous
      (fun t ↦ convolveFunctionMeasure gradW (spatialMarginal (f t)) x))
    (hf_cont_deriv : ContinuousOn
      (fun p : ℝ × PhysSpace d ↦
        ∫ y, fderiv ℝ gradW (p.2 - y) ∂(spatialMarginal (f p.1)))
      (Set.Icc 0 T ×ˢ (Set.univ : Set (PhysSpace d))))
    (M_ρ : ℝ) (hM_ρ_nn : 0 ≤ M_ρ)
    (hM_ρ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∫ y, ‖y‖ ∂(spatialMarginal (f t)) ≤ M_ρ)
    (hTL_PL : LocalSmallness_PL_buffer L T) :
    IsLagrangianVlasovSolutionOn gradW f T := by
  refine (isLagrangianVlasovSolutionOn_def gradW f T).mpr ⟨hf_weak,
    fun t z ↦ (twoParamFlow gradW f T 0 t z).1,
    fun t z ↦ (twoParamFlow gradW f T 0 t z).2,
    ?_, ?_, ?_⟩
  · rw [isCharacteristicFlowOn_def]
    refine ⟨fun z ↦ ⟨by simp [twoParamFlow_self], by simp [twoParamFlow_self]⟩,
      fun t ht z ↦ ?_, fun t ht z ↦ ?_⟩
    · refine ((ContinuousLinearMap.fst ℝ (PhysSpace d) (PhysSpace d)).hasFDerivAt
        |>.comp_hasDerivWithinAt t
          (hasDerivWithinAt_twoParamFlow_Icc hL hT.le hf_mom hf_cont 0 ht z)).congr_deriv ?_
      rw [vlasovField_def]; rfl
    · refine ((ContinuousLinearMap.snd ℝ (PhysSpace d) (PhysSpace d)).hasFDerivAt
        |>.comp_hasDerivWithinAt t
          (hasDerivWithinAt_twoParamFlow_Icc hL hT.le hf_mom hf_cont 0 ht z)).congr_deriv ?_
      rw [vlasovField_def]; rfl
  · intro t ht
    have hmom_t := hf_mom t ht
    have hmom_0 := hf_mom 0 ⟨le_rfl, hT.le⟩
    have : IsProbabilityMeasure (f t) := hmom_t.isProbabilityMeasure
    have : IsProbabilityMeasure (f 0) := hmom_0.isProbabilityMeasure
    have hmeas : AEMeasurable (twoParamFlow gradW f T 0 t) (f 0) :=
      (lipschitzWith_twoParamFlow hL hT.le hf_mom hf_cont 0 t).continuous.aemeasurable
    have : IsProbabilityMeasure (Measure.map (twoParamFlow gradW f T 0 t) (f 0)) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    exact measure_eq_of_forall_integral_smooth_compactSupport_eq
      (f t) (Measure.map (twoParamFlow gradW f T 0 t) (f 0)) fun φ₀ hφ₀ hsupp ↦
        dual_transport_uniqueness W gradW hgradW L hL f hT hf_weak hf_mom hf_narrow
          hf_cont hf_cont_deriv M_ρ hM_ρ_nn hM_ρ hTL_PL hφ₀ hsupp ht
  · intro s _
    exact (lipschitzWith_twoParamFlow hL hT.le hf_mom hf_cont 0 s).continuous.aemeasurable

/-! ### Non-Vacuity Witness on a Two-Particle Harmonic Oscillator -/

/-- **Non-vacuity witness for `weak_isLagrangianVlasovSolutionOn`.**
For $d = 1$, quadratic potential $W(x) = \frac{1}{2}\|x\|^2$ ($L = 1$), window $T = 1/2$
($L T^2 = 1/4 < 1$), and the two-particle symmetric harmonic oscillator $X_0(t) = (\cos t)e_0$,
$X_1(t) = -(\cos t)e_0$, $V_0(t) = -(\sin t)e_0$, $V_1(t) = (\sin t)e_0$, all hypotheses of
`weak_isLagrangianVlasovSolutionOn` are jointly satisfied. -/
theorem weak_isLagrangianVlasovSolutionOn_nonvacuous :
    let d : ℕ := 1
    let W : PhysSpace d → ℝ := quadPotential 1
    let gradW : PhysSpace d → PhysSpace d := gradient W
    let L : NNReal := Real.toNNReal |1|
    let T : ℝ := 1 / 2
    let e₀ : PhysSpace d := EuclideanSpace.single 0 1
    let X : ℝ → Fin 2 → PhysSpace d := fun t ↦ ![Real.cos t • e₀, -(Real.cos t • e₀)]
    let V : ℝ → Fin 2 → PhysSpace d := fun t ↦ ![-(Real.sin t • e₀), Real.sin t • e₀]
    let f : ℝ → Measure (PhaseSpace d) := empiricalMeasureCurve 2 X V
    (∀ x, gradW x = gradient W x) ∧
    LipschitzWith L gradW ∧
    0 < T ∧
    IsVlasovSolutionOn gradW f T ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t)) ∧
    (∀ (g : PhaseSpace d → ℝ), Continuous g → HasCompactSupport g →
      ContinuousOn (fun s ↦ ∫ z, g z ∂(f s)) (Set.Icc 0 T)) ∧
    (∀ x, Continuous (fun t ↦ convolveFunctionMeasure gradW (spatialMarginal (f t)) x)) ∧
    ContinuousOn
      (fun p : ℝ × PhysSpace d ↦
        ∫ y, fderiv ℝ gradW (p.2 - y) ∂(spatialMarginal (f p.1)))
      (Set.Icc 0 T ×ˢ (Set.univ : Set (PhysSpace d))) ∧
    (0 : ℝ) ≤ 1 ∧
    (∀ t ∈ Set.Icc (0 : ℝ) T, ∫ y, ‖y‖ ∂(spatialMarginal (f t)) ≤ 1) ∧
    LocalSmallness_PL_buffer L T := by
  intro d W gradW L T e₀ X V f
  have hgradW : ∀ x, gradW x = gradient W x := fun _ ↦ rfl
  have hL : LipschitzWith L gradW := lipschitzWith_gradient_quadPotential 1
  have hT : 0 < T := by norm_num [T]
  have hX0 : ∀ t, X t 0 = Real.cos t • e₀ := fun _ ↦ rfl
  have hX1 : ∀ t, X t 1 = -(Real.cos t • e₀) := fun _ ↦ rfl
  have hV0 : ∀ t, V t 0 = -(Real.sin t • e₀) := fun _ ↦ rfl
  have hV1 : ∀ t, V t 1 = Real.sin t • e₀ := fun _ ↦ rfl
  have hX_cont : ∀ i : Fin 2, Continuous (fun t ↦ X t i) := fun i ↦ by
    match i with
    | ⟨0, _⟩ => exact Real.continuous_cos.smul continuous_const
    | ⟨1, _⟩ => exact (Real.continuous_cos.smul continuous_const).neg
  have hV_cont : ∀ i : Fin 2, Continuous (fun t ↦ V t i) := fun i ↦ by
    match i with
    | ⟨0, _⟩ => exact (Real.continuous_sin.smul continuous_const).neg
    | ⟨1, _⟩ => exact Real.continuous_sin.smul continuous_const
  have hgradW_id : ∀ x : PhysSpace d, gradW x = x := fun x ↦ by
    dsimp only [gradW, W]; rw [gradient_quadPotential, one_smul]
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hNewton : IsNewtonSolution 2 gradW X V := by
    refine (isNewtonSolution_def 2 gradW X V).mpr ⟨fun t i ↦ ?_, fun t i ↦ ?_⟩
    · match i with
      | ⟨0, _⟩ =>
        exact ((Real.hasDerivAt_cos t).smul_const e₀).congr_deriv (neg_smul (Real.sin t) e₀)
      | ⟨1, _⟩ =>
        exact (((Real.hasDerivAt_cos t).smul_const e₀).neg).congr_deriv
          (by rw [neg_smul, neg_neg]; rfl)
    · match i with
      | ⟨0, hlt⟩ =>
        have hidx : (⟨0, hlt⟩ : Fin 2) = 0 := rfl
        have hd : HasDerivAt (fun s ↦ V s ⟨0, hlt⟩) (-(Real.cos t • e₀)) t :=
          ((Real.hasDerivAt_sin t).smul_const e₀).neg
        refine hd.congr_deriv ?_
        rw [hidx, he0, Finset.sum_singleton, hX0, hX1, hgradW_id, Nat.cast_ofNat]
        module
      | ⟨1, hlt⟩ =>
        have hidx : (⟨1, hlt⟩ : Fin 2) = 1 := rfl
        have hd : HasDerivAt (fun s ↦ V s ⟨1, hlt⟩) (Real.cos t • e₀) t :=
          (Real.hasDerivAt_sin t).smul_const e₀
        refine hd.congr_deriv ?_
        rw [hidx, he1, Finset.sum_singleton, hX0, hX1, hgradW_id, Nat.cast_ofNat]
        module
  have hf_sol : IsVlasovSolutionOn gradW f T :=
    (empiricalMeasureSolvesVlasov 2 W gradW hgradW X V hNewton).isVlasovSolutionOn T
  have hf_mom : ∀ t ∈ Set.Icc (0 : ℝ) T, HasFiniteFirstMoment (f t) := fun t _ ↦ by
    dsimp only [f]
    rw [empiricalMeasureCurve_apply]
    exact hasFiniteFirstMoment_empiricalMeasure (by norm_num) (X t) (V t)
  have hf_narrow : ∀ (g : PhaseSpace d → ℝ), Continuous g → HasCompactSupport g →
      ContinuousOn (fun s ↦ ∫ z, g z ∂(f s)) (Set.Icc 0 T) := by
    intro g hg _
    have heq : (fun s ↦ ∫ z, g z ∂(f s)) =
        fun s ↦ (2 : ℝ)⁻¹ • (g (X s 0, V s 0) + g (X s 1, V s 1)) := by
      funext s
      dsimp only [f]
      rw [empiricalMeasureCurve_apply, integral_empiricalMeasure, Fin.sum_univ_two,
        Nat.cast_ofNat]
    rw [heq]
    exact (((hg.comp ((hX_cont 0).prodMk (hV_cont 0))).add
      (hg.comp ((hX_cont 1).prodMk (hV_cont 1)))).const_smul (2 : ℝ)⁻¹).continuousOn
  have hf_cont : ∀ x, Continuous
      (fun t ↦ convolveFunctionMeasure gradW (spatialMarginal (f t)) x) := by
    intro x
    have heq : (fun t ↦ convolveFunctionMeasure gradW (spatialMarginal (f t)) x) =
        fun t ↦ (2 : ℝ)⁻¹ • (gradW (x - X t 0) + gradW (x - X t 1)) := by
      funext t
      dsimp only [f]
      rw [empiricalMeasureCurve_apply,
        convolveFunctionMeasure_spatialMarginal_empiricalMeasure, Fin.sum_univ_two,
        Nat.cast_ofNat]
    rw [heq]
    exact ((hL.continuous.comp (continuous_const.sub (hX_cont 0))).add
      (hL.continuous.comp (continuous_const.sub (hX_cont 1)))).const_smul (2 : ℝ)⁻¹
  have hf_cont_deriv : ContinuousOn
      (fun p : ℝ × PhysSpace d ↦
        ∫ y, fderiv ℝ gradW (p.2 - y) ∂(spatialMarginal (f p.1)))
      (Set.Icc 0 T ×ˢ (Set.univ : Set (PhysSpace d))) := by
    have hgradW_eq : gradW = ContinuousLinearMap.id ℝ (PhysSpace d) := funext hgradW_id
    have hfderiv_const : ∀ z : PhysSpace d,
        fderiv ℝ gradW z = ContinuousLinearMap.id ℝ (PhysSpace d) := fun z ↦ by
      rw [hgradW_eq, ContinuousLinearMap.fderiv]
    have hconst : (fun p : ℝ × PhysSpace d ↦
        ∫ y, fderiv ℝ gradW (p.2 - y) ∂(spatialMarginal (f p.1))) =
        fun _ ↦ ContinuousLinearMap.id ℝ (PhysSpace d) := by
      funext p
      have : IsProbabilityMeasure (spatialMarginal (f p.1)) := by
        dsimp only [f]
        rw [empiricalMeasureCurve_apply]
        exact (hasFiniteFirstMoment_empiricalMeasure (by norm_num) (X p.1) (V p.1))
          |>.isProbabilityMeasure_spatialMarginal
      simp [hfderiv_const, MeasureTheory.integral_const]
    rw [hconst]
    exact continuousOn_const
  have hM_ρ : ∀ t ∈ Set.Icc (0 : ℝ) T, ∫ y, ‖y‖ ∂(spatialMarginal (f t)) ≤ 1 := by
    intro t _
    have heq : ∫ y, ‖y‖ ∂(spatialMarginal (f t)) =
        (2 : ℝ)⁻¹ * (‖X t 0‖ + ‖X t 1‖) := by
      dsimp only [f]
      rw [spatialMarginal_def, empiricalMeasureCurve_apply,
        integral_map measurable_fst.aemeasurable (by fun_prop), integral_empiricalMeasure,
        smul_eq_mul, Fin.sum_univ_two, Nat.cast_ofNat]
    rw [heq]
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have h0 : ‖X t 0‖ ≤ 1 := by
      simp [hX0, norm_smul, he₀, Real.abs_cos_le_one]
    have h1 : ‖X t 1‖ ≤ 1 := by
      simp [hX1, norm_smul, he₀, Real.abs_cos_le_one]
    linarith
  have hTL_PL : LocalSmallness_PL_buffer L T := by
    rw [localSmallness_PL_buffer_iff]
    norm_num [L, T]
  exact ⟨hgradW, hL, hT, hf_sol, hf_mom, hf_narrow, hf_cont, hf_cont_deriv,
    zero_le_one, hM_ρ, hTL_PL⟩

end Papers.arxiv_2607_08986

end
