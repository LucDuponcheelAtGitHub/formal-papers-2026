module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticDifferentialEquation.MultivariateLipschitz.Uniqueness
public import Papers.arxiv_2606_19681.EulerianTransport
public import Papers.arxiv_2606_19681.SmallNoiseMoments

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Domain Localization and Smooth Cutoff Globalization

Formalization of the smooth cutoff globalization argument for Assumption 3.8 of Shingyu Leung's
preprint *A Moment-Based Eulerian Method for Variance-Based Finite-Time Lyapunov Exponent
Computation in Stochastic Flows* (`arXiv:2606.19681v1`), removing global boundedness and global
Lipschitz requirements outside the spatial domain `Ω ⊂ ℝᵈ`:

1. **Smooth cutoff globalization**: given `DomainSmoothSmallNoiseFlowData d m Ω u B T` and a
   compact set `K ⊆ Ω` (typically the deterministic trajectory image `γ '' Icc 0 T`), constructs
   a compactly supported smooth cutoff `ψ` (`tsupport ψ ⊆ Ω`, `ψ ≡ 1` on a closed thickening
   `r₀ > 0` around `K`) and proves that `(uCut, BCut) := (ψ • u, ψ • B)` satisfies global
   `SmoothSmallNoiseFlowData d m uCut BCut T`.
2. **Deterministic and variational equivalence**: proves `detFlow`, `backwardLabel`,
   `variationalGen`, `variationalMat`, `charCovSol`, `charCovPullback`, and
   `IsLinearizedDisplacement` for `(u, B)` coincide with those for `(uCut, BCut)` along any
   `IsLocalDetTrajectory Ω u T x₀ γ`.

All results are proved under standard Lean axioms.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 3.5 (Assumption 3.8, Theorem 3.9).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
  Topology
open scoped ENNReal InnerProductSpace Interval Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2606_19681

/-! ### 1. Cutoff Globalization and Deterministic/Variational Agreement on Compact Neighborhoods -/

section CutoffGlobalization

variable {d m : ℕ}

/-- Given a compact subset `K` of an open set `Ω ⊆ ℝᵈ`, constructs a smooth cutoff `ψ` with
`range ψ ⊆ [0, 1]`, `HasCompactSupport ψ`, `tsupport ψ ⊆ Ω`, and a radius `r₀ > 0` such that
`closedBall y r₀ ⊆ interior (ψ ⁻¹' {1}) ⊆ Ω` (so `ψ = 1` on `closedBall y r₀`) for every `y ∈ K`.
-/
theorem exists_closedThickening_cutoff
    {K Ω : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (r₀ : ℝ),
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ range ψ ⊆ Icc 0 1 ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ω ∧
      0 < r₀ ∧ ∀ y ∈ K, ∀ z ∈ closedBall y r₀,
        z ∈ interior (ψ ⁻¹' {1}) ∧ z ∈ Ω ∧ ψ z = 1 := by
  obtain ⟨ψ, hψ_cd, hψ_range, hK_int, hψ_cpt, hψ_tsupp⟩ :=
    hK.exists_contDiff_cutoff hΩ hKΩ
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK.exists_thickening_subset_open isOpen_interior hK_int
  refine ⟨ψ, δ / 2, hψ_cd, hψ_range, hψ_cpt, hψ_tsupp, by positivity, fun y hy z hz ↦ ?_⟩
  have hz_int : z ∈ interior (ψ ⁻¹' {1}) :=
    hδ_sub (Metric.ball_subset_thickening hy δ (Metric.closedBall_subset_ball (by linarith) hz))
  have hz_pre : z ∈ ψ ⁻¹' {1} := interior_subset hz_int
  have hz_tsupp : z ∈ tsupport ψ :=
    subset_tsupport ψ (show ψ z ≠ 0 by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz_pre
      rw [hz_pre]; norm_num)
  exact ⟨hz_int, hψ_tsupp hz_tsupp, hz_pre⟩

private lemma prod_continuousOn_cutoff_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ) (hψ_tsupp : tsupport ψ ⊆ Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → E} {T : ℝ}
    (hf : ContinuousOn (uncurry f) (Ω ×ˢ Icc 0 T)) :
    ContinuousOn (uncurry (fun x τ ↦ ψ x • f x τ)) (univ ×ˢ Icc 0 T) := by
  rw [_root_.continuousOn_iff]
  intro ⟨x, τ⟩ hx U hU hfxU
  by_cases hxΩ : x ∈ Ω
  · have h_on : ContinuousOn (uncurry (fun z s ↦ ψ z • f z s)) (Ω ×ˢ Icc 0 T) :=
      ((hψ_cont.comp continuous_fst).continuousOn).smul hf
    have hV_mem := (h_on (x, τ) ⟨hxΩ, hx.2⟩) (hU.mem_nhds hfxU)
    rw [Filter.mem_map, mem_nhdsWithin] at hV_mem
    obtain ⟨W, hW_open, hxW, hW_sub⟩ := hV_mem
    refine ⟨W ∩ (Ω ×ˢ univ), hW_open.inter (hΩ.prod isOpen_univ), ⟨hxW, hxΩ, mem_univ _⟩, ?_⟩
    intro ⟨z, s⟩ hz
    exact hW_sub ⟨hz.1.1, hz.1.2.1, hz.2.2⟩
  · have hx_compl : x ∈ (tsupport ψ)ᶜ := fun hx_ts ↦ hxΩ (hψ_tsupp hx_ts)
    refine ⟨(tsupport ψ)ᶜ ×ˢ univ, (isClosed_tsupport ψ).isOpen_compl.prod isOpen_univ,
      ⟨hx_compl, mem_univ _⟩, ?_⟩
    intro ⟨z, s⟩ hz
    have hψz : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz.1.1
    have hzero : uncurry (fun w t ↦ ψ w • f w t) (x, τ) = 0 := by
      simp [uncurry, image_eq_zero_of_notMem_tsupport hx_compl]
    have hfz : uncurry (fun w t ↦ ψ w • f w t) (z, s) = 0 := by simp [uncurry, hψz]
    change uncurry (fun x τ ↦ ψ x • f x τ) (z, s) ∈ U
    rw [hfz, ← hzero]
    exact hfxU

private lemma fderiv_cutoff_smul_eq_of_mem {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_diff : Differentiable ℝ ψ) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_diff : DifferentiableOn ℝ g Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    fderiv ℝ (fun z ↦ ψ z • g z) x =
      ψ x • fderiv ℝ g x + (fderiv ℝ ψ x).smulRight (g x) := by
  have hg_at : DifferentiableAt ℝ g x := hg_diff.differentiableAt (hΩ.mem_nhds hx)
  exact ((hψ_diff x).hasFDerivAt.smul hg_at.hasFDerivAt).fderiv

private lemma fderiv_cutoff_smul_eq_zero_of_notMem {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ tsupport ψ) :
    fderiv ℝ (fun z ↦ ψ z • g z) x = 0 := by
  have hev : (fun z ↦ ψ z • g z) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  rw [hev.fderiv_eq]; simp

private lemma norm_smulRight_le' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] ℝ) (v : F) :
    ‖L.smulRight v‖ ≤ ‖L‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun y ↦ ?_
  calc ‖L.smulRight v y‖ = ‖L y • v‖ := rfl
    _ = ‖L y‖ * ‖v‖ := norm_smul _ _
    _ ≤ (‖L‖ * ‖y‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖L‖ * ‖v‖ * ‖y‖ := by ring

private lemma cutoff_second_fderiv_norm_le {d m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B T)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_bdd : ∀ x, ‖ψ x‖ ≤ 1) (hψ_tsupp : tsupport ψ ⊆ Ω)
    {L_ψ M_ψ2 M_u0 K_u0 M_u2 : ℝ} (hLψ_nn : 0 ≤ L_ψ) (hMψ2_nn : 0 ≤ M_ψ2)
    (hMu0_nn : 0 ≤ M_u0) (hKu0_nn : 0 ≤ K_u0) (hMu2_nn : 0 ≤ M_u2)
    (hLψ_bound : ∀ x, ‖fderiv ℝ ψ x‖ ≤ L_ψ)
    (hMψ2_bound : ∀ x, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ M_ψ2)
    (hMu0_bound : ∀ x ∈ tsupport ψ, ∀ τ ∈ Icc 0 T, ‖u x τ‖ ≤ M_u0)
    (hKu0_bound : ∀ x ∈ tsupport ψ, ∀ τ ∈ Icc 0 T, ‖fderiv ℝ (fun z ↦ u z τ) x‖ ≤ K_u0)
    (hMu2_bound : ∀ x ∈ tsupport ψ, ∀ τ ∈ Icc 0 T,
      ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) x‖ ≤ M_u2)
    (x : EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    ‖fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ ψ w • u w τ) z) x‖ ≤
      M_u2 + 2 * L_ψ * K_u0 + M_ψ2 * M_u0 := by
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by simp)
  have hψ_fderiv_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := hψ_cd.fderiv_right (by simp)
  have hψ_fderiv_diff : Differentiable ℝ (fderiv ℝ ψ) := hψ_fderiv_cd.differentiable (by simp)
  by_cases hx : x ∈ tsupport ψ
  · have hxΩ : x ∈ Ω := hψ_tsupp hx
    have hev : (fun z ↦ fderiv ℝ (fun w ↦ ψ w • u w τ) z) =ᶠ[𝓝 x]
        (fun z ↦ ψ z • fderiv ℝ (fun w ↦ u w τ) z +
          ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d)) (fderiv ℝ ψ z) (u z τ)) := by
      filter_upwards [hdata.Ω_open.mem_nhds hxΩ] with z hz
      exact fderiv_cutoff_smul_eq_of_mem hψ_diff hdata.Ω_open
        ((hdata.u_contDiff_space τ hτ).differentiableOn (by simp)) hz
    rw [hev.fderiv_eq]
    have hu_diff : DifferentiableAt ℝ (fun w ↦ u w τ) x :=
      ((hdata.u_contDiff_space τ hτ).differentiableOn (by simp)).differentiableAt
        (hdata.Ω_open.mem_nhds hxΩ)
    have hfu_diff : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) x := by
      have hcd1 : ContDiffOn ℝ 1 (fderivWithin ℝ (fun w ↦ u w τ) Ω) Ω :=
        (hdata.u_contDiff_space τ hτ).fderivWithin hdata.Ω_open.uniqueDiffOn (by norm_num)
      have hcongr : (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) =ᶠ[𝓝 x]
          fderivWithin ℝ (fun w ↦ u w τ) Ω := by
        filter_upwards [hdata.Ω_open.mem_nhds hxΩ] with z hz
        exact (fderivWithin_of_isOpen hdata.Ω_open hz).symm
      exact (hcongr.differentiableAt_iff).mpr
        ((hcd1.differentiableOn (by simp)).differentiableAt (hdata.Ω_open.mem_nhds hxΩ))
    have hd1 : HasFDerivAt (fun z ↦ ψ z • fderiv ℝ (fun w ↦ u w τ) z)
        (ψ x • fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) x +
          (fderiv ℝ ψ x).smulRight (fderiv ℝ (fun w ↦ u w τ) x)) x :=
      (hψ_diff x).hasFDerivAt.smul hfu_diff.hasFDerivAt
    have hd2 : HasFDerivAt (fun z ↦ ContinuousLinearMap.smulRightL ℝ
        (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) (fderiv ℝ ψ z) (u z τ))
        ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) (fderiv ℝ ψ x)).comp (fderiv ℝ (fun w ↦ u w τ) x) +
          ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d))).comp (fderiv ℝ (fderiv ℝ ψ) x)).flip (u x τ)) x :=
      ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))).hasFDerivAt.comp x
          (hψ_fderiv_diff x).hasFDerivAt).clm_apply hu_diff.hasFDerivAt
    have hadd_fd : fderiv ℝ (fun z ↦ ψ z • fderiv ℝ (fun w ↦ u w τ) z +
        ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) (fderiv ℝ ψ z) (u z τ)) x =
        (ψ x • fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) x +
          (fderiv ℝ ψ x).smulRight (fderiv ℝ (fun w ↦ u w τ) x)) +
        ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) (fderiv ℝ ψ x)).comp (fderiv ℝ (fun w ↦ u w τ) x) +
          ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d))).comp (fderiv ℝ (fderiv ℝ ψ) x)).flip (u x τ)) :=
      (hd1.add hd2).fderiv
    rw [hadd_fd]
    have h1 : ‖ψ x • fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) x‖ ≤ M_u2 := by
      rw [norm_smul]
      exact (mul_le_mul (hψ_bdd x) (hMu2_bound x hx τ hτ) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have h2 : ‖(fderiv ℝ ψ x).smulRight (fderiv ℝ (fun w ↦ u w τ) x)‖ ≤ L_ψ * K_u0 :=
      (norm_smulRight_le' _ _).trans
        (mul_le_mul (hLψ_bound x) (hKu0_bound x hx τ hτ) (norm_nonneg _) hLψ_nn)
    have hsm_op : ‖ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
      exact norm_smulRight_le' L v
    have h3 : ‖(ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) (fderiv ℝ ψ x)).comp (fderiv ℝ (fun w ↦ u w τ) x)‖ ≤
        L_ψ * K_u0 := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hLnorm : ‖ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d)) (fderiv ℝ ψ x)‖ ≤ L_ψ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          ((mul_le_mul hsm_op (hLψ_bound x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      exact mul_le_mul hLnorm (hKu0_bound x hx τ hτ) (norm_nonneg _) hLψ_nn
    have h4 : ‖((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d))).comp (fderiv ℝ (fderiv ℝ ψ) x)).flip (u x τ)‖ ≤
        M_ψ2 * M_u0 := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hMψ2_nn hMu0_nn) fun h ↦ ?_)
      simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply]
      calc ‖ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
              (EuclideanSpace ℝ (Fin d)) ((fderiv ℝ (fderiv ℝ ψ) x) h) (u x τ)‖
          = ‖((fderiv ℝ (fderiv ℝ ψ) x) h).smulRight (u x τ)‖ := rfl
        _ ≤ ‖(fderiv ℝ (fderiv ℝ ψ) x) h‖ * ‖u x τ‖ := norm_smulRight_le' _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) x‖ * ‖h‖) * ‖u x τ‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (M_ψ2 * ‖h‖) * M_u0 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hMψ2_bound x) (norm_nonneg _))
              (hMu0_bound x hx τ hτ) (norm_nonneg _) (mul_nonneg hMψ2_nn (norm_nonneg _))
        _ = M_ψ2 * M_u0 * ‖h‖ := by ring
    calc ‖(ψ x • fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ u w τ) z) x +
            (fderiv ℝ ψ x).smulRight (fderiv ℝ (fun w ↦ u w τ) x)) +
          ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d)) (fderiv ℝ ψ x)).comp (fderiv ℝ (fun w ↦ u w τ) x) +
          ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d))).comp (fderiv ℝ (fderiv ℝ ψ) x)).flip (u x τ))‖
        ≤ (M_u2 + L_ψ * K_u0) + (L_ψ * K_u0 + M_ψ2 * M_u0) :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add h1 h2))
            ((norm_add_le _ _).trans (add_le_add h3 h4)))
      _ = M_u2 + 2 * L_ψ * K_u0 + M_ψ2 * M_u0 := by ring
  · have hev : (fun z ↦ fderiv ℝ (fun w ↦ ψ w • u w τ) z) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with z hz
      exact fderiv_cutoff_smul_eq_zero_of_notMem hz
    rw [hev.fderiv_eq]; simp only [fderiv_fun_const, Pi.zero_apply, norm_zero]; positivity

/-- Multiplying `(u, B)` by a smooth compactly supported cutoff `ψ` with `tsupport ψ ⊆ Ω` upgrades
`DomainSmoothSmallNoiseFlowData d m Ω u B T` to a global `SmoothSmallNoiseFlowData`. -/
theorem smoothSmallNoiseFlowData_cutoff
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ}
    (_hT : 0 ≤ T) (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B T)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_range : range ψ ⊆ Icc 0 1) (hψ_cpt : HasCompactSupport ψ) (hψ_tsupp : tsupport ψ ⊆ Ω) :
    Nonempty (SmoothSmallNoiseFlowData d m (fun x τ ↦ ψ x • u x τ)
      (fun x τ ↦ ψ x • B x τ) T) := by
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by simp)
  have hψ_fderiv_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) := hψ_cd.fderiv_right (by simp)
  have hψ_fderiv_cont : Continuous (fderiv ℝ ψ) := hψ_fderiv_cd.continuous
  have hψ_fderiv2_cont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ ψ) x) :=
    (hψ_fderiv_cd.fderiv_right (m := (1 : ℕ∞)) (by simp)).continuous
  have hu_cont : ContinuousOn (uncurry (fun x τ ↦ ψ x • u x τ)) (univ ×ˢ Icc 0 T) :=
    prod_continuousOn_cutoff_smul hdata.Ω_open hψ_cont hψ_tsupp hdata.u_continuousOn
  have hB_cont : ContinuousOn (uncurry (fun x τ ↦ ψ x • B x τ)) (univ ×ˢ Icc 0 T) :=
    prod_continuousOn_cutoff_smul hdata.Ω_open hψ_cont hψ_tsupp hdata.B_continuousOn
  have hu_cd : ∀ τ ∈ Icc 0 T, ContDiff ℝ 2 (fun x ↦ ψ x • u x τ) := fun τ hτ ↦
    (hdata.u_contDiff_space τ hτ).contDiff_smul_of_tsupport_subset hdata.Ω_open
      (hψ_cd.contDiffOn.of_le (by simp)) hψ_tsupp
  have hfderiv_u_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (fun x ↦ ψ x • u x p.1) p.2) (Icc 0 T ×ˢ univ) := by
    rw [_root_.continuousOn_iff]
    intro ⟨τ, x⟩ hτx U hU hfU
    by_cases hxΩ : x ∈ Ω
    · let G : ℝ × EuclideanSpace ℝ (Fin d) →
          (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := fun p ↦
        ψ p.2 • fderiv ℝ (fun z ↦ u z p.1) p.2 +
          ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
            (fderiv ℝ ψ p.2) (u p.2 p.1)
      have hG_eq : ∀ q ∈ Icc 0 T ×ˢ Ω,
          fderiv ℝ (fun z ↦ ψ z • u z q.1) q.2 = G q := fun q hq ↦
        fderiv_cutoff_smul_eq_of_mem hψ_diff hdata.Ω_open
          ((hdata.u_contDiff_space q.1 hq.1).differentiableOn (by simp)) hq.2
      have hG_cont : ContinuousOn G (Icc 0 T ×ˢ Ω) := by
        refine ((hψ_cont.comp continuous_snd).continuousOn.smul
          hdata.fderiv_u_continuousOn).add ?_
        have hsm1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
            ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
              (EuclideanSpace ℝ (Fin d)) (fderiv ℝ ψ p.2)) (Icc 0 T ×ˢ Ω) :=
          ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace ℝ (Fin d))).continuous.comp
            (hψ_fderiv_cont.comp continuous_snd)).continuousOn
        have hsm2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.2 p.1)
            (Icc 0 T ×ˢ Ω) :=
          hdata.u_continuousOn.comp continuous_swap.continuousOn fun q hq ↦ ⟨hq.2, hq.1⟩
        exact hsm1.clm_apply hsm2
      have hG_cont' : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ (fun z ↦ ψ z • u z p.1) p.2) (Icc 0 T ×ˢ Ω) :=
        hG_cont.congr fun q hq ↦ hG_eq q hq
      have hV_mem := (hG_cont' (τ, x) ⟨hτx.1, hxΩ⟩) (hU.mem_nhds hfU)
      rw [Filter.mem_map, mem_nhdsWithin] at hV_mem
      obtain ⟨W, hW_open, hxW, hW_sub⟩ := hV_mem
      refine ⟨W ∩ (univ ×ˢ Ω), hW_open.inter (isOpen_univ.prod hdata.Ω_open),
        ⟨hxW, mem_univ _, hxΩ⟩, fun q hq ↦ hW_sub ⟨hq.1.1, hq.2.1, hq.1.2.2⟩⟩
    · have hx_compl : x ∈ (tsupport ψ)ᶜ := fun hx_ts ↦ hxΩ (hψ_tsupp hx_ts)
      refine ⟨univ ×ˢ (tsupport ψ)ᶜ, isOpen_univ.prod (isClosed_tsupport ψ).isOpen_compl,
        ⟨mem_univ _, hx_compl⟩, ?_⟩
      intro ⟨s, z⟩ hzs
      have hz_eq : fderiv ℝ (fun w ↦ ψ w • u w s) z = 0 :=
        fderiv_cutoff_smul_eq_zero_of_notMem hzs.1.2
      have hx_eq : fderiv ℝ (fun w ↦ ψ w • u w τ) x = 0 :=
        fderiv_cutoff_smul_eq_zero_of_notMem hx_compl
      change fderiv ℝ (fun x ↦ ψ x • u x s) z ∈ U
      rw [hz_eq, ← hx_eq]
      exact hfU
  have hKψ_cpt : IsCompact (tsupport ψ) := hψ_cpt
  have hIcc_cpt : IsCompact (Icc 0 T) := isCompact_Icc
  have hψ_bdd : ∀ x, ‖ψ x‖ ≤ 1 := fun x ↦ by
    have hr := hψ_range (mem_range_self x)
    rw [Real.norm_of_nonneg hr.1]
    exact hr.2
  obtain ⟨L_ψ, hLψ_nn, hLψ_bound⟩ :
      ∃ L_ψ : ℝ, 0 ≤ L_ψ ∧ ∀ x, ‖fderiv ℝ ψ x‖ ≤ L_ψ := by
    obtain ⟨L₀, hL₀⟩ := hKψ_cpt.exists_bound_of_continuousOn hψ_fderiv_cont.norm.continuousOn
    refine ⟨max L₀ 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport ψ
    · exact (le_abs_self _).trans ((hL₀ x hx).trans (le_max_left _ _))
    · have hev : ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      simp [hev.fderiv_eq]
  have hψ_lip : ∀ x y, |ψ x - ψ y| ≤ L_ψ * ‖x - y‖ := fun x y ↦ by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hψ_diff z) (fun z _ ↦ hLψ_bound z) (mem_univ y) (mem_univ x)
  obtain ⟨M_ψ2, hMψ2_nn, hMψ2_bound⟩ :
      ∃ M_ψ2 : ℝ, 0 ≤ M_ψ2 ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ M_ψ2 := by
    obtain ⟨M₀, hM₀⟩ := hKψ_cpt.exists_bound_of_continuousOn hψ_fderiv2_cont.norm.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport ψ
    · exact (le_abs_self _).trans ((hM₀ x hx).trans (le_max_left _ _))
    · have hev : fderiv ℝ ψ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with z hz
        have hev2 : ψ =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
          exact image_eq_zero_of_notMem_tsupport hw
        simp [hev2.fderiv_eq]
      simp [hev.fderiv_eq]
  obtain ⟨M_u0, hMu0_nn, hMu0_bound⟩ :
      ∃ M_u0 : ℝ, 0 ≤ M_u0 ∧ ∀ x ∈ tsupport ψ, ∀ τ ∈ Icc 0 T, ‖u x τ‖ ≤ M_u0 := by
    have hcpt : IsCompact (tsupport ψ ×ˢ Icc 0 T) := hKψ_cpt.prod hIcc_cpt
    have h_u_norm : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ‖u p.1 p.2‖)
        (tsupport ψ ×ˢ Icc 0 T) :=
      (hdata.u_continuousOn.mono (Set.prod_mono hψ_tsupp Subset.rfl)).norm
    obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuousOn h_u_norm
    exact ⟨max M₀ 0, le_max_right _ _, fun x hx τ hτ ↦
      (le_abs_self _).trans ((hM₀ (x, τ) ⟨hx, hτ⟩).trans (le_max_left _ _))⟩
  obtain ⟨K_u0, hKu0_nn, hKu0_bound⟩ :
      ∃ K_u0 : ℝ, 0 ≤ K_u0 ∧ ∀ x ∈ tsupport ψ, ∀ τ ∈ Icc 0 T,
        ‖fderiv ℝ (fun z ↦ u z τ) x‖ ≤ K_u0 := by
    have hcpt : IsCompact (Icc 0 T ×ˢ tsupport ψ) := hIcc_cpt.prod hKψ_cpt
    have h_fu_norm : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ‖fderiv ℝ (fun z ↦ u z p.1) p.2‖) (Icc 0 T ×ˢ tsupport ψ) :=
      (hdata.fderiv_u_continuousOn.mono (Set.prod_mono Subset.rfl hψ_tsupp)).norm
    obtain ⟨K₀, hK₀⟩ := hcpt.exists_bound_of_continuousOn h_fu_norm
    exact ⟨max K₀ 0, le_max_right _ _, fun x hx τ hτ ↦
      (le_abs_self _).trans ((hK₀ (τ, x) ⟨hτ, hx⟩).trans (le_max_left _ _))⟩
  obtain ⟨M_u2, hMu2_nn, hMu2_bound⟩ :=
    hdata.second_fderiv_u_loc_bound (tsupport ψ) hψ_tsupp hKψ_cpt
  obtain ⟨B_max, hBmax_nn, hBmax_bound⟩ :
      ∃ B_max : ℝ, 0 ≤ B_max ∧ ∀ x ∈ tsupport ψ, ∀ τ ∈ Icc 0 T, ∀ i k, |B x τ i k| ≤ B_max := by
    have hcpt : IsCompact (tsupport ψ ×ˢ Icc 0 T) := hKψ_cpt.prod hIcc_cpt
    have hB_entry_bdd : ∀ i : Fin d, ∀ k : Fin m,
        ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ x ∈ tsupport ψ, ∀ τ ∈ Icc 0 T, |B x τ i k| ≤ B₀ := by
      intro i k
      have hcont_entry : Continuous (fun M : Matrix (Fin d) (Fin m) ℝ ↦ M i k) :=
        (continuous_apply k).comp (continuous_apply i)
      have hentry : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ |B p.1 p.2 i k|)
          (tsupport ψ ×ˢ Icc 0 T) :=
        (hcont_entry.comp_continuousOn
          (hdata.B_continuousOn.mono (Set.prod_mono hψ_tsupp Subset.rfl))).abs
      obtain ⟨B₀, hB₀⟩ := hcpt.exists_bound_of_continuousOn hentry
      exact ⟨max B₀ 0, le_max_right _ _, fun x hx τ hτ ↦
        (le_max_left _ _).trans'
          ((Real.norm_of_nonneg (abs_nonneg _)).symm.trans_le (hB₀ (x, τ) ⟨hx, hτ⟩))⟩
    choose B_ik hBik_nn hBik_bd using hB_entry_bdd
    refine ⟨∑ i : Fin d, ∑ k : Fin m, B_ik i k,
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦ hBik_nn i k,
      fun x hx τ hτ i k ↦ (hBik_bd i k x hx τ hτ).trans ?_⟩
    exact (Finset.single_le_sum (fun k' _ ↦ hBik_nn i k') (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k' _ ↦ hBik_nn i' k')
        (Finset.mem_univ i))
  obtain ⟨L_B0, hLB0_nn, hLB0_bound⟩ := hdata.B_loc_lip (tsupport ψ) hψ_tsupp hKψ_cpt
  refine ⟨⟨hu_cont, hu_cd, hfderiv_u_cont, K_u0 + L_ψ * M_u0, by positivity, ?_,
    M_u2 + 2 * L_ψ * K_u0 + M_ψ2 * M_u0, by positivity, ?_, hB_cont,
    B_max, hBmax_nn, ?_, L_ψ * B_max + L_B0, by positivity, ?_⟩⟩
  · intro x τ hτ
    by_cases hx : x ∈ tsupport ψ
    · rw [fderiv_cutoff_smul_eq_of_mem hψ_diff hdata.Ω_open
        ((hdata.u_contDiff_space τ hτ).differentiableOn (by simp)) (hψ_tsupp hx)]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · calc ‖ψ x • fderiv ℝ (fun z ↦ u z τ) x‖
            = ‖ψ x‖ * ‖fderiv ℝ (fun z ↦ u z τ) x‖ := norm_smul _ _
          _ ≤ 1 * K_u0 := mul_le_mul (hψ_bdd x) (hKu0_bound x hx τ hτ) (norm_nonneg _) zero_le_one
          _ = K_u0 := one_mul _
      · calc ‖(fderiv ℝ ψ x).smulRight (u x τ)‖
            ≤ ‖fderiv ℝ ψ x‖ * ‖u x τ‖ := norm_smulRight_le' _ _
          _ ≤ L_ψ * M_u0 := mul_le_mul (hLψ_bound x) (hMu0_bound x hx τ hτ) (norm_nonneg _) hLψ_nn
    · rw [fderiv_cutoff_smul_eq_zero_of_notMem hx, norm_zero]
      positivity
  · intro x τ hτ
    exact cutoff_second_fderiv_norm_le hdata hψ_cd hψ_bdd hψ_tsupp hLψ_nn hMψ2_nn hMu0_nn
      hKu0_nn hMu2_nn hLψ_bound hMψ2_bound hMu0_bound hKu0_bound hMu2_bound x hτ
  · intro x τ hτ i k
    by_cases hx : x ∈ tsupport ψ
    · simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]
      calc |ψ x| * |B x τ i k| ≤ 1 * B_max :=
            mul_le_mul (by simpa only [Real.norm_eq_abs] using hψ_bdd x)
              (hBmax_bound x hx τ hτ i k) (abs_nonneg _) zero_le_one
        _ = B_max := one_mul _
    · simp only [Matrix.smul_apply, smul_eq_mul, image_eq_zero_of_notMem_tsupport hx, zero_mul,
        abs_zero]
      exact hBmax_nn
  · intro τ hτ x y i k
    simp only [Matrix.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ tsupport ψ <;> by_cases hy : y ∈ tsupport ψ
    · calc |ψ x * B x τ i k - ψ y * B y τ i k|
          = |(ψ x - ψ y) * B x τ i k + ψ y * (B x τ i k - B y τ i k)| := by ring_nf
        _ ≤ |(ψ x - ψ y) * B x τ i k| + |ψ y * (B x τ i k - B y τ i k)| := abs_add_le _ _
        _ = |ψ x - ψ y| * |B x τ i k| + |ψ y| * |B x τ i k - B y τ i k| := by
            rw [abs_mul, abs_mul]
        _ ≤ (L_ψ * ‖x - y‖) * B_max + 1 * (L_B0 * ‖x - y‖) :=
            add_le_add (mul_le_mul (hψ_lip x y) (hBmax_bound x hx τ hτ i k)
              (abs_nonneg _) (mul_nonneg hLψ_nn (norm_nonneg _)))
              (mul_le_mul (by simpa only [Real.norm_eq_abs] using hψ_bdd y)
                (hLB0_bound τ hτ x hx y hy i k) (abs_nonneg _) zero_le_one)
        _ = (L_ψ * B_max + L_B0) * ‖x - y‖ := by ring
    · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hψy, zero_mul, sub_zero]
      calc |ψ x * B x τ i k| = |ψ x - ψ y| * |B x τ i k| := by rw [hψy, sub_zero, abs_mul]
        _ ≤ (L_ψ * ‖x - y‖) * B_max :=
            mul_le_mul (hψ_lip x y) (hBmax_bound x hx τ hτ i k)
              (abs_nonneg _) (mul_nonneg hLψ_nn (norm_nonneg _))
        _ ≤ (L_ψ * B_max + L_B0) * ‖x - y‖ := by
            nlinarith [norm_nonneg (x - y), hLB0_nn]
    · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      rw [hψx, zero_mul, zero_sub, abs_neg]
      calc |ψ y * B y τ i k| = |ψ x - ψ y| * |B y τ i k| := by
            rw [hψx, zero_sub, abs_neg, abs_mul]
        _ ≤ (L_ψ * ‖x - y‖) * B_max :=
            mul_le_mul (hψ_lip x y) (hBmax_bound y hy τ hτ i k)
              (abs_nonneg _) (mul_nonneg hLψ_nn (norm_nonneg _))
        _ ≤ (L_ψ * B_max + L_B0) * ‖x - y‖ := by
            nlinarith [norm_nonneg (x - y), hLB0_nn]
    · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hψx, hψy, zero_mul, zero_mul, sub_self, abs_zero]
      positivity

/-- Local uniqueness on `[0, T]` inside a compact thickening: any continuous solution `δ` of
`δ(t) = γ(t₀) + ∫_{t₀}^t u(δ(s), s) ds` agrees with `γ` identically on `[0, T]` whenever `u`
agrees with a globally Lipschitz field `uCut` on `⋃ t ∈ Icc 0 T, closedBall (γ t) r₀`. -/
theorem eqOn_of_integral_eq_in_domain
    {u uCut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {T K_uCut r₀ t₀ : ℝ} (hr₀ : 0 < r₀) (ht₀ : t₀ ∈ Icc 0 T) (_hK : 0 ≤ K_uCut)
    (huCut_cont : ContinuousOn (uncurry uCut) (univ ×ˢ Icc 0 T))
    (huCut_lip : ∀ τ ∈ Icc 0 T, ∀ x y, ‖uCut x τ - uCut y τ‖ ≤ K_uCut * ‖x - y‖)
    {γ δ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ_cont : ContinuousOn γ (Icc 0 T)) (hδ_cont : ContinuousOn δ (Icc 0 T))
    (hagree : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (γ t) r₀, u z t = uCut z t)
    (hγ_int : ∀ t ∈ Icc 0 T, γ t = γ t₀ + ∫ s in t₀..t, u (γ s) s)
    (hδ_int : ∀ t ∈ Icc 0 T, δ t = γ t₀ + ∫ s in t₀..t, u (δ s) s) :
    EqOn δ γ (Icc 0 T) := by
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hgronwall_interval : ∀ {a b : ℝ}, 0 ≤ a → a ≤ t₀ → t₀ ≤ b → b ≤ T →
      (∀ t ∈ Icc a b, δ t ∈ closedBall (γ t) r₀) → EqOn δ γ (Icc a b) := by
    intro a b ha hat₀ ht₀b hb hball t ht
    have hdiff_sub : ∀ s ∈ Ioo a b,
        HasDerivAt (fun r ↦ δ r - γ r) (uCut (δ s) s - uCut (γ s) s) s := by
      intro s hs
      have hsI : s ∈ Icc 0 T := ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩
      have hδs_cont : ContinuousOn (fun r ↦ u (δ r) r) (Icc a b) := by
        have : EqOn (fun r ↦ u (δ r) r) (fun r ↦ uCut (δ r) r) (Icc a b) := fun r hr ↦
          hagree r ⟨ha.trans hr.1, hr.2.trans hb⟩ (δ r) (hball r hr)
        refine (huCut_cont.comp ((hδ_cont.mono (Icc_subset_Icc ha hb)).prodMk continuousOn_id)
          fun r hr ↦ ⟨mem_univ _, ha.trans hr.1, hr.2.trans hb⟩).congr this
      have hγs_cont : ContinuousOn (fun r ↦ u (γ r) r) (Icc a b) := by
        have : EqOn (fun r ↦ u (γ r) r) (fun r ↦ uCut (γ r) r) (Icc a b) := fun r hr ↦
          hagree r ⟨ha.trans hr.1, hr.2.trans hb⟩ (γ r) (mem_closedBall_self hr₀.le)
        refine (huCut_cont.comp ((hγ_cont.mono (Icc_subset_Icc ha hb)).prodMk continuousOn_id)
          fun r hr ↦ ⟨mem_univ _, ha.trans hr.1, hr.2.trans hb⟩).congr this
      have hδ_deriv : HasDerivAt (fun r ↦ γ t₀ + ∫ τ in t₀..r, u (δ τ) τ) (u (δ s) s) s := by
        have hI : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        have hsm : ContinuousAt (fun r ↦ u (δ r) r) s := hδs_cont.continuousAt hI
        have hint_t₀s : IntervalIntegrable (fun τ ↦ u (δ τ) τ) volume t₀ s :=
          (hδs_cont.mono (uIcc_subset_Icc ⟨hat₀, ht₀b⟩ ⟨hs.1.le, hs.2.le⟩)).intervalIntegrable
        have hftc := intervalIntegral.integral_hasDerivAt_right hint_t₀s
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            (hδs_cont.mono Ioo_subset_Icc_self) s hs) hsm
        exact hftc.const_add (γ t₀)
      have hγ_deriv : HasDerivAt (fun r ↦ γ t₀ + ∫ τ in t₀..r, u (γ τ) τ) (u (γ s) s) s := by
        have hI : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
        have hsm : ContinuousAt (fun r ↦ u (γ r) r) s := hγs_cont.continuousAt hI
        have hint_t₀s : IntervalIntegrable (fun τ ↦ u (γ τ) τ) volume t₀ s :=
          (hγs_cont.mono (uIcc_subset_Icc ⟨hat₀, ht₀b⟩ ⟨hs.1.le, hs.2.le⟩)).intervalIntegrable
        have hftc := intervalIntegral.integral_hasDerivAt_right hint_t₀s
          (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
            (hγs_cont.mono Ioo_subset_Icc_self) s hs) hsm
        exact hftc.const_add (γ t₀)
      have hcongr_δ : δ =ᶠ[𝓝 s] fun r ↦ γ t₀ + ∫ τ in t₀..r, u (δ τ) τ := by
        filter_upwards [Icc_mem_nhds (ha.trans_lt hs.1) (hs.2.trans_le hb)] with r hr
        exact hδ_int r hr
      have hcongr_γ : γ =ᶠ[𝓝 s] fun r ↦ γ t₀ + ∫ τ in t₀..r, u (γ τ) τ := by
        filter_upwards [Icc_mem_nhds (ha.trans_lt hs.1) (hs.2.trans_le hb)] with r hr
        exact hγ_int r hr
      have h1 : HasDerivAt δ (u (δ s) s) s := hδ_deriv.congr_of_eventuallyEq hcongr_δ
      have h2 : HasDerivAt γ (u (γ s) s) s := hγ_deriv.congr_of_eventuallyEq hcongr_γ
      rw [← hagree s hsI (δ s) (hball s ⟨hs.1.le, hs.2.le⟩),
        ← hagree s hsI (γ s) (mem_closedBall_self hr₀.le)]
      exact h1.sub h2
    have h0_eq : δ t₀ = γ t₀ := by
      rw [hδ_int t₀ ht₀, intervalIntegral.integral_same, add_zero]
    have hnorm_bound := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
      ⟨hat₀, ht₀b⟩ ((hδ_cont.sub hγ_cont).mono (Icc_subset_Icc ha hb))
      hdiff_sub (show ‖(δ - γ) t₀‖ ≤ 0 by simp [Pi.sub_apply, h0_eq])
      (fun s hs ↦ show ‖uCut (δ s) s - uCut (γ s) s‖ ≤ K_uCut * ‖(δ - γ) s‖ + 0 by
        simpa [Pi.sub_apply] using
          huCut_lip s ⟨ha.trans hs.1.le, hs.2.le.trans hb⟩ (δ s) (γ s))
      t ht
    simp only [gronwallBound_ε0_δ0] at hnorm_bound
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_bound)
  have hnorm_cont : ContinuousOn (fun t ↦ ‖δ t - γ t‖) (Icc 0 T) := (hδ_cont.sub hγ_cont).norm
  have h_all_lt : ∀ t ∈ Icc 0 T, ‖δ t - γ t‖ < r₀ := by
    have h_fwd : ∀ t ∈ Icc t₀ T, ‖δ t - γ t‖ < r₀ := by
      by_contra h_ex
      push Not at h_ex
      let S : Set ℝ := {t ∈ Icc t₀ T | r₀ / 2 ≤ ‖δ t - γ t‖}
      obtain ⟨t_bad, ht_bad, hbad_ge⟩ := h_ex
      have hS_ne : S.Nonempty := ⟨t_bad, ht_bad, by linarith⟩
      let t₁ := sInf S
      have hS_closed : IsClosed S :=
        (hnorm_cont.mono (Icc_subset_Icc ht₀.1 le_rfl)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne ⟨t₀, fun t ht ↦ ht.1.1⟩
      have ht₀_lt_t₁ : t₀ < t₁ := by
        refine lt_of_le_of_ne (le_csInf hS_ne fun t ht ↦ ht.1.1) fun heq ↦ ?_
        have h0 : r₀ / 2 ≤ ‖δ t₀ - γ t₀‖ := heq ▸ ht₁_mem.2
        have h0_eq : δ t₀ = γ t₀ := by
          rw [hδ_int t₀ ht₀, intervalIntegral.integral_same, add_zero]
        rw [h0_eq, sub_self, norm_zero] at h0
        linarith
      have hball1 : ∀ t ∈ Icc t₀ t₁, δ t ∈ closedBall (γ t) r₀ := by
        intro t ht
        rw [mem_closedBall_iff_norm]
        by_cases hlt : t < t₁
        · have hnot : t ∉ S := notMem_of_lt_csInf hlt ⟨t₀, fun s hs ↦ hs.1.1⟩
          have : ¬ (r₀ / 2 ≤ ‖δ t - γ t‖) := fun h ↦ hnot ⟨⟨ht.1, ht.2.trans ht₁_mem.1.2⟩, h⟩
          linarith
        · obtain rfl : t = t₁ := le_antisymm ht.2 (not_lt.mp hlt)
          have hlim : Tendsto (fun s ↦ ‖δ s - γ s‖) (𝓝[Icc t₀ t₁] t₁) (𝓝 ‖δ t₁ - γ t₁‖) :=
            (hnorm_cont.mono (Icc_subset_Icc ht₀.1 ht₁_mem.1.2)) t₁ ⟨ht₀_lt_t₁.le, le_rfl⟩
          have hsub_nhds : 𝓝[<] t₁ ≤ 𝓝[Icc t₀ t₁] t₁ :=
            nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT ht₀_lt_t₁) Ioo_subset_Icc_self)
          have hlim' : Tendsto (fun s ↦ ‖δ s - γ s‖) (𝓝[<] t₁) (𝓝 ‖δ t₁ - γ t₁‖) :=
            hlim.mono_left hsub_nhds
          have hev_le : ∀ᶠ s in 𝓝[<] t₁, ‖δ s - γ s‖ ≤ r₀ / 2 := by
            filter_upwards [Ioo_mem_nhdsLT ht₀_lt_t₁] with s hs
            have hnot : s ∉ S := notMem_of_lt_csInf hs.2 ⟨t₀, fun q hq ↦ hq.1.1⟩
            exact le_of_not_ge fun hge ↦ hnot ⟨⟨hs.1.le, hs.2.le.trans ht₁_mem.1.2⟩, hge⟩
          exact (le_of_tendsto hlim' hev_le).trans (by linarith)
      have heq1 : δ t₁ = γ t₁ :=
        hgronwall_interval ht₀.1 le_rfl ht₀_lt_t₁.le ht₁_mem.1.2 hball1 ⟨ht₀_lt_t₁.le, le_rfl⟩
      have hge1 := ht₁_mem.2
      rw [heq1, sub_self, norm_zero] at hge1
      linarith
    have h_bwd : ∀ t ∈ Icc 0 t₀, ‖δ t - γ t‖ < r₀ := by
      by_contra h_ex
      push Not at h_ex
      let S : Set ℝ := {t ∈ Icc 0 t₀ | r₀ / 2 ≤ ‖δ t - γ t‖}
      obtain ⟨t_bad, ht_bad, hbad_ge⟩ := h_ex
      have hS_ne : S.Nonempty := ⟨t_bad, ht_bad, by linarith⟩
      let t₁ := sSup S
      have hS_closed : IsClosed S :=
        (hnorm_cont.mono (Icc_subset_Icc le_rfl ht₀.2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Ici
      have ht₁_mem : t₁ ∈ S := hS_closed.csSup_mem hS_ne ⟨t₀, fun t ht ↦ ht.1.2⟩
      have ht₁_lt_t₀ : t₁ < t₀ := by
        refine lt_of_le_of_ne (csSup_le hS_ne fun t ht ↦ ht.1.2) fun heq ↦ ?_
        have h0 : r₀ / 2 ≤ ‖δ t₀ - γ t₀‖ := heq ▸ ht₁_mem.2
        have h0_eq : δ t₀ = γ t₀ := by
          rw [hδ_int t₀ ht₀, intervalIntegral.integral_same, add_zero]
        rw [h0_eq, sub_self, norm_zero] at h0
        linarith
      have hball1 : ∀ t ∈ Icc t₁ t₀, δ t ∈ closedBall (γ t) r₀ := by
        intro t ht
        rw [mem_closedBall_iff_norm]
        by_cases hgt : t₁ < t
        · have hnot : t ∉ S := notMem_of_csSup_lt hgt ⟨t₀, fun s hs ↦ hs.1.2⟩
          have : ¬ (r₀ / 2 ≤ ‖δ t - γ t‖) := fun h ↦ hnot ⟨⟨ht₁_mem.1.1.trans ht.1, ht.2⟩, h⟩
          linarith
        · obtain rfl : t = t₁ := le_antisymm (not_lt.mp hgt) ht.1
          have hlim : Tendsto (fun s ↦ ‖δ s - γ s‖) (𝓝[Icc t₁ t₀] t₁) (𝓝 ‖δ t₁ - γ t₁‖) :=
            (hnorm_cont.mono (Icc_subset_Icc ht₁_mem.1.1 ht₀.2)) t₁ ⟨le_rfl, ht₁_lt_t₀.le⟩
          have hsub_nhds : 𝓝[>] t₁ ≤ 𝓝[Icc t₁ t₀] t₁ :=
            nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT ht₁_lt_t₀) Ioo_subset_Icc_self)
          have hlim' : Tendsto (fun s ↦ ‖δ s - γ s‖) (𝓝[>] t₁) (𝓝 ‖δ t₁ - γ t₁‖) :=
            hlim.mono_left hsub_nhds
          have hev_le : ∀ᶠ s in 𝓝[>] t₁, ‖δ s - γ s‖ ≤ r₀ / 2 := by
            filter_upwards [Ioo_mem_nhdsGT ht₁_lt_t₀] with s hs
            have hnot : s ∉ S := notMem_of_csSup_lt hs.1 ⟨t₀, fun q hq ↦ hq.1.2⟩
            exact le_of_not_ge fun hge ↦ hnot ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2.le⟩, hge⟩
          exact (le_of_tendsto hlim' hev_le).trans (by linarith)
      have heq1 : δ t₁ = γ t₁ :=
        hgronwall_interval ht₁_mem.1.1 ht₁_lt_t₀.le le_rfl ht₀.2 hball1 ⟨le_rfl, ht₁_lt_t₀.le⟩
      have hge1 := ht₁_mem.2
      rw [heq1, sub_self, norm_zero] at hge1
      linarith
    intro t ht
    rcases le_total t t₀ with hle | hge
    · exact h_bwd t ⟨ht.1, hle⟩
    · exact h_fwd t ⟨hge, ht.2⟩
  exact hgronwall_interval le_rfl ht₀.1 ht₀.2 le_rfl fun t ht ↦
    mem_closedBall_iff_norm.mpr (h_all_lt t ht).le

/-- Local uniqueness of `detFlow u 0 T t₀ (γ t₀)` and `detFlow uCut 0 T t₀ (γ t₀)` along `γ`. -/
theorem eq_detFlow_of_isLocalDetTrajectory_aux
    {u uCut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {T K_uCut r₀ t₀ : ℝ} (hr₀ : 0 < r₀) (ht₀ : t₀ ∈ Icc 0 T) (hK : 0 ≤ K_uCut)
    (huCut_cont : ContinuousOn (uncurry uCut) (univ ×ˢ Icc 0 T))
    (huCut_lip : ∀ τ ∈ Icc 0 T, ∀ x y, ‖uCut x τ - uCut y τ‖ ≤ K_uCut * ‖x - y‖)
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hagree : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (γ t) r₀, u z t = uCut z t)
    (hγ_int : ∀ t ∈ Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, u (γ s) s) :
    EqOn (detFlow u 0 T t₀ (γ t₀)) γ (Icc 0 T) ∧
      EqOn (detFlow uCut 0 T t₀ (γ t₀)) γ (Icc 0 T) := by
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  have hγ_t₀ : ∀ t ∈ Icc 0 T, γ t = γ t₀ + ∫ s in t₀..t, u (γ s) s := by
    intro t ht
    have hcont_uγ : ContinuousOn (fun s ↦ u (γ s) s) (Icc 0 T) := by
      have heq : EqOn (fun s ↦ u (γ s) s) (fun s ↦ uCut (γ s) s) (Icc 0 T) := fun s hs ↦
        hagree s hs (γ s) (mem_closedBall_self hr₀.le)
      exact (huCut_cont.comp (hγ_cont.prodMk continuousOn_id)
        fun s hs ↦ ⟨mem_univ _, hs⟩).congr heq
    have hint_0t₀ : IntervalIntegrable (fun s ↦ u (γ s) s) volume 0 t₀ :=
      (hcont_uγ.mono (uIcc_subset_Icc (left_mem_Icc.mpr hT) ht₀)).intervalIntegrable
    have hint_t₀t : IntervalIntegrable (fun s ↦ u (γ s) s) volume t₀ t :=
      (hcont_uγ.mono (uIcc_subset_Icc ht₀ ht)).intervalIntegrable
    have hsplit : (∫ s in (0 : ℝ)..t₀, u (γ s) s) + ∫ s in t₀..t, u (γ s) s =
        ∫ s in (0 : ℝ)..t, u (γ s) s :=
      intervalIntegral.integral_add_adjacent_intervals hint_0t₀ hint_t₀t
    rw [hγ_int t ht, hγ_int t₀ ht₀, add_assoc, hsplit]
  have hγ_uCut_t₀ : ∀ t ∈ Icc 0 T, γ t = γ t₀ + ∫ s in t₀..t, uCut (γ s) s := by
    intro t ht
    rw [hγ_t₀ t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    exact hagree s (uIcc_subset_Icc ht₀ ht hs) (γ s) (mem_closedBall_self hr₀.le)
  have hex_u : ∃ δ : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn δ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, δ t = γ t₀ + ∫ s in t₀..t, u (δ s) s := ⟨γ, hγ_cont, hγ_t₀⟩
  have hspec_u := Classical.choose_spec hex_u
  have hdet_u_eq : detFlow u 0 T t₀ (γ t₀) = Classical.choose hex_u := by
    ext t
    rw [detFlow_def, ODE.nonautFlow_def]
    split_ifs with h
    · rfl
    · exact absurd hex_u h
  have hu_eqOn : EqOn (detFlow u 0 T t₀ (γ t₀)) γ (Icc 0 T) := by
    rw [hdet_u_eq]
    exact eqOn_of_integral_eq_in_domain hr₀ ht₀ hK huCut_cont huCut_lip hγ_cont hspec_u.1
      hagree hγ_t₀ hspec_u.2
  have huCut_eqOn : EqOn (detFlow uCut 0 T t₀ (γ t₀)) γ (Icc 0 T) := by
    intro t ht
    exact eqOn_of_integral_eq_in_domain hr₀ ht₀ hK huCut_cont huCut_lip hγ_cont
      (continuousOn_detFlow ht₀ huCut_cont huCut_lip (γ t₀))
      (fun _ _ _ _ ↦ rfl) hγ_uCut_t₀
      (fun s hs ↦ detFlow_eq_integral ht₀ huCut_cont huCut_lip (γ t₀) hs) ht
  exact ⟨hu_eqOn, huCut_eqOn⟩

/-- Under `DomainSmoothSmallNoiseFlowData` and `IsLocalDetTrajectory Ω u T x₀ γ` with cutoff
`(ψ, r₀)` and `hcut : SmoothSmallNoiseFlowData d m uCut BCut T` (`uCut = ψ • u`, `BCut = ψ • B`),
`detFlow`, `backwardLabel`, `variationalGen`, `variationalMat`, `charCovSol`, and
`charCovPullback` for `(u, B)` coincide identically with those for `(uCut, BCut)`. -/
theorem domain_local_variational_and_charCov_eq
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ}
    (_hdata : DomainSmoothSmallNoiseFlowData d m Ω u B T)
    {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hT : 0 ≤ T) (hγ : IsLocalDetTrajectory Ω u T x₀ γ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcut : SmoothSmallNoiseFlowData d m (fun x τ ↦ ψ x • u x τ)
      (fun x τ ↦ ψ x • B x τ) T)
    (hr₀_agree : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (γ t) r₀,
      z ∈ interior (ψ ⁻¹' {1}) ∧ z ∈ Ω ∧ ψ z = 1) :
    let uCut : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) := fun x τ ↦ ψ x • u x τ
    let BCut : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ := fun x τ ↦ ψ x • B x τ
    EqOn (detFlow u 0 T 0 x₀) γ (Icc 0 T) ∧
    EqOn (detFlow uCut 0 T 0 x₀) γ (Icc 0 T) ∧
    backwardLabel u 0 T 0 T (γ T) = x₀ ∧
    backwardLabel uCut 0 T 0 T (γ T) = x₀ ∧
    variationalGen u 0 T hT 0 x₀ = variationalGen uCut 0 T hT 0 x₀ ∧
    variationalMat u 0 T hT 0 x₀ = variationalMat uCut 0 T hT 0 x₀ ∧
    EqOn (charCovSol u B 0 T hT 0 0 x₀) (charCovSol uCut BCut 0 T hT 0 0 x₀) (Icc 0 T) ∧
    charCovPullback (eulerianCovField u B 0 T hT 0 (fun _ ↦ 0)) u 0 T 0 T x₀ =
      charCovPullback (eulerianCovField uCut BCut 0 T hT 0 (fun _ ↦ 0)) uCut 0 T 0 T x₀ := by
  intro uCut BCut
  obtain ⟨_, hγ_cont, _, hγ_int⟩ := isLocalDetTrajectory_iff.mp hγ
  have hagree_u : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (γ t) r₀, u z t = uCut z t := fun t ht z hz ↦ by
    simp only [uCut, (hr₀_agree t ht z hz).2.2, one_smul]
  have hγ0 : γ 0 = x₀ := by
    have := hγ_int 0 ⟨le_rfl, hT⟩
    simpa only [intervalIntegral.integral_same, add_zero] using this
  have hγ_int' : ∀ t ∈ Icc 0 T, γ t = γ 0 + ∫ s in (0 : ℝ)..t, u (γ s) s := by
    rw [hγ0]; exact hγ_int
  have huCut_lip : ∀ τ ∈ Icc 0 T, ∀ x y, ‖uCut x τ - uCut y τ‖ ≤ hcut.Ku * ‖x - y‖ :=
    fun τ hτ x y ↦ hcut.u_lipschitz hτ x y
  obtain ⟨hdet_u, hdet_uCut⟩ := eq_detFlow_of_isLocalDetTrajectory_aux hr₀ ⟨le_rfl, hT⟩
    hcut.Ku_nonneg hcut.u_continuousOn huCut_lip hγ_cont hagree_u hγ_int'
  rw [hγ0] at hdet_u hdet_uCut
  obtain ⟨hbwd_u, hbwd_uCut⟩ := eq_detFlow_of_isLocalDetTrajectory_aux hr₀ ⟨hT, le_rfl⟩
    hcut.Ku_nonneg hcut.u_continuousOn huCut_lip hγ_cont hagree_u hγ_int'
  have hbwd_u_eq : backwardLabel u 0 T 0 T (γ T) = x₀ := by
    rw [backwardLabel_def, hbwd_u ⟨le_rfl, hT⟩, hγ0]
  have hbwd_uCut_eq : backwardLabel uCut 0 T 0 T (γ T) = x₀ := by
    rw [backwardLabel_def, hbwd_uCut ⟨le_rfl, hT⟩, hγ0]
  have hvarGen_eq : variationalGen u 0 T hT 0 x₀ = variationalGen uCut 0 T hT 0 x₀ := by
    ext τ i j
    simp only [variationalGen_def]
    let s : ℝ := Set.projIcc 0 T hT τ
    have hs : s ∈ Icc 0 T := (Set.projIcc 0 T hT τ).2
    change jacMatrix (fun x ↦ u x s) (detFlow u 0 T 0 x₀ s) i j =
      jacMatrix (fun x ↦ uCut x s) (detFlow uCut 0 T 0 x₀ s) i j
    rw [hdet_u hs, hdet_uCut hs]
    have hev : (fun x ↦ u x s) =ᶠ[𝓝 (γ s)] (fun x ↦ uCut x s) := by
      filter_upwards [isOpen_interior.mem_nhds
        (hr₀_agree s hs (γ s) (mem_closedBall_self hr₀.le)).1] with z hz
      have hψ1 : ψ z = 1 := interior_subset hz
      simp only [uCut, hψ1, one_smul]
    simp only [jacMatrix_def]
    rw [hev.fderiv_eq]
  have hvarMat_eq : variationalMat u 0 T hT 0 x₀ = variationalMat uCut 0 T hT 0 x₀ := by
    ext t s i j
    simp only [variationalMat_def, hvarGen_eq]
  have hchar_eq :
      EqOn (charCovSol u B 0 T hT 0 0 x₀) (charCovSol uCut BCut 0 T hT 0 0 x₀) (Icc 0 T) := by
    intro t ht
    simp only [charCovSol_def, hvarMat_eq]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc 0 T := uIcc_subset_Icc (left_mem_Icc.mpr hT) ht hs
    have hdet_eq : detFlow u 0 T 0 x₀ s = γ s := hdet_u hs_mem
    have hdet_eq' : detFlow uCut 0 T 0 x₀ s = γ s := hdet_uCut hs_mem
    have hB_eq : B (γ s) s = BCut (γ s) s := by
      simp only [BCut, (hr₀_agree s hs_mem (γ s) (mem_closedBall_self hr₀.le)).2.2, one_smul]
    have hdiff_eq : diffusionTensor B (γ s) s = diffusionTensor BCut (γ s) s := by
      simp only [diffusionTensor_def, hB_eq]
    rw [hdet_eq, hdet_eq', hdiff_eq]
  have hpb_eq :
      charCovPullback (eulerianCovField u B 0 T hT 0 (fun _ ↦ 0)) u 0 T 0 T x₀ =
        charCovPullback (eulerianCovField uCut BCut 0 T hT 0 (fun _ ↦ 0)) uCut 0 T 0 T x₀ := by
    have hdet_uCutT : detFlow uCut 0 T 0 x₀ T = γ T := hdet_uCut ⟨hT, le_rfl⟩
    rw [charCovPullback_def, charCovPullback_def, eulerianCovField_def, eulerianCovField_def,
      hdet_u ⟨hT, le_rfl⟩, hdet_uCutT, hbwd_u_eq, hbwd_uCut_eq, hchar_eq ⟨hT, le_rfl⟩]
  exact ⟨hdet_u, hdet_uCut, hbwd_u_eq, hbwd_uCut_eq, hvarGen_eq, hvarMat_eq, hchar_eq, hpb_eq⟩

/-- Equivalence of `IsLinearizedDisplacement` between `(u, B)` and the cutoff pair `(uCut, BCut)`
along an interior deterministic trajectory `γ` in `Ω`. -/
theorem isLinearizedDisplacement_iff_cutoff
    {Ω₀ : Type*} {mΩ : MeasurableSpace Ω₀} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω₀ → ℝ} {P : Measure Ω₀} {hW : IsFilteredIndepPreBrownian ℱ W P}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {T : ℝ}
    (hdata : DomainSmoothSmallNoiseFlowData d m Ω u B T)
    {x₀ : EuclideanSpace ℝ (Fin d)} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hT : 0 ≤ T) (hγ : IsLocalDetTrajectory Ω u T x₀ γ)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcut : SmoothSmallNoiseFlowData d m (fun x τ ↦ ψ x • u x τ)
      (fun x τ ↦ ψ x • B x τ) T)
    (hr₀_agree : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (γ t) r₀,
      z ∈ interior (ψ ⁻¹' {1}) ∧ z ∈ Ω ∧ ψ z = 1)
    {η : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)} :
    IsLinearizedDisplacement ℱ W P hW u B 0 T hT 0 x₀ η ↔
      IsLinearizedDisplacement ℱ W P hW
        (fun x τ ↦ ψ x • u x τ) (fun x τ ↦ ψ x • B x τ) 0 T hT 0 x₀ η := by
  have heq := domain_local_variational_and_charCov_eq hdata hT hγ hr₀ hcut hr₀_agree
  have hdet_u := heq.1
  have hdet_uCut := heq.2.1
  have hvarGen := heq.2.2.2.2.1
  have hdrift_eq : linearizedDrift u 0 T hT 0 x₀ =
      linearizedDrift (fun x τ ↦ ψ x • u x τ) 0 T hT 0 x₀ := by
    ext τ y i
    simp only [linearizedDrift_def, hvarGen]
  have hdiff_eq : linearizedDiff u B 0 T hT 0 x₀ =
      linearizedDiff (fun x τ ↦ ψ x • u x τ) (fun x τ ↦ ψ x • B x τ) 0 T hT 0 x₀ := by
    ext τ y i k
    simp only [linearizedDiff_def]
    let s : ℝ := Set.projIcc 0 T hT τ
    have hs : s ∈ Icc 0 T := (Set.projIcc 0 T hT τ).2
    change B (detFlow u 0 T 0 x₀ s) s i k =
      (ψ (detFlow (fun x τ ↦ ψ x • u x τ) 0 T 0 x₀ s) •
        B (detFlow (fun x τ ↦ ψ x • u x τ) 0 T 0 x₀ s) s) i k
    rw [hdet_u hs, hdet_uCut hs]
    simp only [Matrix.smul_apply, smul_eq_mul,
      (hr₀_agree s hs (γ s) (mem_closedBall_self hr₀.le)).2.2, one_mul]
  simp only [isLinearizedDisplacement_def, hdrift_eq, hdiff_eq]

end CutoffGlobalization

end Papers.arxiv_2606_19681



