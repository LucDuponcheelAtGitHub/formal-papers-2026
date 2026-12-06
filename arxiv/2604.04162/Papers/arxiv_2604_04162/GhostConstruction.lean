module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.GhostContour

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Cauchy Integral Construction for Ghost Transitions

This module formalizes the entire-function contour construction (`lem:ghostconstruction`,
`eq:cauchyint`, `eq:entireghost`, `eq:Ibound`, and `eq:condition`) from Section 6 (`sec_ghosts`)
of Fontinha–Buescu–Ramalho (`arXiv:2604.04162`):
- the counterclockwise Cauchy integral `ghostCauchyCCW M s` and its clockwise counterpart
  `ghostCauchyCW M s` along $\gamma_M$,
- holomorphicity of `ghostCauchyCCW M` off `ghostContourSet M`,
- the contour-jump identity across $D_M$ and the entire continuation `ghostEntire`, covering both
  the counterclockwise formula `eq:entireghost` and the repaired clockwise formula (Erratum 5),
- the imaginary-axis bound `eq:Ibound` (`norm_ghostCauchyCCW_mul_I_le`) and super-exponential
  growth `eq:condition` (`tendsto_ghostEntire_growth`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Equation `eq:cauchyint` (L1008–1010): `ghostCauchyCCW`, `ghostCauchyCW`.
  - Lemma 6.2 and Eq. (27) (L1006–1040):
    `ghostEntire`, `differentiable_ghostEntire`,
    `ghostEntire_eq_ghostCauchyCCW_of_notMem_closure`,
    `ghostEntire_eq_add_ghostCauchyCCW_of_mem`,
    `neg_ghostEntire_eq_ghostCauchyCW_of_notMem_closure`,
    `neg_ghostEntire_eq_ghostCauchyCW_sub_of_mem`.
  - Equations `eq:Ibound` (L1036–1038) and `eq:condition` (L962–968):
    `norm_ghostCauchyCCW_mul_I_le`, `tendsto_ghostEntire_growth`.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Topology

/-! ### Cauchy Contour Integrals on $\gamma_M$ -/

/-- Counterclockwise Cauchy integral along $\gamma_M$:
`I_CCW(s) = (2πi)⁻¹ ∫_{γ_M^CCW} e^{e^{-ζ²}} / (s - ζ) dζ` (`eq:cauchyint`). -/
noncomputable def ghostCauchyCCW (M : ℝ) (s : ℂ) : ℂ :=
  ghostContourIntegralCCW M (fun ζ : ℂ ↦ ghostExp ζ / (s - ζ))

/-- Unfolding lemma for `ghostCauchyCCW`. -/
theorem ghostCauchyCCW_def (M : ℝ) (s : ℂ) :
    ghostCauchyCCW M s = ghostContourIntegralCCW M (fun ζ : ℂ ↦ ghostExp ζ / (s - ζ)) := by
  unfold ghostCauchyCCW; rfl

/-- Clockwise Cauchy integral along $\gamma_M$ (Fig. 4 orientation). -/
noncomputable def ghostCauchyCW (M : ℝ) (s : ℂ) : ℂ :=
  -ghostCauchyCCW M s

/-- Unfolding lemma for `ghostCauchyCW`. -/
theorem ghostCauchyCW_def (M : ℝ) (s : ℂ) :
    ghostCauchyCW M s = -ghostCauchyCCW M s := by
  unfold ghostCauchyCW; rfl

/-- For `M > 0`, `ghostContourSet M` is closed in `ℂ`. -/
theorem isClosed_ghostContourSet {M : ℝ} (hM : 0 < M) : IsClosed (ghostContourSet M) := by
  have heq : ghostContourSet M =
      ({ζ : ℂ | M ≤ ζ.im} ∩ {ζ : ℂ | |ζ.re| * (2 * ζ.im) = Real.pi}) ∪
        ({ζ : ℂ | ζ.im = M} ∩ {ζ : ℂ | |ζ.re| ≤ Real.pi / (2 * M)}) := by
    ext ζ
    simp only [mem_ghostContourSet_iff, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, (eq_div_iff (by linarith)).mp h2⟩
      · exact Or.inr ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1, (eq_div_iff (by linarith)).mpr h2⟩
      · exact Or.inr ⟨h1, h2⟩
  rw [heq]
  have h1 : IsClosed {ζ : ℂ | M ≤ ζ.im} := isClosed_le continuous_const Complex.continuous_im
  have h2 : IsClosed {ζ : ℂ | |ζ.re| * (2 * ζ.im) = Real.pi} :=
    isClosed_eq ((continuous_abs.comp Complex.continuous_re).mul
      (continuous_const.mul Complex.continuous_im)) continuous_const
  have h3 : IsClosed {ζ : ℂ | ζ.im = M} := isClosed_eq Complex.continuous_im continuous_const
  have h4 : IsClosed {ζ : ℂ | |ζ.re| ≤ Real.pi / (2 * M)} :=
    isClosed_le (continuous_abs.comp Complex.continuous_re) continuous_const
  exact (h1.inter h2).union (h3.inter h4)

private lemma exists_ball_disjoint_ghostContourSet {M : ℝ} (hM : 0 < M) {s₀ : ℂ}
    (hs₀ : s₀ ∉ ghostContourSet M) :
    ∃ r > (0 : ℝ), ∀ s ∈ Metric.ball s₀ r, ∀ ζ ∈ ghostContourSet M, r ≤ ‖s - ζ‖ := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (isClosed_ghostContourSet hM).isOpen_compl s₀ hs₀
  refine ⟨R / 2, half_pos hR, fun s hs ζ hζ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hs_dist : dist s s₀ < R / 2 := Metric.mem_ball.1 hs
  have hζ_dist : dist ζ s₀ < R := by
    calc
      dist ζ s₀ ≤ dist ζ s + dist s s₀ := dist_triangle ζ s s₀
      _ = ‖s - ζ‖ + dist s s₀ := by rw [dist_comm ζ s, dist_eq_norm]
      _ < R / 2 + R / 2 := add_lt_add hlt hs_dist
      _ = R := add_halves R
  exact hball hζ_dist hζ

/-- Right-branch integrability of the Cauchy kernel along $\gamma_M$. -/
theorem integrableOn_ghostRight_cauchy {M : ℝ} (hM : 0 < M) {s : ℂ}
    (hs : s ∉ ghostContourSet M) :
    IntegrableOn (fun τ ↦ ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) /
      (s - ghostRightCurve τ))) (Ioi M) := by
  obtain ⟨r, hr, hdist⟩ := exists_ball_disjoint_ghostContourSet hM hs
  have hcont : ContinuousOn (fun τ ↦ (s - ghostRightCurve τ)⁻¹) (Ici M) := fun τ hτ ↦ by
    have hτ0 : τ ≠ 0 := (hM.trans_le hτ).ne'
    have hmem : ghostRightCurve τ ∈ ghostContourSet M := ghostRightCurve_mem_ghostContourSet hM hτ
    have hne : s - ghostRightCurve τ ≠ 0 := sub_ne_zero.2 fun h ↦ hs (h ▸ hmem)
    have hca : ContinuousAt (fun t ↦ s - ghostRightCurve t) τ :=
      continuousAt_const.sub (hasDerivAt_ghostRightCurve hτ0).continuousAt
    exact (hca.inv₀ hne).continuousWithinAt
  have hint := integrableOn_ghostRight_of_exp_bound hM (G := fun ζ : ℂ ↦ (s - ζ)⁻¹)
    hcont (A := 0) (B := r⁻¹) fun τ hτ ↦ by
      have hle : r ≤ ‖s - ghostRightCurve τ‖ :=
        hdist s (Metric.mem_ball_self hr) _ (ghostRightCurve_mem_ghostContourSet hM hτ)
      rw [norm_inv, zero_mul, Real.exp_zero, mul_one]
      exact inv_anti₀ hr hle
  refine hint.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
  rw [div_eq_mul_inv]

/-- Left-branch integrability of the Cauchy kernel along $\gamma_M$. -/
theorem integrableOn_ghostLeft_cauchy {M : ℝ} (hM : 0 < M) {s : ℂ}
    (hs : s ∉ ghostContourSet M) :
    IntegrableOn (fun τ ↦ ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) /
      (s - ghostLeftCurve τ))) (Ioi M) := by
  obtain ⟨r, hr, hdist⟩ := exists_ball_disjoint_ghostContourSet hM hs
  have hcont : ContinuousOn (fun τ ↦ (s - ghostLeftCurve τ)⁻¹) (Ici M) := fun τ hτ ↦ by
    have hτ0 : τ ≠ 0 := (hM.trans_le hτ).ne'
    have hmem : ghostLeftCurve τ ∈ ghostContourSet M := ghostLeftCurve_mem_ghostContourSet hM hτ
    have hne : s - ghostLeftCurve τ ≠ 0 := sub_ne_zero.2 fun h ↦ hs (h ▸ hmem)
    have hca : ContinuousAt (fun t ↦ s - ghostLeftCurve t) τ :=
      continuousAt_const.sub (hasDerivAt_ghostLeftCurve hτ0).continuousAt
    exact (hca.inv₀ hne).continuousWithinAt
  have hint := integrableOn_ghostLeft_of_exp_bound hM (G := fun ζ : ℂ ↦ (s - ζ)⁻¹)
    hcont (A := 0) (B := r⁻¹) fun τ hτ ↦ by
      have hle : r ≤ ‖s - ghostLeftCurve τ‖ :=
        hdist s (Metric.mem_ball_self hr) _ (ghostLeftCurve_mem_ghostContourSet hM hτ)
      rw [norm_inv, zero_mul, Real.exp_zero, mul_one]
      exact inv_anti₀ hr hle
  refine hint.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
  rw [div_eq_mul_inv]

/-- For `M > 0`, `ghostCauchyCCW M` is complex differentiable on `(ghostContourSet M)ᶜ`. -/
theorem differentiableOn_ghostCauchyCCW {M : ℝ} (hM : 0 < M) :
    DifferentiableOn ℂ (ghostCauchyCCW M) (ghostContourSet M)ᶜ := by
  intro s₀ hs₀
  obtain ⟨r, hr, hdist⟩ := exists_ball_disjoint_ghostContourSet hM hs₀
  have hball_nhds : Metric.ball s₀ r ∈ 𝓝 s₀ := Metric.ball_mem_nhds s₀ hr
  let a : ℝ := -Real.pi / (2 * M)
  let b : ℝ := Real.pi / (2 * M)
  have hab : a ≤ b := by
    have hpos : 0 ≤ Real.pi / (2 * M) := div_nonneg Real.pi_pos.le (by linarith)
    dsimp [a, b]; rw [neg_div]; linarith
  have hbot_cont : ContinuousOn (fun σ : ℝ ↦ ghostExp (ghostBottomPoint M σ)) (Icc a b) :=
    (ghostExp_continuous.comp (continuous_ghostBottomPoint M)).continuousOn
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image hbot_cont.norm
  let F_bot : ℂ → ℝ → ℂ := fun s σ ↦ ghostExp (ghostBottomPoint M σ) / (s - ghostBottomPoint M σ)
  let F_bot' : ℂ → ℝ → ℂ := fun s σ ↦
    -ghostExp (ghostBottomPoint M σ) / (s - ghostBottomPoint M σ) ^ 2
  have hbot_deriv : DifferentiableAt ℂ (fun s : ℂ ↦ ∫ σ in a..b, F_bot s σ) s₀ := by
    have hmeas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F_bot s) (volume.restrict (Ioc a b)) := by
      filter_upwards [hball_nhds] with s hs
      have hc : ContinuousOn (F_bot s) (Icc a b) := fun σ hσ ↦ by
        have hmem : ghostBottomPoint M σ ∈ ghostContourSet M :=
          ghostBottomPoint_mem_ghostContourSet (abs_le.2 ⟨by simpa [a, neg_div] using hσ.1,
            by simpa [b] using hσ.2⟩)
        have hne : s - ghostBottomPoint M σ ≠ 0 :=
          norm_pos_iff.1 (lt_of_lt_of_le hr (hdist s hs _ hmem))
        have hline : ContinuousAt (fun t : ℝ ↦ s - ghostBottomPoint M t) σ :=
          continuousAt_const.sub (continuous_ghostBottomPoint M).continuousAt
        exact (hbot_cont σ hσ).div hline.continuousWithinAt hne
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hint0 : Integrable (F_bot s₀) (volume.restrict (Ioc a b)) := by
      have hc : ContinuousOn (F_bot s₀) (Icc a b) := fun σ hσ ↦ by
        have hmem : ghostBottomPoint M σ ∈ ghostContourSet M :=
          ghostBottomPoint_mem_ghostContourSet (abs_le.2 ⟨by simpa [a, neg_div] using hσ.1,
            by simpa [b] using hσ.2⟩)
        have hne : s₀ - ghostBottomPoint M σ ≠ 0 :=
          norm_pos_iff.1 (lt_of_lt_of_le hr (hdist s₀ (Metric.mem_ball_self hr) _ hmem))
        have hline : ContinuousAt (fun t : ℝ ↦ s₀ - ghostBottomPoint M t) σ :=
          continuousAt_const.sub (continuous_ghostBottomPoint M).continuousAt
        exact (hbot_cont σ hσ).div hline.continuousWithinAt hne
      exact (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hmeas' : AEStronglyMeasurable (F_bot' s₀) (volume.restrict (Ioc a b)) := by
      have hc : ContinuousOn (F_bot' s₀) (Icc a b) := fun σ hσ ↦ by
        have hmem : ghostBottomPoint M σ ∈ ghostContourSet M :=
          ghostBottomPoint_mem_ghostContourSet (abs_le.2 ⟨by simpa [a, neg_div] using hσ.1,
            by simpa [b] using hσ.2⟩)
        have hne : s₀ - ghostBottomPoint M σ ≠ 0 :=
          norm_pos_iff.1 (lt_of_lt_of_le hr (hdist s₀ (Metric.mem_ball_self hr) _ hmem))
        have hline : ContinuousAt (fun t : ℝ ↦ (s₀ - ghostBottomPoint M t) ^ 2) σ :=
          (continuousAt_const.sub (continuous_ghostBottomPoint M).continuousAt).pow 2
        exact (hbot_cont σ hσ).neg.div hline.continuousWithinAt (pow_ne_zero 2 hne)
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hbd : ∀ᵐ σ ∂(volume.restrict (Ioc a b)), ∀ s ∈ Metric.ball s₀ r,
        ‖F_bot' s σ‖ ≤ max B₀ 0 / r ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ s hs
      have hσIcc : σ ∈ Icc a b := Ioc_subset_Icc_self hσ
      have hmem : ghostBottomPoint M σ ∈ ghostContourSet M :=
        ghostBottomPoint_mem_ghostContourSet (abs_le.2 ⟨by simpa [a, neg_div] using hσIcc.1,
          by simpa [b] using hσIcc.2⟩)
      have hle_e : ‖ghostExp (ghostBottomPoint M σ)‖ ≤ max B₀ 0 :=
        (hB₀ ⟨σ, hσIcc, rfl⟩).trans (le_max_left _ _)
      have hle_d : r ^ 2 ≤ ‖s - ghostBottomPoint M σ‖ ^ 2 := by
        gcongr; exact hdist s hs _ hmem
      dsimp [F_bot']
      rw [norm_div, norm_neg, norm_pow]
      exact div_le_div₀ (by positivity) hle_e (by positivity) hle_d
    have hdiff : ∀ᵐ σ ∂(volume.restrict (Ioc a b)), ∀ s ∈ Metric.ball s₀ r,
        HasDerivAt (fun z : ℂ ↦ F_bot z σ) (F_bot' s σ) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ s hs
      have hσIcc : σ ∈ Icc a b := Ioc_subset_Icc_self hσ
      have hmem : ghostBottomPoint M σ ∈ ghostContourSet M :=
        ghostBottomPoint_mem_ghostContourSet (abs_le.2 ⟨by simpa [a, neg_div] using hσIcc.1,
          by simpa [b] using hσIcc.2⟩)
      have hne : s - ghostBottomPoint M σ ≠ 0 :=
        norm_pos_iff.1 (lt_of_lt_of_le hr (hdist s hs _ hmem))
      have hinv := ((hasDerivAt_id s).sub_const (ghostBottomPoint M σ)).inv hne
      have hmul := (hasDerivAt_const s (ghostExp (ghostBottomPoint M σ))).mul hinv
      convert hmul using 1
      · ext z; dsimp [F_bot]; rw [div_eq_mul_inv]
      · dsimp [F_bot']; ring
    have hpar := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hmeas hint0 hmeas'
      hbd (integrable_const (max B₀ 0 / r ^ 2)) hdiff).2
    have heq_int : (fun s : ℂ ↦ ∫ σ in a..b, F_bot s σ) =
        fun s : ℂ ↦ ∫ σ in Ioc a b, F_bot s σ := by
      ext s; exact intervalIntegral.integral_of_le hab
    rw [heq_int]
    exact hpar.differentiableAt
  let F_R : ℂ → ℝ → ℂ := fun s τ ↦
    ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) / (s - ghostRightCurve τ))
  let F_R' : ℂ → ℝ → ℂ := fun s τ ↦
    ghostRightDeriv τ * (-ghostExp (ghostRightCurve τ) / (s - ghostRightCurve τ) ^ 2)
  have hR_deriv : DifferentiableAt ℂ (fun s : ℂ ↦ ∫ τ in Ioi M, F_R s τ) s₀ := by
    have hmeas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F_R s) (volume.restrict (Ioi M)) := by
      filter_upwards [hball_nhds] with s hs
      have hs_not : s ∉ ghostContourSet M := fun h ↦ by
        have := lt_of_lt_of_le hr (hdist s hs _ h); simp at this
      exact (integrableOn_ghostRight_cauchy hM hs_not).aestronglyMeasurable
    have hint0 : Integrable (F_R s₀) (volume.restrict (Ioi M)) :=
      integrableOn_ghostRight_cauchy hM hs₀
    have hbd_norm : Integrable (fun τ ↦ ‖ghostRightDeriv τ‖ * ‖ghostExp (ghostRightCurve τ)‖ /
        r ^ 2) (volume.restrict (Ioi M)) := by
      have hint_base := integrableOn_ghostRight_of_exp_bound hM (G := fun _ ↦ (1 : ℂ))
        continuousOn_const (A := 0) (B := 1) fun _ _ ↦ by simp
      refine (hint_base.norm.div_const (r ^ 2)).congr (ae_of_all _ fun τ ↦ ?_)
      simp
    have hmeas' : AEStronglyMeasurable (F_R' s₀) (volume.restrict (Ioi M)) := by
      have hc : ContinuousOn (F_R' s₀) (Ioi M) := fun τ hτ ↦ by
        have hτ0 : τ ≠ 0 := (hM.trans hτ).ne'
        have hmem : ghostRightCurve τ ∈ ghostContourSet M :=
          ghostRightCurve_mem_ghostContourSet hM hτ.le
        have hne : s₀ - ghostRightCurve τ ≠ 0 :=
          norm_pos_iff.1 (lt_of_lt_of_le hr (hdist s₀ (Metric.mem_ball_self hr) _ hmem))
        have h1 : ContinuousAt ghostRightDeriv τ := continuousAt_ghostRightDeriv hτ0
        have h2 : ContinuousAt (fun t : ℝ ↦ -ghostExp (ghostRightCurve t)) τ :=
          (ghostExp_continuous.continuousAt.comp (hasDerivAt_ghostRightCurve hτ0).continuousAt).neg
        have h3 : ContinuousAt (fun t : ℝ ↦ (s₀ - ghostRightCurve t) ^ 2) τ :=
          (continuousAt_const.sub (hasDerivAt_ghostRightCurve hτ0).continuousAt).pow 2
        exact (h1.mul (h2.div h3 (pow_ne_zero 2 hne))).continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_Ioi
    have hbd : ∀ᵐ τ ∂(volume.restrict (Ioi M)), ∀ s ∈ Metric.ball s₀ r,
        ‖F_R' s τ‖ ≤ ‖ghostRightDeriv τ‖ * ‖ghostExp (ghostRightCurve τ)‖ / r ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : M < τ) s hs
      have hmem : ghostRightCurve τ ∈ ghostContourSet M :=
        ghostRightCurve_mem_ghostContourSet hM hτ.le
      have hle_d : r ^ 2 ≤ ‖s - ghostRightCurve τ‖ ^ 2 := by gcongr; exact hdist s hs _ hmem
      dsimp [F_R']
      rw [norm_mul, norm_div, norm_neg, norm_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _)
        (sq_pos_of_pos hr) hle_d) (norm_nonneg _)
    have hdiff : ∀ᵐ τ ∂(volume.restrict (Ioi M)), ∀ s ∈ Metric.ball s₀ r,
        HasDerivAt (fun z : ℂ ↦ F_R z τ) (F_R' s τ) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : M < τ) s hs
      have hmem : ghostRightCurve τ ∈ ghostContourSet M :=
        ghostRightCurve_mem_ghostContourSet hM hτ.le
      have hne : s - ghostRightCurve τ ≠ 0 :=
        norm_pos_iff.1 (lt_of_lt_of_le hr (hdist s hs _ hmem))
      have hinv := ((hasDerivAt_id s).sub_const (ghostRightCurve τ)).inv hne
      have hmul := (hasDerivAt_const s (ghostRightDeriv τ * ghostExp (ghostRightCurve τ))).mul hinv
      convert hmul using 1
      · ext z; dsimp [F_R]; rw [div_eq_mul_inv]; ring
      · dsimp [F_R']; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hmeas hint0 hmeas' hbd
      hbd_norm hdiff).2.differentiableAt
  let F_L : ℂ → ℝ → ℂ := fun s τ ↦
    ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) / (s - ghostLeftCurve τ))
  let F_L' : ℂ → ℝ → ℂ := fun s τ ↦
    ghostLeftDeriv τ * (-ghostExp (ghostLeftCurve τ) / (s - ghostLeftCurve τ) ^ 2)
  have hL_deriv : DifferentiableAt ℂ (fun s : ℂ ↦ ∫ τ in Ioi M, F_L s τ) s₀ := by
    have hmeas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F_L s) (volume.restrict (Ioi M)) := by
      filter_upwards [hball_nhds] with s hs
      have hs_not : s ∉ ghostContourSet M := fun h ↦ by
        have := lt_of_lt_of_le hr (hdist s hs _ h); simp at this
      exact (integrableOn_ghostLeft_cauchy hM hs_not).aestronglyMeasurable
    have hint0 : Integrable (F_L s₀) (volume.restrict (Ioi M)) :=
      integrableOn_ghostLeft_cauchy hM hs₀
    have hbd_norm : Integrable (fun τ ↦ ‖ghostLeftDeriv τ‖ * ‖ghostExp (ghostLeftCurve τ)‖ /
        r ^ 2) (volume.restrict (Ioi M)) := by
      have hint_base := integrableOn_ghostLeft_of_exp_bound hM (G := fun _ ↦ (1 : ℂ))
        continuousOn_const (A := 0) (B := 1) fun _ _ ↦ by simp
      refine (hint_base.norm.div_const (r ^ 2)).congr (ae_of_all _ fun τ ↦ ?_)
      simp
    have hmeas' : AEStronglyMeasurable (F_L' s₀) (volume.restrict (Ioi M)) := by
      have hc : ContinuousOn (F_L' s₀) (Ioi M) := fun τ hτ ↦ by
        have hτ0 : τ ≠ 0 := (hM.trans hτ).ne'
        have hmem : ghostLeftCurve τ ∈ ghostContourSet M :=
          ghostLeftCurve_mem_ghostContourSet hM hτ.le
        have hne : s₀ - ghostLeftCurve τ ≠ 0 :=
          norm_pos_iff.1 (lt_of_lt_of_le hr (hdist s₀ (Metric.mem_ball_self hr) _ hmem))
        have h1 : ContinuousAt ghostLeftDeriv τ := continuousAt_ghostLeftDeriv hτ0
        have h2 : ContinuousAt (fun t : ℝ ↦ -ghostExp (ghostLeftCurve t)) τ :=
          (ghostExp_continuous.continuousAt.comp (hasDerivAt_ghostLeftCurve hτ0).continuousAt).neg
        have h3 : ContinuousAt (fun t : ℝ ↦ (s₀ - ghostLeftCurve t) ^ 2) τ :=
          (continuousAt_const.sub (hasDerivAt_ghostLeftCurve hτ0).continuousAt).pow 2
        exact (h1.mul (h2.div h3 (pow_ne_zero 2 hne))).continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_Ioi
    have hbd : ∀ᵐ τ ∂(volume.restrict (Ioi M)), ∀ s ∈ Metric.ball s₀ r,
        ‖F_L' s τ‖ ≤ ‖ghostLeftDeriv τ‖ * ‖ghostExp (ghostLeftCurve τ)‖ / r ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : M < τ) s hs
      have hmem : ghostLeftCurve τ ∈ ghostContourSet M :=
        ghostLeftCurve_mem_ghostContourSet hM hτ.le
      have hle_d : r ^ 2 ≤ ‖s - ghostLeftCurve τ‖ ^ 2 := by gcongr; exact hdist s hs _ hmem
      dsimp [F_L']
      rw [norm_mul, norm_div, norm_neg, norm_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _)
        (sq_pos_of_pos hr) hle_d) (norm_nonneg _)
    have hdiff : ∀ᵐ τ ∂(volume.restrict (Ioi M)), ∀ s ∈ Metric.ball s₀ r,
        HasDerivAt (fun z : ℂ ↦ F_L z τ) (F_L' s τ) s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : M < τ) s hs
      have hmem : ghostLeftCurve τ ∈ ghostContourSet M :=
        ghostLeftCurve_mem_ghostContourSet hM hτ.le
      have hne : s - ghostLeftCurve τ ≠ 0 :=
        norm_pos_iff.1 (lt_of_lt_of_le hr (hdist s hs _ hmem))
      have hinv := ((hasDerivAt_id s).sub_const (ghostLeftCurve τ)).inv hne
      have hmul := (hasDerivAt_const s (ghostLeftDeriv τ * ghostExp (ghostLeftCurve τ))).mul hinv
      convert hmul using 1
      · ext z; dsimp [F_L]; rw [div_eq_mul_inv]; ring
      · dsimp [F_L']; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds hmeas hint0 hmeas' hbd
      hbd_norm hdiff).2.differentiableAt
  have hcomb : DifferentiableAt ℂ (ghostCauchyCCW M) s₀ := by
    have heq : ghostCauchyCCW M = fun s : ℂ ↦
        (2 * Real.pi * Complex.I)⁻¹ *
          ((∫ σ in a..b, F_bot s σ) + (∫ τ in Ioi M, F_R s τ) - ∫ τ in Ioi M, F_L s τ) := by
      ext s
      simp only [ghostCauchyCCW_def, ghostContourIntegralCCW_def, ghostRawContourCCW_def,
        a, b, F_bot, F_R, F_L]
    rw [heq]
    exact (((hbot_deriv.add hR_deriv).sub hL_deriv).const_mul _)
  exact hcomb.differentiableWithinAt

/-! ### Residue of $(s - \zeta)^{-1}$ and Contour Jump Formula -/

private lemma integral_ofReal_add_mul_I_inv {a b : ℝ} (hb : b ≠ 0) :
    ∫ t in (-a)..a, ((t : ℂ) + (b : ℂ) * Complex.I)⁻¹ =
      -(((2 * Real.arctan (a / b) : ℝ) : ℂ) * Complex.I) := by
  have hdecomp : ∀ t : ℝ, ((t : ℂ) + (b : ℂ) * Complex.I)⁻¹ =
      ((t / (t ^ 2 + b ^ 2) : ℝ) : ℂ) - ((b / (t ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I := by
    intro t
    have hden_r : t ^ 2 + b ^ 2 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_ne_zero hb)).ne'
    have hden_c : (t : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at him
      exact hb him
    rw [inv_eq_one_div, div_eq_iff hden_c]
    apply Complex.ext <;>
    · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero, zero_sub, zero_add]
      field_simp [hden_r]
      ring
  have hodd : ∫ t in (-a)..a, (t / (t ^ 2 + b ^ 2) : ℝ) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -a) (b := a)
      (f := fun t : ℝ ↦ t / (t ^ 2 + b ^ 2))
    have heq : (fun t : ℝ ↦ (-t) / ((-t) ^ 2 + b ^ 2)) =
        fun t : ℝ ↦ -(t / (t ^ 2 + b ^ 2)) := by
      ext t; ring
    rw [heq, intervalIntegral.integral_neg, neg_neg] at hcomp
    linarith
  have heven : ∫ t in (-a)..a, (b / (t ^ 2 + b ^ 2) : ℝ) = 2 * Real.arctan (a / b) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -a) (b := a)
      (f := fun t : ℝ ↦ Real.arctan (t / b))
      (f' := fun t : ℝ ↦ b / (t ^ 2 + b ^ 2))
      (fun t _ ↦ by
        have hdiv : HasDerivAt (fun x : ℝ ↦ Real.arctan (x / b))
            (1 / (1 + (id t / b) ^ 2) * (1 / b)) t :=
          (((hasDerivAt_id t).div_const b).arctan).congr_of_eventuallyEq
            (Eventually.of_forall fun x ↦ by simp [div_eq_mul_inv])
        refine hdiv.congr_deriv ?_
        have hden : t ^ 2 + b ^ 2 ≠ 0 :=
          (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_ne_zero hb)).ne'
        simp only [id_eq]
        field_simp [hb, hden]
        ring)
      (by
        have hc : Continuous fun t : ℝ ↦ b / (t ^ 2 + b ^ 2) :=
          continuous_const.div ((continuous_id.pow 2).add continuous_const) fun t ↦
            (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_ne_zero hb)).ne'
        exact hc.intervalIntegrable _ _)
    rw [hftc, neg_div, Real.arctan_neg]
    ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ ((t / (t ^ 2 + b ^ 2) : ℝ) : ℂ)) volume (-a) a := by
    have hc : Continuous fun t : ℝ ↦ ((t / (t ^ 2 + b ^ 2) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        (continuous_id.div ((continuous_id.pow 2).add continuous_const) fun t ↦
          (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_ne_zero hb)).ne')
    exact hc.intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ ((b / (t ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I) volume (-a) a := by
    have hc : Continuous fun t : ℝ ↦ ((b / (t ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp
        (continuous_const.div ((continuous_id.pow 2).add continuous_const) fun t ↦
          (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_ne_zero hb)).ne')).mul
        continuous_const
    exact hc.intervalIntegrable _ _
  have hr1 : ∫ t in (-a)..a, ((t / (t ^ 2 + b ^ 2) : ℝ) : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal, hodd, Complex.ofReal_zero]
  have hr2 : ∫ t in (-a)..a, ((b / (t ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.arctan (a / b) : ℝ) : ℂ) * Complex.I := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, heven]
  calc
    ∫ t in (-a)..a, ((t : ℂ) + (b : ℂ) * Complex.I)⁻¹
      = ∫ t in (-a)..a, (((t / (t ^ 2 + b ^ 2) : ℝ) : ℂ) -
          ((b / (t ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I) :=
        intervalIntegral.integral_congr fun t _ ↦ hdecomp t
    _ = (∫ t in (-a)..a, ((t / (t ^ 2 + b ^ 2) : ℝ) : ℂ)) -
          ∫ t in (-a)..a, ((b / (t ^ 2 + b ^ 2) : ℝ) : ℂ) * Complex.I :=
        intervalIntegral.integral_sub hint1 hint2
    _ = -(((2 * Real.arctan (a / b) : ℝ) : ℂ) * Complex.I) := by rw [hr1, hr2, zero_sub]

private lemma integral_boundary_square_sub_inv (s : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ σ in (s.re - δ)..(s.re + δ), (s - ((σ : ℂ) + ((s.im - δ : ℝ) : ℂ) * Complex.I))⁻¹) -
      (∫ σ in (s.re - δ)..(s.re + δ), (s - ((σ : ℂ) + ((s.im + δ : ℝ) : ℂ) * Complex.I))⁻¹) +
      Complex.I *
        (∫ τ in (s.im - δ)..(s.im + δ), (s - (((s.re + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I))⁻¹) -
      Complex.I *
        (∫ τ in (s.im - δ)..(s.im + δ), (s - (((s.re - δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I))⁻¹) =
      -(2 * Real.pi * Complex.I) := by
  have hs_eq : s = (s.re : ℂ) + (s.im : ℂ) * Complex.I := (Complex.re_add_im s).symm
  have hbot :
      (∫ σ in (s.re - δ)..(s.re + δ), (s - ((σ : ℂ) + ((s.im - δ : ℝ) : ℂ) * Complex.I))⁻¹) =
        -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hshift := intervalIntegral.integral_comp_add_right (a := -δ) (b := δ)
      (f := fun σ : ℝ ↦ (s - ((σ : ℂ) + ((s.im - δ : ℝ) : ℂ) * Complex.I))⁻¹) s.re
    rw [show -δ + s.re = s.re - δ from by ring, show δ + s.re = s.re + δ from by ring] at hshift
    rw [← hshift]
    have hcongr : (fun x : ℝ ↦ (s - (((x + s.re : ℝ) : ℂ) + ((s.im - δ : ℝ) : ℂ) * Complex.I))⁻¹) =
        fun x : ℝ ↦ -(((x : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)⁻¹) := by
      ext x
      rw [← inv_neg]
      congr 1
      nth_rw 1 [hs_eq]
      push_cast
      ring
    rw [hcongr, intervalIntegral.integral_neg, integral_ofReal_add_mul_I_inv (neg_ne_zero.2 hδ.ne'),
      neg_neg, div_neg, div_self hδ.ne', Real.arctan_neg, Real.arctan_one]
    push_cast; ring
  have htop :
      (∫ σ in (s.re - δ)..(s.re + δ), (s - ((σ : ℂ) + ((s.im + δ : ℝ) : ℂ) * Complex.I))⁻¹) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hshift := intervalIntegral.integral_comp_add_right (a := -δ) (b := δ)
      (f := fun σ : ℝ ↦ (s - ((σ : ℂ) + ((s.im + δ : ℝ) : ℂ) * Complex.I))⁻¹) s.re
    rw [show -δ + s.re = s.re - δ from by ring, show δ + s.re = s.re + δ from by ring] at hshift
    rw [← hshift]
    have hcongr : (fun x : ℝ ↦ (s - (((x + s.re : ℝ) : ℂ) + ((s.im + δ : ℝ) : ℂ) * Complex.I))⁻¹) =
        fun x : ℝ ↦ -(((x : ℂ) + (δ : ℂ) * Complex.I)⁻¹) := by
      ext x
      rw [← inv_neg]
      congr 1
      nth_rw 1 [hs_eq]
      push_cast
      ring
    rw [hcongr, intervalIntegral.integral_neg, integral_ofReal_add_mul_I_inv hδ.ne',
      div_self hδ.ne', Real.arctan_one]
    push_cast; ring
  have hright :
      Complex.I *
        (∫ τ in (s.im - δ)..(s.im + δ), (s - (((s.re + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I))⁻¹) =
        -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hshift := intervalIntegral.integral_comp_add_right (a := -δ) (b := δ)
      (f := fun τ : ℝ ↦ (s - (((s.re + δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I))⁻¹) s.im
    rw [show -δ + s.im = s.im - δ from by ring, show δ + s.im = s.im + δ from by ring] at hshift
    rw [← hshift, ← intervalIntegral.integral_const_mul]
    have hcongr : (fun y : ℝ ↦
        Complex.I * (s - (((s.re + δ : ℝ) : ℂ) + ((y + s.im : ℝ) : ℂ) * Complex.I))⁻¹) =
        fun y : ℝ ↦ -(((y : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)⁻¹) := by
      ext y
      have hden : (y : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at him
        linarith
      have hfactor : s - (((s.re + δ : ℝ) : ℂ) + ((y + s.im : ℝ) : ℂ) * Complex.I) =
          -(Complex.I * ((y : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I)) := by
        nth_rw 1 [hs_eq]
        push_cast
        linear_combination (-(δ : ℂ)) * Complex.I_sq
      rw [hfactor]
      field_simp [Complex.I_ne_zero, hden]
    rw [hcongr, intervalIntegral.integral_neg, integral_ofReal_add_mul_I_inv (neg_ne_zero.2 hδ.ne'),
      neg_neg, div_neg, div_self hδ.ne', Real.arctan_neg, Real.arctan_one]
    push_cast; ring
  have hleft :
      Complex.I *
        (∫ τ in (s.im - δ)..(s.im + δ), (s - (((s.re - δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I))⁻¹) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    have hshift := intervalIntegral.integral_comp_add_right (a := -δ) (b := δ)
      (f := fun τ : ℝ ↦ (s - (((s.re - δ : ℝ) : ℂ) + (τ : ℂ) * Complex.I))⁻¹) s.im
    rw [show -δ + s.im = s.im - δ from by ring, show δ + s.im = s.im + δ from by ring] at hshift
    rw [← hshift, ← intervalIntegral.integral_const_mul]
    have hcongr : (fun y : ℝ ↦
        Complex.I * (s - (((s.re - δ : ℝ) : ℂ) + ((y + s.im : ℝ) : ℂ) * Complex.I))⁻¹) =
        fun y : ℝ ↦ -(((y : ℂ) + (δ : ℂ) * Complex.I)⁻¹) := by
      ext y
      have hden : (y : ℂ) + (δ : ℂ) * Complex.I ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, Complex.zero_im] at him
        linarith
      have hfactor : s - (((s.re - δ : ℝ) : ℂ) + ((y + s.im : ℝ) : ℂ) * Complex.I) =
          -(Complex.I * ((y : ℂ) + (δ : ℂ) * Complex.I)) := by
        nth_rw 1 [hs_eq]
        push_cast
        linear_combination (δ : ℂ) * Complex.I_sq
      rw [hfactor]
      field_simp [Complex.I_ne_zero, hden]
    rw [hcongr, intervalIntegral.integral_neg, integral_ofReal_add_mul_I_inv hδ.ne',
      div_self hδ.ne', Real.arctan_one]
    push_cast; ring
  rw [hbot, htop, hright, hleft]
  push_cast
  ring

private lemma ghostFiniteStrip_sub_inv_eq {a b : ℝ} {s : ℂ} (ha : 0 < a) (has : a < s.im)
    (hsb : s.im < b) (hsre : |s.re| < Real.pi / (2 * s.im)) :
    (∫ σ in (-Real.pi / (2 * a))..(Real.pi / (2 * a)), (s - ghostBottomPoint a σ)⁻¹) -
      (∫ σ in (-Real.pi / (2 * b))..(Real.pi / (2 * b)), (s - ghostBottomPoint b σ)⁻¹) +
      (∫ τ in a..b, ghostRightDeriv τ * (s - ghostRightCurve τ)⁻¹) -
      (∫ τ in a..b, ghostLeftDeriv τ * (s - ghostLeftCurve τ)⁻¹) =
      -(2 * Real.pi * Complex.I) := by
  let H : ℂ → ℂ := fun ζ ↦ (s - ζ)⁻¹
  have hU : IsOpen ({s}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hH : DifferentiableOn ℂ H ({s}ᶜ : Set ℂ) := fun ζ hζ ↦
    ((differentiableAt_const s).sub differentiableAt_id).inv
      (sub_ne_zero.2 (Ne.symm hζ)) |>.differentiableWithinAt
  let ε₀ : ℝ := Real.pi / (2 * s.im) - |s.re|
  have hε₀ : 0 < ε₀ := sub_pos.2 hsre
  let δ : ℝ := min ((s.im - a) / 2)
    (min ((b - s.im) / 2) (ε₀ / (2 * (1 + Real.pi / (2 * s.im ^ 2)))))
  have hs_pos : 0 < s.im := ha.trans has
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.2 has))
    (lt_min (half_pos (sub_pos.2 hsb)) (by positivity))
  have ha_lt : a < s.im - δ := by
    have : δ ≤ (s.im - a) / 2 := min_le_left _ _
    linarith
  have hb_gt : s.im + δ < b := by
    have : δ ≤ (b - s.im) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ_re : |s.re| + δ < Real.pi / (2 * (s.im + δ)) := by
    have hδ_bd : δ ≤ ε₀ / (2 * (1 + Real.pi / (2 * s.im ^ 2))) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hpos_den : 0 < 1 + Real.pi / (2 * s.im ^ 2) := by positivity
    have h1 : δ * (1 + Real.pi / (2 * s.im ^ 2)) ≤ ε₀ / 2 := by
      calc
        δ * (1 + Real.pi / (2 * s.im ^ 2))
          ≤ (ε₀ / (2 * (1 + Real.pi / (2 * s.im ^ 2)))) * (1 + Real.pi / (2 * s.im ^ 2)) :=
            mul_le_mul_of_nonneg_right hδ_bd hpos_den.le
        _ = ε₀ / 2 := by field_simp [hpos_den.ne']
    have hdiff_eq : Real.pi / (2 * s.im) - Real.pi / (2 * (s.im + δ)) =
        Real.pi * δ / (2 * s.im * (s.im + δ)) := by
      field_simp [hs_pos.ne', (add_pos hs_pos hδ).ne']
      ring
    have hdiff_le : Real.pi * δ / (2 * s.im * (s.im + δ)) ≤ δ * (Real.pi / (2 * s.im ^ 2)) := by
      have hmul_le : 2 * s.im ^ 2 ≤ 2 * s.im * (s.im + δ) := by nlinarith
      rw [show δ * (Real.pi / (2 * s.im ^ 2)) = Real.pi * δ / (2 * s.im ^ 2) by ring]
      exact div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le hδ.le) (by positivity) hmul_le
    linarith
  have hlow := ghostFiniteStrip_eq_zero hU hH ha ha_lt.le fun ζ _ h2 _ ↦ by
    intro heq; subst heq; linarith
  have hhigh := ghostFiniteStrip_eq_zero hU hH (ha.trans (ha_lt.trans (by linarith))) hb_gt.le
    fun ζ h1 _ _ ↦ by intro heq; subst heq; linarith
  let β : ℝ → ℝ := fun τ ↦ Real.pi / (2 * τ)
  let β' : ℝ → ℝ := fun τ ↦ -Real.pi / (2 * τ ^ 2)
  have hβ_deriv : ∀ τ ∈ Icc (s.im - δ) (s.im + δ), HasDerivAt β (β' τ) τ := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := (ha.trans ha_lt).trans_le hτ.1
    have hmul : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 : ℝ)
    have hdiv := (hasDerivAt_const τ Real.pi).div hmul (mul_ne_zero two_ne_zero hτ_pos.ne')
    convert hdiv using 1
    dsimp [β']; field_simp [hτ_pos.ne']; ring
  have hα_deriv : ∀ τ ∈ Icc (s.im - δ) (s.im + δ), HasDerivAt (fun t ↦ -β t) (-β' τ) τ :=
    fun τ hτ ↦ (hβ_deriv τ hτ).neg
  have hβ'c : ContinuousOn β' (Icc (s.im - δ) (s.im + δ)) := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := (ha.trans ha_lt).trans_le hτ.1
    exact (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 hτ_pos.ne'))).continuousWithinAt
  have hre_mono : ∀ τ ∈ Icc (s.im - δ) (s.im + δ),
      Real.pi / (2 * (s.im + δ)) ≤ β τ := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := (ha.trans ha_lt).trans_le hτ.1
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith [hτ.2])
  have hs_re_abs : -(Real.pi / (2 * (s.im + δ)) - δ) ≤ s.re ∧
      s.re ≤ Real.pi / (2 * (s.im + δ)) - δ :=
    abs_le.1 (by linarith : |s.re| ≤ Real.pi / (2 * (s.im + δ)) - δ)
  have hleft_trap := ghostTrapezoid_eq_zero hU hH (by linarith : s.im - δ ≤ s.im + δ)
    hα_deriv (fun _ _ ↦ hasDerivAt_const _ (s.re - δ))
    (fun τ hτ ↦ by
      have h1 : Real.pi / (2 * (s.im + δ)) ≤ β τ := hre_mono τ hτ
      have h2 : -Real.pi / (2 * (s.im + δ)) ≤ s.re - δ := by rw [neg_div]; linarith [hs_re_abs.1]
      have h3 : -β τ ≤ -(Real.pi / (2 * (s.im + δ))) := neg_le_neg h1
      linarith)
    hβ'c.neg continuousOn_const
    fun ζ h1 h2 _ h4 ↦ by
      intro heq; subst heq; linarith
  have hright_trap := ghostTrapezoid_eq_zero hU hH (by linarith : s.im - δ ≤ s.im + δ)
    (fun _ _ ↦ hasDerivAt_const _ (s.re + δ)) hβ_deriv
    (fun τ hτ ↦ by
      have h1 : Real.pi / (2 * (s.im + δ)) ≤ β τ := hre_mono τ hτ
      have h2 : s.re + δ ≤ Real.pi / (2 * (s.im + δ)) := by linarith [hs_re_abs.2]
      linarith)
    continuousOn_const hβ'c
    fun ζ h1 h2 h3 _ ↦ by
      intro heq; subst heq; linarith
  have hsq := integral_boundary_square_sub_inv s hδ
  have hsplit_bot_lo :
      ∫ σ in (-β (s.im - δ))..(β (s.im - δ)), H (ghostBottomPoint (s.im - δ) σ) =
        (∫ σ in (-β (s.im - δ))..(s.re - δ), H (ghostBottomPoint (s.im - δ) σ)) +
          (∫ σ in (s.re - δ)..(s.re + δ), H (ghostBottomPoint (s.im - δ) σ)) +
          (∫ σ in (s.re + δ)..(β (s.im - δ)), H (ghostBottomPoint (s.im - δ) σ)) := by
    have hc : ContinuousOn (fun σ : ℝ ↦ H (ghostBottomPoint (s.im - δ) σ))
        (Icc (-β (s.im - δ)) (β (s.im - δ))) := fun σ _ ↦ by
      have hne : s - ghostBottomPoint (s.im - δ) σ ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.sub_im, ghostBottomPoint_im, Complex.zero_im] at him
        linarith
      have hc0 : ContinuousAt (fun t : ℝ ↦ s - ghostBottomPoint (s.im - δ) t) σ :=
        continuousAt_const.sub (continuous_ghostBottomPoint (s.im - δ)).continuousAt
      exact (hc0.inv₀ hne).continuousWithinAt
    have h1 : -β (s.im - δ) ≤ s.re - δ := by
      have := hre_mono (s.im - δ) ⟨le_rfl, by linarith⟩
      linarith [hs_re_abs.1]
    have h2 : s.re - δ ≤ s.re + δ := by linarith
    have h3 : s.re + δ ≤ β (s.im - δ) := by
      have := hre_mono (s.im - δ) ⟨le_rfl, by linarith⟩
      linarith [hs_re_abs.2]
    have hi1 : IntervalIntegrable (fun σ ↦ H (ghostBottomPoint (s.im - δ) σ)) volume
        (-β (s.im - δ)) (s.re - δ) :=
      (hc.mono (by rw [uIcc_of_le h1]; exact Icc_subset_Icc_right (h2.trans h3))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun σ ↦ H (ghostBottomPoint (s.im - δ) σ)) volume
        (s.re - δ) (s.re + δ) :=
      (hc.mono (by rw [uIcc_of_le h2]; exact Icc_subset_Icc h1 h3)).intervalIntegrable
    have hi3 : IntervalIntegrable (fun σ ↦ H (ghostBottomPoint (s.im - δ) σ)) volume
        (s.re + δ) (β (s.im - δ)) :=
      (hc.mono (by rw [uIcc_of_le h3]; exact Icc_subset_Icc_left (h1.trans h2))).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hsplit_bot_hi :
      ∫ σ in (-β (s.im + δ))..(β (s.im + δ)), H (ghostBottomPoint (s.im + δ) σ) =
        (∫ σ in (-β (s.im + δ))..(s.re - δ), H (ghostBottomPoint (s.im + δ) σ)) +
          (∫ σ in (s.re - δ)..(s.re + δ), H (ghostBottomPoint (s.im + δ) σ)) +
          (∫ σ in (s.re + δ)..(β (s.im + δ)), H (ghostBottomPoint (s.im + δ) σ)) := by
    have hc : ContinuousOn (fun σ : ℝ ↦ H (ghostBottomPoint (s.im + δ) σ))
        (Icc (-β (s.im + δ)) (β (s.im + δ))) := fun σ _ ↦ by
      have hne : s - ghostBottomPoint (s.im + δ) σ ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.sub_im, ghostBottomPoint_im, Complex.zero_im] at him
        linarith
      have hc0 : ContinuousAt (fun t : ℝ ↦ s - ghostBottomPoint (s.im + δ) t) σ :=
        continuousAt_const.sub (continuous_ghostBottomPoint (s.im + δ)).continuousAt
      exact (hc0.inv₀ hne).continuousWithinAt
    have h1 : -β (s.im + δ) ≤ s.re - δ := by
      have := hre_mono (s.im + δ) ⟨by linarith, le_rfl⟩
      linarith [hs_re_abs.1]
    have h2 : s.re - δ ≤ s.re + δ := by linarith
    have h3 : s.re + δ ≤ β (s.im + δ) := by
      have := hre_mono (s.im + δ) ⟨by linarith, le_rfl⟩
      linarith [hs_re_abs.2]
    have hi1 : IntervalIntegrable (fun σ ↦ H (ghostBottomPoint (s.im + δ) σ)) volume
        (-β (s.im + δ)) (s.re - δ) :=
      (hc.mono (by rw [uIcc_of_le h1]; exact Icc_subset_Icc_right (h2.trans h3))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun σ ↦ H (ghostBottomPoint (s.im + δ) σ)) volume
        (s.re - δ) (s.re + δ) :=
      (hc.mono (by rw [uIcc_of_le h2]; exact Icc_subset_Icc h1 h3)).intervalIntegrable
    have hi3 : IntervalIntegrable (fun σ ↦ H (ghostBottomPoint (s.im + δ) σ)) volume
        (s.re + δ) (β (s.im + δ)) :=
      (hc.mono (by rw [uIcc_of_le h3]; exact Icc_subset_Icc_left (h1.trans h2))).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hsplit_R :
      ∫ τ in a..b, ghostRightDeriv τ * H (ghostRightCurve τ) =
        (∫ τ in a..(s.im - δ), ghostRightDeriv τ * H (ghostRightCurve τ)) +
          (∫ τ in (s.im - δ)..(s.im + δ), ghostRightDeriv τ * H (ghostRightCurve τ)) +
          (∫ τ in (s.im + δ)..b, ghostRightDeriv τ * H (ghostRightCurve τ)) := by
    have hc : ContinuousOn (fun τ : ℝ ↦ ghostRightDeriv τ * H (ghostRightCurve τ)) (Icc a b) :=
      fun τ hτ ↦ by
        have hτ0 : τ ≠ 0 := (ha.trans_le hτ.1).ne'
        have hne : s - ghostRightCurve τ ≠ 0 := by
          intro h0
          have h0' := sub_eq_zero.1 h0
          have hre := congrArg Complex.re h0'
          have him := congrArg Complex.im h0'
          simp only [ghostRightCurve_re, ghostRightCurve_im] at hre him
          have hpos : 0 < Real.pi / (2 * τ) := div_pos Real.pi_pos (by linarith [ha.trans_le hτ.1])
          exact hsre.ne (by rw [hre, him, abs_of_pos hpos])
        have hd : ContinuousAt ghostRightDeriv τ := continuousAt_ghostRightDeriv hτ0
        have hc0 : ContinuousAt (fun t : ℝ ↦ H (ghostRightCurve t)) τ :=
          (continuousAt_const.sub (hasDerivAt_ghostRightCurve hτ0).continuousAt).inv₀ hne
        exact (hd.mul hc0).continuousWithinAt
    have hi1 := (hc.mono (by
      rw [uIcc_of_le ha_lt.le]
      exact Icc_subset_Icc_right (by linarith))).intervalIntegrable (μ := volume)
    have hi2 := (hc.mono (by
      rw [uIcc_of_le (by linarith : s.im - δ ≤ s.im + δ)]
      exact Icc_subset_Icc ha_lt.le hb_gt.le)).intervalIntegrable (μ := volume)
    have hi3 := (hc.mono (by
      rw [uIcc_of_le hb_gt.le]
      exact Icc_subset_Icc_left (by linarith))).intervalIntegrable (μ := volume)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hsplit_L :
      ∫ τ in a..b, ghostLeftDeriv τ * H (ghostLeftCurve τ) =
        (∫ τ in a..(s.im - δ), ghostLeftDeriv τ * H (ghostLeftCurve τ)) +
          (∫ τ in (s.im - δ)..(s.im + δ), ghostLeftDeriv τ * H (ghostLeftCurve τ)) +
          (∫ τ in (s.im + δ)..b, ghostLeftDeriv τ * H (ghostLeftCurve τ)) := by
    have hc : ContinuousOn (fun τ : ℝ ↦ ghostLeftDeriv τ * H (ghostLeftCurve τ)) (Icc a b) :=
      fun τ hτ ↦ by
        have hτ0 : τ ≠ 0 := (ha.trans_le hτ.1).ne'
        have hne : s - ghostLeftCurve τ ≠ 0 := by
          intro heq
          have h0' := sub_eq_zero.1 heq
          have hre := congrArg Complex.re h0'
          have him := congrArg Complex.im h0'
          simp only [ghostLeftCurve_re, ghostLeftCurve_im] at hre him
          have hpos : 0 < Real.pi / (2 * τ) := div_pos Real.pi_pos (by linarith [ha.trans_le hτ.1])
          exact hsre.ne (by rw [hre, him, neg_div, abs_neg, abs_of_pos hpos])
        have hd : ContinuousAt ghostLeftDeriv τ := continuousAt_ghostLeftDeriv hτ0
        have hc0 : ContinuousAt (fun t : ℝ ↦ H (ghostLeftCurve t)) τ :=
          (continuousAt_const.sub (hasDerivAt_ghostLeftCurve hτ0).continuousAt).inv₀ hne
        exact (hd.mul hc0).continuousWithinAt
    have hi1 := (hc.mono (by
      rw [uIcc_of_le ha_lt.le]
      exact Icc_subset_Icc_right (by linarith))).intervalIntegrable (μ := volume)
    have hi2 := (hc.mono (by
      rw [uIcc_of_le (by linarith : s.im - δ ≤ s.im + δ)]
      exact Icc_subset_Icc ha_lt.le hb_gt.le)).intervalIntegrable (μ := volume)
    have hi3 := (hc.mono (by
      rw [uIcc_of_le hb_gt.le]
      exact Icc_subset_Icc_left (by linarith))).intervalIntegrable (μ := volume)
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  simp only [H, β, β', neg_div, neg_neg, ghostBottomPoint_def, ghostRightCurve_def,
    ghostRightDeriv_def, ghostLeftCurve_def, ghostLeftDeriv_def, Complex.ofReal_zero,
    zero_add] at hlow hhigh hleft_trap hright_trap hsplit_bot_lo hsplit_bot_hi hsplit_R hsplit_L ⊢
  rw [hsplit_R, hsplit_L]
  rw [intervalIntegral.integral_const_mul] at hleft_trap hright_trap
  linear_combination hlow + hhigh + hleft_trap + hright_trap + hsq +
    hsplit_bot_lo - hsplit_bot_hi

/-! ### Entire Continuation `ghostEntire` and `lem:ghostconstruction` -/

/-- The entire analytic continuation $F(s)$ of the Cauchy integral (`eq:entireghost`). -/
noncomputable def ghostEntire (s : ℂ) : ℂ :=
  ghostCauchyCCW (max 1 (|s.im| + 2)) s

/-- For `0 < M₁ ≤ M₂`, if `s ∉ ghostContourSet M₁` and `s` avoids the closed hyperbolic-strip
block between `M₁` and `M₂`, then `ghostCauchyCCW M₁ s = ghostCauchyCCW M₂ s`. -/
theorem ghostCauchyCCW_eq_of_le_of_notMem {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₁₂ : M₁ ≤ M₂) {s : ℂ}
    (hs₁ : s ∉ ghostContourSet M₁)
    (hs : ∀ ζ : ℂ, M₁ ≤ ζ.im → ζ.im ≤ M₂ → |ζ.re| ≤ Real.pi / (2 * ζ.im) → ζ ≠ s) :
    ghostCauchyCCW M₁ s = ghostCauchyCCW M₂ s := by
  have hU : IsOpen ({s}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hH : DifferentiableOn ℂ (fun ζ : ℂ ↦ ghostExp ζ / (s - ζ)) ({s}ᶜ : Set ℂ) := fun ζ hζ ↦
    (ghostExp_differentiable.differentiableAt.div
      ((differentiableAt_const s).sub differentiableAt_id)
      (sub_ne_zero.2 (Ne.symm hζ))).differentiableWithinAt
  exact ghostContourIntegralCCW_eq_of_differentiableOn hU hH hM₁ hM₁₂ hs
    (integrableOn_ghostRight_cauchy hM₁ hs₁) (integrableOn_ghostLeft_cauchy hM₁ hs₁)

/-- Contour jump identity: for `0 < M₁`, `s ∈ ghostRegion M₁`, and `s.im < M₂`,
`ghostCauchyCCW M₂ s = ghostExp s + ghostCauchyCCW M₁ s`. -/
theorem ghostCauchyCCW_eq_add_of_mem {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) {s : ℂ}
    (hs : s ∈ ghostRegion M₁) (hsM₂ : s.im < M₂) :
    ghostCauchyCCW M₂ s = ghostExp s + ghostCauchyCCW M₁ s := by
  have hs_mem := (mem_ghostRegion_iff M₁ s).1 hs
  have hM₁₂ : M₁ ≤ M₂ := (hs_mem.1.trans hsM₂).le
  have hs_not1 : s ∉ ghostContourSet M₁ :=
    Set.disjoint_left.1 (disjoint_ghostRegion_ghostContourSet M₁) hs
  have hintR1 := integrableOn_ghostRight_cauchy hM₁ hs_not1
  have hintL1 := integrableOn_ghostLeft_cauchy hM₁ hs_not1
  let H : ℂ → ℂ := fun ζ ↦ ghostExp ζ / (s - ζ)
  let G : ℂ → ℂ := fun ζ ↦ -dslope ghostExp s ζ
  have hdecomp : ∀ ζ : ℂ, ζ ≠ s → H ζ = G ζ + ghostExp s * (s - ζ)⁻¹ := fun ζ hζ ↦ by
    dsimp [H, G]
    have hslope := sub_smul_dslope ghostExp s ζ
    rw [smul_eq_mul] at hslope
    have hne : s - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hζ)
    rw [div_eq_iff hne, add_mul, inv_mul_cancel_right₀ hne]
    linear_combination -hslope
  have hG_diff : DifferentiableOn ℂ G univ := by
    have hd := (Complex.differentiableOn_dslope (s := univ) (c := s) Filter.univ_mem).2
      ghostExp_differentiable.differentiableOn
    exact hd.neg
  have hG_zero := ghostFiniteStrip_eq_zero isOpen_univ hG_diff hM₁ hM₁₂ (fun _ _ _ _ ↦ trivial)
  have hres := ghostFiniteStrip_sub_inv_eq hM₁ hs_mem.1 hsM₂ hs_mem.2
  have hbot1 :
      ∫ σ in (-Real.pi / (2 * M₁))..(Real.pi / (2 * M₁)), H (ghostBottomPoint M₁ σ) =
        (∫ σ in (-Real.pi / (2 * M₁))..(Real.pi / (2 * M₁)), G (ghostBottomPoint M₁ σ)) +
          ghostExp s * (∫ σ in (-Real.pi / (2 * M₁))..(Real.pi / (2 * M₁)),
            (s - ghostBottomPoint M₁ σ)⁻¹) := by
    have hne : ∀ σ : ℝ, ghostBottomPoint M₁ σ ≠ s := fun σ h ↦ by
      have := congrArg Complex.im h; simp only [ghostBottomPoint_im] at this; linarith [hs_mem.1]
    have hc1 : ContinuousOn (fun σ : ℝ ↦ G (ghostBottomPoint M₁ σ))
        (uIcc (-Real.pi / (2 * M₁)) (Real.pi / (2 * M₁))) :=
      (hG_diff.continuousOn.comp (continuous_ghostBottomPoint M₁).continuousOn
        fun _ _ ↦ trivial)
    have hc2 : ContinuousOn (fun σ : ℝ ↦ ghostExp s * (s - ghostBottomPoint M₁ σ)⁻¹)
        (uIcc (-Real.pi / (2 * M₁)) (Real.pi / (2 * M₁))) := fun σ _ ↦ by
      have hca : ContinuousAt (fun t : ℝ ↦ s - ghostBottomPoint M₁ t) σ :=
        continuousAt_const.sub (continuous_ghostBottomPoint M₁).continuousAt
      exact (continuousAt_const.mul (hca.inv₀ (sub_ne_zero.2 (hne σ).symm))).continuousWithinAt
    rw [intervalIntegral.integral_congr (fun σ _ ↦ hdecomp _ (hne σ)),
      intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  have hbot2 :
      ∫ σ in (-Real.pi / (2 * M₂))..(Real.pi / (2 * M₂)), H (ghostBottomPoint M₂ σ) =
        (∫ σ in (-Real.pi / (2 * M₂))..(Real.pi / (2 * M₂)), G (ghostBottomPoint M₂ σ)) +
          ghostExp s * (∫ σ in (-Real.pi / (2 * M₂))..(Real.pi / (2 * M₂)),
            (s - ghostBottomPoint M₂ σ)⁻¹) := by
    have hne : ∀ σ : ℝ, ghostBottomPoint M₂ σ ≠ s := fun σ h ↦ by
      have := congrArg Complex.im h; simp only [ghostBottomPoint_im] at this; linarith [hsM₂]
    have hc1 : ContinuousOn (fun σ : ℝ ↦ G (ghostBottomPoint M₂ σ))
        (uIcc (-Real.pi / (2 * M₂)) (Real.pi / (2 * M₂))) :=
      (hG_diff.continuousOn.comp (continuous_ghostBottomPoint M₂).continuousOn
        fun _ _ ↦ trivial)
    have hc2 : ContinuousOn (fun σ : ℝ ↦ ghostExp s * (s - ghostBottomPoint M₂ σ)⁻¹)
        (uIcc (-Real.pi / (2 * M₂)) (Real.pi / (2 * M₂))) := fun σ _ ↦ by
      have hca : ContinuousAt (fun t : ℝ ↦ s - ghostBottomPoint M₂ t) σ :=
        continuousAt_const.sub (continuous_ghostBottomPoint M₂).continuousAt
      exact (continuousAt_const.mul (hca.inv₀ (sub_ne_zero.2 (hne σ).symm))).continuousWithinAt
    rw [intervalIntegral.integral_congr (fun σ _ ↦ hdecomp _ (hne σ)),
      intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  have hR_seg :
      ∫ τ in M₁..M₂, ghostRightDeriv τ * H (ghostRightCurve τ) =
        (∫ τ in M₁..M₂, ghostRightDeriv τ * G (ghostRightCurve τ)) +
          ghostExp s * (∫ τ in M₁..M₂, ghostRightDeriv τ * (s - ghostRightCurve τ)⁻¹) := by
    have hne : ∀ τ ∈ uIcc M₁ M₂, ghostRightCurve τ ≠ s := fun τ hτ heq ↦ by
      rw [uIcc_of_le hM₁₂] at hτ
      have hmem := ghostRightCurve_mem_ghostContourSet hM₁ hτ.1
      rw [heq] at hmem; exact hs_not1 hmem
    have hτ_pos : ∀ τ ∈ Icc M₁ M₂, τ ≠ 0 := fun τ hτ ↦ (hM₁.trans_le hτ.1).ne'
    have hcG : ContinuousOn (fun τ : ℝ ↦ ghostRightDeriv τ * G (ghostRightCurve τ)) (Icc M₁ M₂) :=
      fun τ hτ ↦ by
        have hd : ContinuousAt ghostRightDeriv τ := continuousAt_ghostRightDeriv (hτ_pos τ hτ)
        have hc := (hG_diff.differentiableAt Filter.univ_mem).continuousAt.comp
          (hasDerivAt_ghostRightCurve (hτ_pos τ hτ)).continuousAt
        exact (hd.mul hc).continuousWithinAt
    have hcI : ContinuousOn
        (fun τ : ℝ ↦ ghostExp s * (ghostRightDeriv τ * (s - ghostRightCurve τ)⁻¹)) (Icc M₁ M₂) :=
      fun τ hτ ↦ by
        have hd : ContinuousAt ghostRightDeriv τ := continuousAt_ghostRightDeriv (hτ_pos τ hτ)
        have hinv := (continuousAt_const.sub
          (hasDerivAt_ghostRightCurve (hτ_pos τ hτ)).continuousAt).inv₀
            (sub_ne_zero.2 (hne τ (by rw [uIcc_of_le hM₁₂]; exact hτ)).symm)
        exact (continuousAt_const.mul (hd.mul hinv)).continuousWithinAt
    have hcongr :
        ∫ τ in M₁..M₂, ghostRightDeriv τ * H (ghostRightCurve τ) =
          ∫ τ in M₁..M₂, (ghostRightDeriv τ * G (ghostRightCurve τ) +
            ghostExp s * (ghostRightDeriv τ * (s - ghostRightCurve τ)⁻¹)) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [hdecomp _ (hne τ hτ)]
        ring
    rw [hcongr, intervalIntegral.integral_add
      (hcG.mono (by rw [uIcc_of_le hM₁₂])).intervalIntegrable
      (hcI.mono (by rw [uIcc_of_le hM₁₂])).intervalIntegrable,
      intervalIntegral.integral_const_mul]
  have hL_seg :
      ∫ τ in M₁..M₂, ghostLeftDeriv τ * H (ghostLeftCurve τ) =
        (∫ τ in M₁..M₂, ghostLeftDeriv τ * G (ghostLeftCurve τ)) +
          ghostExp s * (∫ τ in M₁..M₂, ghostLeftDeriv τ * (s - ghostLeftCurve τ)⁻¹) := by
    have hne : ∀ τ ∈ uIcc M₁ M₂, ghostLeftCurve τ ≠ s := fun τ hτ heq ↦ by
      rw [uIcc_of_le hM₁₂] at hτ
      have hmem := ghostLeftCurve_mem_ghostContourSet hM₁ hτ.1
      rw [heq] at hmem; exact hs_not1 hmem
    have hτ_pos : ∀ τ ∈ Icc M₁ M₂, τ ≠ 0 := fun τ hτ ↦ (hM₁.trans_le hτ.1).ne'
    have hcG : ContinuousOn (fun τ : ℝ ↦ ghostLeftDeriv τ * G (ghostLeftCurve τ)) (Icc M₁ M₂) :=
      fun τ hτ ↦ by
        have hd : ContinuousAt ghostLeftDeriv τ := continuousAt_ghostLeftDeriv (hτ_pos τ hτ)
        have hc := (hG_diff.differentiableAt Filter.univ_mem).continuousAt.comp
          (hasDerivAt_ghostLeftCurve (hτ_pos τ hτ)).continuousAt
        exact (hd.mul hc).continuousWithinAt
    have hcI : ContinuousOn
        (fun τ : ℝ ↦ ghostExp s * (ghostLeftDeriv τ * (s - ghostLeftCurve τ)⁻¹)) (Icc M₁ M₂) :=
      fun τ hτ ↦ by
        have hd : ContinuousAt ghostLeftDeriv τ := continuousAt_ghostLeftDeriv (hτ_pos τ hτ)
        have hinv := (continuousAt_const.sub
          (hasDerivAt_ghostLeftCurve (hτ_pos τ hτ)).continuousAt).inv₀
            (sub_ne_zero.2 (hne τ (by rw [uIcc_of_le hM₁₂]; exact hτ)).symm)
        exact (continuousAt_const.mul (hd.mul hinv)).continuousWithinAt
    have hcongr :
        ∫ τ in M₁..M₂, ghostLeftDeriv τ * H (ghostLeftCurve τ) =
          ∫ τ in M₁..M₂, (ghostLeftDeriv τ * G (ghostLeftCurve τ) +
            ghostExp s * (ghostLeftDeriv τ * (s - ghostLeftCurve τ)⁻¹)) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [hdecomp _ (hne τ hτ)]
        ring
    rw [hcongr, intervalIntegral.integral_add
      (hcG.mono (by rw [uIcc_of_le hM₁₂])).intervalIntegrable
      (hcI.mono (by rw [uIcc_of_le hM₁₂])).intervalIntegrable,
      intervalIntegral.integral_const_mul]
  have hsplitR : ∫ τ in Ioi M₁, ghostRightDeriv τ * H (ghostRightCurve τ) =
      (∫ τ in M₁..M₂, ghostRightDeriv τ * H (ghostRightCurve τ)) +
        ∫ τ in Ioi M₂, ghostRightDeriv τ * H (ghostRightCurve τ) := by
    rw [intervalIntegral.integral_of_le hM₁₂, ← setIntegral_union
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hintR1.mono_set Ioc_subset_Ioi_self) (hintR1.mono_set (Ioi_subset_Ioi hM₁₂)),
      Set.Ioc_union_Ioi_eq_Ioi hM₁₂]
  have hsplitL : ∫ τ in Ioi M₁, ghostLeftDeriv τ * H (ghostLeftCurve τ) =
      (∫ τ in M₁..M₂, ghostLeftDeriv τ * H (ghostLeftCurve τ)) +
        ∫ τ in Ioi M₂, ghostLeftDeriv τ * H (ghostLeftCurve τ) := by
    rw [intervalIntegral.integral_of_le hM₁₂, ← setIntegral_union
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hintL1.mono_set Ioc_subset_Ioi_self) (hintL1.mono_set (Ioi_subset_Ioi hM₁₂)),
      Set.Ioc_union_Ioi_eq_Ioi hM₁₂]
  have hraw : ghostRawContourCCW M₁ H - ghostRawContourCCW M₂ H =
      -(2 * Real.pi * Complex.I) * ghostExp s := by
    rw [ghostRawContourCCW_def, ghostRawContourCCW_def]
    rw [hsplitR, hsplitL]
    linear_combination hbot1 - hbot2 + hR_seg - hL_seg + hG_zero + ghostExp s * hres
  have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [ghostCauchyCCW_def, ghostCauchyCCW_def, ghostContourIntegralCCW_def,
    ghostContourIntegralCCW_def]
  change (2 * Real.pi * Complex.I)⁻¹ * ghostRawContourCCW M₂ H =
    ghostExp s + (2 * Real.pi * Complex.I)⁻¹ * ghostRawContourCCW M₁ H
  have hdiv : ghostRawContourCCW M₂ H =
      2 * Real.pi * Complex.I * ghostExp s + ghostRawContourCCW M₁ H := by
    linear_combination -hraw
  rw [hdiv, mul_add, ← mul_assoc, inv_mul_cancel₀ hpiI, one_mul]

/-- Outside $\overline{D_M}$, `ghostEntire s = ghostCauchyCCW M s` (`eq:entireghost`). -/
theorem ghostEntire_eq_ghostCauchyCCW_of_notMem_closure {M : ℝ} (hM : 0 < M) {s : ℂ}
    (hs : s ∉ closure (ghostRegion M)) : ghostEntire s = ghostCauchyCCW M s := by
  let M₂ : ℝ := max 1 (|s.im| + 2)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let M₃ : ℝ := max M M₂
  have h1 : ghostCauchyCCW M s = ghostCauchyCCW M₃ s := by
    refine ghostCauchyCCW_eq_of_le_of_notMem hM (le_max_left _ _) ?_ fun ζ h1 _ h3 heq ↦ ?_
    · rw [closure_ghostRegion_eq_union hM] at hs
      exact fun h ↦ hs (Or.inr h)
    · rw [closure_ghostRegion_eq hM] at hs
      exact hs ⟨heq ▸ h1, heq ▸ h3⟩
  have h2 : ghostCauchyCCW M₂ s = ghostCauchyCCW M₃ s := by
    refine ghostCauchyCCW_eq_of_le_of_notMem hM₂ (le_max_right _ _) ?_ fun ζ h1 _ _ heq ↦ ?_
    · rw [mem_ghostContourSet_iff]
      rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> linarith [le_max_right (1 : ℝ) (|s.im| + 2), le_abs_self s.im]
    · subst heq; linarith [le_max_right (1 : ℝ) (|ζ.im| + 2), le_abs_self ζ.im]
  exact h2.trans h1.symm

/-- Inside $D_M$, `ghostEntire s = e^{e^{-s^2}} + ghostCauchyCCW M s`
(`lem:ghostconstruction`, `eq:entireghost` for counterclockwise $\gamma_M$). -/
theorem ghostEntire_eq_add_ghostCauchyCCW_of_mem {M : ℝ} (hM : 0 < M) {s : ℂ}
    (hs : s ∈ ghostRegion M) : ghostEntire s = ghostExp s + ghostCauchyCCW M s := by
  let M₂ : ℝ := max 1 (|s.im| + 2)
  have hsM₂ : s.im < M₂ := by
    have : s.im ≤ |s.im| := le_abs_self s.im
    linarith [le_max_right (1 : ℝ) (|s.im| + 2)]
  exact ghostCauchyCCW_eq_add_of_mem hM hs hsM₂

/-- Outside $\overline{D_M}$, `-ghostEntire s = ghostCauchyCW M s` (clockwise orientation). -/
theorem neg_ghostEntire_eq_ghostCauchyCW_of_notMem_closure {M : ℝ} (hM : 0 < M) {s : ℂ}
    (hs : s ∉ closure (ghostRegion M)) : -ghostEntire s = ghostCauchyCW M s := by
  rw [ghostEntire_eq_ghostCauchyCCW_of_notMem_closure hM hs, ghostCauchyCW_def]

/-- Inside $D_M$, `-ghostEntire s = ghostCauchyCW M s - e^{e^{-s^2}}`
(repaired clockwise branch of `lem:ghostconstruction`, Erratum 5). -/
theorem neg_ghostEntire_eq_ghostCauchyCW_sub_of_mem {M : ℝ} (hM : 0 < M) {s : ℂ}
    (hs : s ∈ ghostRegion M) : -ghostEntire s = ghostCauchyCW M s - ghostExp s := by
  rw [ghostEntire_eq_add_ghostCauchyCCW_of_mem hM hs, ghostCauchyCW_def]
  ring

/-- `ghostEntire` is entire on $\mathbb{C}$ (`lem:ghostconstruction`). -/
theorem differentiable_ghostEntire : Differentiable ℂ ghostEntire := by
  intro s₀
  let M₀ : ℝ := max 1 (|s₀.im| + 3)
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hev : ghostEntire =ᶠ[𝓝 s₀] ghostCauchyCCW M₀ := by
    filter_upwards [Metric.ball_mem_nhds s₀ zero_lt_one] with s hs
    have him : |s.im - s₀.im| < 1 := by
      have hd : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.1 hs
      calc
        |s.im - s₀.im| = |(s - s₀).im| := by simp
        _ ≤ ‖s - s₀‖ := Complex.abs_im_le_norm _
        _ < 1 := hd
    have hnot : s ∉ closure (ghostRegion M₀) := by
      rw [closure_ghostRegion_eq hM₀]
      rintro ⟨h1, _⟩
      have hle1 : |s.im| < |s₀.im| + 1 := by
        have := abs_sub_lt_iff.1 him
        rw [abs_lt]; constructor <;> linarith [neg_abs_le s₀.im, le_abs_self s₀.im]
      linarith [le_max_right (1 : ℝ) (|s₀.im| + 3), le_abs_self s.im]
    exact ghostEntire_eq_ghostCauchyCCW_of_notMem_closure hM₀ hnot
  have hs₀_not : s₀ ∉ ghostContourSet M₀ := by
    rw [mem_ghostContourSet_iff]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;>
      linarith [le_max_right (1 : ℝ) (|s₀.im| + 3), le_abs_self s₀.im]
  have hdiff : DifferentiableAt ℂ (ghostCauchyCCW M₀) s₀ :=
    (differentiableOn_ghostCauchyCCW hM₀).differentiableAt
      ((isClosed_ghostContourSet hM₀).isOpen_compl.mem_nhds hs₀_not)
  exact hdiff.congr_of_eventuallyEq hev

/-- Imaginary-axis Cauchy integral bound `‖I_CCW(i y)‖ ≤ C * y` (`eq:Ibound`). -/
theorem norm_ghostCauchyCCW_mul_I_le {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, ∀ y : ℝ, max (M + 1) 1 ≤ y →
      ‖ghostCauchyCCW M ((y : ℂ) * Complex.I)‖ ≤ C * y := by
  let I_bot : ℝ := ∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
    ‖ghostExp (ghostBottomPoint M σ)‖
  have hR_int : IntegrableOn (fun τ ↦ ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) * 1))
      (Ioi M) :=
    integrableOn_ghostRight_of_exp_bound hM (G := fun _ ↦ (1 : ℂ)) continuousOn_const
      (A := 0) (B := 1) fun _ _ ↦ by simp
  have hL_int : IntegrableOn (fun τ ↦ ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) * 1))
      (Ioi M) :=
    integrableOn_ghostLeft_of_exp_bound hM (G := fun _ ↦ (1 : ℂ)) continuousOn_const
      (A := 0) (B := 1) fun _ _ ↦ by simp
  let I_R : ℝ := ∫ τ in Ioi M, ‖ghostRightDeriv τ * ghostExp (ghostRightCurve τ)‖
  let I_L : ℝ := ∫ τ in Ioi M, ‖ghostLeftDeriv τ * ghostExp (ghostLeftCurve τ)‖
  let C : ℝ := (2 * Real.pi)⁻¹ * (4 / Real.pi) * (I_bot + I_R + I_L)
  refine ⟨C, fun y hy ↦ ?_⟩
  have hy1 : 1 ≤ y := (le_max_right _ _).trans hy
  have hyM : M + 1 ≤ y := (le_max_left _ _).trans hy
  have hdist_inv : ∀ ζ ∈ ghostContourSet M,
      ‖((y : ℂ) * Complex.I - ζ)⁻¹‖ ≤ (4 / Real.pi) * y := fun ζ hζ ↦ by
    have hlow : Real.pi / (4 * y) ≤ ‖(y : ℂ) * Complex.I - ζ‖ := by
      have him_bd : |y - ζ.im| ≤ ‖(y : ℂ) * Complex.I - ζ‖ := by
        calc
          |y - ζ.im| = |((y : ℂ) * Complex.I - ζ).im| := by simp
          _ ≤ ‖(y : ℂ) * Complex.I - ζ‖ := Complex.abs_im_le_norm _
      have hre_bd : |ζ.re| ≤ ‖(y : ℂ) * Complex.I - ζ‖ := by
        calc
          |ζ.re| = |-ζ.re| := (abs_neg _).symm
          _ = |((y : ℂ) * Complex.I - ζ).re| := by simp
          _ ≤ ‖(y : ℂ) * Complex.I - ζ‖ := Complex.abs_re_le_norm _
      have hpi4 : Real.pi / (4 * y) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Real.pi_lt_four]
      rw [mem_ghostContourSet_iff] at hζ
      rcases hζ with ⟨h1, h2⟩ | ⟨h1, _⟩
      · rcases le_or_gt ζ.im (2 * y) with hle | hgt
        · calc
            Real.pi / (4 * y) = Real.pi / (2 * (2 * y)) := by ring
            _ ≤ Real.pi / (2 * ζ.im) :=
                div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by linarith)
            _ = |ζ.re| := h2.symm
            _ ≤ ‖(y : ℂ) * Complex.I - ζ‖ := hre_bd
        · have : 1 ≤ |y - ζ.im| := by
            rw [abs_of_nonpos (by linarith)]; linarith
          exact hpi4.trans (this.trans him_bd)
      · have : 1 ≤ |y - ζ.im| := by rw [h1, abs_of_nonneg (by linarith)]; linarith
        exact hpi4.trans (this.trans him_bd)
    rw [norm_inv, show (4 / Real.pi) * y = (Real.pi / (4 * y))⁻¹ by field_simp [Real.pi_ne_zero]]
    exact inv_anti₀ (div_pos Real.pi_pos (by positivity)) hlow
  have hab : -Real.pi / (2 * M) ≤ Real.pi / (2 * M) := by
    have hpos : 0 ≤ Real.pi / (2 * M) := div_nonneg Real.pi_pos.le (by linarith)
    rw [neg_div]; linarith
  have hn_bot : ‖∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
      ghostExp (ghostBottomPoint M σ) / ((y : ℂ) * Complex.I - ghostBottomPoint M σ)‖ ≤
      (4 / Real.pi) * y * I_bot := by
    have hc1 : ContinuousOn (fun σ : ℝ ↦
        ‖ghostExp (ghostBottomPoint M σ) / ((y : ℂ) * Complex.I - ghostBottomPoint M σ)‖)
        (Icc (-Real.pi / (2 * M)) (Real.pi / (2 * M))) := fun σ _ ↦ by
      have hne : (y : ℂ) * Complex.I - ghostBottomPoint M σ ≠ 0 := by
        intro h0
        have him := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, ghostBottomPoint_im,
          Complex.zero_im] at him
        linarith
      have hc0 : ContinuousAt (fun t : ℝ ↦
          ghostExp (ghostBottomPoint M t) / ((y : ℂ) * Complex.I - ghostBottomPoint M t)) σ :=
        (ghostExp_continuous.continuousAt.comp (continuous_ghostBottomPoint M).continuousAt).div
          (continuousAt_const.sub (continuous_ghostBottomPoint M).continuousAt) hne
      exact hc0.norm.continuousWithinAt
    have hc2 : ContinuousOn (fun σ : ℝ ↦ (4 / Real.pi) * y * ‖ghostExp (ghostBottomPoint M σ)‖)
        (Icc (-Real.pi / (2 * M)) (Real.pi / (2 * M))) := fun σ _ ↦
      (continuousAt_const.mul (ghostExp_continuous.continuousAt.comp
        (continuous_ghostBottomPoint M).continuousAt).norm).continuousWithinAt
    calc
      ‖∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
          ghostExp (ghostBottomPoint M σ) / ((y : ℂ) * Complex.I - ghostBottomPoint M σ)‖
        ≤ ∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
            ‖ghostExp (ghostBottomPoint M σ) / ((y : ℂ) * Complex.I - ghostBottomPoint M σ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
            (4 / Real.pi) * y * ‖ghostExp (ghostBottomPoint M σ)‖ := by
          refine intervalIntegral.integral_mono_on hab
            (hc1.mono (by rw [uIcc_of_le hab])).intervalIntegrable
            (hc2.mono (by rw [uIcc_of_le hab])).intervalIntegrable fun σ hσ ↦ ?_
          rw [div_eq_mul_inv, norm_mul, mul_comm ((4 / Real.pi) * y)]
          exact mul_le_mul_of_nonneg_left (hdist_inv _ (ghostBottomPoint_mem_ghostContourSet
            (abs_le.2 ⟨by rw [neg_div] at hσ; exact hσ.1, hσ.2⟩))) (norm_nonneg _)
      _ = (4 / Real.pi) * y * I_bot := intervalIntegral.integral_const_mul _ _
  have hn_R : ‖∫ τ in Ioi M, ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) /
      ((y : ℂ) * Complex.I - ghostRightCurve τ))‖ ≤ (4 / Real.pi) * y * I_R := by
    calc
      ‖∫ τ in Ioi M, ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) /
          ((y : ℂ) * Complex.I - ghostRightCurve τ))‖
        ≤ ∫ τ in Ioi M, ‖ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) /
            ((y : ℂ) * Complex.I - ghostRightCurve τ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioi M, (4 / Real.pi) * y * ‖ghostRightDeriv τ * ghostExp (ghostRightCurve τ)‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((hR_int.norm.congr (ae_of_all _ fun _ ↦ by simp)).const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : M < τ)
          rw [div_eq_mul_inv, ← mul_assoc, norm_mul, mul_comm ((4 / Real.pi) * y)]
          exact mul_le_mul_of_nonneg_left
            (hdist_inv _ (ghostRightCurve_mem_ghostContourSet hM hτ.le)) (norm_nonneg _)
      _ = (4 / Real.pi) * y * I_R := integral_const_mul _ _
  have hn_L : ‖∫ τ in Ioi M, ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) /
      ((y : ℂ) * Complex.I - ghostLeftCurve τ))‖ ≤ (4 / Real.pi) * y * I_L := by
    calc
      ‖∫ τ in Ioi M, ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) /
          ((y : ℂ) * Complex.I - ghostLeftCurve τ))‖
        ≤ ∫ τ in Ioi M, ‖ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) /
            ((y : ℂ) * Complex.I - ghostLeftCurve τ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ τ in Ioi M, (4 / Real.pi) * y * ‖ghostLeftDeriv τ * ghostExp (ghostLeftCurve τ)‖ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            ((hL_int.norm.congr (ae_of_all _ fun _ ↦ by simp)).const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : M < τ)
          rw [div_eq_mul_inv, ← mul_assoc, norm_mul, mul_comm ((4 / Real.pi) * y)]
          exact mul_le_mul_of_nonneg_left
            (hdist_inv _ (ghostLeftCurve_mem_ghostContourSet hM hτ.le)) (norm_nonneg _)
      _ = (4 / Real.pi) * y * I_L := integral_const_mul _ _
  have hnorm_coeff : ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  rw [ghostCauchyCCW_def, ghostContourIntegralCCW_def, ghostRawContourCCW_def]
  rw [norm_mul, hnorm_coeff]
  calc
    (2 * Real.pi)⁻¹ * ‖(∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
        ghostExp (ghostBottomPoint M σ) / ((y : ℂ) * Complex.I - ghostBottomPoint M σ)) +
        (∫ τ in Ioi M, ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) /
          ((y : ℂ) * Complex.I - ghostRightCurve τ))) -
        (∫ τ in Ioi M, ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) /
          ((y : ℂ) * Complex.I - ghostLeftCurve τ)))‖
      ≤ (2 * Real.pi)⁻¹ * ((4 / Real.pi) * y * I_bot + (4 / Real.pi) * y * I_R +
          (4 / Real.pi) * y * I_L) := by
          gcongr
          calc
            ‖_ + _ - _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_sub_le _ _
            _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := by gcongr; exact norm_add_le _ _
            _ ≤ ((4 / Real.pi) * y * I_bot + (4 / Real.pi) * y * I_R) + (4 / Real.pi) * y * I_L :=
                by gcongr
    _ = C * y := by dsimp [C]; ring

/-- Super-exponential vertical growth condition `eq:condition` along the imaginary axis
(`lem:ghostconstruction`, L964–970). -/
theorem tendsto_ghostEntire_growth {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    Tendsto (fun y : ℝ ↦ ‖ghostEntire ((y : ℂ) * Complex.I)‖ /
      Real.exp (a * Real.exp (y / ε))) atTop atTop := by
  obtain ⟨C, hC⟩ := norm_ghostCauchyCCW_mul_I_le zero_lt_one
  have hexp_ratio : Tendsto (fun y : ℝ ↦ Real.exp (y ^ 2) - a * Real.exp (y / ε)) atTop atTop := by
    have hdiff : Tendsto (fun y : ℝ ↦ y ^ 2 - y / ε) atTop atTop := by
      have heq : (fun y : ℝ ↦ y ^ 2 - y / ε) = fun y : ℝ ↦ y * (y - 1 / ε) := by
        ext y; ring
      rw [heq, tendsto_atTop_atTop]
      intro b
      refine ⟨max 1 (max (1 / ε) (b + 1 / ε)), fun y hy ↦ ?_⟩
      have hy1 : 1 ≤ y := (le_max_left _ _).trans hy
      have hy2 : 1 / ε ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
      have hy3 : b + 1 / ε ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
      nlinarith
    have hratio : Tendsto (fun y : ℝ ↦ Real.exp (y ^ 2 - y / ε)) atTop atTop :=
      Real.tendsto_exp_atTop.comp hdiff
    have h_ev : ∀ᶠ y : ℝ in atTop, Real.exp (y / ε) * a ≤ (1 / 2 : ℝ) * Real.exp (y ^ 2) := by
      filter_upwards [hratio.eventually (eventually_ge_atTop (2 * a)),
        eventually_ge_atTop (0 : ℝ)] with y hy _
      calc
        Real.exp (y / ε) * a = (1 / 2 : ℝ) * (2 * a) * Real.exp (y / ε) := by ring
        _ ≤ (1 / 2 : ℝ) * Real.exp (y ^ 2 - y / ε) * Real.exp (y / ε) := by gcongr
        _ = (1 / 2 : ℝ) * Real.exp (y ^ 2) := by
            rw [mul_assoc, ← Real.exp_add, sub_add_cancel]
    have hlow : ∀ᶠ y : ℝ in atTop, (1 / 2 : ℝ) * Real.exp (y ^ 2) ≤
        Real.exp (y ^ 2) - a * Real.exp (y / ε) := by
      filter_upwards [h_ev] with y hy; linarith
    refine tendsto_atTop_mono' atTop hlow ?_
    exact (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul_atTop
      (by norm_num)
  have hmain : Tendsto (fun y : ℝ ↦ Real.exp (Real.exp (y ^ 2) - a * Real.exp (y / ε)) -
      max C 0 * (ε / a)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨y₀, hy₀⟩ := tendsto_atTop_atTop.1 (Real.tendsto_exp_atTop.comp hexp_ratio)
      (b + max C 0 * (ε / a))
    exact ⟨y₀, fun y hy ↦ by have h := hy₀ y hy; dsimp only [Function.comp_def] at h; linarith⟩
  refine tendsto_atTop_mono' atTop ?_ hmain
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
  have hmem : (y : ℂ) * Complex.I ∈ ghostRegion 1 := by
    rw [mem_ghostRegion_iff]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
      mul_one, mul_zero, add_zero, Complex.mul_re, sub_zero, abs_zero]
    exact ⟨by linarith, div_pos Real.pi_pos (by linarith)⟩
  rw [ghostEntire_eq_add_ghostCauchyCCW_of_mem zero_lt_one hmem]
  have hge_norm : Real.exp (Real.exp (y ^ 2)) - C * y ≤
      ‖ghostExp ((y : ℂ) * Complex.I) + ghostCauchyCCW 1 ((y : ℂ) * Complex.I)‖ := by
    have hnorm_e : ‖ghostExp ((y : ℂ) * Complex.I)‖ = Real.exp (Real.exp (y ^ 2)) := by
      rw [ghostExp_def]
      have hsq : -((y : ℂ) * Complex.I) ^ 2 = ((y ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination (-((y : ℂ) ^ 2)) * Complex.I_sq
      rw [hsq, ← Complex.ofReal_exp, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
    have h1 := norm_sub_norm_le (ghostExp ((y : ℂ) * Complex.I))
      (-ghostCauchyCCW 1 ((y : ℂ) * Complex.I))
    rw [sub_neg_eq_add, hnorm_e, norm_neg] at h1
    have hbd := hC y (max_le (by linarith) (by linarith))
    linarith
  have htail : C * y / Real.exp (a * Real.exp (y / ε)) ≤ max C 0 * (ε / a) := by
    have hexp_low : a * (y / ε) ≤ Real.exp (a * Real.exp (y / ε)) := by
      have h1 : 1 + y / ε ≤ Real.exp (y / ε) := by linarith [Real.add_one_le_exp (y / ε)]
      have h2 : a * (y / ε) ≤ a * Real.exp (y / ε) := by gcongr; linarith
      exact h2.trans (by linarith [Real.add_one_le_exp (a * Real.exp (y / ε))])
    have hy0 : 0 < y := by linarith
    calc
      C * y / Real.exp (a * Real.exp (y / ε))
        ≤ max C 0 * y / Real.exp (a * Real.exp (y / ε)) := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * y / (a * (y / ε)) :=
          div_le_div_of_nonneg_left (mul_nonneg (le_max_right _ _) hy0.le)
            (by positivity) hexp_low
      _ = max C 0 * (ε / a) := by field_simp [hy0.ne', ha.ne', hε.ne']
  calc
    Real.exp (Real.exp (y ^ 2) - a * Real.exp (y / ε)) - max C 0 * (ε / a)
      = Real.exp (Real.exp (y ^ 2)) / Real.exp (a * Real.exp (y / ε)) - max C 0 * (ε / a) := by
          rw [Real.exp_sub]
    _ ≤ Real.exp (Real.exp (y ^ 2)) / Real.exp (a * Real.exp (y / ε)) -
          C * y / Real.exp (a * Real.exp (y / ε)) := by linarith
    _ = (Real.exp (Real.exp (y ^ 2)) - C * y) / Real.exp (a * Real.exp (y / ε)) := by ring
    _ ≤ ‖ghostExp ((y : ℂ) * Complex.I) + ghostCauchyCCW 1 ((y : ℂ) * Complex.I)‖ /
          Real.exp (a * Real.exp (y / ε)) := by gcongr

end Papers.arxiv_2604_04162
