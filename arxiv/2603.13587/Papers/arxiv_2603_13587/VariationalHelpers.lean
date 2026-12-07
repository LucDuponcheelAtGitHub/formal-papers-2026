module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Feng, Jianfeng Lu, "State-space models
   through the lens of ensemble control", arXiv:2603.13587v1, https://arxiv.org/abs/2603.13587.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_13587.APriori

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic, Bochner, and Calculus Helpers for Variational Regularity

Shared Bochner integrability, uniform parameter convergence, uniform Fr\'echet differentiability,
and joint $C^1([0, T] \times \tilde{\Omega})$ helpers used in the proof of Lemma 4.1 Parts (2)–(3)
(`ForwardVariational` and `BackwardVariational`), proved under standard Lean axioms.

## Main declarations

* `exists_omega_bound_on_Icc_U`: uniform norm bound on $[0, T] \times \Omega \times U$.
* `integrableOn_domRestrict_of_bound`: Bochner integrability on $[0, T]$ from joint continuity
  and uniform boundedness.
* `contDiffOn_one_prod_Icc_of_partial`: joint $C^1$ regularity on `[a, b] × U` from continuous
  time and parameter partial derivatives.
* `tendsto_integral_norm_diff_of_continuousOn`, `tendsto_norm_fderiv_diff_div`: dominated
  convergence estimates for parameter increments.

## Source correspondence

Anchored to `main.tex` (`arXiv:2603.13587v1`):
Appendix A (Parts (2)–(3) supporting Lemma 4.1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_13587

open Filter Function MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

section VarHelpers

/-- Restrict a jointly continuous map on `[0, T] × S.ΩTilde × S.U` to fixed `ω ∈ S.ΩTilde`. -/
lemma continuousOn_slice_Icc_U {n m d d' : ℕ} {S : SSMProblem n m d d'} {E : Type*}
    [TopologicalSpace E]
    {F : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) → E}
    (hF : ContinuousOn F (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)) {ω} (hω : ω ∈ S.ΩTilde) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ F (q.1, ω, q.2))
      (Icc 0 S.T ×ˢ S.U) :=
  hF.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
    fun _ hq ↦ ⟨hq.1, hω, hq.2⟩

/-- Measurability of `t ↦ Φ (t, u t)` on `[0, T]` for continuous `Φ` and measurable `u`. -/
lemma aesm_domRestrict {m : ℕ} {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {Φ : ℝ × EuclideanSpace ℝ (Fin m) → E}
    (hΦ : ContinuousOn Φ (Icc 0 T ×ˢ U)) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_meas : Measurable (Set.domRestrict (Icc 0 T) u)) (hu_U : ∀ t ∈ Icc 0 T, u t ∈ U) :
    AEStronglyMeasurable (fun t ↦ Φ (t, u t)) (volume.restrict (Icc 0 T)) := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  have hg : Measurable fun t : ↥(Icc 0 T) ↦
      (⟨(t.1, u t.1), ⟨t.2, hu_U t.1 t.2⟩⟩ : ↥(Icc 0 T ×ˢ U)) :=
    (continuous_subtype_val.measurable.prodMk hu_meas).subtype_mk
  have hc := continuousOn_iff_continuous_domRestrict.mp hΦ
  refine aestronglyMeasurable_iff_aemeasurable_separable.mpr
    ⟨aemeasurable_restrict_of_measurable_subtype measurableSet_Icc (hc.measurable.comp hg),
      range (fun p : ↥(Icc 0 T ×ˢ U) ↦ Φ p.1), hc.stronglyMeasurable.isSeparable_range, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact ⟨⟨(t, u t), ⟨ht, hu_U t ht⟩⟩, rfl⟩

private lemma aesm_Icc {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {g : ℝ → E}
    (hg : ContinuousOn g (Icc a b)) : AEStronglyMeasurable g (volume.restrict (Icc a b)) := by
  let _ : MeasurableSpace E := borel E; have _ : BorelSpace E := ⟨rfl⟩
  have hc := continuousOn_iff_continuous_domRestrict.mp hg
  refine aestronglyMeasurable_iff_aemeasurable_separable.mpr
    ⟨aemeasurable_restrict_of_measurable_subtype measurableSet_Icc hc.measurable,
      range (fun t : ↥(Icc a b) ↦ g t.1), hc.stronglyMeasurable.isSeparable_range, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact ⟨⟨t, ht⟩, rfl⟩

/-- Integrability of `t ↦ Φ (t, u t)` on `[0, T]` from joint continuity and a uniform bound. -/
lemma integrableOn_domRestrict_of_bound {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {U : Set (EuclideanSpace ℝ (Fin m))} {Φ : ℝ × EuclideanSpace ℝ (Fin m) → E}
    (hΦ : ContinuousOn Φ (Icc 0 T ×ˢ U)) {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hu_meas : Measurable (Set.domRestrict (Icc 0 T) u)) (hu_U : ∀ t ∈ Icc 0 T, u t ∈ U)
    {C : ℝ} (hC : ∀ t ∈ Icc 0 T, ‖Φ (t, u t)‖ ≤ C) :
    IntegrableOn (fun t ↦ Φ (t, u t)) (Icc 0 T) :=
  IntegrableOn.of_bound measure_Icc_lt_top (aesm_domRestrict hΦ hu_meas hu_U) C
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hC t ht)

/-- Operator norm bound for post-composition by a continuous linear map `L`. -/
lemma norm_compL_apply_le {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) : ‖ContinuousLinearMap.compL ℝ E F G L‖ ≤ ‖L‖ :=
  ((ContinuousLinearMap.compL ℝ E F G).le_opNorm L).trans
    (mul_le_of_le_one_left (norm_nonneg L) (ContinuousLinearMap.norm_compL_le _ _ _ _))

/-- Bilinear difference bound for `(matVecApplyCLM x').comp D' - (matVecApplyCLM x).comp D`. -/
lemma norm_matVecApplyCLM_comp_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q : ℕ} {x' x : EuclideanSpace ℝ (Fin q)}
    {D' D : E →L[ℝ] Matrix (Fin p) (Fin q) ℝ} :
    ‖(matVecApplyCLM x').comp D' - (matVecApplyCLM x).comp D‖ ≤
      ‖x' - x‖ * ‖D'‖ + ‖x‖ * ‖D' - D‖ := by
  have heq : (matVecApplyCLM x').comp D' - (matVecApplyCLM x).comp D =
      (matVecApplyCLM (x' - x)).comp D' + (matVecApplyCLM x).comp (D' - D) := by
    ext v; simp [map_sub]
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_matVecApplyCLM_le _) (norm_nonneg _)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_matVecApplyCLM_le _) (norm_nonneg _))))

/-- Joint continuity of `(t, ω) ↦ ssmTargetAt S ω t` on `[0, T] × S.ΩTilde`. -/
lemma continuousOn_ssmTargetAt_prod {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      ssmTargetAt S p.2 p.1) (Icc 0 S.T ×ˢ S.ΩTilde) :=
  (continuous_eval.comp_continuousOn ((h.contDiff_F.continuousOn.comp continuousOn_snd
    fun (p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))
      (hp : p ∈ Icc 0 S.T ×ˢ S.ΩTilde) ↦ hp.2).prodMk
    ((continuous_projIcc (h := S.hT.le)).comp continuous_fst).continuousOn)).congr
    fun p _ ↦ ssmTargetAt_def S p.2 p.1

/-- Any jointly continuous map on `[0, T] × S.ΩTilde × S.U` is uniformly bounded in norm on
the compact subset `[0, T] × S.ΩSet × S.U`. -/
theorem exists_omega_bound_on_Icc_U {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B) {E : Type*}
    [NormedAddCommGroup E]
    {F : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) → E}
    (hF : ContinuousOn F (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 S.T, ∀ ω ∈ S.ΩSet, ∀ v ∈ S.U, ‖F (t, ω, v)‖ ≤ C := by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc.prod (h.isCompact_omega.prod h.isCompact_U)).exists_bound_of_continuousOn
      (hF.mono (prod_mono_right (prod_mono_left S.hΩ_sub)))
  exact ⟨max M 0, le_max_right M 0, fun t ht ω hω v hv ↦
    (hM (t, ω, v) ⟨ht, hω, hv⟩).trans (le_max_left M 0)⟩

/-- Integrability of `t ↦ (matVecApplyCLM (φ t)).comp (D (t, ω, u t))` on `[0, T]`. -/
lemma integrableOn_matVecApplyCLM_comp {n m d d' p q : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → EuclideanSpace ℝ (Fin q)} (hφ : ContinuousOn φ (Icc 0 S.T))
    {D : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      (E →L[ℝ] Matrix (Fin p) (Fin q) ℝ)}
    (hD : ContinuousOn D (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_meas : Measurable (Set.domRestrict (Icc 0 S.T) u))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) {ω} (hω : ω ∈ S.ΩTilde) :
    IntegrableOn (fun t ↦ (matVecApplyCLM (φ t)).comp (D (t, ω, u t))) (Icc 0 S.T) := by
  obtain ⟨M_φ, hM_φ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  obtain ⟨M_D, hM_D⟩ := (isCompact_Icc.prod h.isCompact_U).exists_bound_of_continuousOn
    (continuousOn_slice_Icc_U hD hω)
  refine IntegrableOn.of_bound measure_Icc_lt_top ((ContinuousLinearMap.compL ℝ E
    (Matrix (Fin p) (Fin q) ℝ) (EuclideanSpace ℝ (Fin p))).continuous₂.comp_aestronglyMeasurable
      ((aesm_Icc (matVecApplyCLM.continuous.comp_continuousOn hφ)).prodMk
        (aesm_domRestrict (continuousOn_slice_Icc_U hD hω) hu_meas hu_U)))
    (max M_φ 0 * max M_D 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
    ((norm_matVecApplyCLM_le _).trans ((hM_φ t ht).trans (le_max_left _ _)))
    ((hM_D (t, u t) ⟨ht, hu_U t ht⟩).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _))

/-- Integrability of `t ↦ matVec (D_dir (t, ω, u t)) (φ t)` on `[0, T]` from directional
continuity of `D_dir`. -/
lemma integrableOn_matVec_fderiv_apply {n m d d' p q : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B)
    {φ : ℝ → EuclideanSpace ℝ (Fin q)} (hφ : ContinuousOn φ (Icc 0 S.T))
    {D_dir : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      Matrix (Fin p) (Fin q) ℝ}
    (hD : ContinuousOn D_dir (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_meas : Measurable (Set.domRestrict (Icc 0 S.T) u))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) {ω} (hω : ω ∈ S.ΩTilde) :
    IntegrableOn (fun t ↦ matVec (D_dir (t, ω, u t)) (φ t)) (Icc 0 S.T) := by
  obtain ⟨M_φ, hM_φ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  obtain ⟨M_D, hM_D⟩ := (isCompact_Icc.prod h.isCompact_U).exists_bound_of_continuousOn
    (continuousOn_slice_Icc_U hD hω)
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (continuous_matVec.comp_aestronglyMeasurable
      ((aesm_domRestrict (continuousOn_slice_Icc_U hD hω) hu_meas hu_U).prodMk (aesm_Icc hφ)))
    (max M_D 0 * max M_φ 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (norm_matVec_le _ _).trans (mul_le_mul
    ((hM_D (t, u t) ⟨ht, hu_U t ht⟩).trans (le_max_left _ _))
    ((hM_φ t ht).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _))

/-- Pointwise bound on `[a, b]` by the supremum norm difference over `Icc a b`. -/
lemma norm_sub_le_sSup_Icc {E : Type*} [NormedAddCommGroup E] {a b : ℝ} {g₁ g₂ : ℝ → E}
    (h₁ : ContinuousOn g₁ (Icc a b)) (h₂ : ContinuousOn g₂ (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖g₁ t - g₂ t‖ ≤ sSup ((fun s ↦ ‖g₁ s - g₂ s‖) '' Icc a b) :=
  le_csSup (isCompact_Icc.image_of_continuousOn (h₁.sub h₂).norm).bddAbove ⟨t, ht, rfl⟩

/-- Local uniform bound in a neighborhood of `ω ∈ S.ΩTilde` uniformly over `[0, T] × S.U`. -/
lemma exists_ball_bound_on_Icc_U {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B) {E : Type*}
    [NormedAddCommGroup E]
    {F : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) → E}
    (hF : ContinuousOn F (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)) {ω} (hω : ω ∈ S.ΩTilde) :
    ∃ δ > 0, Metric.ball ω δ ⊆ S.ΩTilde ∧
      ∃ C ≥ 0, ∀ t ∈ Icc 0 S.T, ∀ ω' ∈ Metric.ball ω δ, ∀ v ∈ S.U, ‖F (t, ω', v)‖ ≤ C := by
  classical
  have hK : IsCompact (Icc 0 S.T ×ˢ S.U) := isCompact_Icc.prod h.isCompact_U
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuousOn_slice_Icc_U hF hω)
  have hpt : ∀ q : ℝ × EuclideanSpace ℝ (Fin m), ∃ δ > 0, q ∈ Icc 0 S.T ×ˢ S.U →
      ∀ t ∈ Icc 0 S.T, ∀ ω' ∈ S.ΩTilde, ∀ v ∈ S.U,
        dist (t, v) q < δ → dist ω' ω < δ → ‖F (t, ω', v) - F (q.1, ω, q.2)‖ < 1 := fun q ↦ by
    by_cases hq : q ∈ Icc 0 S.T ×ˢ S.U
    · obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp
        (hF (q.1, ω, q.2) ⟨hq.1, hω, hq.2⟩) 1 zero_lt_one
      refine ⟨δ, hδ, fun _ t ht ω' hω' v hv htv hω'ω ↦ ?_⟩
      rw [Prod.dist_eq] at htv; rw [← dist_eq_norm]; refine hb ⟨ht, hω', hv⟩ ?_
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_lt ((le_max_left _ _).trans_lt htv) (max_lt hω'ω ((le_max_right _ _).trans_lt htv))
    · exact ⟨1, zero_lt_one, fun h' ↦ absurd h' hq⟩
  choose δ hδ_pos hδ using hpt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (b := Icc 0 S.T ×ˢ S.U) (c := fun q ↦ Metric.ball q (δ q))
    (fun _ _ ↦ Metric.isOpen_ball) (fun q hq ↦ mem_biUnion hq (Metric.mem_ball_self (hδ_pos q)))
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp h.isOpen_tilde ω hω
  obtain ⟨u₀, hu₀⟩ := h.nonempty_U
  have hs_ne : hs_fin.toFinset.Nonempty := by
    obtain ⟨q, hq, _⟩ := mem_iUnion₂.mp
      (hs_cov (show ((0 : ℝ), u₀) ∈ Icc 0 S.T ×ˢ S.U from ⟨left_mem_Icc.mpr S.hT.le, hu₀⟩))
    exact ⟨q, hs_fin.mem_toFinset.mpr hq⟩
  let r₁ := hs_fin.toFinset.inf' hs_ne δ
  refine ⟨min r₀ r₁, lt_min hr₀ ((Finset.lt_inf'_iff _).mpr fun q _ ↦ hδ_pos q),
    (Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub,
    max M 0 + 1, by linarith [le_max_right M 0], fun t ht ω' hω' v hv ↦ ?_⟩
  obtain ⟨q, hq_s, hq_ball⟩ :=
    mem_iUnion₂.mp (hs_cov (show (t, v) ∈ Icc 0 S.T ×ˢ S.U from ⟨ht, hv⟩))
  have hdiff := hδ q (hs_sub hq_s) t ht ω'
    (hr₀_sub (Metric.ball_subset_ball (min_le_left _ _) hω')) v hv hq_ball
    ((Metric.mem_ball.mp hω').trans_le
      ((min_le_right r₀ r₁).trans (Finset.inf'_le δ (hs_fin.mem_toFinset.mpr hq_s))))
  linarith [norm_le_norm_sub_add (F (t, ω', v)) (F (q.1, ω, q.2)),
    hM q (hs_sub hq_s), le_max_left M 0]

/-- Joint $C^1$ regularity on `[a, b] × U` from continuous partial derivatives in `t` and `x`. -/
lemma contDiffOn_one_prod_Icc_of_partial {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (hab : a < b) {U : Set X} (hU : IsOpen U)
    {f f_t : ℝ → X → F} {f_x : ℝ → X → (X →L[ℝ] F)}
    (hft : ∀ t ∈ Icc a b, ∀ x ∈ U, HasDerivWithinAt (fun s ↦ f s x) (f_t t x) (Icc a b) t)
    (hfx : ∀ t ∈ Icc a b, ∀ x ∈ U, HasFDerivAt (fun y ↦ f t y) (f_x t x) x)
    (hcont_t : ContinuousOn (fun q : ℝ × X ↦ f_t q.1 q.2) (Icc a b ×ˢ U))
    (hcont_x : ContinuousOn (fun q : ℝ × X ↦ f_x q.1 q.2) (Icc a b ×ˢ U)) :
    ContDiffOn ℝ 1 (fun q : ℝ × X ↦ f q.1 q.2) (Icc a b ×ˢ U) := by
  have hud : UniqueDiffOn ℝ (Icc a b ×ˢ U) := (uniqueDiffOn_Icc hab).prod hU.uniqueDiffOn
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from (zero_add 1).symm]
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hud).mpr ⟨by simp,
    fun p ↦ (ContinuousLinearMap.fst ℝ ℝ X).smulRight (f_t p.1 p.2) +
      (f_x p.1 p.2).comp (ContinuousLinearMap.snd ℝ ℝ X), ?_, ?_⟩
  · rw [contDiffOn_zero]
    exact ((ContinuousLinearMap.smulRightL ℝ (ℝ × X) F
        (ContinuousLinearMap.fst ℝ ℝ X)).continuous.comp_continuousOn hcont_t).add
      (((ContinuousLinearMap.compL ℝ (ℝ × X) X F).flip
        (ContinuousLinearMap.snd ℝ ℝ X)).continuous.comp_continuousOn hcont_x)
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ :=
      Metric.continuousWithinAt_iff.mp (hcont_t (t, x) ⟨ht, hx⟩) (ε / 3) (by linarith)
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.tendsto_nhds_nhds.mp
      (hasFDerivAt_iff_tendsto.mp (hfx t ht x hx)) (ε / 3) (by linarith)
    obtain ⟨r_U, hr_U, hr_sub⟩ := Metric.isOpen_iff.mp hU x hx
    refine ⟨min δ₁ (min δ₂ r_U), lt_min hδ₁ (lt_min hδ₂ hr_U), fun ⟨s, y⟩ ⟨hs, hy⟩ hd ↦ ?_⟩
    have hsy : dist (s, y) (t, x) < δ₁ := hd.trans_le (min_le_left _ _)
    have hyx : dist y x < δ₂ := (le_max_right (dist s t) (dist y x)).trans_lt
      (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hy_U : y ∈ U := hr_sub <| (le_max_right (dist s t) (dist y x)).trans_lt
      (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hseg : uIcc t s ⊆ Icc a b := uIcc_subset_Icc ht hs
    have hmv : ‖(f s y - s • f_t t x) - (f t y - t • f_t t x)‖ ≤ (ε / 3) * ‖s - t‖ := by
      refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (G := F)
        (f := fun r ↦ f r y - r • f_t t x) (f' := fun r ↦ f_t r y - f_t t x)
        (fun r hr ↦ (((hft r (hseg hr) y hy_U).mono hseg).sub
          ((hasDerivWithinAt_id r (uIcc t s)).smul_const (f_t t x))).congr_deriv (by simp))
        (fun r hr ↦ by
          have hrt : dist r t ≤ dist s t := by
            rw [mem_uIcc] at hr; rw [Real.dist_eq, Real.dist_eq, abs_le]
            rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;>
              linarith [neg_abs_le (s - t), le_abs_self (s - t), abs_nonneg (s - t)]
          have hdr : dist (r, y) (t, x) < δ₁ := by
            rw [Prod.dist_eq]
            exact max_lt (hrt.trans_lt ((le_max_left (dist s t) (dist y x)).trans_lt hsy))
              ((le_max_right (dist s t) (dist y x)).trans_lt hsy)
          simpa [dist_eq_norm] using (h₁ ⟨hseg hr, hy_U⟩ hdr).le)
        (convex_uIcc t s) left_mem_uIcc right_mem_uIcc
    have hrem : ‖f t y - f t x - f_x t x (y - x)‖ ≤ (ε / 3) * ‖y - x‖ := by
      by_cases hyx0 : y = x
      · subst hyx0; simp
      · have h := h₂ hyx
        rw [dist_zero_right, Real.norm_of_nonneg (by positivity),
          inv_mul_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hyx0)), mul_comm] at h; exact h.le
    by_cases hzero : (s, y) = (t, x)
    · rcases Prod.mk.inj hzero with ⟨rfl, rfl⟩; simpa using hε
    · have hpos : 0 < ‖(s, y) - (t, x)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzero)
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hpos, mul_comm]
      have htot : ‖f s y - f t x - ((s - t) • f_t t x + f_x t x (y - x))‖ ≤
          (ε / 3) * ‖s - t‖ + (ε / 3) * ‖y - x‖ :=
        calc ‖f s y - f t x - ((s - t) • f_t t x + f_x t x (y - x))‖
          _ = ‖((f s y - s • f_t t x) - (f t y - t • f_t t x)) +
                (f t y - f t x - f_x t x (y - x))‖ := by rw [sub_smul]; congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add hmv hrem)
      calc ‖f (s, y).1 (s, y).2 - f (t, x).1 (t, x).2 -
            ((ContinuousLinearMap.fst ℝ ℝ X).smulRight (f_t (t, x).1 (t, x).2) +
              (f_x (t, x).1 (t, x).2).comp (ContinuousLinearMap.snd ℝ ℝ X))
              ((s, y) - (t, x))‖
        _ = ‖f s y - f t x - ((s - t) • f_t t x + f_x t x (y - x))‖ := rfl
        _ ≤ (ε / 3) * ‖(s, y) - (t, x)‖ + (ε / 3) * ‖(s, y) - (t, x)‖ :=
            htot.trans (by gcongr; exacts [le_max_left _ _, le_max_right _ _])
        _ < ε * ‖(s, y) - (t, x)‖ := by nlinarith

/-- Joint continuity on `[0, T] × S.ΩTilde` from `t`-continuity and uniform-in-`t` continuity in
`ω`. -/
lemma continuousOn_prod_of_uniform_omega {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {E : Type*} [NormedAddCommGroup E]
    {g : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ → E}
    (hg_t : ∀ ω ∈ S.ΩTilde, ContinuousOn (g ω) (Icc 0 S.T))
    (hg_ω : ∀ ω ∈ S.ΩTilde, ∀ ε > 0, ∃ δ > 0, ∀ ω' ∈ S.ΩTilde, ‖ω' - ω‖ < δ →
      ∀ t ∈ Icc 0 S.T, ‖g ω' t - g ω t‖ < ε) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦ g p.2 p.1)
      (Icc 0 S.T ×ˢ S.ΩTilde) := by
  rintro ⟨t₀, ω₀⟩ ⟨ht₀, hω₀⟩; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, ht_b⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_t ω₀ hω₀ t₀ ht₀) (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hω_b⟩ := hg_ω ω₀ hω₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ⟨t, ω⟩ ⟨ht, hω⟩ hd ↦ ?_⟩; rw [dist_eq_norm]
  calc ‖g ω t - g ω₀ t₀‖
    _ ≤ ‖g ω t - g ω₀ t‖ + ‖g ω₀ t - g ω₀ t₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add
        (hω_b ω hω (dist_eq_norm ω ω₀ ▸ (le_max_right (dist t t₀) (dist ω ω₀)).trans_lt
          (hd.trans_le (min_le_right _ _))) t ht)
        (by simpa [dist_eq_norm] using (ht_b ht
          ((le_max_left (dist t t₀) (dist ω ω₀)).trans_lt (hd.trans_le (min_le_left _ _)))))
    _ = ε := add_halves ε

/-- Extract uniform-in-`t` continuity and sup-norm convergence from a vanishing `t`-independent
upper bound `R ω' → 0`. -/
lemma tendsto_uniform_and_sup_of_bound {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {E : Type*} [NormedAddCommGroup E]
    {g : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ → E}
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))}
    {R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ}
    (hR : Tendsto R (𝓝[S.ΩTilde] ω) (𝓝 0))
    (hbd : ∀ᶠ ω' in 𝓝[S.ΩTilde] ω, ∀ t ∈ Icc 0 S.T, ‖g ω' t - g ω t‖ ≤ R ω') :
    (∀ ε > 0, ∃ δ > 0, ∀ ω' ∈ S.ΩTilde, ‖ω' - ω‖ < δ →
        ∀ t ∈ Icc 0 S.T, ‖g ω' t - g ω t‖ < ε) ∧
      Tendsto (fun ω' ↦ sSup ((fun t ↦ ‖g ω' t - g ω t‖) '' Icc 0 S.T))
        (𝓝[S.ΩTilde] ω) (𝓝 0) := by
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ₁, hδ₁, hm₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hR ε hε
    obtain ⟨δ₂, hδ₂, hm₂⟩ := Metric.mem_nhdsWithin_iff.mp hbd
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ω' hω' hdist t ht ↦ ?_⟩
    have hd₁ : dist ω' ω < δ₁ := dist_eq_norm ω' ω ▸ hdist.trans_le (min_le_left _ _)
    have hd₂ : ω' ∈ Metric.ball ω δ₂ ∩ S.ΩTilde :=
      ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hdist.trans_le (min_le_right _ _), hω'⟩
    exact (hm₂ hd₂ t ht).trans_lt
      ((le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hm₁ hω' hd₁))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR ?_ ?_
    · filter_upwards [hbd] with ω' hω'
      exact (norm_nonneg _).trans (le_csSup ⟨R ω', fun _ ⟨t, ht, heq⟩ ↦ heq ▸ hω' t ht⟩
        ⟨0, left_mem_Icc.mpr S.hT.le, rfl⟩)
    · filter_upwards [hbd] with ω' hω'
      exact csSup_le ((nonempty_Icc.mpr S.hT.le).image _) fun _ ⟨t, ht, heq⟩ ↦ heq ▸ hω' t ht

/-- The normalized Fr\'echet remainder `‖f (x + h) - f x - L h‖ / ‖h‖` tends to `0` as `h → 0`
in `𝓝[≠] 0`. -/
lemma tendsto_fderiv_rem_div {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → E} {L : X →L[ℝ] E} {x : X}
    (hf : HasFDerivAt f L x) :
    Tendsto (fun h : X ↦ ‖f (x + h) - f x - L h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  have hadd : Tendsto (fun h : X ↦ x + h) (𝓝[≠] (0 : X)) (𝓝 x) := by
    simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := x)).add
      (continuous_id.continuousWithinAt (s := ({(0 : X)}ᶜ)) (x := (0 : X)))
  have hnorm : Tendsto (fun h : X ↦
      ‖‖x + h - x‖⁻¹ * ‖f (x + h) - f x - L (x + h - x)‖‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_apply, norm_zero] using
      ((hasFDerivAt_iff_tendsto.mp hf).comp hadd).norm
  refine hnorm.congr fun h ↦ ?_; simp only [add_sub_cancel_left]
  rw [Real.norm_of_nonneg (by positivity), mul_comm, div_eq_mul_inv]

/-- Uniform-in-`t` Fr\'echet differentiability from a vanishing directional remainder bound
`R h`. -/
lemma hasFDerivAt_uniform_of_bound {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ → E}
    {L : ℝ → C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) →L[ℝ] E}
    {ω : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {R : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → ℝ}
    (hR : Tendsto R (𝓝[≠] (0 : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)))) (𝓝 0))
    (hbd : ∀ h_dir, 0 < ‖h_dir‖ → ‖h_dir‖ < r₀ → ∀ t ∈ Icc 0 S.T,
      ‖f (ω + h_dir) t - f ω t - L t h_dir‖ ≤ R h_dir * ‖h_dir‖) :
    (∀ ε > 0, ∃ δ > 0, ∀ h_dir, ‖h_dir‖ < δ → ∀ t ∈ Icc 0 S.T,
        ‖f (ω + h_dir) t - f ω t - L t h_dir‖ ≤ ε * ‖h_dir‖) ∧
      (∀ t ∈ Icc 0 S.T, HasFDerivAt (fun ω' ↦ f ω' t) (L t) ω) := by
  have hunif : ∀ ε > 0, ∃ δ > 0, ∀ h_dir, ‖h_dir‖ < δ → ∀ t ∈ Icc 0 S.T,
      ‖f (ω + h_dir) t - f ω t - L t h_dir‖ ≤ ε * ‖h_dir‖ := by
    intro ε hε; obtain ⟨δ₁, hδ₁, hmem⟩ := Metric.tendsto_nhdsWithin_nhds.mp hR ε hε
    refine ⟨min r₀ δ₁, lt_min hr₀ hδ₁, fun h_dir hh t ht ↦ ?_⟩
    by_cases h0 : h_dir = 0
    · subst h0; simp
    · have hpos := norm_pos_iff.mpr h0
      have hR_lt : R h_dir < ε := (le_abs_self _).trans_lt
        (by simpa [Real.dist_eq] using (hmem (mem_compl_singleton_iff.mpr h0)
          (by simpa [dist_zero_right] using hh.trans_le (min_le_right _ _))))
      exact (hbd h_dir hpos (hh.trans_le (min_le_left _ _)) t ht).trans
        (mul_le_mul_of_nonneg_right hR_lt.le hpos.le)
  refine ⟨hunif, fun t ht ↦
      hasFDerivAt_iff_tendsto.mpr (Metric.tendsto_nhds_nhds.mpr fun ε hε ↦ ?_)⟩
  obtain ⟨δ, hδ, hball⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun ω' hω' ↦ ?_⟩
  by_cases h0 : ω' = ω
  · subst h0; simpa using hε
  · have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
    have hest := hball (ω' - ω) (dist_eq_norm ω' ω ▸ hω') t ht; rw [add_sub_cancel] at hest
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    calc ‖ω' - ω‖⁻¹ * ‖f ω' t - f ω t - L t (ω' - ω)‖
      _ ≤ ‖ω' - ω‖⁻¹ * (ε / 2 * ‖ω' - ω‖) := mul_le_mul_of_nonneg_left hest (by positivity)
      _ = ε / 2 := by rw [mul_left_comm, inv_mul_cancel₀ hpos.ne', mul_one]
      _ < ε := half_lt_self hε

/-- Integrability of the norm increment `s ↦ ‖F (s, ω', u s) - F (s, ω, u s)‖` on `[0, T]`. -/
lemma integrableOn_norm_diff_of_continuousOn {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B) {E : Type*}
    [NormedAddCommGroup E]
    {F : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) → E}
    (hF : ContinuousOn F (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_meas : Measurable (Set.domRestrict (Icc 0 S.T) u))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) {ω ω'} (hω : ω ∈ S.ΩTilde) (hω' : ω' ∈ S.ΩTilde) :
    IntegrableOn (fun s ↦ ‖F (s, ω', u s) - F (s, ω, u s)‖) (Icc 0 S.T) := by
  have hc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦
      ‖F (q.1, ω', q.2) - F (q.1, ω, q.2)‖) (Icc 0 S.T ×ˢ S.U) :=
    ((continuousOn_slice_Icc_U hF hω').sub (continuousOn_slice_Icc_U hF hω)).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod h.isCompact_U).exists_bound_of_continuousOn hc
  exact integrableOn_domRestrict_of_bound hc hu_meas hu_U fun s hs ↦
    by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM (s, u s) ⟨hs, hu_U s hs⟩

/-- Integrability of the normalized Fr\'echet remainder of `F` along `(s, ω, u s)` on `[0, T]`,
requiring only directional continuity of `∂_ω F(t, ω, u) h_dir`. -/
lemma integrableOn_norm_fderiv_diff_div {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin m) → E}
    (hF_cont : ContinuousOn
      (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
        F p.1 p.2.1 p.2.2) (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
    {ω h_dir}
    (hcont_apply : ContinuousOn
      (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
        fderiv ℝ (fun η ↦ F p.1 η p.2.2) p.2.1 h_dir) (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_meas : Measurable (Set.domRestrict (Icc 0 S.T) u))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U)
    (hω : ω ∈ S.ΩTilde) (hωh : ω + h_dir ∈ S.ΩTilde) :
    IntegrableOn (fun s ↦ ‖F s (ω + h_dir) (u s) - F s ω (u s) -
      fderiv ℝ (fun η ↦ F s η (u s)) ω h_dir‖ / ‖h_dir‖) (Icc 0 S.T) := by
  have hc : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦
      ‖F q.1 (ω + h_dir) q.2 - F q.1 ω q.2 -
        fderiv ℝ (fun η ↦ F q.1 η q.2) ω h_dir‖ / ‖h_dir‖) (Icc 0 S.T ×ˢ S.U) :=
    (((continuousOn_slice_Icc_U hF_cont hωh).sub (continuousOn_slice_Icc_U hF_cont hω)).sub
      (continuousOn_slice_Icc_U hcont_apply hω)).norm.div_const _
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod h.isCompact_U).exists_bound_of_continuousOn hc
  exact integrableOn_domRestrict_of_bound hc hu_meas hu_U fun s hs ↦ by
    simpa [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))] using
      hM (s, u s) ⟨hs, hu_U s hs⟩

/-- Dominated convergence for `ω' ↦ ∫ s in 0..T, ‖F (s, ω', u s) - F (s, ω, u s)‖` as
`ω' → ω`. -/
lemma tendsto_integral_norm_diff_of_continuousOn {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B) {E : Type*}
    [NormedAddCommGroup E]
    {F : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) → E}
    (hF : ContinuousOn F (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_meas : Measurable (Set.domRestrict (Icc 0 S.T) u))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U) {ω} (hω : ω ∈ S.ΩTilde) :
    Tendsto (fun ω' ↦ ∫ s in (0 : ℝ)..S.T, ‖F (s, ω', u s) - F (s, ω, u s)‖)
      (𝓝[S.ΩTilde] ω) (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ_sub, C, _, hbound⟩ := exists_ball_bound_on_Icc_U h hF hω
  have hmem : Metric.ball ω δ ∈ 𝓝[S.ΩTilde] ω :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ω hδ_pos)
  conv_rhs => rw [show (0 : ℝ) = ∫ _ in (0 : ℝ)..S.T, (0 : ℝ) by simp]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * C)
    (Eventually.mono hmem fun ω' hω' ↦ (integrableOn_norm_diff_of_continuousOn h hF hu_meas hu_U
      hω (hδ_sub hω')).aestronglyMeasurable.mono_set (uIoc_of_le S.hT.le ▸ Ioc_subset_Icc_self))
    (Eventually.mono hmem fun ω' hω' ↦ Eventually.of_forall fun s hs ↦ by
      have hs_I := Ioc_subset_Icc_self (uIoc_of_le S.hT.le ▸ hs); rw [norm_norm]
      linarith [norm_sub_le (F (s, ω', u s)) (F (s, ω, u s)),
        hbound s hs_I ω' hω' (u s) (hu_U s hs_I),
        hbound s hs_I ω (Metric.mem_ball_self hδ_pos) (u s) (hu_U s hs_I)])
    intervalIntegrable_const (Eventually.of_forall fun s hs ↦ by
      have hs_I := Ioc_subset_Icc_self (uIoc_of_le S.hT.le ▸ hs)
      have hct : ContinuousWithinAt (fun ω' ↦ F (s, ω', u s)) S.ΩTilde ω :=
        (hF.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
          fun ω' hω' ↦ ⟨hs_I, hω', hu_U s hs_I⟩) ω hω
      simpa only [sub_self, norm_zero] using
        (hct.tendsto.sub (tendsto_const_nhds (x := F (s, ω, u s)))).norm)

/-- Dominated convergence for the integrated normalized Fr\'echet remainder of `F` in `ω`,
requiring only directional continuity and a local uniform operator-norm bound near `ω`. -/
lemma tendsto_norm_fderiv_diff_div {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin m) → E}
    (hdiff : ∀ t ∈ Icc 0 S.T, ∀ ω' ∈ S.ΩTilde, ∀ v ∈ S.U,
      DifferentiableAt ℝ (fun η ↦ F t η v) ω')
    (hcont_apply : ∀ h_dir, ContinuousOn
      (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
        fderiv ℝ (fun η ↦ F p.1 η p.2.2) p.2.1 h_dir) (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U))
    {ω} (hω : ω ∈ S.ΩTilde)
    (hball : ∃ δ > 0, Metric.ball ω δ ⊆ S.ΩTilde ∧
      ∃ C ≥ 0, ∀ t ∈ Icc 0 S.T, ∀ ω' ∈ Metric.ball ω δ, ∀ v ∈ S.U,
        ‖fderiv ℝ (fun η ↦ F t η v) ω'‖ ≤ C)
    {u : ℝ → EuclideanSpace ℝ (Fin m)} (hu_meas : Measurable (Set.domRestrict (Icc 0 S.T) u))
    (hu_U : ∀ t ∈ Icc 0 S.T, u t ∈ S.U)
    (hF_cont : ContinuousOn
      (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) ↦
        F p.1 p.2.1 p.2.2) (Icc 0 S.T ×ˢ S.ΩTilde ×ˢ S.U)) :
    Tendsto (fun h_dir : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
        ∫ s in (0 : ℝ)..S.T, ‖F s (ω + h_dir) (u s) - F s ω (u s) -
          fderiv ℝ (fun η ↦ F s η (u s)) ω h_dir‖ / ‖h_dir‖)
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ_sub, C, _, hbound⟩ := hball
  have hmem : Metric.ball (0 : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) δ ∩ {0}ᶜ ∈
      𝓝[≠] (0 : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d))) := by
    rw [inter_comm]; exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hδ_pos)
  conv_rhs => rw [show (0 : ℝ) = ∫ _ in (0 : ℝ)..S.T, (0 : ℝ) by simp]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * C)
    (Eventually.mono hmem fun h_dir hh ↦ by
      have hωh : ω + h_dir ∈ S.ΩTilde := hδ_sub
        (by simpa [Metric.mem_ball, dist_eq_norm, dist_zero_right] using hh.1)
      exact (integrableOn_norm_fderiv_diff_div h hF_cont (hcont_apply h_dir) hu_meas hu_U hω
        hωh).aestronglyMeasurable.mono_set (uIoc_of_le S.hT.le ▸ Ioc_subset_Icc_self))
    (Eventually.mono hmem fun h_dir hh ↦ Eventually.of_forall fun s hs ↦ by
      have hs_I := Ioc_subset_Icc_self (uIoc_of_le S.hT.le ▸ hs)
      have hh_b : ω + h_dir ∈ Metric.ball ω δ := by
        simpa [Metric.mem_ball, dist_eq_norm, dist_zero_right] using hh.1
      let g := fun η ↦ F s η (u s) - fderiv ℝ (fun η' ↦ F s η' (u s)) ω η
      have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := g)
        (f' := fun η ↦ fderiv ℝ (fun η' ↦ F s η' (u s)) η - fderiv ℝ (fun η' ↦ F s η' (u s)) ω)
        (C := 2 * C)
        (fun η hη ↦ ((hdiff s hs_I η (hδ_sub hη) (u s) (hu_U s hs_I)).hasFDerivAt.sub
          (fderiv ℝ (fun η' ↦ F s η' (u s)) ω).hasFDerivAt).hasFDerivWithinAt)
        (fun η hη ↦ (norm_sub_le _ _).trans (by
          have hb₁ := hbound s hs_I η hη (u s) (hu_U s hs_I)
          have hb₂ := hbound s hs_I ω (Metric.mem_ball_self hδ_pos) (u s) (hu_U s hs_I)
          linarith))
        (convex_ball ω δ) (Metric.mem_ball_self hδ_pos) hh_b
      have hgsub : g (ω + h_dir) - g ω = F s (ω + h_dir) (u s) - F s ω (u s) -
          fderiv ℝ (fun η ↦ F s η (u s)) ω h_dir := by simp only [g, map_add]; abel
      rw [hgsub, add_sub_cancel_left] at hmv
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
        div_le_iff₀ (norm_pos_iff.mpr hh.2)]
      exact hmv)
    intervalIntegrable_const (Eventually.of_forall fun s hs ↦ by
      have hs_I := Ioc_subset_Icc_self (uIoc_of_le S.hT.le ▸ hs)
      exact tendsto_fderiv_rem_div (f := fun η ↦ F s η (u s))
        (L := fderiv ℝ (fun η ↦ F s η (u s)) ω)
        (hdiff s hs_I ω hω (u s) (hu_U s hs_I)).hasFDerivAt)

/-- Joint continuity of `(t, ω) ↦ (evalTargetAt S t).comp (fderiv ℝ S.FTarget ω)` on
`[0, T] × S.ΩTilde`, obtained from compactness of the target image `S.ΩOut`. -/
lemma continuousOn_evalTargetAt_comp_fderiv_F {n m d d' : ℕ} {S : SSMProblem n m d d'}
    {M_out M_A M_B : ℝ} (h : SSMRepairedAssumption S M_out M_A M_B) :
    ContinuousOn (fun p : ℝ × C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d)) ↦
      (evalTargetAt S p.1).comp (fderiv ℝ S.FTarget p.2)) (Icc 0 S.T ×ˢ S.ΩTilde) := by
  classical
  rintro ⟨t₀, ω₀⟩ ⟨ht₀, hω₀⟩; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hη : 0 < ε / 6 := by linarith
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp h.isOpen_tilde ω₀ hω₀
  have hfd : HasFDerivAt S.FTarget (fderiv ℝ S.FTarget ω₀) ω₀ :=
    ((h.contDiff_F.differentiableOn one_ne_zero ω₀ hω₀).differentiableAt
      (h.isOpen_tilde.mem_nhds hω₀)).hasFDerivAt
  obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
    Metric.tendsto_nhds_nhds.mp (hasFDerivAt_iff_tendsto.mp hfd) (ε / 6) hη
  let r := min (r₁ / 2) (r₂ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
  let L := fderiv ℝ S.FTarget ω₀
  have hK_comp : IsCompact ((fun g : C(Icc (0 : ℝ) S.T, EuclideanSpace ℝ (Fin d')) ↦
      r⁻¹ • (g - S.FTarget ω₀)) '' S.ΩOut) :=
    h.isCompact_out.image ((continuous_id.sub continuous_const).const_smul r⁻¹)
  obtain ⟨F_set, hF_fin, hF_cov⟩ :=
    Metric.totallyBounded_iff.mp hK_comp.totallyBounded (ε / 6) hη
  have hF_ne : F_set.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty.mp hemp] at hF_cov
    simpa using hF_cov ⟨S.FTarget ω₀, S.hF_maps hω₀, rfl⟩
  let F_fin := hF_fin.toFinset
  have huc : ∀ g : ↥F_fin, ∃ δ_g > 0, ∀ t s : ↥(Icc (0 : ℝ) S.T),
      dist t s < δ_g → ‖g.1 t - g.1 s‖ < ε / 6 := fun g ↦ by
    obtain ⟨δ_g, hδ_g_pos, hδ_g⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_univ.uniformContinuousOn_of_continuous g.1.continuous.continuousOn) (ε / 6) hη
    exact ⟨δ_g, hδ_g_pos, fun t s hts ↦ by simpa [dist_eq_norm] using hδ_g t trivial s trivial hts⟩
  choose δ_g hδ_g_pos hδ_g using huc
  let δ_t :=
    F_fin.attach.inf' (Finset.attach_nonempty_iff.mpr (by simpa [F_fin] using hF_ne)) δ_g
  have hδ_t_pos : 0 < δ_t := (Finset.lt_inf'_iff _).mpr fun g _ ↦ hδ_g_pos g
  obtain ⟨δ_ω, hδ_ω_pos, hδ_ω⟩ := Metric.continuousAt_iff.mp
    (((h.contDiff_F.continuousOn_fderiv_of_isOpen h.isOpen_tilde le_rfl) ω₀ hω₀).continuousAt
      (h.isOpen_tilde.mem_nhds hω₀)) (ε / 6) hη
  refine ⟨min δ_t δ_ω, lt_min hδ_t_pos hδ_ω_pos, fun ⟨t, ω⟩ ⟨ht, hω⟩ hdist ↦ ?_⟩
  have h1 : ‖(evalTargetAt S t).comp (fderiv ℝ S.FTarget ω - L)‖ < ε / 6 :=
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_evalTargetAt_le S t))).trans_lt
      (by simpa [dist_eq_norm] using hδ_ω ((le_max_right (dist t t₀) (dist ω ω₀)).trans_lt
        (hdist.trans_le (min_le_right _ _))))
  have h2 : ‖(evalTargetAt S t - evalTargetAt S t₀).comp L‖ ≤ 5 * (ε / 6) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    by_cases hv0 : ‖v‖ = 0
    · rw [norm_eq_zero.mp hv0]; simp
    have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    let w := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ = 1 := norm_smul_inv_norm (norm_eq_zero.not.mp hv0)
    let h_vec := r • w
    have hh_norm : ‖h_vec‖ = r := by
      rw [norm_smul, hw_norm, mul_one, Real.norm_of_nonneg hr_pos.le]
    have hω_in : ω₀ + h_vec ∈ S.ΩTilde := hr₁_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hh_norm]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos)
    have hfd_est : ‖L w - r⁻¹ • (S.FTarget (ω₀ + h_vec) - S.FTarget ω₀)‖ ≤ ε / 6 := by
      have hh := hr₂ (show dist (ω₀ + h_vec) ω₀ < r₂ by
        rw [dist_eq_norm, add_sub_cancel_left, hh_norm]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂_pos))
      rw [dist_zero_right, add_sub_cancel_left, hh_norm,
        Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr_pos, mul_comm] at hh
      have hscale : L w - r⁻¹ • (S.FTarget (ω₀ + h_vec) - S.FTarget ω₀) =
          -(r⁻¹ • (S.FTarget (ω₀ + h_vec) - S.FTarget ω₀ - L h_vec)) := by
        simp only [h_vec, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
        abel
      rw [hscale, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_le_iff₀ hr_pos]; linarith
    obtain ⟨g, hg_mem, hg_ball⟩ :=
      mem_iUnion₂.mp (hF_cov ⟨S.FTarget (ω₀ + h_vec), S.hF_maps hω_in, rfl⟩)
    have hg_fin : g ∈ F_fin := hF_fin.mem_toFinset.mpr hg_mem
    have hg_dist : ‖r⁻¹ • (S.FTarget (ω₀ + h_vec) - S.FTarget ω₀) - g‖ < ε / 6 := by
      simpa [dist_eq_norm] using hg_ball
    have hLw_g : ‖L w - g‖ < 2 * (ε / 6) := (norm_sub_le_norm_sub_add_norm_sub _
      (r⁻¹ • (S.FTarget (ω₀ + h_vec) - S.FTarget ω₀)) _).trans_lt (by linarith)
    have hg_diff : ‖g ⟨t, ht⟩ - g ⟨t₀, ht₀⟩‖ < ε / 6 := hδ_g ⟨g, hg_fin⟩ ⟨t, ht⟩ ⟨t₀, ht₀⟩
      (((le_max_left (dist t t₀) (dist ω ω₀)).trans_lt
        (hdist.trans_le (min_le_left _ _))).trans_le
        (Finset.inf'_le δ_g (Finset.mem_attach F_fin ⟨g, hg_fin⟩)))
    have hLw_diff : ‖(evalTargetAt S t - evalTargetAt S t₀) (L w)‖ < 5 * (ε / 6) := by
      rw [sub_apply, evalTargetAt_of_mem S ht, evalTargetAt_of_mem S ht₀]
      have h1' : ‖L w ⟨t, ht⟩ - g ⟨t, ht⟩‖ ≤ ‖L w - g‖ := by
        simpa only [ContinuousMap.sub_apply] using ContinuousMap.norm_coe_le_norm (L w - g) ⟨t, ht⟩
      have h2' : ‖g ⟨t₀, ht₀⟩ - L w ⟨t₀, ht₀⟩‖ ≤ ‖L w - g‖ := by
        rw [norm_sub_rev]; simpa only [ContinuousMap.sub_apply] using
          ContinuousMap.norm_coe_le_norm (L w - g) ⟨t₀, ht₀⟩
      change ‖L w ⟨t, ht⟩ - L w ⟨t₀, ht₀⟩‖ < 5 * (ε / 6)
      linarith [norm_sub_le_norm_sub_add_norm_sub (L w ⟨t, ht⟩) (g ⟨t, ht⟩) (L w ⟨t₀, ht₀⟩),
        norm_sub_le_norm_sub_add_norm_sub (g ⟨t, ht⟩) (g ⟨t₀, ht₀⟩) (L w ⟨t₀, ht₀⟩)]
    conv_lhs => rw [ContinuousLinearMap.comp_apply, show v = ‖v‖ • w by
      simp [w, smul_smul, mul_inv_cancel₀ hv_pos.ne'], map_smul, map_smul, norm_smul,
      Real.norm_of_nonneg (norm_nonneg v), mul_comm]
    exact mul_le_mul_of_nonneg_right hLw_diff.le (norm_nonneg v)
  rw [dist_eq_norm]
  calc ‖(evalTargetAt S t).comp (fderiv ℝ S.FTarget ω) - (evalTargetAt S t₀).comp L‖
    _ = ‖(evalTargetAt S t).comp (fderiv ℝ S.FTarget ω - L) +
          (evalTargetAt S t - evalTargetAt S t₀).comp L‖ := by congr 1; ext v; simp
    _ ≤ ‖(evalTargetAt S t).comp (fderiv ℝ S.FTarget ω - L)‖ +
        ‖(evalTargetAt S t - evalTargetAt S t₀).comp L‖ := norm_add_le _ _
    _ < ε / 6 + 5 * (ε / 6) := add_lt_add_of_lt_of_le h1 h2
    _ = ε := by ring

end VarHelpers

end Papers.arxiv_2603_13587
