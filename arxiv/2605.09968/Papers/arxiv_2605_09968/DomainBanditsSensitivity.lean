module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debashis Guha, "Consolidation-Expansion
   Operator Mechanics:A Unified Framework for Adaptive Learning", arXiv:2605.09968 (v2),
   https://arxiv.org/abs/2605.09968v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09968.DomainBanditsCollapse

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Bandit Variance-Subspace Order-Gap Sensitivity

This module formalizes local order-gap sensitivity on the variance subspace `banditVarSubspace A`
at `θ★ = (μ_p, 0)` for both unbounded Gaussian rewards and bounded-support rewards in Section 4.9
("Bandits: Bayesian State with Posterior Contraction and Mean Shrinkage") of Debashis Guha's
preprint *"Consolidation-Expansion Operator Mechanics: A Unified Framework for Adaptive Learning"*
(`arXiv:2605.09968v2`), inside `namespace Papers.arxiv_2605_09968`.

## Main declarations

- `bandit_varSubspace_orderGap_sensitivity_gaussian`: direct local first-moment order-gap
  sensitivity `μ_var * ‖x‖ ≤ ∫ e, orderGap ... ∂banditEventMeasure` on `banditVarSubspace A` around
  `(μ_p, 0)` under Gaussian arm rewards when `∀ a, 0 < p a`, `0 ≤ λ ≤ 1`, `0 < κ`, `σ_r ≠ 0`, and
  `κ * (1 - λ) ≠ λ`.
- `bandit_varSubspace_orderGap_sensitivity_bounded`: local order-gap sensitivity
  `(μ₁ ^ 2 / (2 * C)) * ‖x‖ ≤ ∫ e, orderGap ... ∂μE` on `banditVarSubspace A` around `(μ_p, 0)` for
  any probability measure `μE` with bounded reward support and positive variance-subspace Gramian
  constant `μ₁ > 0`, proved via `second_moment_of_gramian_local` and
  `first_moment_of_second_moment`.

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.9 ("Bandits: Bayesian State with Posterior Contraction and Mean Shrinkage",
    "Variance subspace via the commutator Gramian" and "Order-gap sensitivity"):
    `bandit_varSubspace_orderGap_sensitivity_gaussian`,
    `bandit_varSubspace_orderGap_sensitivity_bounded`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_09968

attribute [local ext] banditState_ext

section BanditVarSensitivity

private lemma norm_banditState_le_add_norm {A : ℕ} (z : BanditState A) :
    ‖z‖ ≤ ‖banditMean z‖ + ‖banditVar z‖ := by
  have hsq : ‖z‖ ^ 2 ≤ (‖banditMean z‖ + ‖banditVar z‖) ^ 2 := by
    rw [banditState_norm_sq]
    nlinarith [norm_nonneg (banditMean z), norm_nonneg (banditVar z)]
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

private lemma integrable_orderGap_banditEventMeasure {A : ℕ}
    {σ_r lam kappa : ℝ} (hσ : σ_r ≠ 0) (hlam1 : lam ≤ 1) (hkap : 0 < kappa)
    (μ_p : EuclideanSpace ℝ (Fin A)) {p μ_arm : Fin A → ℝ}
    (hp0 : ∀ a, 0 < p a) (hpsum : ∑ a : Fin A, p a = 1)
    {x : BanditState A} (hx_mem : x ∈ banditVarSubspace A)
    (hxb_le : ∀ a, |banditVar x a| ≤ σ_r ^ 2 / 2) :
    Integrable (fun e : Fin A × ℝ ↦
      orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 + x) e)
      (banditEventMeasure p μ_arm σ_r) := by
  have hσ2 : 0 < σ_r ^ 2 := sq_pos_of_ne_zero hσ
  have hmeas_ogap : StronglyMeasurable
      (fun e : Fin A × ℝ ↦ orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 +
        x) e) := by
    refine (measurable_from_prod_countable_right fun a ↦
      Continuous.measurable ?_).stronglyMeasurable
    rw [show (fun r : ℝ ↦ orderGap (banditQ lam kappa μ_p) (banditP σ_r)
        (banditStateMk μ_p 0 + x) (a, r)) =
        fun r ↦ ‖banditQ lam kappa μ_p (banditP σ_r (a, r) (banditStateMk μ_p 0 + x)) -
          banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x))‖ by
        ext r; exact orderGap_eq_norm _ _ _ _]
    have hcontP : ∀ (θ' : BanditState A), Continuous (fun r : ℝ ↦ banditP σ_r (a, r) θ') := by
      intro θ'
      have hfn_eq : (fun r : ℝ ↦ banditP σ_r (a, r) θ') =
          (banditCoordEquiv A).symm ∘ fun r : ℝ ↦
            ((fun b : Fin A ↦ banditMean (banditP σ_r (a, r) θ') b),
             (fun b : Fin A ↦ banditVar (banditP σ_r (a, r) θ') b)) := by
        ext r b <;> simp
      rw [hfn_eq]
      refine (banditCoordEquiv A).symm.continuous.comp (Continuous.prodMk ?_ ?_)
      · refine continuous_pi fun b ↦ ?_
        by_cases hba : b = a
        · subst hba
          simp only [banditMean_banditP_apply, ↓reduceIte]
          exact (continuous_const.add (continuous_id.mul continuous_const)).div_const _
        · simp only [banditMean_banditP_apply, hba, ↓reduceIte]; exact continuous_const
      · refine continuous_pi fun b ↦ ?_
        simp only [banditVar_banditP_apply]
        exact continuous_const
    exact ((LipschitzWith.of_dist_le_mul (K := ⟨banditContractionRate lam kappa,
        banditContractionRate_nonneg hlam1⟩)
      (fun θ₁ θ₂ ↦ by rw [dist_eq_norm,
        dist_eq_norm]; exact norm_banditQ_sub_le hlam1 hkap.le μ_p θ₁ θ₂)).continuous.comp
      (hcontP _)).sub (hcontP _) |>.norm
  refine integrable_banditEventMeasure μ_arm σ_r (fun a ↦ (hp0 a).le) hpsum
    hmeas_ogap.aestronglyMeasurable fun a ↦ ?_
  have : IsProbabilityMeasure (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  have h1 : Integrable (fun r : ℝ ↦ r) (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hdom_arm : Integrable (fun r : ℝ ↦
      |r - μ_p a| * (|banditVar x a| * ((1 - lam) / (banditVar x a + σ_r ^ 2) +
        (1 + kappa)⁻¹ / ((1 + kappa)⁻¹ * banditVar x a + σ_r ^ 2))) +
      |-(kappa * (banditVar x a) ^ 2 * σ_r ^ 2 /
        ((1 + kappa) * (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2)))|)
      (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
    ((h1.sub (integrable_const _)).norm.mul_const _).add (integrable_const _)
  refine hdom_arm.mono'
    (hmeas_ogap.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r ↦ ?_)
  have hxa_le : |banditVar x a| ≤ σ_r ^ 2 / 2 := hxb_le a
  have hd1_pos : 0 < banditVar x a + σ_r ^ 2 := by linarith [(abs_le.mp hxa_le).1]
  have hd2_pos : 0 < banditVar x a + (1 + kappa) * σ_r ^ 2 := by
    nlinarith [(abs_le.mp hxa_le).1, hkap, hσ2]
  have hd_q : 0 < (1 + kappa)⁻¹ * banditVar x a + σ_r ^ 2 := by
    have : (1 + kappa) * ((1 + kappa)⁻¹ * banditVar x a + σ_r ^ 2) =
        banditVar x a + (1 + kappa) * σ_r ^ 2 := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]
    nlinarith
  set gapVec : BanditState A :=
    banditQ lam kappa μ_p (banditP σ_r (a, r) (banditStateMk μ_p 0 + x)) -
      banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x))
  have hcoord : banditMean gapVec a =
        (r - μ_p a) * banditVar x a *
          (((kappa * (1 - lam) - lam) * σ_r ^ 2 - lam * banditVar x a) /
            ((banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2))) ∧
      banditVar gapVec a =
        -(kappa * (banditVar x a) ^ 2 * σ_r ^ 2 /
          ((1 + kappa) * (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2))) :=
    bandit_orderGap_var_coords (lam := lam) μ_p a r hx_mem (by linarith) hd1_pos.ne' hd2_pos.ne'
  have hother : ∀ b : Fin A, b ≠ a → banditMean gapVec b = 0 ∧ banditVar gapVec b = 0 :=
    fun b hba ↦
      bandit_orderGap_var_coords_other (σ_r := σ_r) (lam := lam) (kappa := kappa) μ_p a b hba r
        hx_mem
  have hdiff_μ : ‖banditMean gapVec‖ ≤
      |r - μ_p a| * (|banditVar x a| * ((1 - lam) / (banditVar x a + σ_r ^ 2) +
        (1 + kappa)⁻¹ / ((1 + kappa)⁻¹ * banditVar x a + σ_r ^ 2))) := by
    have hsq : ‖banditMean gapVec‖ ^ 2 = (banditMean gapVec a) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
      · rw [Real.norm_eq_abs, sq_abs]
      · intro b _ hba; rw [(hother b hba).1]; simp
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs, hcoord.1]
    have heq_id : (r - μ_p a) * banditVar x a *
        (((kappa * (1 - lam) - lam) * σ_r ^ 2 - lam * banditVar x a) /
          ((banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2))) =
        (r - μ_p a) * banditVar x a *
          ((1 - lam) / (banditVar x a + σ_r ^ 2) -
            (1 + kappa)⁻¹ / ((1 + kappa)⁻¹ * banditVar x a + σ_r ^ 2)) := by
      field_simp (disch := grind)
      ring
    rw [heq_id, abs_mul, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_nonneg _)
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (div_nonneg (by linarith) hd1_pos.le),
      abs_of_nonneg (div_nonneg (inv_nonneg.mpr (by linarith)) hd_q.le)])
  have hdiff_v : ‖banditVar gapVec‖ =
      |-(kappa * (banditVar x a) ^ 2 * σ_r ^ 2 /
        ((1 + kappa) * (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2)))| := by
    have hsq : ‖banditVar gapVec‖ ^ 2 = (banditVar gapVec a) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
      · rw [Real.norm_eq_abs, sq_abs]
      · intro b _ hba; rw [(hother b hba).2]; simp
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs, hcoord.2]
  rw [orderGap_eq_norm, norm_norm]
  exact (norm_banditState_le_add_norm gapVec).trans (add_le_add hdiff_μ hdiff_v.le)

/-- **Variance-subspace local order-gap sensitivity (Gaussian rewards)**: at `θ★ = (μ_p, 0)`,
under exploration coverage `∀ a, 0 < p a`, `0 ≤ λ ≤ 1`, `0 < κ`, `σ_r ≠ 0`, and
`κ (1 - λ) ≠ λ`, the expected order-gap over `banditEventMeasure p μ_arm σ_r` is locally bounded
below by `μ_var * ‖x‖` on `banditVarSubspace A`. -/
theorem bandit_varSubspace_orderGap_sensitivity_gaussian {A : ℕ} [NeZero A]
    {σ_r lam kappa : ℝ} (hσ : σ_r ≠ 0) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hkap : 0 < kappa)
    (hnondeg : kappa * (1 - lam) ≠ lam) (μ_p : EuclideanSpace ℝ (Fin A))
    {p μ_arm : Fin A → ℝ} (hp0 : ∀ a, 0 < p a) (hpsum : ∑ a : Fin A, p a = 1) :
    ∃ r₀ > 0, ∃ μ_var > 0, ∀ x ∈ banditVarSubspace A, ‖x‖ ≤ r₀ →
      μ_var * ‖x‖ ≤
        ∫ e, orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 + x) e
          ∂banditEventMeasure p μ_arm σ_r := by
  have hσ2 : 0 < σ_r ^ 2 := sq_pos_of_ne_zero hσ
  have hgap_pos : 0 < |kappa * (1 - lam) - lam| := abs_pos.mpr (sub_ne_zero.mpr hnondeg)
  let r₀ : ℝ := min (σ_r ^ 2 / 2)
    (|kappa * (1 - lam) - lam| * σ_r ^ 2 / (2 * (lam + 1)))
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  let c₀ : ℝ := |kappa * (1 - lam) - lam| / (3 * (3 / 2 + kappa) * σ_r ^ 2)
  have hc₀ : 0 < c₀ := by positivity
  let m_min : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun a ↦ p a * ∫ r, |r - μ_p a| ∂gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩)
  have hm_pos : 0 < m_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦
      mul_pos (hp0 a) (gaussianReal_abs_sub_integral_pos hσ)
  refine ⟨r₀, hr₀, c₀ * m_min, mul_pos hc₀ hm_pos, fun x hx_mem hx_norm ↦ ?_⟩
  have hxb_bound : ∀ a : Fin A, |banditVar x a| ≤ r₀ := fun a ↦ by
    have h1 : |banditVar x a| ≤ ‖banditVar x‖ :=
      (PiLp.norm_apply_le (banditVar x) a).trans_eq' (Real.norm_eq_abs _)
    have h2 : ‖banditVar x‖ ≤ ‖x‖ := by
      have := banditState_norm_sq x
      nlinarith [sq_nonneg ‖banditMean x‖, norm_nonneg (banditVar x), norm_nonneg x]
    exact (h1.trans h2).trans hx_norm
  have hpt : ∀ e : Fin A × ℝ,
      c₀ * |e.2 - μ_p e.1| * |banditVar x e.1| ≤
        orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 + x) e := by
    rintro ⟨a, r⟩
    have hxa_le : |banditVar x a| ≤ σ_r ^ 2 / 2 := (hxb_bound a).trans (min_le_left _ _)
    have hxa_le2 : |banditVar x a| ≤ |kappa * (1 - lam) - lam| * σ_r ^ 2 / (2 * (lam + 1)) :=
      (hxb_bound a).trans (min_le_right _ _)
    have hd1_pos : 0 < banditVar x a + σ_r ^ 2 := by linarith [(abs_le.mp hxa_le).1]
    have hd1_le : banditVar x a + σ_r ^ 2 ≤ (3 / 2) * σ_r ^ 2 := by
      linarith [(abs_le.mp hxa_le).2]
    have hd2_pos : 0 < banditVar x a + (1 + kappa) * σ_r ^ 2 := by
      nlinarith [(abs_le.mp hxa_le).1, hkap, hσ2]
    have hd2_le : banditVar x a + (1 + kappa) * σ_r ^ 2 ≤ (3 / 2 + kappa) * σ_r ^ 2 := by
      nlinarith [(abs_le.mp hxa_le).2]
    have hnum_ge : |kappa * (1 - lam) - lam| * σ_r ^ 2 / 2 ≤
        |(kappa * (1 - lam) - lam) * σ_r ^ 2 - lam * banditVar x a| := by
      have hlam_abs : |lam * banditVar x a| ≤ |kappa * (1 - lam) - lam| * σ_r ^ 2 / 2 := by
        rw [abs_mul, abs_of_nonneg hlam0]
        calc
          lam * |banditVar x a| ≤ (lam + 1) * |banditVar x a| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ ≤ (lam + 1) * (|kappa * (1 - lam) - lam| * σ_r ^ 2 / (2 * (lam + 1))) :=
              mul_le_mul_of_nonneg_left hxa_le2 (by linarith)
          _ = |kappa * (1 - lam) - lam| * σ_r ^ 2 / 2 := by
              field_simp [(by linarith : lam + 1 ≠ 0)]
      have htri := abs_sub_abs_le_abs_sub ((kappa * (1 - lam) -
        lam) * σ_r ^ 2) (lam * banditVar x a)
      rw [abs_mul, abs_of_pos hσ2] at htri
      linarith
    have hden_le : (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2) ≤
        ((3 / 2) * σ_r ^ 2) * ((3 / 2 + kappa) * σ_r ^ 2) :=
      mul_le_mul hd1_le hd2_le hd2_pos.le (by positivity)
    have hfrac_ge : c₀ ≤
        |(kappa * (1 - lam) - lam) * σ_r ^ 2 - lam * banditVar x a| /
          ((banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2)) := by
      have hden_pos : 0 < (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2) :=
        mul_pos hd1_pos hd2_pos
      calc
        c₀ = (|kappa * (1 - lam) - lam| * σ_r ^ 2 / 2) /
              (((3 / 2) * σ_r ^ 2) * ((3 / 2 + kappa) * σ_r ^ 2)) := by
            dsimp only [c₀]; field_simp [hσ2.ne']
        _ ≤ |(kappa * (1 - lam) - lam) * σ_r ^ 2 - lam * banditVar x a| /
              ((banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2)) := by
            refine div_le_div₀ (by positivity) hnum_ge hden_pos hden_le
    have hcoord := (bandit_orderGap_var_coords (lam := lam) μ_p a r hx_mem
      (by linarith) hd1_pos.ne' hd2_pos.ne').1
    have hnorm_coord : |banditMean (banditQ lam kappa μ_p (banditP σ_r (a, r)
          (banditStateMk μ_p 0 + x)) -
        banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x))) a| ≤
        orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 + x) (a, r) := by
      rw [orderGap_eq_norm]
      have h1 : |banditMean (banditQ lam kappa μ_p (banditP σ_r (a, r) (banditStateMk μ_p 0 + x)) -
          banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x))) a| ≤
          ‖banditMean (banditQ lam kappa μ_p (banditP σ_r (a, r) (banditStateMk μ_p 0 + x)) -
          banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x)))‖ :=
        (PiLp.norm_apply_le _ a).trans_eq' (Real.norm_eq_abs _)
      have h2 : ‖banditMean (banditQ lam kappa μ_p (banditP σ_r (a, r) (banditStateMk μ_p 0 + x)) -
          banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x)))‖ ≤
          ‖banditQ lam kappa μ_p (banditP σ_r (a, r) (banditStateMk μ_p 0 + x)) -
          banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x))‖ := by
        have := banditState_norm_sq (banditQ lam kappa μ_p (banditP σ_r (a, r)
          (banditStateMk μ_p 0 + x)) - banditP σ_r (a, r) (banditQ lam kappa μ_p
          (banditStateMk μ_p 0 + x)))
        nlinarith [sq_nonneg ‖banditVar (banditQ lam kappa μ_p (banditP σ_r (a, r)
          (banditStateMk μ_p 0 + x)) - banditP σ_r (a, r) (banditQ lam kappa μ_p
          (banditStateMk μ_p 0 + x)))‖,
          norm_nonneg (banditMean (banditQ lam kappa μ_p (banditP σ_r (a, r)
          (banditStateMk μ_p 0 + x)) - banditP σ_r (a, r) (banditQ lam kappa μ_p
          (banditStateMk μ_p 0 + x)))),
          norm_nonneg (banditQ lam kappa μ_p (banditP σ_r (a, r) (banditStateMk μ_p 0 + x)) -
          banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x)))]
      exact h1.trans h2
    refine le_trans ?_ hnorm_coord
    rw [hcoord, abs_mul, abs_mul, abs_div,
      abs_of_pos (mul_pos hd1_pos hd2_pos)]
    calc
      c₀ * |r - μ_p a| * |banditVar x a|
        = |r - μ_p a| * |banditVar x a| * c₀ := by ring
      _ ≤ |r - μ_p a| * |banditVar x a| *
            (|(kappa * (1 - lam) - lam) * σ_r ^ 2 - lam * banditVar x a| /
              ((banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2))) :=
          mul_le_mul_of_nonneg_left hfrac_ge (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hmeas_lb : StronglyMeasurable
      (fun e : Fin A × ℝ ↦ c₀ * |e.2 - μ_p e.1| * |banditVar x e.1|) :=
    (measurable_from_prod_countable_right fun a ↦ by
      dsimp only
      exact ((continuous_const.mul
        (continuous_id.sub continuous_const).abs).mul_const _).measurable)
    |>.stronglyMeasurable
  have hint_lb_arm : ∀ a : Fin A,
      Integrable (fun r : ℝ ↦ c₀ * |r - μ_p a| * |banditVar x a|)
        (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) := by
    intro a
    have : IsProbabilityMeasure (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
      instIsProbabilityMeasureGaussianReal _ _
    have h1 : Integrable (fun r : ℝ ↦ r) (gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) :=
      memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
    have heq : (fun r : ℝ ↦ c₀ * |r - μ_p a| * |banditVar x a|) =
        fun r ↦ (c₀ * |banditVar x a|) * ‖r - μ_p a‖ := by
      ext r; rw [Real.norm_eq_abs]; ring
    rw [heq]
    exact (h1.sub (integrable_const _)).norm.const_mul _
  have hint_lb := integrable_banditEventMeasure μ_arm σ_r (fun a ↦ (hp0 a).le) hpsum
    hmeas_lb.aestronglyMeasurable hint_lb_arm
  have hint_ogap := integrable_orderGap_banditEventMeasure (μ_arm := μ_arm) hσ hlam1 hkap μ_p
    hp0 hpsum hx_mem fun a ↦ (hxb_bound a).trans (min_le_left _ _)
  have hmono := integral_mono hint_lb hint_ogap hpt
  rw [integral_banditEventMeasure μ_arm σ_r (fun a ↦ (hp0 a).le) hpsum hint_lb] at hmono
  have hsum_lb : c₀ * m_min * ‖x‖ ≤
      ∑ a : Fin A, p a • ∫ r, c₀ * |r - μ_p a| * |banditVar x a|
        ∂gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩ := by
    have hnorm_l1 : ‖x‖ ≤ ∑ a : Fin A, |banditVar x a| := by
      have hsq : ‖x‖ ^ 2 ≤ (∑ a : Fin A, |banditVar x a|) ^ 2 := by
        rw [norm_sq_eq_var_of_mem_banditVarSubspace hx_mem]
        simpa [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (f :=
          fun a : Fin A ↦ |banditVar x a|)
          (s := Finset.univ) fun _ _ ↦ abs_nonneg _
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦
        abs_nonneg _)] at hs
    calc
      c₀ * m_min * ‖x‖ ≤ c₀ * m_min * ∑ a : Fin A, |banditVar x a| :=
          mul_le_mul_of_nonneg_left hnorm_l1 (mul_nonneg hc₀.le hm_pos.le)
      _ = ∑ a : Fin A, c₀ * m_min * |banditVar x a| := by rw [Finset.mul_sum]
      _ ≤ ∑ a : Fin A, p a • ∫ r, c₀ * |r - μ_p a| * |banditVar x a|
            ∂gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩ := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hfn : (fun r : ℝ ↦ c₀ * |r - μ_p a| * |banditVar x a|) =
              fun r ↦ (c₀ * |banditVar x a|) * |r - μ_p a| := by ext r; ring
          rw [smul_eq_mul, hfn, integral_const_mul]
          have hm_le := Finset.inf'_le (s := Finset.univ)
            (fun b ↦ p b * ∫ r, |r - μ_p b| ∂gaussianReal (μ_arm b) ⟨σ_r ^ 2, sq_nonneg σ_r⟩)
            (Finset.mem_univ a)
          calc
            c₀ * m_min * |banditVar x a|
              ≤ c₀ * (p a * ∫ r, |r - μ_p a| ∂gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) *
                  |banditVar x a| :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le hc₀.le) (abs_nonneg _)
            _ = p a * (c₀ * |banditVar x a| *
                  ∫ r, |r - μ_p a| ∂gaussianReal (μ_arm a) ⟨σ_r ^ 2, sq_nonneg σ_r⟩) := by ring
  exact hsum_lb.trans hmono

/-- Pointwise quadratic Taylor remainder between `orderGap` and the linearized commutator norm on
`banditVarSubspace A` at `(μ_p, 0)` when `‖x‖ ≤ σ_r ^ 2 / 2` and `|r| ≤ Rmax`. -/
private lemma bandit_orderGap_taylor_remainder_varSubspace {A : ℕ}
    {σ_r lam kappa Rmax : ℝ} (hσ : σ_r ≠ 0) (hlam0 : 0 ≤ lam) (hkap : 0 < kappa)
    (hRmax : 0 ≤ Rmax) (μ_p : EuclideanSpace ℝ (Fin A))
    {a : Fin A} {r : ℝ} (hr : |r| ≤ Rmax) {x : BanditState A}
    (hx : x ∈ banditVarSubspace A) (hxr : ‖x‖ ≤ σ_r ^ 2 / 2) :
    |orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 + x) (a, r) -
        ‖commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) (banditStateMk μ_p 0))
          (fderiv ℝ (banditP σ_r (a, r)) (banditStateMk μ_p 0)) x‖| ≤
      ((Rmax + ‖μ_p‖) * ((lam * (1 + kappa) + |kappa * (1 - lam) - lam| * (5 / 2 + kappa)) /
          ((1 + kappa) * (1 / 4) * σ_r ^ 4)) +
        kappa * σ_r ^ 2 / ((1 + kappa) * (1 / 4) * σ_r ^ 4)) * ‖x‖ ^ 2 := by
  have hσ2 : 0 < σ_r ^ 2 := sq_pos_of_ne_zero hσ
  have hden_a : banditVar (banditStateMk μ_p 0) a + σ_r ^ 2 ≠ 0 := by
    rw [banditVar_banditStateMk]; simpa using hσ2.ne'
  have hD0 : 0 ≤ Rmax + ‖μ_p‖ := add_nonneg hRmax (norm_nonneg _)
  have hxa_abs : |banditVar x a| ≤ σ_r ^ 2 / 2 := by
    have h1 : |banditVar x a| ≤ ‖banditVar x‖ :=
      (PiLp.norm_apply_le (banditVar x) a).trans_eq' (Real.norm_eq_abs _)
    have h2 : ‖banditVar x‖ ≤ ‖x‖ := by
      have := banditState_norm_sq x
      nlinarith [sq_nonneg ‖banditMean x‖, norm_nonneg (banditVar x), norm_nonneg x]
    exact (h1.trans h2).trans hxr
  have hxa_sq : (banditVar x a) ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 : |banditVar x a| ≤ ‖banditVar x‖ :=
      (PiLp.norm_apply_le (banditVar x) a).trans_eq' (Real.norm_eq_abs _)
    have h2 : ‖banditVar x‖ ≤ ‖x‖ := by
      have := banditState_norm_sq x
      nlinarith [sq_nonneg ‖banditMean x‖, norm_nonneg (banditVar x), norm_nonneg x]
    simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (banditVar x a), norm_nonneg x])
      (h1.trans h2)
  have hd1_lb : σ_r ^ 2 / 2 ≤ banditVar x a + σ_r ^ 2 := by linarith [(abs_le.mp hxa_abs).1]
  have hd1_pos : 0 < banditVar x a + σ_r ^ 2 := by linarith
  have hd2_pos : 0 < banditVar x a + (1 + kappa) * σ_r ^ 2 := by nlinarith [(abs_le.mp hxa_abs).1]
  have hden_lb : (1 / 4) * σ_r ^ 4 ≤
      (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2) := by
    have h2' : σ_r ^ 2 / 2 ≤ banditVar x a + (1 + kappa) * σ_r ^ 2 := by
      nlinarith [(abs_le.mp hxa_abs).1]
    calc
      (1 / 4) * σ_r ^ 4 = (σ_r ^ 2 / 2) * (σ_r ^ 2 / 2) := by ring
      _ ≤ (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2) :=
          mul_le_mul hd1_lb h2' (by positivity) hd1_pos.le
  have hrm : |r - μ_p a| ≤ Rmax + ‖μ_p‖ := by
    have hμa : |μ_p a| ≤ ‖μ_p‖ := (PiLp.norm_apply_le μ_p a).trans_eq' (Real.norm_eq_abs _)
    exact (abs_sub r (μ_p a)).trans (add_le_add hr hμa)
  set gapVec : BanditState A :=
    banditQ lam kappa μ_p (banditP σ_r (a, r) (banditStateMk μ_p 0 + x)) -
      banditP σ_r (a, r) (banditQ lam kappa μ_p (banditStateMk μ_p 0 + x))
  set commVec : BanditState A :=
    commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) (banditStateMk μ_p 0))
      (fderiv ℝ (banditP σ_r (a, r)) (banditStateMk μ_p 0)) x
  set diffVec : BanditState A := gapVec - commVec
  have hcoord : banditMean gapVec a =
        (r - μ_p a) * banditVar x a *
          (((kappa * (1 - lam) - lam) * σ_r ^ 2 - lam * banditVar x a) /
            ((banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2))) ∧
      banditVar gapVec a =
        -(kappa * (banditVar x a) ^ 2 * σ_r ^ 2 /
          ((1 + kappa) * (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2))) :=
    bandit_orderGap_var_coords (lam := lam) μ_p a r hx (by linarith) hd1_pos.ne' hd2_pos.ne'
  have hother : ∀ b : Fin A, b ≠ a → banditMean gapVec b = 0 ∧ banditVar gapVec b = 0 :=
    fun b hba ↦
      bandit_orderGap_var_coords_other (σ_r := σ_r) (lam := lam) (kappa := kappa) μ_p a b hba r hx
  have hcomm_eq : commVec = banditStateMk (WithLp.toLp 2 fun b ↦
      if b = a then banditCommutatorCoeff σ_r lam kappa (banditStateMk μ_p 0) a r * banditVar x a
      else 0) 0 :=
    commutatorJacobian_bandit σ_r lam kappa μ_p a r hden_a (by linarith) x
  set K_μ : ℝ := (Rmax + ‖μ_p‖) *
    ((lam * (1 + kappa) + |kappa * (1 - lam) - lam| * (5 / 2 + kappa)) /
      ((1 + kappa) * (1 / 4) * σ_r ^ 4))
  set K_v : ℝ := kappa * σ_r ^ 2 / ((1 + kappa) * (1 / 4) * σ_r ^ 4)
  have hR₀0 : 0 ≤ K_μ + K_v := by positivity
  have hdiff_μ_a : |banditMean diffVec a| ≤ K_μ * ‖x‖ ^ 2 := by
    have hdiff_eq : banditMean diffVec a = (r - μ_p a) * (banditVar x a) ^ 2 *
        (-((lam * (1 + kappa) * σ_r ^ 2 +
            (kappa * (1 - lam) - lam) * ((2 + kappa) * σ_r ^ 2 + banditVar x a))) /
          ((1 + kappa) * σ_r ^ 2 * (banditVar x a + σ_r ^ 2) *
            (banditVar x a + (1 + kappa) * σ_r ^ 2))) := by
      have hd : banditMean diffVec a = banditMean gapVec a - banditMean commVec a := by
        rw [show diffVec = gapVec - commVec from rfl, banditMean_sub, PiLp.sub_apply]
      have hc_a : banditMean commVec a =
          banditCommutatorCoeff σ_r lam kappa (banditStateMk μ_p 0) a r * banditVar x a := by
        rw [hcomm_eq, banditMean_banditStateMk]
        change (if a = a then _ else 0) = _
        simp
      rw [hd, hcoord.1, hc_a, banditCommutatorCoeff_def, banditMean_banditStateMk,
        banditVar_banditStateMk, PiLp.zero_apply, zero_add]
      field_simp (disch := grind)
      ring
    have hbrack : |lam * (1 + kappa) * σ_r ^ 2 +
          (kappa * (1 - lam) - lam) * ((2 + kappa) * σ_r ^ 2 + banditVar x a)| ≤
        (lam * (1 + kappa) + |kappa * (1 - lam) - lam| * (5 / 2 + kappa)) * σ_r ^ 2 := by
      have h1 : |lam * (1 + kappa) * σ_r ^ 2| = lam * (1 + kappa) * σ_r ^ 2 :=
        abs_of_nonneg (by positivity)
      have h2 : |(2 + kappa) * σ_r ^ 2 + banditVar x a| ≤ (5 / 2 + kappa) * σ_r ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_pos (mul_pos (by linarith) hσ2)]
        linarith
      calc
        |lam * (1 + kappa) * σ_r ^ 2 +
            (kappa * (1 - lam) - lam) * ((2 + kappa) * σ_r ^ 2 + banditVar x a)|
          ≤ |lam * (1 + kappa) * σ_r ^ 2| +
              |kappa * (1 - lam) - lam| * |(2 + kappa) * σ_r ^ 2 + banditVar x a| :=
              (abs_add_le _ _).trans_eq (by rw [abs_mul (kappa * (1 - lam) - lam) _])
        _ ≤ lam * (1 + kappa) * σ_r ^ 2 +
              |kappa * (1 - lam) - lam| * ((5 / 2 + kappa) * σ_r ^ 2) := by
              rw [h1]; gcongr
        _ = (lam * (1 + kappa) + |kappa * (1 - lam) - lam| * (5 / 2 + kappa)) * σ_r ^ 2 := by
              ring
    have hden_full_pos : 0 < (1 + kappa) * σ_r ^ 2 * (banditVar x a + σ_r ^ 2) *
        (banditVar x a + (1 + kappa) * σ_r ^ 2) := by positivity
    have hden_full_lb : (1 + kappa) * (1 / 4) * σ_r ^ 4 * σ_r ^ 2 ≤
        (1 + kappa) * σ_r ^ 2 * (banditVar x a + σ_r ^ 2) *
          (banditVar x a + (1 + kappa) * σ_r ^ 2) := by
      calc
        (1 + kappa) * (1 / 4) * σ_r ^ 4 * σ_r ^ 2
          = (1 + kappa) * σ_r ^ 2 * ((1 / 4) * σ_r ^ 4) := by ring
        _ ≤ (1 + kappa) * σ_r ^ 2 *
              ((banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2)) :=
            mul_le_mul_of_nonneg_left hden_lb (by positivity)
        _ = (1 + kappa) * σ_r ^ 2 * (banditVar x a + σ_r ^ 2) *
              (banditVar x a + (1 + kappa) * σ_r ^ 2) := by ring
    have hfrac_le : |-((lam * (1 + kappa) * σ_r ^ 2 +
          (kappa * (1 - lam) - lam) * ((2 + kappa) * σ_r ^ 2 + banditVar x a))) /
        ((1 + kappa) * σ_r ^ 2 * (banditVar x a + σ_r ^ 2) *
          (banditVar x a + (1 + kappa) * σ_r ^ 2))| ≤
        (lam * (1 + kappa) + |kappa * (1 - lam) - lam| * (5 / 2 + kappa)) /
          ((1 + kappa) * (1 / 4) * σ_r ^ 4) := by
      rw [abs_div, abs_neg, abs_of_pos hden_full_pos]
      calc
        |lam * (1 + kappa) * σ_r ^ 2 +
            (kappa * (1 - lam) - lam) * ((2 + kappa) * σ_r ^ 2 + banditVar x a)| /
            ((1 + kappa) * σ_r ^ 2 * (banditVar x a + σ_r ^ 2) *
              (banditVar x a + (1 + kappa) * σ_r ^ 2))
          ≤ ((lam * (1 + kappa) + |kappa * (1 - lam) - lam| * (5 / 2 + kappa)) * σ_r ^ 2) /
              ((1 + kappa) * (1 / 4) * σ_r ^ 4 * σ_r ^ 2) :=
            div_le_div₀ (by positivity) hbrack (by positivity) hden_full_lb
        _ = (lam * (1 + kappa) + |kappa * (1 - lam) - lam| * (5 / 2 + kappa)) /
              ((1 + kappa) * (1 / 4) * σ_r ^ 4) := by
            field_simp [hσ2.ne']
    rw [hdiff_eq, abs_mul, abs_mul]
    calc
      |r - μ_p a| * |(banditVar x a) ^ 2| *
          |-((lam * (1 + kappa) * σ_r ^ 2 +
              (kappa * (1 - lam) - lam) * ((2 + kappa) * σ_r ^ 2 + banditVar x a))) /
            ((1 + kappa) * σ_r ^ 2 * (banditVar x a + σ_r ^ 2) *
              (banditVar x a + (1 + kappa) * σ_r ^ 2))|
        ≤ (Rmax + ‖μ_p‖) * ‖x‖ ^ 2 *
            ((lam * (1 + kappa) + |kappa * (1 - lam) - lam| * (5 / 2 + kappa)) /
              ((1 + kappa) * (1 / 4) * σ_r ^ 4)) := by
            refine mul_le_mul (mul_le_mul hrm ?_ (abs_nonneg _) hD0) hfrac_le (abs_nonneg _)
              (mul_nonneg hD0 (sq_nonneg _))
            simpa [abs_pow, sq_abs] using hxa_sq
      _ = K_μ * ‖x‖ ^ 2 := by ring
  have hdiff_v_a : |banditVar diffVec a| ≤ K_v * ‖x‖ ^ 2 := by
    have hveq : banditVar diffVec a = -(kappa * (banditVar x a) ^ 2 * σ_r ^ 2 /
        ((1 + kappa) * (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2))) := by
      rw [show diffVec = gapVec - commVec from rfl, banditVar_sub, PiLp.sub_apply, hcoord.2,
        hcomm_eq, banditVar_banditStateMk, PiLp.zero_apply, sub_zero]
    have hnum_v_nn : 0 ≤ kappa * (banditVar x a) ^ 2 * σ_r ^ 2 := by positivity
    have hden_v_pos :
        0 < (1 + kappa) * (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2) :=
      mul_pos (mul_pos (by linarith) hd1_pos) hd2_pos
    rw [hveq, abs_neg, abs_div, abs_of_nonneg hnum_v_nn, abs_of_pos hden_v_pos]
    have hden_v_lb : (1 + kappa) * (1 / 4) * σ_r ^ 4 ≤
        (1 + kappa) * (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2) := by
      calc
        (1 + kappa) * (1 / 4) * σ_r ^ 4
          = (1 + kappa) * ((1 / 4) * σ_r ^ 4) := by ring
        _ ≤ (1 + kappa) * ((banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2)) :=
            mul_le_mul_of_nonneg_left hden_lb (by positivity)
        _ = (1 + kappa) * (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 +
          kappa) * σ_r ^ 2) := by
            ring
    calc
      kappa * (banditVar x a) ^ 2 * σ_r ^ 2 /
          ((1 + kappa) * (banditVar x a + σ_r ^ 2) * (banditVar x a + (1 + kappa) * σ_r ^ 2))
        ≤ (kappa * ‖x‖ ^ 2 * σ_r ^ 2) / ((1 + kappa) * (1 / 4) * σ_r ^ 4) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxa_sq hkap.le) hσ2.le)
            (by positivity) hden_v_lb
      _ = K_v * ‖x‖ ^ 2 := by ring
  have hdiff_other : ∀ b : Fin A, b ≠ a →
      banditMean diffVec b = 0 ∧ banditVar diffVec b = 0 := by
    intro b hba
    refine ⟨?_, ?_⟩
    · rw [show diffVec = gapVec - commVec from rfl, banditMean_sub, PiLp.sub_apply,
        (hother b hba).1, hcomm_eq, banditMean_banditStateMk]
      change (0 : ℝ) - (if b = a then _ else 0) = 0
      simp [hba]
    · rw [show diffVec = gapVec - commVec from rfl, banditVar_sub, PiLp.sub_apply,
        (hother b hba).2, hcomm_eq, banditVar_banditStateMk, PiLp.zero_apply, sub_self]
  have hdiff_norm : ‖diffVec‖ ≤ (K_μ + K_v) * ‖x‖ ^ 2 := by
    have hμ_norm : ‖banditMean diffVec‖ ≤ K_μ * ‖x‖ ^ 2 := by
      have hsq : ‖banditMean diffVec‖ ^ 2 = (banditMean diffVec a) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
        · rw [Real.norm_eq_abs, sq_abs]
        · intro b _ hba; simp [(hdiff_other b hba).1]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
      exact hdiff_μ_a
    have hv_norm : ‖banditVar diffVec‖ ≤ K_v * ‖x‖ ^ 2 := by
      have hsq : ‖banditVar diffVec‖ ^ 2 = (banditVar diffVec a) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
        · rw [Real.norm_eq_abs, sq_abs]
        · intro b _ hba; simp [(hdiff_other b hba).2]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
      exact hdiff_v_a
    calc
      ‖diffVec‖ ≤ ‖banditMean diffVec‖ + ‖banditVar diffVec‖ :=
        norm_banditState_le_add_norm diffVec
      _ ≤ K_μ * ‖x‖ ^ 2 + K_v * ‖x‖ ^ 2 := add_le_add hμ_norm hv_norm
      _ = (K_μ + K_v) * ‖x‖ ^ 2 := by ring
  rw [orderGap_eq_norm]
  exact (abs_norm_sub_norm_le gapVec commVec).trans hdiff_norm

/-- **Variance-subspace local order-gap sensitivity (bounded rewards)**: when `μE` is a probability
measure over `Fin A × ℝ` with a.e. bounded reward support `|r| ≤ Rmax` (`0 ≤ Rmax`) and
variance-subspace Gramian lower bound `μ₁ > 0` at `θ★ = (μ_p, 0)` (`σ_r ≠ 0`, `0 ≤ λ`, `0 < κ`),
`second_moment_of_gramian_local` and `first_moment_of_second_moment` yield local first-moment
sensitivity `(μ₁ ^ 2 / (2 * C)) * ‖x‖` on `banditVarSubspace A`. -/
theorem bandit_varSubspace_orderGap_sensitivity_bounded {A : ℕ}
    (μE : Measure (Fin A × ℝ)) [IsProbabilityMeasure μE]
    {σ_r lam kappa μ₁ Rmax : ℝ} (hσ : σ_r ≠ 0) (hlam0 : 0 ≤ lam)
    (hkap : 0 < kappa) (hμ₁ : 0 < μ₁) (hRmax : 0 ≤ Rmax)
    (μ_p : EuclideanSpace ℝ (Fin A))
    (hsupp : ∀ᵐ e ∂μE, |e.2| ≤ Rmax)
    (h_gram : ∀ x ∈ banditVarSubspace A,
      μ₁ ^ 2 * ‖x‖ ^ 2 ≤
        ∫ e, ‖commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) (banditStateMk μ_p 0))
          (fderiv ℝ (banditP σ_r e) (banditStateMk μ_p 0)) x‖ ^ 2 ∂μE)
    (h_meas : ∀ x ∈ banditVarSubspace A, ‖x‖ ≤ σ_r ^ 2 / 2 →
      AEStronglyMeasurable (fun e ↦
        orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 + x) e) μE) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ banditVarSubspace A, ‖x‖ ≤ r →
      (μ₁ ^ 2 / (2 * C)) * ‖x‖ ≤
        ∫ e, orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 + x) e ∂μE := by
  have hσ2 : 0 < σ_r ^ 2 := sq_pos_of_ne_zero hσ
  have hden_a : ∀ a : Fin A, banditVar (banditStateMk μ_p 0) a + σ_r ^ 2 ≠ 0 := fun a ↦ by
    rw [banditVar_banditStateMk]; simpa using hσ2.ne'
  let r₀ : ℝ := σ_r ^ 2 / 2
  have hr₀ : 0 < r₀ := by positivity
  let comm : Fin A × ℝ → BanditState A → BanditState A := fun e x ↦
    commutatorJacobian (fderiv ℝ (banditQ lam kappa μ_p) (banditStateMk μ_p 0))
      (fderiv ℝ (banditP σ_r e) (banditStateMk μ_p 0)) x
  let D : ℝ := Rmax + ‖μ_p‖
  let K_μ : ℝ := D * ((lam * (1 + kappa) + |kappa * (1 - lam) - lam| * (5 / 2 + kappa)) /
    ((1 + kappa) * (1 / 4) * σ_r ^ 4))
  let K_v : ℝ := kappa * σ_r ^ 2 / ((1 + kappa) * (1 / 4) * σ_r ^ 4)
  let R₀ : ℝ := K_μ + K_v
  have hR₀0 : 0 ≤ R₀ := by
    have : 0 ≤ D := add_nonneg hRmax (norm_nonneg _)
    dsimp only [R₀, K_μ, K_v]; positivity
  let B_comm : ℝ := (σ_r ^ 2 * D / σ_r ^ 4) * (|kappa * (1 - lam) - lam| / (1 + kappa))
  have hB0 : 0 ≤ B_comm := by
    have : 0 ≤ D := add_nonneg hRmax (norm_nonneg _)
    dsimp only [B_comm]; positivity
  let C : ℝ := max 1 (B_comm + R₀ * r₀)
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hcomm_bound : ∀ x : BanditState A, ∀ e : Fin A × ℝ, |e.2| ≤ Rmax →
      ‖comm e x‖ ≤ B_comm * ‖x‖ := by
    intro x ⟨a, r⟩ hr
    dsimp only [comm]
    rw [commutatorJacobian_bandit σ_r lam kappa μ_p a r (hden_a a) (by linarith) x]
    have hsq : ‖banditStateMk (WithLp.toLp 2 fun b ↦
        if b = a then banditCommutatorCoeff σ_r lam kappa (banditStateMk μ_p 0) a r *
          banditVar x a else 0) 0‖ ^ 2 =
        (banditCommutatorCoeff σ_r lam kappa (banditStateMk μ_p 0) a r * banditVar x a) ^ 2 := by
      rw [banditState_norm_sq, banditMean_banditStateMk, banditVar_banditStateMk, norm_zero,
        zero_pow two_ne_zero, add_zero, EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
      · simp [Real.norm_eq_abs, mul_pow, sq_abs]
      · intro b _ hba; simp [hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hrm : |r - μ_p a| ≤ D := by
      have hμa : |μ_p a| ≤ ‖μ_p‖ := (PiLp.norm_apply_le μ_p a).trans_eq' (Real.norm_eq_abs _)
      exact (abs_sub r (μ_p a)).trans (add_le_add hr hμa)
    have hxa : |banditVar x a| ≤ ‖x‖ := abs_banditVar_le_norm x a
    have habs : |banditCommutatorCoeff σ_r lam kappa (banditStateMk μ_p 0) a r * banditVar x a| ≤
        B_comm * ‖x‖ := by
      rw [abs_mul, banditCommutatorCoeff_def, abs_mul, abs_div, abs_div,
        banditMean_banditStateMk, banditVar_banditStateMk]
      simp only [PiLp.zero_apply, zero_add, abs_of_pos (pow_pos hσ2 2),
        abs_of_pos (by linarith : 0 < 1 + kappa), abs_mul, abs_of_pos hσ2]
      rw [show (σ_r ^ 2) ^ 2 = σ_r ^ 4 by ring]
      refine mul_le_mul ?_ hxa (abs_nonneg _) hB0
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrm hσ2.le) (by positivity)
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
    exact habs
  have hcomm_int : ∀ x ∈ banditVarSubspace A, Integrable (fun e ↦ ‖comm e x‖ ^ 2) μE := by
    intro x _
    have hmeas : AEStronglyMeasurable (fun e ↦ ‖comm e x‖ ^ 2) μE := by
      have hcomm_eq : (fun e : Fin A × ℝ ↦ ‖comm e x‖ ^ 2) =
          fun e ↦ (banditCommutatorCoeff σ_r lam kappa (banditStateMk μ_p 0) e.1 e.2 *
            banditVar x e.1) ^ 2 := by
        ext ⟨a, r⟩
        dsimp only [comm]
        rw [commutatorJacobian_bandit σ_r lam kappa μ_p a r (hden_a a) (by linarith) x,
          banditState_norm_sq, banditMean_banditStateMk, banditVar_banditStateMk, norm_zero,
          zero_pow two_ne_zero, add_zero, EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
        · simp [Real.norm_eq_abs, mul_pow, sq_abs]
        · intro b _ hba; simp [hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hcomm_eq]
      exact (measurable_from_prod_countable_right (fun a ↦ Continuous.measurable <| by
        dsimp only
        simp only [banditCommutatorCoeff_def]
        exact (((continuous_const.mul (continuous_id.sub continuous_const)).div_const _).mul_const
          _ |>.mul continuous_const).pow 2)).stronglyMeasurable.aestronglyMeasurable
    refine Integrable.of_bound hmeas ((B_comm * ‖x‖) ^ 2) (hsupp.mono fun e he ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [norm_nonneg (comm e x), mul_nonneg hB0 (norm_nonneg x)])
      (hcomm_bound x e he)
  have h_rem : ∀ x ∈ banditVarSubspace A, ‖x‖ ≤ r₀ → ∀ᵐ e ∂μE,
      |orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 + x) e - ‖comm e x‖| ≤
        R₀ * ‖x‖ ^ 2 :=
    fun x hx hxr ↦ hsupp.mono fun ⟨_, _⟩ hr ↦
      bandit_orderGap_taylor_remainder_varSubspace hσ hlam0 hkap hRmax μ_p hr hx hxr
  obtain ⟨r₁, hr₁, hsm⟩ := second_moment_of_gramian_local μE (banditQ lam kappa μ_p) (banditP σ_r)
    (banditStateMk μ_p 0) comm (banditVarSubspace A) hμ₁ hr₀ h_gram hcomm_int h_meas
    (integrable_const (R₀ ^ 2)) h_rem
  let r : ℝ := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  have h_ub : ∀ x ∈ banditVarSubspace A, ‖x‖ ≤ r → ∀ᵐ e ∂μE,
      orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 + x) e ≤ C * ‖x‖ := by
    intro x hx hxr
    have hxr₀ : ‖x‖ ≤ r₀ := hxr.trans (min_le_left _ _)
    filter_upwards [h_rem x hx hxr₀, hsupp] with e he_rem he_supp
    have he_abs := (abs_le.mp he_rem).2
    have hc_le : ‖comm e x‖ ≤ B_comm * ‖x‖ := hcomm_bound x e he_supp
    have hrx : R₀ * ‖x‖ ^ 2 ≤ (R₀ * r₀) * ‖x‖ := by
      calc
        R₀ * ‖x‖ ^ 2 = (R₀ * ‖x‖) * ‖x‖ := by ring
        _ ≤ (R₀ * r₀) * ‖x‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxr₀ hR₀0) (norm_nonneg _)
    calc
      orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 + x) e
        ≤ ‖comm e x‖ + R₀ * ‖x‖ ^ 2 := by linarith
      _ ≤ B_comm * ‖x‖ + (R₀ * r₀) * ‖x‖ := add_le_add hc_le hrx
      _ = (B_comm + R₀ * r₀) * ‖x‖ := by ring
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have h_sm' : ∀ x ∈ banditVarSubspace A, ‖x‖ ≤ r →
      (μ₁ ^ 2 / 2) * ‖x‖ ^ 2 ≤
        ∫ e, orderGap (banditQ lam kappa μ_p) (banditP σ_r) (banditStateMk μ_p 0 + x) e ^ 2 ∂μE :=
    fun x hx hxr ↦ hsm x hx (hxr.trans (min_le_right _ _))
  exact ⟨r, hr, C, hC, first_moment_of_second_moment μE (banditQ lam kappa μ_p) (banditP σ_r)
    (banditStateMk μ_p 0) (banditVarSubspace A) hC h_sm' h_ub⟩

end BanditVarSensitivity

end Papers.arxiv_2605_09968
