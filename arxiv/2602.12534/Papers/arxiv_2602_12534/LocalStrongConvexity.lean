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

public import Papers.arxiv_2602_12534.PerturbedNLL

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Local Strong Convexity of the Perturbed Negative Log-Likelihood

Pointwise Hessian lower bound (`lem:strongConvexity`), local strong convexity of
$\widetilde{\mathcal{L}}_S$ over $B = \overline{B}(\hat{w}, 6 \Lambda / (\rho^2 \alpha))$
(repaired `cor:strongConvexity`), and the 1D sharpness counterexample to the $\Lambda^4$ exponent
from *Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`).

## Main declarations

- `Papers.«arxiv-2602.12534».hessianPerturbedNLL_lower_bound` (`lem:strongConvexity`)
- `Papers.«arxiv-2602.12534».strongConvexOn_perturbedNLL_closedBall` (`cor:strongConvexity`)
- `Papers.«arxiv-2602.12534».alpha_Icc_neg_one_one_bounds`
- `Papers.«arxiv-2602.12534».variance_id_truncatedNormalMeasure_Icc_le`
- `Papers.«arxiv-2602.12534».counterexample_strongConvexity_lambda_pow_four`

## Formalization notes

- `cor:strongConvexity` (`eq:epsRequirement`, `eq:strongConvexityConstant`): substituting the ball
  radius $6 \Lambda / (\rho^2 \alpha)$ into `lem:strongConvexity` gives $\Lambda^2$ rather than
  $\Lambda^4$ in the exponent; see `counterexample_strongConvexity_lambda_pow_four`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

/-! ### Section 1: Hessian lower bound and local strong convexity -/

section HessianAndStrongConvexity

private lemma integral_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt ((∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ) := by
  refine Real.le_sqrt_of_sq_le ?_
  set A := ∫ ω, f ω ^ 2 ∂μ; set B := ∫ ω, g ω ^ 2 ∂μ; set C := ∫ ω, f ω * g ω ∂μ
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    have h2 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2) μ := hf2.const_mul (t ^ 2)
    have h3 : Integrable (fun ω ↦ 2 * t * (f ω * g ω)) μ := hfg.const_mul (2 * t)
    have h23 : Integrable (fun ω ↦ t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) μ := h2.sub h3
    have hnn : 0 ≤ ∫ ω, ((t ^ 2 * f ω ^ 2 - 2 * t * (f ω * g ω)) + g ω ^ 2) ∂μ :=
      integral_nonneg fun ω ↦ by change (0 : ℝ) ≤ _; nlinarith [sq_nonneg (t * f ω - g ω)]
    rwa [integral_add h23 hg2, integral_sub h2 h3, integral_const_mul, integral_const_mul] at hnn
  have hA_nn : 0 ≤ A := integral_nonneg fun ω ↦ show (0 : ℝ) ≤ f ω ^ 2 from sq_nonneg _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · by_cases hC0 : C = 0
    · rw [← hA0, zero_mul, hC0]; norm_num
    · have hq := hquad ((B + 1) / (2 * C))
      rw [← hA0, mul_zero, zero_sub, show 2 * ((B + 1) / (2 * C)) * C = B + 1 by
        field_simp [hC0]] at hq; linarith
  · have hq := hquad (C / A)
    rw [show (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A by
      field_simp [hA_pos.ne']; ring] at hq; linarith [(div_le_iff₀ hA_pos).mp (sub_nonneg.mp hq)]

private lemma holder_five_integral_le_weight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p w : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hw : ∀ ω, 0 ≤ w ω) (hpw : Integrable (fun ω ↦ p ω * w ω) μ)
    (hp5w : Integrable (fun ω ↦ p ω ^ 5 * w ω) μ) (hw_int : Integrable w μ) :
    (∫ ω, p ω * w ω ∂μ) ^ 5 ≤ (∫ ω, p ω ^ 5 * w ω ∂μ) * (∫ ω, w ω ∂μ) ^ 4 := by
  set I := ∫ ω, p ω * w ω ∂μ; set A := ∫ ω, p ω ^ 5 * w ω ∂μ; set B := ∫ ω, w ω ∂μ
  have hI : 0 ≤ I := integral_nonneg fun ω ↦ mul_nonneg (hp ω) (hw ω)
  have hA : 0 ≤ A := integral_nonneg fun ω ↦ mul_nonneg (pow_nonneg (hp ω) 5) (hw ω)
  have hB : 0 ≤ B := integral_nonneg hw
  rcases eq_or_lt_of_le hI with hI0 | hI_pos
  · simp [← hI0, mul_nonneg hA (pow_nonneg hB 4)]
  have hbound (s : ℝ) (hs : 0 ≤ s) : 5 * s ^ 4 * I ≤ A + 4 * s ^ 5 * B := by
    have h4 : Integrable (fun ω ↦ 4 * s ^ 5 * w ω) μ := hw_int.const_mul (4 * s ^ 5)
    have hsum : Integrable (fun ω ↦ p ω ^ 5 * w ω + 4 * s ^ 5 * w ω) μ := hp5w.add h4
    have hint := integral_mono (hpw.const_mul (5 * s ^ 4)) hsum fun ω ↦ by
      have hpω := hp ω; have hnn := mul_nonneg (sq_nonneg (p ω - s))
        (by positivity : 0 ≤ p ω ^ 3 + 2 * p ω ^ 2 * s + 3 * p ω * s ^ 2 + 4 * s ^ 3)
      dsimp only; nlinarith [hw ω]
    rwa [integral_const_mul, integral_add hp5w h4, integral_const_mul] at hint
  rcases eq_or_lt_of_le hB with hB0 | hB_pos
  · set s := max 1 (A / (5 * I) + 1); have hs := hbound s (by positivity)
    have hs1 : 1 ≤ s := le_max_left 1 _
    have hs4 : s ≤ s ^ 4 := by nlinarith [sq_nonneg s, show s ≤ s ^ 2 by nlinarith [sq_nonneg s]]
    have hle := mul_le_mul_of_nonneg_right (le_max_right 1 (A / (5 * I) + 1))
      (by positivity : 0 ≤ 5 * I)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at hle; rw [← hB0, mul_zero, add_zero] at hs
    nlinarith
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hs := hbound (I / (2 * B)) (by positivity)
    have hpos := mul_pos (pow_pos (by positivity : 0 < I / (2 * B)) 4) hI_pos
    rw [← hA0, zero_add, show 4 * (I / (2 * B)) ^ 5 * B = 2 * (I / (2 * B)) ^ 4 * I by
      field_simp [hB_pos.ne']; ring] at hs; linarith
  set s := (A / B) ^ (1 / 5 : ℝ)
  have hs5 : s ^ 5 = A / B := by
    dsimp [s]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hA_pos hB_pos).le]; norm_num
  have hs := hbound s (Real.rpow_pos_of_pos (div_pos hA_pos hB_pos) _).le
  rw [hs5, show 4 * (A / B) * B = 4 * A by field_simp [hB_pos.ne']] at hs
  have h5 := pow_le_pow_left₀ (by positivity) (by linarith : s ^ 4 * I ≤ A) 5
  rw [mul_pow, ← pow_mul, show 4 * 5 = 5 * 4 by rfl, pow_mul, hs5, div_pow, div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos hB_pos 4)] at h5
  exact le_of_mul_le_mul_left (h5.trans_eq (by ring)) (pow_pos hA_pos 4)

private lemma integrable_mul_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : Measurable f) (hf01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1)
    (hg : Integrable g μ) (hg_nn : ∀ ω, 0 ≤ g ω) : Integrable (fun ω ↦ f ω * g ω) μ :=
  hg.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (hf01 ω).1 (hg_nn ω))]
    exact mul_le_of_le_one_left (hg_nn ω) (hf01 ω).2)

/-- Integrability of `survivalProb x w S ^ k * g x` when `g ≥ 0` is integrable. -/
lemma integrable_survivalProb_pow_mul {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d)} {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Integrable g μ) (hg_nn : ∀ x, 0 ≤ g x) :
    Integrable (fun x ↦ survivalProb x w S ^ k * g x) μ :=
  integrable_mul_of_mem_Icc ((measurable_survivalProb w hS).pow_const k) (fun _ ↦ ⟨pow_nonneg
    (survivalProb_nonneg _ _ _) k, pow_le_one₀ (survivalProb_nonneg _ _ _)
    (survivalProb_le_one _ _ _)⟩) hg hg_nn

private lemma fourth_power_sub_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a - b ≤ c) : a ^ 4 - 4 * a ^ 3 * b ≤ c ^ 4 := by
  by_cases hab : a ≤ b
  · exact (by nlinarith [pow_nonneg ha 3] : a ^ 4 - 4 * a ^ 3 * b ≤ 0).trans (pow_nonneg hc 4)
  · have h4 := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge hab)) h 4
    nlinarith [sq_nonneg b, sq_nonneg (2 * a - b), sq_nonneg a]

private lemma obs_integral_inner_pow_le {d : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ} {α Λ M : ℝ}
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) :
    ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂(obsFeatureMeasure D wStar SStar) ≤ Λ ^ 2 / α ∧
      ∫ x, ⟪x, v⟫_ℝ ^ 4 ∂(obsFeatureMeasure D wStar SStar) ≤ M ^ 4 / α := by
  have hb2 := integral_obsFeatureMeasure_bounds hSStar hmass
    (hmom.2.2.1 v).integrable_sq (fun _ ↦ sq_nonneg _)
  have hb4 := integral_obsFeatureMeasure_bounds hSStar hmass (hmom.integrable_inner_pow_four v)
    (fun _ ↦ by positivity)
  exact ⟨(hb2.2.1.trans (hb2.2.2.trans (mul_le_mul_of_nonneg_left (hmom.2.2.2.2 v hv).1
    (one_div_nonneg.mpr hmass.1.le)))).trans_eq (by ring),
    (hb4.2.1.trans (hb4.2.2.trans (mul_le_mul_of_nonneg_left (hmom.2.2.2.2 v hv).2
      (one_div_nonneg.mpr hmass.1.le)))).trans_eq (by ring)⟩

private lemma integral_exp_neg_mul_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q w : Ω → ℝ} {A B : ℝ} (hw_nn : ∀ ω, 0 ≤ w ω) (hA_pos : 0 < A)
    (hA_eq : ∫ ω, w ω ∂μ = A) (hB_eq : ∫ ω, q ω * w ω ∂μ = B) (hw_int : Integrable w μ)
    (hqw_int : Integrable (fun ω ↦ q ω * w ω) μ)
    (hexp_int : Integrable (fun ω ↦ Real.exp (-q ω) * w ω) μ) :
    A * Real.exp (-B / A) ≤ ∫ ω, Real.exp (-q ω) * w ω ∂μ := by
  set L := -B / A
  have h1 : Integrable (fun ω ↦ (1 - L) * w ω) μ := hw_int.const_mul (1 - L)
  have h1sub : Integrable (fun ω ↦ (1 - L) * w ω - q ω * w ω) μ := h1.sub hqw_int
  have hi := integral_mono (h1sub.const_mul (Real.exp L)) hexp_int fun ω ↦ by
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-q ω - L))
      (mul_nonneg (Real.exp_nonneg L) (hw_nn ω))
    have h3 : Real.exp L * w ω * Real.exp (-q ω - L) = Real.exp (-q ω) * w ω := by
      rw [mul_right_comm, ← Real.exp_add, add_sub_cancel]
    dsimp only; linarith
  rw [integral_const_mul, integral_sub h1 hqw_int, integral_const_mul, hA_eq, hB_eq] at hi
  rwa [show Real.exp L * ((1 - L) * A - B) = A * Real.exp (-B / A) by
    dsimp [L]; field_simp [hA_pos.ne']; ring] at hi
private lemma rpow_one_third_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
private lemma rpow_frac_cubed {x p : ℝ} (hx : 0 ≤ x) {n : ℕ} (hp : p * 3 = n) :
    (x ^ p) ^ 3 = x ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show p * ((3 : ℕ) : ℝ) = n by simpa using hp,
    Real.rpow_natCast]

/-- **Lemma 3.6 (`lem:strongConvexity`)**: Pointwise lower bound on the Hessian quadratic form
$\langle v, \nabla^2 \widetilde{\mathcal{L}}_S(w) v \rangle$ for any unit vector $v$. -/
theorem hessianPerturbedNLL_lower_bound {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {α Λ M ρ ε : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hΛ : 0 < Λ) (hM : 0 < M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hε : 0 < ε)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε)
    (w v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
    (1 / 12 : ℝ) * Real.exp (-4) * (α ^ 5 * ρ ^ 10 / Λ ^ 8) *
        Real.exp (-(10 * M ^ 4 / (ρ ^ 2 * α)) * ‖w - wStar‖ ^ 2) -
      Real.exp (-4) / (4 : ℝ) ^ (1 / 3 : ℝ) *
        (M ^ (4 / 3 : ℝ) * Λ ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) / α ^ (2 / 3 : ℝ)) ≤
      ⟪v, hessianPerturbedNLL D wStar SStar S w v⟫_ℝ := by
  set Dobs := obsFeatureMeasure D wStar SStar; set Z := expectedSurvivalProb D wStar SStar
  have hα := hmass.1; have hZ_pos := hmass.expectedSurvivalProb_pos; have hρ := hcons.1
  have hZ_le1 := expectedSurvivalProb_le_one D wStar hSStar
  set pS := fun x ↦ survivalProb x wStar S; set pSStar := fun x ↦ survivalProb x wStar SStar
  set pSm := fun x ↦ survivalProb x wStar (SStar \ S)
  set pDiff := fun x ↦ survivalProb x wStar (symmDiff SStar S)
  set wx := fun x ↦ Real.exp (-(2 * ⟪w - wStar, x⟫_ℝ ^ 2)) * ⟪x, v⟫_ℝ ^ 2
  have hwx_nn : ∀ x, 0 ≤ wx x := fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
  have hwx_le : ∀ x, wx x ≤ ⟪x, v⟫_ℝ ^ 2 := fun x ↦ mul_le_of_le_one_left (sq_nonneg _)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ⟪w - wStar, x⟫_ℝ]))
  have hint_xv2_D := (hmom.2.2.1 v).integrable_sq
  have hint_xv2_obs := integrable_obsFeatureMeasure hSStar (wStar := wStar) hint_xv2_D
  have hint_wx_D : Integrable wx D := hint_xv2_D.mono' (by fun_prop)
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hwx_nn x)]; exact hwx_le x)
  have hint_wx_obs := integrable_obsFeatureMeasure hSStar (wStar := wStar) hint_wx_D
  have hpSStar_meas := measurable_survivalProb wStar hSStar
  have hpDiff_meas := measurable_survivalProb wStar (hSStar.symmDiff hS)
  have hint_t1_obs := integrable_survivalProb_pow_mul (w := wStar) hSStar 4 hint_wx_obs hwx_nn
  have hint_t2_obs : Integrable (fun x ↦ pSStar x ^ 3 * pSm x * wx x) Dobs :=
    integrable_mul_of_mem_Icc ((hpSStar_meas.pow_const 3).mul (measurable_survivalProb wStar
      (hSStar.diff hS))) (fun _ ↦ ⟨mul_nonneg (pow_nonneg (survivalProb_nonneg _ _ _) 3)
      (survivalProb_nonneg _ _ _), (mul_le_mul (pow_le_one₀ (survivalProb_nonneg _ _ _)
      (survivalProb_le_one _ _ _)) (survivalProb_le_one _ _ _) (survivalProb_nonneg _ _ _)
      zero_le_one).trans_eq (one_mul 1)⟩) hint_wx_obs hwx_nn
  have hint_var_obs : Integrable (fun x ↦
      variance id (truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) * ⟪x, v⟫_ℝ ^ 2) Dobs :=
    ((innerSL ℝ v).integrable_comp ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
      v).integrable_comp (integrable_hessianLocalPerturbedNLL (D := D) hS hSStar hSS hmom
      (wStar := wStar) (w := w)))).congr (ae_of_all _ fun x ↦ by
        dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
        rw [innerSL_apply_apply, hessianLocalPerturbedNLL_apply, inner_smul_right,
          real_inner_comm v x]; ring)
  have hpt_lb : ∀ x, ((1 / 12 : ℝ) * Real.exp (-4)) *
      (pSStar x ^ 4 * wx x - 4 * (pSStar x ^ 3 * pSm x * wx x)) ≤
      variance id (truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) * ⟪x, v⟫_ℝ ^ 2 := fun x ↦ by
    have he2 : Real.exp (-⟪w - wStar, x⟫_ℝ ^ 2 - 2) ^ 2 =
        Real.exp (-4) * Real.exp (-(2 * ⟪w - wStar, x⟫_ℝ ^ 2)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hsq : pS x ^ 4 * (Real.exp (-4) * Real.exp (-(2 * ⟪w - wStar, x⟫_ℝ ^ 2))) ≤
        survivalProb x w S ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) (survivalProb_ge_sq_mul_exp_w x w wStar hS) 2
      rwa [mul_pow, ← pow_mul, show 2 * 2 = 4 by rfl, he2] at h2
    have hsub_p : pSStar x - pSm x ≤ pS x := by
      have hm := (measureReal_mono (fun z hz ↦ by by_cases hzS : z ∈ S <;> simp [hz, hzS] :
        SStar ⊆ S ∪ (SStar \ S)) (measure_ne_top (gaussianReal ⟪wStar, x⟫_ℝ 1) _)).trans
        (measureReal_union_le S (SStar \ S))
      change pSStar x ≤ pS x + pSm x at hm; linarith
    have hm1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (fourth_power_sub_le
      (survivalProb_nonneg _ _ _) (survivalProb_nonneg _ _ _) (survivalProb_nonneg _ _ _) hsub_p)
      (hwx_nn x)) (by positivity : (0 : ℝ) ≤ 1 / 12 * Real.exp (-4))
    have hm2 : (1 / 12 : ℝ) * Real.exp (-4) * (pS x ^ 4 * wx x) ≤
        (survivalProb x w S ^ 2 / 12) * ⟪x, v⟫_ℝ ^ 2 := by
      dsimp [wx]; exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq
        (by norm_num : (0 : ℝ) ≤ 12)) (sq_nonneg ⟪x, v⟫_ℝ)).trans_eq' (by ring)
    have hvar_ge : survivalProb x w S ^ 2 / 12 ≤
        variance id (truncatedNormalMeasure ⟪w, x⟫_ℝ 1 S) := by
      simpa [survivalProb_def] using variance_id_truncatedNormalMeasure_ge ⟪w, x⟫_ℝ hS
    have hm3 := mul_le_mul_of_nonneg_right hvar_ge (sq_nonneg ⟪x, v⟫_ℝ)
    dsimp only [pSStar, pSm, pS] at hm1 hm2 ⊢
    exact (hm1.trans' (le_of_eq (by ring))).trans (hm2.trans hm3)
  have hterm1 : (α ^ 5 * ρ ^ 10 / Λ ^ 8) *
      Real.exp (-(10 * M ^ 4 / (ρ ^ 2 * α)) * ‖w - wStar‖ ^ 2) ≤
      ∫ x, pSStar x ^ 4 * wx x ∂Dobs := by
    have hp_D : ∀ {k}, Integrable (fun x ↦ pSStar x ^ k * wx x) D := fun {k} ↦
      integrable_survivalProb_pow_mul hSStar k hint_wx_D hwx_nn
    have hobs1 : ∫ x, pSStar x ^ 5 * wx x ∂D ≤ ∫ x, pSStar x ^ 4 * wx x ∂Dobs := by
      rw [integral_obsFeatureMeasure_real D wStar hSStar, show (fun x ↦ pSStar x *
        (pSStar x ^ 4 * wx x)) = fun x ↦ pSStar x ^ 5 * wx x from funext fun _ ↦ by ring]
      exact (le_div_iff₀ hZ_pos).mpr (mul_le_of_le_one_right (integral_nonneg fun x ↦
        mul_nonneg (pow_nonneg (survivalProb_nonneg _ _ _) 5) (hwx_nn x)) hZ_le1)
    have hZ_wx : α * ∫ x, wx x ∂Dobs ≤ ∫ x, pSStar x * wx x ∂D := by
      rw [← show Z * ∫ x, wx x ∂Dobs = ∫ x, pSStar x * wx x ∂D by
        rw [integral_obsFeatureMeasure_real D wStar hSStar wx, mul_div_cancel₀ _ hZ_pos.ne']]
      exact mul_le_mul_of_nonneg_right hmass.2.2 (integral_nonneg hwx_nn)
    have hpow5 : (α * ∫ x, wx x ∂Dobs) ^ 5 ≤ (∫ x, pSStar x ^ 5 * wx x ∂D) * Λ ^ 8 :=
      ((pow_le_pow_left₀ (mul_nonneg hα.le (integral_nonneg hwx_nn)) hZ_wx 5).trans
        (holder_five_integral_le_weight (fun x ↦ survivalProb_nonneg _ _ _) hwx_nn
          (by simpa using hp_D (k := 1)) hp_D hint_wx_D)).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg hwx_nn)
          ((integral_mono hint_wx_D hint_xv2_D hwx_le).trans (hmom.2.2.2.2 v hv).1) 4)
          (integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (survivalProb_nonneg _ _ _) 5)
            (hwx_nn x))).trans_eq (by ring))
    set A := ∫ x, ⟪x, v⟫_ℝ ^ 2 ∂Dobs; set B := ∫ x, 2 * ⟪w - wStar, x⟫_ℝ ^ 2 * ⟪x, v⟫_ℝ ^ 2 ∂Dobs
    have hA_ge : ρ ^ 2 ≤ A := by simpa [A, hv, one_pow, mul_one] using hcons.2 v
    have hA_pos : 0 < A := (sq_pos_of_pos hρ).trans_le hA_ge
    have hint_cross_D : Integrable (fun x ↦ ⟪w - wStar, x⟫_ℝ ^ 2 * ⟪x, v⟫_ℝ ^ 2) D :=
      ((hmom.integrable_inner_pow_four (w - wStar)).add
        (hmom.integrable_inner_pow_four v)).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), real_inner_comm]
          have h1 := two_mul_le_add_sq (⟪x, w - wStar⟫_ℝ ^ 2) (⟪x, v⟫_ℝ ^ 2)
          have h2 : 0 ≤ ⟪x, w - wStar⟫_ℝ ^ 2 * ⟪x, v⟫_ℝ ^ 2 := by positivity
          calc ⟪x, w - wStar⟫_ℝ ^ 2 * ⟪x, v⟫_ℝ ^ 2
              ≤ 2 * ⟪x, w - wStar⟫_ℝ ^ 2 * ⟪x, v⟫_ℝ ^ 2 :=
                (le_mul_of_one_le_left h2 one_le_two).trans_eq (mul_assoc _ _ _).symm
            _ ≤ (⟪x, w - wStar⟫_ℝ ^ 2) ^ 2 + (⟪x, v⟫_ℝ ^ 2) ^ 2 := h1
            _ = ((fun x ↦ ⟪x, w - wStar⟫_ℝ ^ 4) + (fun x ↦ ⟪x, v⟫_ℝ ^ 4)) x := by
                  dsimp only [Pi.add_apply]; ring)
    have hjensen := integral_exp_neg_mul_ge (q := fun x ↦ 2 * ⟪w - wStar, x⟫_ℝ ^ 2)
      (w := fun x ↦ ⟪x, v⟫_ℝ ^ 2) (fun _ ↦ sq_nonneg _) hA_pos rfl rfl hint_xv2_obs
      (((integrable_obsFeatureMeasure hSStar hint_cross_D).const_mul 2).congr
        (ae_of_all _ fun x ↦ by ring)) hint_wx_obs
    have hcs_D : ∫ x, ⟪w - wStar, x⟫_ℝ ^ 2 * ⟪x, v⟫_ℝ ^ 2 ∂D ≤ M ^ 4 * ‖w - wStar‖ ^ 2 := by
      have hcs := integral_mul_le_sqrt ((hmom.integrable_inner_pow_four (w - wStar)).congr
        (ae_of_all _ fun x ↦ by dsimp only; rw [real_inner_comm]; ring))
        ((hmom.integrable_inner_pow_four v).congr (ae_of_all _ fun _ ↦ by ring)) hint_cross_D
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ (⟪w - wStar, x⟫_ℝ ^ 2) ^ 2) =
          fun x ↦ ⟪x, w - wStar⟫_ℝ ^ 4 from funext fun x ↦ by rw [real_inner_comm]; ring,
        show (fun x : EuclideanSpace ℝ (Fin d) ↦ (⟪x, v⟫_ℝ ^ 2) ^ 2) =
          fun x ↦ ⟪x, v⟫_ℝ ^ 4 from funext fun _ ↦ by ring] at hcs
      refine hcs.trans ((Real.sqrt_le_sqrt (mul_le_mul (hmom.integral_inner_pow_four_le (w - wStar))
        (hmom.2.2.2.2 v hv).2 (integral_nonneg fun _ ↦ by positivity) (by positivity))).trans_eq ?_)
      rw [show M ^ 4 * ‖w - wStar‖ ^ 4 * M ^ 4 = (M ^ 4 * ‖w - wStar‖ ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hB_le : B ≤ 2 * M ^ 4 / α * ‖w - wStar‖ ^ 2 := by
      have hb := integral_obsFeatureMeasure_bounds hSStar hmass hint_cross_D (fun _ ↦ by positivity)
      have hB_eq : B = 2 * ∫ x, ⟪w - wStar, x⟫_ℝ ^ 2 * ⟪x, v⟫_ℝ ^ 2 ∂Dobs := by
        dsimp [B]; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      rw [hB_eq]; linarith [(hb.2.1.trans hb.2.2).trans (mul_le_mul_of_nonneg_left hcs_D
        (by positivity)), show 2 * ((1 / α) * (M ^ 4 * ‖w - wStar‖ ^ 2)) =
          2 * M ^ 4 / α * ‖w - wStar‖ ^ 2 by ring]
    have hexp_ge : Real.exp (-(2 * M ^ 4 / (ρ ^ 2 * α)) * ‖w - wStar‖ ^ 2) ≤ Real.exp (-B / A) :=
      Real.exp_le_exp.mpr (by
        have := div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ by positivity : 0 ≤ B)
          (sq_pos_of_pos hρ) hA_ge
        have := div_le_div_of_nonneg_right hB_le (sq_pos_of_pos hρ).le
        rw [neg_div]; linarith [show (2 * M ^ 4 / α * ‖w - wStar‖ ^ 2) / ρ ^ 2 =
          2 * M ^ 4 / (ρ ^ 2 * α) * ‖w - wStar‖ ^ 2 by ring])
    have h5 : α ^ 5 * ρ ^ 10 * Real.exp (-(10 * M ^ 4 / (ρ ^ 2 * α)) * ‖w - wStar‖ ^ 2) ≤
        (∫ x, pSStar x ^ 5 * wx x ∂D) * Λ ^ 8 := by
      have h1 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        ((mul_le_mul hA_ge hexp_ge (Real.exp_nonneg _) hA_pos.le).trans hjensen) hα.le) 5
      rw [mul_pow, mul_pow, ← pow_mul, show 2 * 5 = 10 by rfl, ← Real.exp_nat_mul,
        show ((5 : ℕ) : ℝ) * (-(2 * M ^ 4 / (ρ ^ 2 * α)) * ‖w - wStar‖ ^ 2) =
          -(10 * M ^ 4 / (ρ ^ 2 * α)) * ‖w - wStar‖ ^ 2 by push_cast; ring] at h1
      exact (mul_assoc (α ^ 5) (ρ ^ 10) _ ▸ h1).trans hpow5
    exact (((div_le_iff₀ (pow_pos hΛ 8)).mpr h5).trans_eq' (by ring)).trans hobs1
  set γ := (M ^ 4 * ε * α / (4 * Λ ^ 4)) ^ (1 / 3 : ℝ)
  have hγ_pos : 0 < γ := Real.rpow_pos_of_pos (by positivity) _
  have hterm2 : ∫ x, pSStar x ^ 3 * pSm x * wx x ∂Dobs ≤ (3 / (4 : ℝ) ^ (1 / 3 : ℝ)) *
      (M ^ (4 / 3 : ℝ) * Λ ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) / α ^ (2 / 3 : ℝ)) := by
    set E : Set (EuclideanSpace ℝ (Fin d)) := {x | γ ≤ pDiff x}
    have hE_meas : MeasurableSet E := measurableSet_le measurable_const hpDiff_meas
    have hprob_obs := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hZ_pos
    have hint_diff_obs : Integrable pDiff Dobs := Integrable.of_mem_Icc 0 1 hpDiff_meas.aemeasurable
      (ae_of_all _ fun _ ↦ ⟨survivalProb_nonneg _ _ _, survivalProb_le_one _ _ _⟩)
    have hint_ind1 : Integrable (E.indicator (fun _ ↦ (1 : ℝ))) Dobs :=
      (integrable_const (1 : ℝ)).indicator hE_meas
    have hint_ind_obs : Integrable (fun x ↦ E.indicator (fun _ ↦ (1 : ℝ)) x * ⟪x, v⟫_ℝ ^ 2) Dobs :=
      integrable_mul_of_mem_Icc (measurable_const.indicator hE_meas)
        (fun x ↦ by by_cases hx : x ∈ E <;> simp [hx]) hint_xv2_obs (fun _ ↦ sq_nonneg _)
    have hmarkov : Dobs.real E ≤ ε / γ := (le_div_iff₀' hγ_pos).mpr (le_trans (by
      rw [← show ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂Dobs = Dobs.real E by
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real],
        ← integral_const_mul]
      exact integral_mono (hint_ind1.const_mul γ) hint_diff_obs fun x ↦ by
        dsimp only; by_cases hx : x ∈ E
        · rw [Set.indicator_of_mem hx, mul_one]; exact hx
        · rw [Set.indicator_of_notMem hx, mul_zero]; exact survivalProb_nonneg _ _ _) hS_close)
    have hcs_E : ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x * ⟪x, v⟫_ℝ ^ 2 ∂Dobs ≤
        M ^ 2 * Real.sqrt (ε / (γ * α)) := by
      have hcs := integral_mul_le_sqrt (hint_ind1.congr (ae_of_all _ fun x ↦ by
          by_cases hx : x ∈ E <;> simp [hx]) :
          Integrable (fun x ↦ E.indicator (fun _ ↦ (1 : ℝ)) x ^ 2) Dobs)
        ((integrable_obsFeatureMeasure hSStar (hmom.integrable_inner_pow_four v)).congr
          (ae_of_all _ fun _ ↦ by ring)) hint_ind_obs
      rw [show ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ^ 2 ∂Dobs = Dobs.real E by
          rw [show (fun x ↦ E.indicator (fun _ ↦ (1 : ℝ)) x ^ 2) = E.indicator (fun _ ↦ (1 : ℝ)) by
              ext x; by_cases hx : x ∈ E <;> simp [hx],
            integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real],
        show ∫ x, (⟪x, v⟫_ℝ ^ 2) ^ 2 ∂Dobs = ∫ x, ⟪x, v⟫_ℝ ^ 4 ∂Dobs from
          integral_congr_ae (ae_of_all _ fun _ ↦ by ring)] at hcs
      refine hcs.trans ((Real.sqrt_le_sqrt (mul_le_mul hmarkov
        (obs_integral_inner_pow_le hSStar hmass hmom hv).2 (integral_nonneg fun _ ↦ by positivity)
        (by positivity))).trans_eq ?_)
      rw [show ε / γ * (M ^ 4 / α) = (M ^ 2) ^ 2 * (ε / (γ * α)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hgam_int : Integrable (fun x ↦ γ * ⟪x, v⟫_ℝ ^ 2) Dobs := hint_xv2_obs.const_mul γ
    have hsum_int : Integrable (fun x ↦ γ * ⟪x, v⟫_ℝ ^ 2 +
        E.indicator (fun _ ↦ (1 : ℝ)) x * ⟪x, v⟫_ℝ ^ 2) Dobs := hgam_int.add hint_ind_obs
    have hmono := integral_mono hint_t2_obs hsum_int fun x ↦ by
      have hp3 : pSStar x ^ 3 * pSm x ≤ pDiff x :=
        (mul_le_of_le_one_left (survivalProb_nonneg _ _ _) (pow_le_one₀
          (survivalProb_nonneg _ _ _) (survivalProb_le_one _ _ _))).trans
          (by dsimp only [pSm, pDiff]; rw [survivalProb_def, survivalProb_def]
              exact measureReal_mono (by rw [Set.symmDiff_def]; exact subset_union_left)
                (measure_ne_top _ _))
      have h1 := mul_le_mul hp3 (hwx_le x) (hwx_nn x) (survivalProb_nonneg _ _ _)
      dsimp only; by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx, one_mul]
        linarith [mul_le_mul_of_nonneg_right (survivalProb_le_one x wStar (symmDiff SStar S))
          (sq_nonneg ⟪x, v⟫_ℝ), mul_nonneg hγ_pos.le (sq_nonneg ⟪x, v⟫_ℝ)]
      · rw [Set.indicator_of_notMem hx, zero_mul, add_zero]
        exact h1.trans (mul_le_mul_of_nonneg_right (lt_of_not_ge hx).le (sq_nonneg _))
    rw [integral_add hgam_int hint_ind_obs, integral_const_mul] at hmono
    have hsum_le : ∫ x, pSStar x ^ 3 * pSm x * wx x ∂Dobs ≤
        γ * (Λ ^ 2 / α) + M ^ 2 * Real.sqrt (ε / (γ * α)) := by
      have := mul_le_mul_of_nonneg_left (obs_integral_inner_pow_le hSStar hmass hmom hv).1 hγ_pos.le
      linarith
    set T := M ^ (4 / 3 : ℝ) * Λ ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) / α ^ (2 / 3 : ℝ)
    have hγ3 := rpow_one_third_cubed (by positivity : 0 ≤ M ^ 4 * ε * α / (4 * Λ ^ 4))
    have hT3 : T ^ 3 = M ^ 4 * Λ ^ 2 * ε / α ^ 2 := by
      dsimp [T]; rw [div_pow, mul_pow, mul_pow, rpow_frac_cubed hM.le (n := 4) (by norm_num),
        rpow_frac_cubed hΛ.le (n := 2) (by norm_num), rpow_one_third_cubed hε.le,
        rpow_frac_cubed hα.le (n := 2) (by norm_num)]
    have hterm_a : γ * (Λ ^ 2 / α) = (1 / (4 : ℝ) ^ (1 / 3 : ℝ)) * T :=
      (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp (by
        simp only [mul_pow, div_pow, one_pow]
        rw [hγ3, rpow_one_third_cubed (by norm_num : (0 : ℝ) ≤ 4), hT3]
        field_simp [hΛ.ne', hα.ne'])
    have hterm_b : M ^ 2 * Real.sqrt (ε / (γ * α)) = (2 : ℝ) ^ (1 / 3 : ℝ) * T :=
      (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 6 ≠ 0)).mp (by
        have hsq : (M ^ 2 * Real.sqrt (ε / (γ * α))) ^ 2 = M ^ 4 * (ε / (γ * α)) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        have h26 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (2 * 3) = 4 := by
          rw [mul_comm 2 3, pow_mul, rpow_one_third_cubed zero_le_two]; norm_num
        rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul (M ^ 2 * Real.sqrt (ε / (γ * α))) 2 3, hsq,
          mul_pow ((2 : ℝ) ^ (1 / 3 : ℝ)) T (2 * 3), h26, pow_mul T 3 2, hT3]
        simp only [div_pow, mul_pow]; rw [hγ3]; field_simp [hM.ne', hΛ.ne', hα.ne', hε.ne'])
    have hcoef :
        1 / (4 : ℝ) ^ (1 / 3 : ℝ) + (2 : ℝ) ^ (1 / 3 : ℝ) = 3 / (4 : ℝ) ^ (1 / 3 : ℝ) := by
      have h4p := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (1 / 3 : ℝ)
      refine mul_left_cancel₀ h4p.ne' ?_
      have h8 : (4 : ℝ) ^ (1 / 3 : ℝ) * (2 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num), show (4 * 2 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by
          norm_num, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
      field_simp [h4p.ne']; linarith
    rwa [hterm_a, hterm_b, ← add_mul, hcoef] at hsum_le
  rw [inner_hessianPerturbedNLL_apply hS hSStar hSS hmom w v]
  have h4t2 : Integrable (fun x ↦ 4 * (pSStar x ^ 3 * pSm x * wx x)) Dobs :=
    hint_t2_obs.const_mul 4
  have hsub_int : Integrable (fun x ↦ ((1 / 12 : ℝ) * Real.exp (-4)) *
      (pSStar x ^ 4 * wx x - 4 * (pSStar x ^ 3 * pSm x * wx x))) Dobs :=
    ((hint_t1_obs.sub h4t2).congr (ae_of_all _ fun _ ↦ rfl)).const_mul _
  have hint_comb := integral_mono hsub_int hint_var_obs hpt_lb
  rw [integral_const_mul, integral_sub hint_t1_obs h4t2, integral_const_mul] at hint_comb
  exact ((mul_le_mul_of_nonneg_left (sub_le_sub hterm1 (mul_le_mul_of_nonneg_left hterm2
    (by norm_num : (0 : ℝ) ≤ 4))) (by positivity :
      0 ≤ (1 / 12 : ℝ) * Real.exp (-4))).trans hint_comb).trans_eq' (by ring)

/-- **Repaired Corollary 3.7 (`cor:strongConvexity`)**: On
$B = \overline{B}(\hat{w}, 6 \Lambda / (\rho^2 \alpha))$, if $w^\star \in B$ and
$\varepsilon \le \frac{1}{3456} \frac{\alpha^{17} \rho^{30}}{\Lambda^{26} M^4}
\exp\!\left(-\frac{4320 M^4 \Lambda^2}{\rho^6 \alpha^3}\right)$, then `perturbedNLL` is
strongly convex on $B$ with modulus
$\frac{1}{24} e^{-4} \frac{\alpha^5 \rho^{10}}{\Lambda^8}
\exp\!\left(-\frac{1440 M^4 \Lambda^2}{\rho^6 \alpha^3}\right)$. -/
theorem strongConvexOn_perturbedNLL_closedBall {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar wHat : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {α Λ M ρ ε : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hΛ : 0 < Λ) (hM : 0 < M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hwStar : wStar ∈ Metric.closedBall wHat (6 * Λ / (ρ ^ 2 * α))) (hε : 0 < ε)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε)
    (hε_le : ε ≤ (1 / 3456 : ℝ) * (α ^ 17 * ρ ^ 30 / (Λ ^ 26 * M ^ 4)) *
      Real.exp (-(4320 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3)))) :
    StrongConvexOn (Metric.closedBall wHat (6 * Λ / (ρ ^ 2 * α)))
      ((1 / 24 : ℝ) * Real.exp (-4) * (α ^ 5 * ρ ^ 10 / Λ ^ 8) *
        Real.exp (-(1440 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3))))
      (perturbedNLL D wStar SStar S) := by
  set κ : ℝ := (1 / 24 : ℝ) * Real.exp (-4) * (α ^ 5 * ρ ^ 10 / Λ ^ 8) *
    Real.exp (-(1440 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3)))
  have hα := hmass.1; have hρ := hcons.1; have hκ_pos : 0 < κ := by positivity
  have hhess : ∀ w ∈ Metric.closedBall wHat (6 * Λ / (ρ ^ 2 * α)),
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      κ ≤ ⟪v, hessianPerturbedNLL D wStar SStar S w v⟫_ℝ := fun w hw v hv ↦ by
    have hlb := hessianPerturbedNLL_lower_bound hS hSStar hSS hmass hmom hΛ hM hcons hε
      hS_close w v hv
    rw [Metric.mem_closedBall, dist_eq_norm] at hw hwStar
    have hnorm_w : ‖w - wStar‖ ≤ 12 * Λ / (ρ ^ 2 * α) := by
      have htr := (norm_sub_le (w - wHat) (wStar - wHat)).trans (add_le_add hw hwStar)
      rwa [show (w - wHat) - (wStar - wHat) = w - wStar by abel,
        show 6 * Λ / (ρ ^ 2 * α) + 6 * Λ / (ρ ^ 2 * α) = 12 * Λ / (ρ ^ 2 * α) by ring] at htr
    have hexp_ge : Real.exp (-(1440 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3))) ≤
        Real.exp (-(10 * M ^ 4 / (ρ ^ 2 * α)) * ‖w - wStar‖ ^ 2) := Real.exp_le_exp.mpr (by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_w 2)
        (by positivity : 0 ≤ 10 * M ^ 4 / (ρ ^ 2 * α))
      linarith [show 10 * M ^ 4 / (ρ ^ 2 * α) * (12 * Λ / (ρ ^ 2 * α)) ^ 2 =
        1440 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3) by field_simp [hρ.ne', hα.ne']; ring])
    have hmain : 2 * κ ≤ (1 / 12 : ℝ) * Real.exp (-4) * (α ^ 5 * ρ ^ 10 / Λ ^ 8) *
        Real.exp (-(10 * M ^ 4 / (ρ ^ 2 * α)) * ‖w - wStar‖ ^ 2) :=
      (mul_le_mul_of_nonneg_left hexp_ge (by positivity)).trans_eq' (by dsimp [κ]; ring)
    set err := Real.exp (-4) / (4 : ℝ) ^ (1 / 3 : ℝ) *
      (M ^ (4 / 3 : ℝ) * Λ ^ (2 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) / α ^ (2 / 3 : ℝ))
    have herr_le : err ≤ κ := by
      refine (pow_le_pow_iff_left₀ (by positivity) hκ_pos.le (by norm_num : 3 ≠ 0)).mp ?_
      have herr3 : err ^ 3 = (Real.exp (-12) / 4) * (M ^ 4 * Λ ^ 2 * ε / α ^ 2) := by
        dsimp [err]; rw [mul_pow, div_pow, div_pow, mul_pow, mul_pow, ← Real.exp_nat_mul,
          rpow_one_third_cubed (by norm_num), rpow_frac_cubed hM.le (n := 4) (by norm_num),
          rpow_frac_cubed hΛ.le (n := 2) (by norm_num), rpow_one_third_cubed hε.le,
          rpow_frac_cubed hα.le (n := 2) (by norm_num)]; norm_num
      have hκ3 : κ ^ 3 = (1 / 13824 : ℝ) * Real.exp (-12) * (α ^ 15 * ρ ^ 30 / Λ ^ 24) *
          Real.exp (-(4320 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3))) := by
        dsimp [κ]; simp only [mul_pow, div_pow, one_pow, ← pow_mul, ← Real.exp_nat_mul]; ring_nf
      rw [herr3, hκ3]; exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left hε_le
        (by positivity : 0 ≤ Real.exp (-12) / 4 * (M ^ 4 * Λ ^ 2 / α ^ 2))).trans_eq
        (by field_simp [hM.ne', hΛ.ne', hα.ne', hρ.ne']; ring))
    linarith
  rw [PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt
    (convex_closedBall _ _) (fun w _ ↦ hasGradientAt_perturbedNLL hS hSStar hSS hmom w)]
  intro x hx y hy; by_cases hxy : x = y; · subst hxy; simp
  have hnorm_pos := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  set u : EuclideanSpace ℝ (Fin d) := (‖y - x‖)⁻¹ • (y - x)
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  let ψ : ℝ → ℝ := fun t ↦ ⟪gradPerturbedNLL D wStar SStar S (x + t • (y - x)), y - x⟫_ℝ -
    (κ * ‖y - x‖ ^ 2) * t
  have hψ_deriv (t : ℝ) : HasDerivAt ψ
      (⟪y - x, hessianPerturbedNLL D wStar SStar S (x + t • (y - x)) (y - x)⟫_ℝ -
        κ * ‖y - x‖ ^ 2) t := by
    simpa only [ψ, mul_one] using (hasDerivAt_perturbedNLL_path (wStar := wStar)
      hS hSStar hSS hmom x y t).fun_sub ((hasDerivAt_id' t).const_mul (κ * ‖y - x‖ ^ 2))
  have hmono : MonotoneOn ψ (Set.Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t _ ↦ (hψ_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hψ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      have hmem := (convex_closedBall wHat (6 * Λ / (ρ ^ 2 * α))).add_smul_sub_mem hx hy
        (interior_subset ht)
      have hyx : y - x = ‖y - x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      set H := hessianPerturbedNLL D wStar SStar S (x + t • (y - x))
      have hscale : ⟪y - x, H (y - x)⟫_ℝ = ‖y - x‖ ^ 2 * ⟪u, H u⟫_ℝ := by
        conv_lhs => rw [hyx]
        rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]; ring
      rw [(hψ_deriv t).deriv, hscale, sub_nonneg, mul_comm κ]
      exact mul_le_mul_of_nonneg_left (hhess _ hmem u hu) (sq_nonneg _)
  have hle := hmono (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) zero_le_one
  dsimp only [ψ] at hle
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, mul_zero, sub_zero, mul_one] at hle
  have := inner_sub_left (𝕜 := ℝ) (gradPerturbedNLL D wStar SStar S y)
    (gradPerturbedNLL D wStar SStar S x) (y - x); linarith

end HessianAndStrongConvexity

/-! ### Section 2: Sharpness counterexample to `Λ^4` in `cor:strongConvexity` -/

section SharpnessCounterexample

/-- Lower bound on `(gaussianReal μ 1).real (Set.Icc a b)` from a uniform density lower bound. -/
lemma gaussianReal_Icc_ge_const_mul {μ a b c : ℝ} (hab : a ≤ b)
    (hpt : ∀ z ∈ Set.Icc a b, c ≤ gaussianPDFReal μ 1 z) :
    c * (b - a) ≤ (gaussianReal μ 1).real (Set.Icc a b) := by
  have hmeas : MeasurableSet (Set.Icc a b) := measurableSet_Icc
  rw [gaussianReal_real_eq_integral_indicator μ hmeas]
  have hle := integral_mono ((integrableOn_const (hs := measure_Icc_lt_top.ne) :
    IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc a b)).integrable_indicator hmeas)
    ((integrable_gaussianPDFReal μ 1).indicator hmeas) fun z ↦ by
      by_cases hz : z ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; exact hpt z hz
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  rwa [integral_indicator hmeas, setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm] at hle

/-- Standard Gaussian mass of `[-1, 1]` lies in `[1 / 3, 1)`. -/
theorem alpha_Icc_neg_one_one_bounds :
    (1 / 3 : ℝ) ≤ (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) ∧
      (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1) < 1 := by
  refine ⟨le_trans (by norm_num) (gaussianReal_Icc_ge_const_mul (μ := 0) (c := 1 / 6)
    (by norm_num) fun z hz ↦ ?_), ?_⟩
  · rw [gaussianPDFReal_zero_one]; have : z ^ 2 ≤ 1 := by rcases hz with ⟨_, _⟩; nlinarith
    have hsq : Real.sqrt (2 * π) * Real.exp (1 / 2 : ℝ) ≤ 6 :=
      (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 2 ≠ 0)).mp (by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]; norm_num
        nlinarith [Real.pi_le_four, Real.exp_one_lt_three, Real.pi_pos, Real.exp_pos (1 : ℝ)])
    have hinv : (1 / 6 : ℝ) ≤ (Real.sqrt (2 * π))⁻¹ * Real.exp (-1 / 2 : ℝ) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg, ← mul_inv, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) hsq
    exact hinv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  · have hcompl : 0 < (gaussianReal 0 1).real (Set.Icc (-1 : ℝ) 1)ᶜ := by
      refine lt_of_lt_of_le ?_ (measureReal_mono (fun z ⟨hz, _⟩ h ↦ by linarith [h.2] :
        Set.Icc (2 : ℝ) 3 ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ) (measure_ne_top _ _))
      have h3 := gaussianReal_Icc_ge_const_mul (μ := 0) (a := 2) (b := 3)
        (c := gaussianPDFReal 0 1 3) (by norm_num) fun z hz ↦ by
          rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hz.1, hz.2]))
            (by positivity)
      linarith [gaussianPDFReal_pos 0 1 3 one_ne_zero]
    linarith [probReal_compl_eq_one_sub (μ := gaussianReal 0 1)
      (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))]

/-- For $\mu \ge 2$, the variance of $\mathcal{N}(\mu, 1, [-1, 1])$ decays as $O(1/(\mu-1)^2)$. -/
theorem variance_id_truncatedNormalMeasure_Icc_le {μ : ℝ} (hμ : 2 ≤ μ) :
    variance id (truncatedNormalMeasure μ 1 (Set.Icc (-1 : ℝ) 1)) ≤
      2 * Real.exp (3 / 2) / (μ - 1) ^ 2 := by
  set S := Set.Icc (-1 : ℝ) 1; set c := μ - 1; have hc1 : 1 ≤ c := by linarith
  have hc_pos : 0 < c := (by positivity); set ν := truncatedNormalMeasure μ 1 S; set m := ∫ z, z ∂ν
  have hprob := isProbabilityMeasure_truncatedNormalMeasure_of_pos μ
    (gaussianReal_real_pos_of_zero_one_pos measurableSet_Icc
      (by linarith [alpha_Icc_neg_one_one_bounds.1]) μ)
  have hmem2 := memLp_id_truncatedNormalMeasure μ 1 S 2
  have hint_id : Integrable (fun z : ℝ ↦ z) ν :=
    (memLp_id_truncatedNormalMeasure μ 1 S 1).integrable le_rfl
  have hvar_le : variance id ν ≤ ∫ z, (1 - z) ^ 2 ∂ν := by
    have hsq_m : Integrable (fun z : ℝ ↦ (z - m) ^ 2) ν :=
      ((hmem2.sub (memLp_const m)).integrable_sq).congr (ae_of_all _ fun _ ↦ rfl)
    have hlin : Integrable (fun z : ℝ ↦ 2 * (m - 1) * (z - m)) ν :=
      (hint_id.sub (integrable_const m)).const_mul (2 * (m - 1))
    have hlin0 : ∫ z, 2 * (m - 1) * (z - m) ∂ν = 0 := by
      rw [integral_const_mul, integral_sub hint_id (integrable_const m), integral_const,
        probReal_univ, one_smul]; dsimp [m]; ring
    have hsum_int : Integrable (fun z : ℝ ↦ (z - m) ^ 2 + 2 * (m - 1) * (z - m)) ν := hsq_m.add hlin
    have hrhs_int : Integrable (fun z : ℝ ↦ (1 - z) ^ 2) ν :=
      (((memLp_const (1 : ℝ)).sub hmem2).integrable_sq).congr (ae_of_all _ fun _ ↦ rfl)
    rw [show variance id ν = ∫ z, (z - m) ^ 2 ∂ν from variance_eq_integral hmem2.aemeasurable,
      ← add_zero (∫ z, (z - m) ^ 2 ∂ν), ← hlin0, ← integral_add hsq_m hlin]
    exact integral_mono hsum_int hrhs_int fun z ↦ by dsimp only; nlinarith [sq_nonneg (m - 1)]
  have hpS_lb : c⁻¹ * (gaussianPDFReal μ 1 1 * Real.exp (-3 / 2)) ≤ (gaussianReal μ 1).real S := by
    refine le_trans ?_ (measureReal_mono (fun z ⟨_, hhi⟩ ↦
      ⟨by linarith [inv_le_one_of_one_le₀ hc1], hhi⟩ : Set.Icc (1 - c⁻¹) 1 ⊆ S)
      (measure_ne_top _ _))
    refine (gaussianReal_Icc_ge_const_mul (μ := μ) (c := gaussianPDFReal μ 1 1 * Real.exp (-3 / 2))
      (by linarith [inv_pos.mpr hc_pos]) fun z hz ↦ ?_).trans_eq' (by ring)
    simp_rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hu1 : 1 - z ≤ c⁻¹ := by linarith [hz.1]
    have h1z_sq : (1 - z) ^ 2 ≤ 1 := by nlinarith [hz.2, hu1.trans (inv_le_one_of_one_le₀ hc1)]
    have hc1z := (mul_le_mul_of_nonneg_left hu1 hc_pos.le).trans_eq (mul_inv_cancel₀ hc_pos.ne')
    linarith [show -(z - μ) ^ 2 / 2 = -(1 - μ) ^ 2 / 2 - c * (1 - z) - (1 - z) ^ 2 / 2 by
      dsimp [c]; ring]
  have hnum_ub : ∫ z, S.indicator (fun z ↦ (1 - z) ^ 2 * gaussianPDFReal μ 1 z) z ≤
      gaussianPDFReal μ 1 1 * (2 / c ^ 3) := by
    let g : ℝ → ℝ := fun z ↦ gaussianPDFReal μ 1 1 * ((1 - z) ^ 2 * Real.exp (-c * (1 - z)))
    have hint_lhs : Integrable (S.indicator (fun z ↦ (1 - z) ^ 2 * gaussianPDFReal μ 1 z)) := by
      have h1 := ((memLp_const (1 : ℝ)).sub
        (memLp_id_gaussianReal (μ := μ) (v := 1) 2)).integrable_sq
      rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero] at h1
      exact (h1.congr (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm])).indicator
        (measurableSet_Icc : MeasurableSet S)
    have hmono := integral_mono hint_lhs (((by fun_prop : Continuous g).integrableOn_Icc (a := -1)
      (b := 1)).integrable_indicator (measurableSet_Icc : MeasurableSet S)) fun z ↦ by
      by_cases hz : z ∈ S
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; dsimp only [g]
        simp_rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
        have hexp : Real.exp (-(z - μ) ^ 2 / 2) ≤
            Real.exp (-(1 - μ) ^ 2 / 2) * Real.exp (-c * (1 - z)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          nlinarith [sq_nonneg (1 - z), show -(z - μ) ^ 2 / 2 =
            -(1 - μ) ^ 2 / 2 + -c * (1 - z) - (1 - z) ^ 2 / 2 by dsimp [c]; ring]
        nlinarith [mul_le_mul_of_nonneg_left hexp
          (by positivity : 0 ≤ (1 - z) ^ 2 * (Real.sqrt (2 * π))⁻¹)]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
    let G : ℝ → ℝ := fun z ↦
      ((c ^ 2 * (1 - z) ^ 2 + 2 * c * (1 - z) + 2) / c ^ 3) * Real.exp (-c * (1 - z))
    have hG_deriv : ∀ z ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G ((1 - z) ^ 2 * Real.exp (-c * (1 - z))) z := fun z _ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z := by
        simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id z)
      have hpoly := (((((by simpa using hlin.fun_pow 2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2)
        (2 * (1 - z) * -1) z).const_mul (c ^ 2)).fun_add (hlin.const_mul (2 * c))).add_const
        2).div_const (c ^ 3))
      convert hpoly.fun_mul (hlin.const_mul (-c)).exp using 1; field_simp [hc_pos.ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv ((by fun_prop :
      Continuous fun z ↦ (1 - z) ^ 2 * Real.exp (-c * (1 - z))).intervalIntegrable (-1) 1)
    have hG_eval : G 1 - G (-1) ≤ 2 / c ^ 3 := by
      linarith [show 0 ≤ G (-1) by dsimp [G]; positivity, show G 1 = 2 / c ^ 3 by simp [G]]
    have hrhs_eq : ∫ z, S.indicator g z = gaussianPDFReal μ 1 1 * (G 1 - G (-1)) := by
      rw [integral_indicator (measurableSet_Icc : MeasurableSet S), integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      dsimp only [g]; rw [intervalIntegral.integral_const_mul, hftc]
    exact (hmono.trans_eq hrhs_eq).trans
      (mul_le_mul_of_nonneg_left hG_eval (gaussianPDFReal_nonneg μ 1 1))
  rw [integral_truncatedNormalMeasure_eq_indicator μ measurableSet_Icc] at hvar_le
  have hpdf_pos := gaussianPDFReal_pos μ 1 1 one_ne_zero
  have hinv_le := (inv_anti₀ (by positivity) hpS_lb).trans_eq (by
    rw [mul_inv, mul_inv, inv_inv, ← Real.exp_neg, neg_div, neg_neg]; ring :
      (c⁻¹ * (gaussianPDFReal μ 1 1 * Real.exp (-3 / 2)))⁻¹ =
        c * (gaussianPDFReal μ 1 1)⁻¹ * Real.exp (3 / 2))
  exact hvar_le.trans ((mul_le_mul hinv_le hnum_ub (integral_nonneg fun z ↦ Set.indicator_nonneg
    (fun y _ ↦ mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg μ 1 y)) z) (by positivity)).trans_eq
    (by field_simp [hpdf_pos.ne', hc_pos.ne']))

private lemma isSubGaussianFeature_one_of_ae_norm_le {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    (hD_int : Integrable id D) (hbd : ∀ᵐ x ∂D, ‖x - ∫ x', x' ∂D‖ ≤ (1 / 2 : ℝ)) :
    IsSubGaussianFeature D 1 := by
  refine ⟨le_rfl, hD_int, fun v hv ↦ psiOrliczNorm_le_of_lintegral_exp_le_two zero_lt_two
    zero_lt_one (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪x - ∫ x', x' ∂D, v⟫_ℝ).aestronglyMeasurable ?_⟩
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 :=
    (pow_le_pow_iff_left₀ (Real.exp_nonneg _) zero_le_two (by norm_num : 2 ≠ 0)).mp (by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_three])
  refine (lintegral_mono_ae (g := fun _ ↦ (2 : ℝ≥0∞)) (hbd.mono fun x hx ↦ ?_)).trans_eq (by simp)
  have hX : |⟪x - ∫ x', x' ∂D, v⟫_ℝ| ≤ 1 / 2 := by
    simpa [hv] using (abs_real_inner_le_norm (x - ∫ x', x' ∂D) v).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg v))
  refine (ENNReal.ofReal_le_ofReal ?_).trans (by norm_num : ENNReal.ofReal 2 ≤ 2)
  rw [div_one, Real.rpow_two]; exact (Real.exp_le_exp.mpr
    (by nlinarith [abs_nonneg ⟪x - ∫ x', x' ∂D, v⟫_ℝ])).trans hexp

/-- One-dimensional two-point Dirac mixture `(1 - p) δ₀ + p δ_{K e₀}` for sharpness examples. -/
def twoDirac1D (p K : ℝ) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal (1 - p) • Measure.dirac 0 +
    ENNReal.ofReal p • Measure.dirac (K • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
theorem twoDirac1D_def (p K : ℝ) :
    twoDirac1D p K = ENNReal.ofReal (1 - p) • Measure.dirac 0 +
      ENNReal.ofReal p • Measure.dirac (K • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := rfl

/-- Integrability and Bochner integral formula under `twoDirac1D p K` for `p ∈ [0, 1]`. -/
lemma twoDirac1D_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p K : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : EuclideanSpace ℝ (Fin 1) → E) :
    Integrable f (twoDirac1D p K) ∧ ∫ x, f x ∂(twoDirac1D p K) =
      (1 - p) • f 0 + p • f (K • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
  set x₁ : EuclideanSpace ℝ (Fin 1) := K • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have h1 := (integrable_dirac (a := (0 : EuclideanSpace ℝ (Fin 1))) (by simp) :
    Integrable f _).smul_measure (by simp : ENNReal.ofReal (1 - p) ≠ ⊤)
  have h2 := (integrable_dirac (a := x₁) (by simp) :
    Integrable f _).smul_measure (by simp : ENNReal.ofReal p ≠ ⊤)
  refine ⟨h1.add_measure h2, ?_⟩; dsimp only [twoDirac1D]
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0]

/-- Standing-assumption verification for `twoDirac1D p K` with `wStar = 0` and `SStar = [-1, 1]`. -/
lemma twoDirac1D_setup {p K : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hK0 : 0 < K) (hK_half : K ≤ 1 / 2) :
    let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let x₁ : EuclideanSpace ℝ (Fin 1) := K • u₀; let D := twoDirac1D p K
    let SStar : Set ℝ := Set.Icc (-1 : ℝ) 1; let α : ℝ := (gaussianReal 0 1).real SStar
    let Λ : ℝ := Real.sqrt p * K; let M : ℝ := Real.sqrt (Real.sqrt p) * K
    IsProbabilityMeasure D ∧ (∀ᵐ x ∂D, x = 0 ∨ x = x₁) ∧ expectedSurvivalProb D 0 SStar = α ∧
      HasSurvivalMass D 0 SStar α ∧ HasFeatureMomentBounds D Λ M ∧ IsSubGaussianFeature D 1 ∧
      (∀ f : EuclideanSpace ℝ (Fin 1) → ℝ, ∫ x, f x ∂(obsFeatureMeasure D 0 SStar) = ∫ x, f x ∂D) ∧
      HasIdentifiableObsSecondMoment D 0 SStar Λ := by
  intro u₀ x₁ D SStar α Λ M; have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  have hα_bds := alpha_Icc_neg_one_one_bounds; have hα_pos : 0 < α := by linarith [hα_bds.1]
  have hprob : IsProbabilityMeasure D := ⟨by
    simp only [D, twoDirac1D, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _
      MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0.le]; simp⟩
  have hD_ae : ∀ᵐ x ∂D, x = 0 ∨ x = x₁ := by
    rw [ae_iff, show {x : EuclideanSpace ℝ (Fin 1) | ¬(x = 0 ∨ x = x₁)} = {0}ᶜ ∩ {x₁}ᶜ by
      ext; simp [not_or]]
    simp [D, twoDirac1D, u₀, x₁, Measure.dirac_apply' _ ((measurableSet_singleton 0).compl.inter
      (measurableSet_singleton x₁).compl)]
  have hΛ_pos : 0 < Λ := (by positivity); have hM_pos : 0 < M := by positivity
  have hΛ_sq : Λ ^ 2 = p * K ^ 2 := by dsimp [Λ]; rw [mul_pow, Real.sq_sqrt hp0.le]
  have hM4 : M ^ 4 = p * K ^ 4 := by
    dsimp [M]; rw [mul_pow, show (Real.sqrt (Real.sqrt p)) ^ 4 = ((Real.sqrt (Real.sqrt p)) ^ 2) ^ 2
      by ring, Real.sq_sqrt (Real.sqrt_nonneg p), Real.sq_sqrt hp0.le]
  have hZ : expectedSurvivalProb D 0 SStar = α := by
    rw [expectedSurvivalProb_def, (twoDirac1D_integral hp0.le hp1
      (fun x ↦ survivalProb x 0 SStar)).2]
    simp only [survivalProb_def, inner_zero_left, smul_eq_mul, α]; ring
  have hmass : HasSurvivalMass D 0 SStar α := ⟨hα_pos, hα_bds.2.le, hZ.ge⟩
  have hmom : HasFeatureMomentBounds D Λ M := by
    have hmem (q : ℝ≥0∞) (v : EuclideanSpace ℝ (Fin 1)) : MemLp (fun x ↦ ⟪x, v⟫_ℝ) q D :=
      MemLp.of_bound (twoDirac1D_integral hp0.le hp1 _).1.aestronglyMeasurable (K * ‖v‖)
        (hD_ae.mono fun x hx ↦ by
          rcases hx with rfl | rfl
          · simp [mul_nonneg hK0.le (norm_nonneg v)]
          · simpa [x₁, inner_smul_left, abs_mul, abs_of_nonneg hK0.le, hu₀] using
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u₀ v) hK0.le)
    refine ⟨hΛ_pos.le, hM_pos.le, hmem 2, hmem 4, fun v hv ↦ ?_⟩
    have hu_le : |⟪u₀, v⟫_ℝ| ≤ 1 := by simpa [hu₀, hv] using abs_real_inner_le_norm u₀ v
    have hu2 : ⟪u₀, v⟫_ℝ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ⟪u₀, v⟫_ℝ, hu_le]
    have hu4 : ⟪u₀, v⟫_ℝ ^ 4 ≤ 1 := by nlinarith [sq_nonneg ⟪u₀, v⟫_ℝ]
    rw [(twoDirac1D_integral hp0.le hp1 (fun x ↦ ⟪x, v⟫_ℝ ^ 2)).2,
      (twoDirac1D_integral hp0.le hp1 (fun x ↦ ⟪x, v⟫_ℝ ^ 4)).2]
    simp only [inner_zero_left, inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, hΛ_sq, hM4]
    exact ⟨by rw [mul_pow, ← mul_assoc]; exact (mul_le_mul_of_nonneg_left hu2
        (by positivity)).trans_eq (mul_one _),
      by rw [mul_pow, ← mul_assoc]; exact (mul_le_mul_of_nonneg_left hu4
        (by positivity)).trans_eq (mul_one _)⟩
  have hobs_eq (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
      ∫ x, f x ∂(obsFeatureMeasure D 0 SStar) = ∫ x, f x ∂D := by
    rw [integral_obsFeatureMeasure_real D 0 measurableSet_Icc f, hZ]
    rw [show ∫ x, survivalProb x 0 SStar * f x ∂D = α * ∫ x, f x ∂D by
      rw [(twoDirac1D_integral hp0.le hp1 (fun x ↦ survivalProb x 0 SStar * f x)).2,
        (twoDirac1D_integral hp0.le hp1 f).2]
      simp only [survivalProb_def, inner_zero_left, smul_eq_mul, α]; ring,
      mul_div_cancel_left₀ _ hα_pos.ne']
  have hcons : HasIdentifiableObsSecondMoment D 0 SStar Λ := ⟨hΛ_pos, fun v ↦ by
    rw [hobs_eq (fun x ↦ ⟪x, v⟫_ℝ ^ 2), (twoDirac1D_integral hp0.le hp1 (fun x ↦ ⟪x, v⟫_ℝ ^ 2)).2]
    have hnorm_v : ‖v‖ ^ 2 = ⟪u₀, v⟫_ℝ ^ 2 := by
      have h := norm_sq_eq_sum_inner_sq v; rw [Fin.sum_univ_one] at h; simpa [u₀, real_inner_comm]
        using h
    simp only [inner_zero_left, inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, hΛ_sq, hnorm_v]
    exact le_of_eq (by ring)⟩
  have hsg : IsSubGaussianFeature D 1 := by
    refine isSubGaussianFeature_one_of_ae_norm_le (twoDirac1D_integral hp0.le hp1 id).1
      (hD_ae.mono fun x hx ↦ ?_)
    rw [show ∫ x', x' ∂D = (p * K) • u₀ by
      rw [(twoDirac1D_integral hp0.le hp1 (fun x ↦ x)).2]; simp [u₀, smul_smul]]
    rcases hx with rfl | rfl
    · rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg hp0.le hK0.le), hu₀,
        mul_one]; exact (mul_le_mul hp1 le_rfl hK0.le zero_le_one).trans (by linarith)
    · rw [show x₁ - (p * K) • u₀ = ((1 - p) * K) • u₀ by dsimp [x₁]; rw [← sub_smul]; congr 1; ring,
        norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) hK0.le), hu₀, mul_one]
      exact (mul_le_mul (by linarith) le_rfl hK0.le zero_le_one).trans (by linarith)
  exact ⟨hprob, hD_ae, hZ, hmass, hmom, hsg, hobs_eq, hcons⟩

/-- **Counterexample to `Λ^4` in `eq:strongConvexityConstant` (`cor:strongConvexity`)**:
In `d = 1` with `SStar = S = [-1, 1]`, `wStar = 0`, `K = 1/100`, and `D = (1 - p) δ₀ + p δ_K`,
`w = (12 Λ / (ρ^2 α)) u₀ ∈ B(wHat, 6 Λ / (ρ^2 α))`, yet for any `c > 0` some `p ∈ (0, 1)` makes
the Hessian quadratic form strictly below `c * (α^5 * ρ^10 / Λ^8) * exp(-45 M^4 Λ^4 / (ρ^6 α^3))`.
-/
theorem counterexample_strongConvexity_lambda_pow_four (c : ℝ) (hc : 0 < c) :
    ∃ (p : ℝ) (D : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure D)
      (wStar wHat w u₀ : EuclideanSpace ℝ (Fin 1)) (SStar S : Set ℝ) (α Λ M ρ ε : ℝ),
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ MeasurableSet S ∧ MeasurableSet SStar ∧
      0 < (gaussianReal 0 1).real (S ∩ SStar) ∧ HasSurvivalMass D wStar SStar α ∧
      HasFeatureMomentBounds D Λ M ∧ 0 < Λ ∧ 0 < M ∧ IsSubGaussianFeature D 1 ∧
      HasIdentifiableObsSecondMoment D wStar SStar ρ ∧ 0 < ε ∧
      responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε ∧
      ε ≤ (1 / 3456 : ℝ) * (α ^ 17 * ρ ^ 30 / (Λ ^ 26 * M ^ 4)) *
        Real.exp (-(4320 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3))) ∧
      ‖u₀‖ = 1 ∧ wStar ∈ Metric.closedBall wHat (6 * Λ / (ρ ^ 2 * α)) ∧
      w ∈ Metric.closedBall wHat (6 * Λ / (ρ ^ 2 * α)) ∧
      ⟪u₀, hessianPerturbedNLL D wStar SStar S w u₀⟫_ℝ <
        c * (α ^ 5 * ρ ^ 10 / Λ ^ 8) * Real.exp (-(45 * M ^ 4 * Λ ^ 4 / (ρ ^ 6 * α ^ 3))) := by
  set K : ℝ := 1 / 100; set S : Set ℝ := Set.Icc (-1 : ℝ) 1; set α : ℝ := (gaussianReal 0 1).real S
  have hα_bds := alpha_Icc_neg_one_one_bounds; have hα_pos : 0 < α := by linarith [hα_bds.1]
  set C_rhs : ℝ := c * α ^ 5 * K ^ 2 * Real.exp (-(45 * K ^ 2 / α ^ 3))
  set C_lhs : ℝ := 2 * Real.exp (3 / 2) * K ^ 2 * α ^ 2 / 36
  have hC_rhs_pos : 0 < C_rhs := by positivity
  set p : ℝ := min (1 / 4 : ℝ) (C_rhs / (2 * (C_lhs + 1)))
  have hp_pos : 0 < p := lt_min (by norm_num) (by positivity)
  have hp_lt_one : p < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hp_lt_ratio : p < C_rhs / (C_lhs + 1) := (min_le_right (1 / 4 : ℝ) _).trans_lt
    (div_lt_div_of_pos_left hC_rhs_pos (by positivity) (by linarith [show 0 ≤ C_lhs by positivity]))
  obtain ⟨hprob, _, _, hmass, hmom, hsg, hobs_eq, hcons⟩ :=
    twoDirac1D_setup (p := p) (K := K) hp_pos hp_lt_one.le (by norm_num [K]) (by norm_num [K])
  set D := twoDirac1D p K; set u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  set Λ : ℝ := Real.sqrt p * K; set M : ℝ := Real.sqrt (Real.sqrt p) * K; set ρ : ℝ := Λ
  have hΛ_pos : 0 < Λ := (by positivity); have hM_pos : 0 < M := by positivity
  have hΛ_sq : Λ ^ 2 = p * K ^ 2 := by dsimp [Λ]; rw [mul_pow, Real.sq_sqrt hp_pos.le]
  have hM4 : M ^ 4 = p * K ^ 4 := by
    dsimp [M]; rw [mul_pow, show (Real.sqrt (Real.sqrt p)) ^ 4 = ((Real.sqrt (Real.sqrt p)) ^ 2) ^ 2
      by ring, Real.sq_sqrt (Real.sqrt_nonneg p), Real.sq_sqrt hp_pos.le]
  set r : ℝ := 6 * Λ / (ρ ^ 2 * α); set wHat : EuclideanSpace ℝ (Fin 1) := r • u₀
  set w : EuclideanSpace ℝ (Fin 1) := (2 * r) • u₀; have hr_pos : 0 < r := by positivity
  set ε : ℝ := (1 / 3456 : ℝ) * (α ^ 17 * ρ ^ 30 / (Λ ^ 26 * M ^ 4)) *
    Real.exp (-(4320 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3)))
  have hwStar_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall wHat r := by
    rw [Metric.mem_closedBall, dist_zero_left, norm_smul, Real.norm_of_nonneg hr_pos.le, hu₀,
      mul_one]
  have hw_mem : w ∈ Metric.closedBall wHat r := by
    rw [Metric.mem_closedBall, dist_eq_norm, show w - wHat = r • u₀ by
      dsimp [w, wHat]; rw [← sub_smul]; congr 1; ring,
      norm_smul, Real.norm_of_nonneg hr_pos.le, hu₀, mul_one]
  have hSS_pos : 0 < (gaussianReal 0 1).real (S ∩ S) := by simpa only [inter_self] using hα_pos
  have hhess_lt : ⟪u₀, hessianPerturbedNLL D 0 S S w u₀⟫_ℝ <
      c * (α ^ 5 * ρ ^ 10 / Λ ^ 8) * Real.exp (-(45 * M ^ 4 * Λ ^ 4 / (ρ ^ 6 * α ^ 3))) := by
    rw [inner_hessianPerturbedNLL_apply measurableSet_Icc measurableSet_Icc hSS_pos hmom w u₀,
      hobs_eq, (twoDirac1D_integral hp_pos.le hp_lt_one.le _).2]
    simp only [inner_zero_left, inner_smul_left, starRingEnd_apply, star_trivial, smul_eq_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    have hμ_eq : ⟪w, K • u₀⟫_ℝ = 12 / (Real.sqrt p * α) := by
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
      dsimp [w, r, ρ, Λ]; field_simp [hp_pos.ne', show K ≠ 0 by norm_num [K], hα_pos.ne']; ring
    have hspα_pos : 0 < Real.sqrt p * α := by positivity
    have hsp_le : Real.sqrt p ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by
      linarith [min_le_left (1 / 4 : ℝ) (C_rhs / (2 * (C_lhs + 1)))]⟩
    have hspα_le : Real.sqrt p * α ≤ 1 / 2 :=
      (mul_le_mul hsp_le hα_bds.2.le hα_pos.le (by norm_num)).trans_eq (by ring)
    have hμ_ge : 2 ≤ ⟪w, K • u₀⟫_ℝ := hμ_eq ▸ (by norm_num : (2 : ℝ) ≤ 12 / (1 / 2)).trans
      (div_le_div_of_nonneg_left (by norm_num) hspα_pos hspα_le)
    have hden_ge : 6 / (Real.sqrt p * α) ≤ ⟪w, K • u₀⟫_ℝ - 1 := by
      rw [hμ_eq]; have := (one_le_div hspα_pos).mpr (by linarith : Real.sqrt p * α ≤ 6)
      linarith [show 12 / (Real.sqrt p * α) = 2 * (6 / (Real.sqrt p * α)) by ring]
    have hvar_bd := (variance_id_truncatedNormalMeasure_Icc_le hμ_ge).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) hden_ge 2))
    have hvar_eq : p * (variance id (truncatedNormalMeasure ⟪w, K • u₀⟫_ℝ 1 S) *
        (K * ⟪u₀, u₀⟫_ℝ) ^ 2) ≤ p ^ 2 * C_lhs := by
      rw [real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
      have hdiv_eq : 2 * Real.exp (3 / 2) / (6 / (Real.sqrt p * α)) ^ 2 =
          (2 * Real.exp (3 / 2) * α ^ 2 / 36) * p := by
        rw [div_pow, div_div_eq_mul_div, mul_pow, Real.sq_sqrt hp_pos.le]; ring
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hvar_bd (sq_nonneg K))
        hp_pos.le).trans_eq (by rw [hdiv_eq]; dsimp [C_lhs]; ring)
    have hrhs_eq : c * (α ^ 5 * ρ ^ 10 / Λ ^ 8) *
        Real.exp (-(45 * M ^ 4 * Λ ^ 4 / (ρ ^ 6 * α ^ 3))) = p * C_rhs := by
      dsimp [C_rhs, ρ]; rw [hM4, show Λ ^ 6 = (Λ ^ 2) ^ 3 by ring,
        show Λ ^ 4 = (Λ ^ 2) ^ 2 by ring, hΛ_sq]
      field_simp [hp_pos.ne', hα_pos.ne', hΛ_pos.ne', show K ≠ 0 by norm_num [K]]; exact hΛ_sq
    have hp_ineq : p ^ 2 * C_lhs < p * C_rhs := by
      have hlt := mul_lt_mul_of_pos_right hp_lt_ratio (by positivity : 0 < C_lhs + 1)
      rw [div_mul_cancel₀ _ (by positivity)] at hlt
      simpa only [← mul_assoc, ← sq] using mul_lt_mul_of_pos_left
        (lt_trans (lt_add_of_pos_right (p * C_lhs) hp_pos) (by linarith)) hp_pos
    exact (hvar_eq.trans_lt hp_ineq).trans_eq hrhs_eq.symm
  exact ⟨p, D, hprob, 0, wHat, w, u₀, S, S, α, Λ, M, ρ, ε, ⟨hp_pos, hp_lt_one⟩,
    measurableSet_Icc, measurableSet_Icc, hSS_pos, hmass, hmom, hΛ_pos, hM_pos, hsg, hcons,
    by positivity, by simp only [symmDiff_self, bot_eq_empty, responseMarginalMass_def,
      survivalProb_def, measureReal_empty, integral_zero]; positivity,
    le_rfl, hu₀, hwStar_mem, hw_mem, hhess_lt⟩
end SharpnessCounterexample
end Papers.arxiv_2602_12534
end
