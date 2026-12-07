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

public import Papers.arxiv_2602_12534.LocalStrongConvexity

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Gradient Norm Bound at the True Parameter and Minimizer Closeness

Gradient norm bound of $\nabla \widetilde{\mathcal{L}}_S(w^\star)$ at $w^\star$ (repaired
`lem:gradientNormBound`), 1D sharpness counterexample to pure $\Lambda^2$ scaling when
$\Lambda \ll 1$, existence and uniqueness of the constrained minimizer $w_{\min}$ on the
projection ball, and distance bound $\|w^\star - w_{\min}\|$ (`lem:closeness`) from *Linear
Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.12534».norm_gradPerturbedNLL_wStar_le` (`lem:gradientNormBound`)
- `Papers.«arxiv-2602.12534».norm_gradPerturbedNLL_wStar_le_of_radius_bound` (repaired
  `lem:gradientNormBound`)
- `Papers.«arxiv-2602.12534».counterexample_gradientNormBound_lambda_sq`
- `Papers.«arxiv-2602.12534».existsUnique_isMinOn_perturbedNLL_closedBall`
- `Papers.«arxiv-2602.12534».norm_wStar_sub_isMinOn_le_div`
- `Papers.«arxiv-2602.12534».norm_wStar_sub_isMinOn_le` (`lem:closeness`)

## Formalization notes

- `lem:gradientNormBound` (and propagated prefactor in `lem:closeness`):
  Combining the good-event and bad-event terms under the support radius bound scales as
  $(\Lambda + \Lambda^2)/\alpha$ rather than $\Lambda^2/\alpha$ when $\Lambda < 1$; see
  `counterexample_gradientNormBound_lambda_sq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open PaperLib.Optimization.FirstOrder
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

/-! ### Section 1: Gradient norm bound at `wStar` (`lem:gradientNormBound`) -/

section GradientNormBound

private lemma integral_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ := by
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
      field_simp [hA_pos.ne']; ring] at hq
    linarith [(div_le_iff₀ hA_pos).mp (sub_nonneg.mp hq)]

private lemma integral_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt ((∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ) :=
  Real.le_sqrt_of_sq_le (integral_mul_sq_le hf2 hg2 hfg)

private lemma abs_integral_id_truncatedNormalMeasure_le_of_subset_Icc (μ : ℝ) {T : Set ℝ}
    (hT : MeasurableSet T) (hpT : 0 < (gaussianReal μ 1).real T) {R : ℝ}
    (hTR : T ⊆ Set.Icc (-R) R) : |∫ z, z ∂(truncatedNormalMeasure μ 1 T)| ≤ R := by
  have hprob := isProbabilityMeasure_truncatedNormalMeasure_of_pos μ hpT
  exact ((Real.norm_eq_abs _).symm ▸ norm_integral_le_integral_norm _).trans ((integral_mono_ae
    ((memLp_id_truncatedNormalMeasure μ 1 T 1).integrable le_rfl).norm (integrable_const R)
    ((ae_mem_truncatedNormalMeasure μ hT).mono fun z hz ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_le]; exact hTR hz)).trans_eq (by simp))

private lemma norm_grad_indicator_le_sqrt {d : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ}
    {Λ M ε R_S : ℝ} (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hmom : HasFeatureMomentBounds D Λ M) (hε : 0 ≤ ε)
    (hZ_pos : 0 < expectedSurvivalProb D wStar SStar) {Δ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΔ_meas : Measurable Δ) (hΔ_bd : ∀ x, |Δ x| ≤ 2 * R_S)
    (hint_F : Integrable (fun x ↦ survivalProb x wStar SStar * |Δ x| * ‖x‖) D)
    (hdiff : ∫ x, survivalProb x wStar SStar * survivalProb x wStar (symmDiff SStar S) ∂D ≤
      expectedSurvivalProb D wStar SStar * ε)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) {K : ℝ} (hK : 0 ≤ K)
    (hpt : ∀ x ∈ E, (survivalProb x wStar SStar * |Δ x|) ^ 2 ≤
      K * (survivalProb x wStar SStar * survivalProb x wStar (symmDiff SStar S))) :
    (expectedSurvivalProb D wStar SStar)⁻¹ *
      ∫ x, E.indicator (fun x ↦ survivalProb x wStar SStar * |Δ x| * ‖x‖) x ∂D ≤
      Real.sqrt (K * (1 / expectedSurvivalProb D wStar SStar) * ε * (d : ℝ) * Λ ^ 2) := by
  set Z := expectedSurvivalProb D wStar SStar; have hΛ := hmom.1
  set fE := fun x ↦ E.indicator (fun x ↦ survivalProb x wStar SStar * |Δ x|) x
  have hfE_sq : Integrable (fun x ↦ fE x ^ 2) D := (integrable_const ((2 * R_S) ^ 2)).mono'
    ((((measurable_survivalProb wStar hSStar).mul
      (continuous_abs.measurable.comp hΔ_meas)).indicator hE).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [fE]
      by_cases hx : x ∈ E
      · rw [Set.indicator_of_mem hx]
        exact pow_le_pow_left₀ (mul_nonneg (survivalProb_nonneg _ _ _) (abs_nonneg _))
          ((mul_le_mul (survivalProb_le_one _ _ _) (hΔ_bd x) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _)) 2
      · rw [Set.indicator_of_notMem hx, zero_pow two_ne_zero]; positivity)
  have hfE_eq : E.indicator (fun x ↦ survivalProb x wStar SStar * |Δ x| * ‖x‖) =
      fun x ↦ fE x * ‖x‖ := funext fun x ↦ by by_cases hx : x ∈ E <;> simp [fE, hx]
  have hcs := integral_mul_le_sqrt hfE_sq hmom.integrable_norm_sq
    ((hint_F.indicator hE).congr (ae_of_all _ fun x ↦ congrFun hfE_eq x))
  have hfE2_le : ∫ x, fE x ^ 2 ∂D ≤ K * Z * ε := (integral_mono hfE_sq
    ((integrable_survivalProb_pow_mul (w := wStar) hSStar 1
      (integrable_survivalProb D wStar (hSStar.symmDiff hS))
      (fun _ ↦ survivalProb_nonneg _ _ _)).const_mul K) fun x ↦ by
    by_cases hx : x ∈ E
    · simpa [fE, hx] using hpt x hx
    · simp only [fE, Set.indicator_of_notMem hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact mul_nonneg hK (mul_nonneg (pow_nonneg (survivalProb_nonneg _ _ _) 1)
        (survivalProb_nonneg _ _ _))).trans (by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (by simpa only [pow_one] using hdiff) hK).trans_eq (by ring))
  have hnorm_sq := hmom.integral_norm_sq_le
  have hrad : Z⁻¹ ^ 2 * (K * Z * ε * ((d : ℝ) * Λ ^ 2)) = K * (1 / Z) * ε * (d : ℝ) * Λ ^ 2 := by
    calc Z⁻¹ ^ 2 * (K * Z * ε * ((d : ℝ) * Λ ^ 2)) =
          K * (Z⁻¹ * (Z⁻¹ * Z)) * ε * (d : ℝ) * Λ ^ 2 := by ring
      _ = K * (1 / Z) * ε * (d : ℝ) * Λ ^ 2 := by rw [inv_mul_cancel₀ hZ_pos.ne', mul_one, one_div]
  refine (le_of_eq (by rw [hfE_eq])).trans ((mul_le_mul_of_nonneg_left hcs
    (inv_nonneg.mpr hZ_pos.le)).trans ((by gcongr : Z⁻¹ * Real.sqrt ((∫ x, fE x ^ 2 ∂D) *
      ∫ x, ‖x‖ ^ 2 ∂D) ≤ Z⁻¹ * Real.sqrt ((K * Z * ε) * ((d : ℝ) * Λ ^ 2))).trans_eq (by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hZ_pos.le), ← Real.sqrt_mul (by positivity), hrad])))

/-- **Lemma 3.8 (`lem:gradientNormBound`, core bound)**: Under survival mass `α`, moment bounds
`Λ, M`, support bound `S ⊆ [-R_S, R_S]`, and symmetric-difference mass `≤ ε < α^3 / 8`,
`‖gradPerturbedNLL D wStar SStar S wStar‖ ≤
24 * Λ * √d * ε^(1/6) * (√((1/α) log(2/(α ε))) + R_S)`. -/
theorem norm_gradPerturbedNLL_wStar_le {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {α Λ M ε R_S : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hR_S : 0 ≤ R_S) (hS_bdd : S ⊆ Set.Icc (-R_S) R_S)
    (hε_pos : 0 < ε) (hε_lt : ε < α ^ 3 / 8)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε) :
    ‖gradPerturbedNLL D wStar SStar S wStar‖ ≤ 24 * Λ * Real.sqrt d * ε ^ (1 / 6 : ℝ) *
      (Real.sqrt ((1 / α) * Real.log (2 / (α * ε))) + R_S) := by
  set Z := expectedSurvivalProb D wStar SStar; have hα := hmass.1; have hα_lt := hmass.2.1
  have hZ_ge := hmass.2.2; have hΛ := hmom.1; have hZ_pos := hmass.expectedSurvivalProb_pos
  have hS0 := hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
  have hε_18 : ε < 1 / 8 := by
    have hα3 : α ^ 3 ≤ 1 := pow_le_one₀ hα.le hα_lt
    linarith
  have hε_13_lt : ε ^ (1 / 3 : ℝ) < 1 / 2 := (Real.rpow_lt_rpow hε_pos.le hε_18
    (by norm_num : (0 : ℝ) < 1 / 3)).trans_eq (by
      rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num)
  have hε_13_3 : (ε ^ (1 / 3 : ℝ)) ^ 3 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le]; norm_num
  have hε_16_2 : (ε ^ (1 / 6 : ℝ)) ^ 2 = ε ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε_pos.le]; norm_num
  have hlog_nn : 0 ≤ Real.log (2 / (α * ε)) :=
    Real.log_nonneg ((one_le_div (by positivity : 0 < α * ε)).mpr (by nlinarith))
  set pS := fun x ↦ survivalProb x wStar S; set pSStar := fun x ↦ survivalProb x wStar SStar
  set pSS := fun x ↦ survivalProb x wStar (S ∩ SStar)
  set pDiff := fun x ↦ survivalProb x wStar (symmDiff SStar S)
  set Δ := fun x ↦ (∫ z, z ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 S)) -
    ∫ y, y ∂(truncatedNormalMeasure ⟪wStar, x⟫_ℝ 1 (S ∩ SStar))
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ pSStar x * |Δ x| * ‖x‖
  have hpSStar_meas := measurable_survivalProb wStar hSStar
  have hpDiff_meas := measurable_survivalProb wStar (hSStar.symmDiff hS)
  have hΔ_meas : Measurable Δ :=
    (((continuous_integral_id_truncatedNormalMeasure hS hS0).comp
      (by fun_prop : Continuous fun x ↦ ⟪wStar, x⟫_ℝ)).sub
      ((continuous_integral_id_truncatedNormalMeasure (hS.inter hSStar) hSS).comp
        (by fun_prop : Continuous fun x ↦ ⟪wStar, x⟫_ℝ))).measurable
  have hΔ_bd : ∀ x, |Δ x| ≤ 2 * R_S := fun x ↦ (abs_sub _ _).trans (by
    linarith [abs_integral_id_truncatedNormalMeasure_le_of_subset_Icc ⟪wStar, x⟫_ℝ hS
      (gaussianReal_real_pos_of_zero_one_pos hS hS0 _) hS_bdd,
      abs_integral_id_truncatedNormalMeasure_le_of_subset_Icc ⟪wStar, x⟫_ℝ (hS.inter hSStar)
        (gaussianReal_real_pos_of_zero_one_pos (hS.inter hSStar) hSS _)
        (inter_subset_left.trans hS_bdd)])
  have hint_norm_D : Integrable F D := (hmom.integrable_norm.const_mul (2 * R_S)).mono'
    ((hpSStar_meas.mul (continuous_abs.measurable.comp hΔ_meas)).mul
      continuous_norm.measurable).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (survivalProb_nonneg _ _ _) (abs_nonneg _))
          (norm_nonneg _))]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul (survivalProb_le_one _ _ _) (hΔ_bd x)
          (abs_nonneg _) zero_le_one) (norm_nonneg _)).trans_eq (by ring))
  have hnorm_le : ‖gradPerturbedNLL D wStar SStar S wStar‖ ≤ Z⁻¹ * ∫ x, F x ∂D := by
    rw [gradPerturbedNLL_def]; refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [integral_obsFeatureMeasure_real D wStar hSStar, div_eq_inv_mul]
    simp_rw [gradLocalPerturbedNLL_def, norm_smul, Real.norm_eq_abs, ← mul_assoc]; dsimp only [F, Z]
  set E₁ : Set (EuclideanSpace ℝ (Fin d)) := {x | pSStar x < α * ε ^ (1 / 3 : ℝ)}
  set B : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | α * ε ^ (1 / 3 : ℝ) ≤ pSStar x ∧ pSStar x < 2 * pDiff x}
  set G : Set (EuclideanSpace ℝ (Fin d)) := (E₁ ∪ B)ᶜ
  have hE1_meas : MeasurableSet E₁ := measurableSet_lt hpSStar_meas measurable_const
  have hB_meas : MeasurableSet B := (measurableSet_le measurable_const hpSStar_meas).inter
    (measurableSet_lt hpSStar_meas (hpDiff_meas.const_mul 2))
  have hG_meas : MeasurableSet G := (hE1_meas.union hB_meas).compl
  have hsplit : ∫ x, F x ∂D = (∫ x, E₁.indicator F x ∂D) + (∫ x, B.indicator F x ∂D) +
      ∫ x, G.indicator F x ∂D := by
    have hpt : ∀ x, F x = (E₁.indicator F x + B.indicator F x) + G.indicator F x := fun x ↦ by
      by_cases h1 : x ∈ E₁
      · simp [h1, show x ∉ B from fun h ↦ not_lt_of_ge h.1 h1,
          show x ∉ G from fun h ↦ h (Or.inl h1)]
      · by_cases hB : x ∈ B <;> simp [h1, hB, G]
    have hint_EB : Integrable (fun x ↦ E₁.indicator F x + B.indicator F x) D :=
      (hint_norm_D.indicator hE1_meas).add (hint_norm_D.indicator hB_meas)
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add hint_EB (hint_norm_D.indicator hG_meas),
      integral_add (hint_norm_D.indicator hE1_meas) (hint_norm_D.indicator hB_meas)]
  have hE1_bd : Z⁻¹ * ∫ x, E₁.indicator F x ∂D ≤ 2 * Λ * Real.sqrt d * ε ^ (1 / 6 : ℝ) * R_S := by
    have hmono := integral_mono (hint_norm_D.indicator hE1_meas)
      (hmom.integrable_norm.const_mul (Z * ε ^ (1 / 3 : ℝ) * (2 * R_S))) fun x ↦ by
      by_cases hx : x ∈ E₁
      · rw [Set.indicator_of_mem hx]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul ((le_of_lt hx).trans
          (mul_le_mul_of_nonneg_right hZ_ge (by positivity))) (hΔ_bd x) (abs_nonneg _)
          (by positivity)) (norm_nonneg _)).trans_eq (by ring)
      · rw [Set.indicator_of_notMem hx]; positivity
    have hcs := integral_mul_le_sqrt
      (by simp : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) ^ 2) D)
      hmom.integrable_norm_sq (by simpa using hmom.integrable_norm :
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) * ‖x‖) D)
    simp only [one_mul, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
    have hcs_norm : ∫ x, ‖x‖ ∂D ≤ Λ * Real.sqrt d := hcs.trans ((Real.sqrt_le_sqrt
      hmom.integral_norm_sq_le).trans_eq (by rw [mul_comm (d : ℝ) _, Real.sqrt_mul (sq_nonneg Λ),
        Real.sqrt_sq hΛ]))
    have := Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith)
      (by norm_num : (1 / 6 : ℝ) ≤ 1 / 3)
    rw [integral_const_mul] at hmono
    have heq : Z⁻¹ * (Z * ε ^ (1 / 3 : ℝ) * (2 * R_S) * ∫ x, ‖x‖ ∂D) =
        2 * (∫ x, ‖x‖ ∂D) * ε ^ (1 / 3 : ℝ) * R_S := by
      dsimp only [Z] at *; field_simp [hZ_pos.ne']
    exact ((mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hZ_pos.le)).trans_eq heq).trans
      ((by gcongr : 2 * (∫ x, ‖x‖ ∂D) * ε ^ (1 / 3 : ℝ) * R_S ≤
        2 * (Λ * Real.sqrt d) * ε ^ (1 / 6 : ℝ) * R_S).trans_eq (by ring))
  have hdiff_eq : ∫ x, pSStar x * pDiff x ∂D ≤ Z * ε := by
    have hrm := hS_close
    rw [responseMarginalMass_def, integral_obsFeatureMeasure_real D wStar hSStar] at hrm
    exact ((div_le_iff₀ hZ_pos).mp hrm).trans_eq (mul_comm _ Z)
  have hB_bd : Z⁻¹ * ∫ x, B.indicator F x ∂D ≤ 2 * Λ * Real.sqrt d * ε ^ (1 / 6 : ℝ) * R_S := by
    have hεα_le : 2 * ε / α ≤ ε ^ (1 / 3 : ℝ) := by
      have hlt : ε ^ (1 / 3 : ℝ) < α / 2 := (pow_lt_pow_iff_left₀ (by positivity) (by positivity)
        (by norm_num : 3 ≠ 0)).mp (by rw [hε_13_3]; linarith)
      have hsq_le : (ε ^ (1 / 3 : ℝ)) ^ 2 ≤ α / 4 := by
        have hmul := mul_le_mul hε_13_lt.le hlt.le (by positivity) (by norm_num)
        linarith [show ε ^ (1 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) = (ε ^ (1 / 3 : ℝ)) ^ 2 by ring]
      have h2sq : 2 * (ε ^ (1 / 3 : ℝ)) ^ 2 ≤ α := by linarith
      exact (div_le_iff₀ hα).mpr ((mul_le_mul_of_nonneg_left h2sq (by positivity)).trans_eq'
        (by rw [show ε ^ (1 / 3 : ℝ) * (2 * (ε ^ (1 / 3 : ℝ)) ^ 2) = 2 * (ε ^ (1 / 3 : ℝ)) ^ 3 by
          ring, hε_13_3]))
    refine (norm_grad_indicator_le_sqrt hS hSStar hmom hε_pos.le hZ_pos hΔ_meas hΔ_bd hint_norm_D
      hdiff_eq hB_meas (by positivity : 0 ≤ 8 * R_S ^ 2) fun x hx ↦ ?_).trans
      ((Real.sqrt_le_sqrt (y := (2 * R_S) ^ 2 * ε ^ (1 / 3 : ℝ) * (d : ℝ) * Λ ^ 2) ?_).trans_eq ?_)
    · have h2 : pSStar x ^ 2 ≤ 2 * (pSStar x * pDiff x) := by
        nlinarith [hx.2.le, survivalProb_nonneg x wStar SStar]
      have hΔ2 : |Δ x| ^ 2 ≤ 4 * R_S ^ 2 :=
        (pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd x) 2).trans_eq (by ring)
      rw [mul_pow]; exact (mul_le_mul h2 hΔ2 (sq_nonneg _) (mul_nonneg zero_le_two
        (mul_nonneg (survivalProb_nonneg _ _ _) (survivalProb_nonneg _ _ _)))).trans_eq (by ring)
    · have hZε : 2 * ε / Z ≤ ε ^ (1 / 3 : ℝ) :=
        (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * ε) hα hZ_ge).trans hεα_le
      calc 8 * R_S ^ 2 * (1 / Z) * ε * (d : ℝ) * Λ ^ 2
          = (2 * R_S) ^ 2 * (2 * ε / Z) * (d : ℝ) * Λ ^ 2 := by ring
        _ ≤ (2 * R_S) ^ 2 * ε ^ (1 / 3 : ℝ) * (d : ℝ) * Λ ^ 2 := by gcongr
    · rw [← hε_16_2, show (2 * R_S) ^ 2 * (ε ^ (1 / 6 : ℝ)) ^ 2 * (d : ℝ) * Λ ^ 2 =
        (2 * Λ * ε ^ (1 / 6 : ℝ) * R_S) ^ 2 * (d : ℝ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity)]; ring
  have hG_bd : Z⁻¹ * ∫ x, G.indicator F x ∂D ≤
      20 * Λ * Real.sqrt d * ε ^ (1 / 6 : ℝ) * Real.sqrt ((1 / α) * Real.log (2 / (α * ε))) := by
    refine (norm_grad_indicator_le_sqrt hS hSStar hmom hε_pos.le hZ_pos hΔ_meas hΔ_bd hint_norm_D
      hdiff_eq hG_meas (by positivity : 0 ≤ 288 * Real.log (2 / (α * ε))) fun x hx ↦ ?_).trans
      ((Real.sqrt_le_sqrt (y := 400 * ((1 / α) * Real.log (2 / (α * ε))) *
        ε ^ (1 / 3 : ℝ) * (d : ℝ) * Λ ^ 2) ?_).trans_eq ?_)
    · have hnot1 : α * ε ^ (1 / 3 : ℝ) ≤ pSStar x := not_lt.mp fun h ↦ hx (Or.inl h)
      have hnotB : 2 * pDiff x ≤ pSStar x := not_lt.mp fun h ↦ hx (Or.inr ⟨hnot1, h⟩)
      have hpSStar_pos : 0 < pSStar x := (by positivity : 0 < α * ε ^ (1 / 3 : ℝ)).trans_le hnot1
      have hpSS_pos := gaussianReal_real_pos_of_zero_one_pos (hS.inter hSStar) hSS ⟪wStar, x⟫_ℝ
      have hpS_pos : 0 < pS x := gaussianReal_real_pos_of_zero_one_pos hS hS0 ⟪wStar, x⟫_ℝ
      have hsub1 : pSStar x ≤ pSS x + pDiff x := (measureReal_mono (fun z hz ↦ by
        by_cases hzS : z ∈ S <;> simp [Set.mem_symmDiff, hz, hzS] :
          SStar ⊆ (S ∩ SStar) ∪ symmDiff SStar S) (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)
      have hsub2 : pS x ≤ pSS x + pDiff x := (measureReal_mono (fun z hz ↦ by
        by_cases hzS : z ∈ SStar <;> simp [Set.mem_symmDiff, hz, hzS] :
          S ⊆ (S ∩ SStar) ∪ symmDiff SStar S) (measure_ne_top _ _)).trans
        (measureReal_union_le _ _)
      have hpSS_ge : pSStar x / 2 ≤ pSS x := by linarith
      have hpS_ge : α * ε ^ (1 / 3 : ℝ) / 2 ≤ pS x := (by linarith :
        α * ε ^ (1 / 3 : ℝ) / 2 ≤ pSStar x / 2).trans
        (hpSS_ge.trans (measureReal_mono inter_subset_left (measure_ne_top _ _)))
      have hlog1 : 1 + Real.log (1 / pS x) ≤ Real.log (2 / (α * ε)) := by
        have hε23 : (ε ^ (1 / 3 : ℝ)) ^ 2 ≤ 1 / 4 :=
          (pow_le_pow_left₀ (by positivity) hε_13_lt.le 2).trans_eq (by norm_num)
        have hexp_mul : Real.exp 1 * (ε ^ (1 / 3 : ℝ)) ^ 2 ≤ 1 :=
          (mul_le_mul Real.exp_one_lt_three.le hε23 (by positivity) (by positivity)).trans
            (by norm_num)
        have hdiv : Real.exp 1 * (2 / (α * ε ^ (1 / 3 : ℝ))) =
            (Real.exp 1 * (ε ^ (1 / 3 : ℝ)) ^ 2) * (2 / (α * ε)) := by
          simp_rw [← mul_div_assoc]; rw [div_eq_div_iff (by positivity) (by positivity)]
          rw [show Real.exp 1 * (ε ^ (1 / 3 : ℝ)) ^ 2 * 2 * (α * ε ^ (1 / 3 : ℝ)) =
            2 * Real.exp 1 * α * (ε ^ (1 / 3 : ℝ)) ^ 3 by ring, hε_13_3]; ring
        have hle_exp : Real.exp 1 * (1 / pS x) ≤ 2 / (α * ε) :=
          ((mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (by positivity) hpS_ge).trans_eq
            (by ring)) (Real.exp_nonneg _)).trans_eq hdiv).trans
            ((mul_le_mul_of_nonneg_right hexp_mul (by positivity)).trans_eq (one_mul _))
        simpa only [Real.log_mul (Real.exp_pos 1).ne' (one_div_pos.mpr hpS_pos).ne', Real.log_exp]
          using Real.log_le_log (by positivity) hle_exp
      have hcmp := abs_mean_truncatedNormalMeasure_sub_le_of_subset ⟪wStar, x⟫_ℝ (hS.inter hSStar)
        hS inter_subset_left hpSS_pos
      dsimp only at hcmp; rw [abs_sub_comm] at hcmp
      change |Δ x| ≤ 12 * Real.sqrt ((1 + Real.log (1 / pS x)) * Real.log (pS x / pSS x)) at hcmp
      have hlog2 : Real.log (pS x / pSS x) ≤ 2 * pDiff x / pSStar x :=
        (Real.log_le_sub_one_of_pos (div_pos hpS_pos hpSS_pos)).trans (by
          rw [div_sub_one hpSS_pos.ne']
          exact (div_le_div_of_nonneg_right (by linarith : pS x - pSS x ≤ pDiff x)
            hpSS_pos.le).trans ((div_le_div_of_nonneg_left (survivalProb_nonneg _ _ _)
              (by positivity) hpSS_ge).trans_eq (by ring)))
      have hnn1 : 0 ≤ 1 + Real.log (1 / pS x) := by
        linarith [Real.log_nonneg ((one_le_div hpS_pos).mpr (survivalProb_le_one x wStar S))]
      have hnn2 : 0 ≤ Real.log (pS x / pSS x) := Real.log_nonneg ((one_le_div hpSS_pos).mpr
        (measureReal_mono inter_subset_left (measure_ne_top _ _)))
      have hΔ_sq : Δ x ^ 2 ≤ 144 * ((1 + Real.log (1 / pS x)) * Real.log (pS x / pSS x)) := by
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hcmp 2
        rwa [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hnn1 hnn2),
          show (12 : ℝ) ^ 2 = 144 by norm_num] at hsq
      rw [mul_pow, sq_abs]
      refine (mul_le_mul_of_nonneg_left (hΔ_sq.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hlog1 hlog2 hnn2 hlog_nn) (by norm_num))) (sq_nonneg _)).trans_eq ?_
      field_simp [hpSStar_pos.ne']; ring
    · have hε_le_13 : ε ≤ ε ^ (1 / 3 : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hε_pos (by linarith)
          (by norm_num : (1 / 3 : ℝ) ≤ 1)
      have hZ_inv : 1 / Z ≤ 1 / α := one_div_le_one_div_of_le hα hZ_ge
      calc 288 * Real.log (2 / (α * ε)) * (1 / Z) * ε * (d : ℝ) * Λ ^ 2
          ≤ 400 * Real.log (2 / (α * ε)) * (1 / α) * ε ^ (1 / 3 : ℝ) * (d : ℝ) * Λ ^ 2 := by
            gcongr; norm_num
        _ = 400 * ((1 / α) * Real.log (2 / (α * ε))) * ε ^ (1 / 3 : ℝ) * (d : ℝ) * Λ ^ 2 := by
            ring
    · rw [← hε_16_2, show 400 * ((1 / α) * Real.log (2 / (α * ε))) * (ε ^ (1 / 6 : ℝ)) ^ 2 *
        (d : ℝ) * Λ ^ 2 = (20 * Λ * ε ^ (1 / 6 : ℝ)) ^ 2 * (d : ℝ) *
        ((1 / α) * Real.log (2 / (α * ε))) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  set u := Λ * Real.sqrt d * ε ^ (1 / 6 : ℝ) * R_S
  set v := Λ * Real.sqrt d * ε ^ (1 / 6 : ℝ) * Real.sqrt ((1 / α) * Real.log (2 / (α * ε)))
  have hu : 0 ≤ u := by positivity
  have hv : 0 ≤ v := by positivity
  calc ‖gradPerturbedNLL D wStar SStar S wStar‖ ≤ Z⁻¹ * ∫ x, F x ∂D := hnorm_le
    _ = Z⁻¹ * ∫ x, E₁.indicator F x ∂D + Z⁻¹ * ∫ x, B.indicator F x ∂D +
          Z⁻¹ * ∫ x, G.indicator F x ∂D := by rw [hsplit, mul_add, mul_add]
    _ ≤ 2 * u + 2 * u + 20 * v := add_le_add (add_le_add (hE1_bd.trans_eq (by dsimp [u]; ring))
          (hB_bd.trans_eq (by dsimp [u]; ring))) (hG_bd.trans_eq (by dsimp [v]; ring))
    _ ≤ 24 * Λ * Real.sqrt d * ε ^ (1 / 6 : ℝ) *
          (Real.sqrt ((1 / α) * Real.log (2 / (α * ε))) + R_S) :=
          (by linarith : 2 * u + 2 * u + 20 * v ≤ 24 * u + 24 * v).trans_eq (by dsimp [u, v]; ring)

/-- **Repaired Lemma 3.8 (`lem:gradientNormBound`)**: Plugging the support radius bound
$R_S \le C_R (1 + \|w^\star\|) (\|\mathbb{E}_{\mathcal{D}} x\| + \sigma + \Lambda/\alpha)
\sqrt{\log(1/\varepsilon)}$ gives a bound scaling as $(\Lambda + \Lambda^2)/\alpha$. -/
theorem norm_gradPerturbedNLL_wStar_le_of_radius_bound {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {α Λ M ε R_S σ : ℝ} (C_R : ℝ)
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hσ : 1 ≤ σ) (hC_R : 0 < C_R) (hR_S : 0 ≤ R_S)
    (hS_bdd : S ⊆ Set.Icc (-R_S) R_S)
    (hR_S_le : R_S ≤ C_R * (1 + ‖wStar‖) * (‖∫ x, x ∂D‖ + σ + Λ / α) *
      Real.sqrt (Real.log (1 / ε)))
    (hε_pos : 0 < ε) (hε_lt : ε < α ^ 3 / 8)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε) :
    ‖gradPerturbedNLL D wStar SStar S wStar‖ ≤
      24 * (1 + C_R) * ((Λ + Λ ^ 2) / α) * (1 + ‖wStar‖) * (‖∫ x, x ∂D‖ + σ) *
        Real.sqrt d * ε ^ (1 / 6 : ℝ) * Real.sqrt (Real.log (2 / (α * ε))) := by
  have hα := hmass.1; have hα_lt := hmass.2.1; have hΛ := hmom.1; set μ_norm := ‖∫ x, x ∂D‖
  have hμσ1 : 1 ≤ μ_norm + σ := by linarith [norm_nonneg (∫ x, x ∂D)]
  have hlog_le := Real.log_le_log (one_div_pos.mpr hε_pos) (div_le_div₀ (by norm_num) (by norm_num)
    (by positivity) (by nlinarith [sq_nonneg α]) : 1 / ε ≤ 2 / (α * ε))
  have hsqrt_α : Real.sqrt (1 / α) ≤ 1 / α := Real.sqrt_le_iff.mpr ⟨by positivity, by
    rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (sq_pos_of_pos hα) (by nlinarith)⟩
  have hterm1 : Λ * Real.sqrt ((1 / α) * Real.log (2 / (α * ε))) ≤
      ((Λ + Λ ^ 2) / α) * (1 + ‖wStar‖) * (μ_norm + σ) * Real.sqrt (Real.log (2 / (α * ε))) := by
    rw [Real.sqrt_mul (one_div_nonneg.mpr hα.le), ← mul_assoc]
    have h1 : Λ * Real.sqrt (1 / α) ≤ (Λ + Λ ^ 2) / α :=
      (mul_le_mul_of_nonneg_left hsqrt_α hΛ).trans
        (by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith [sq_nonneg Λ]) hα.le)
    exact mul_le_mul_of_nonneg_right (h1.trans ((le_mul_of_one_le_right (by positivity)
      (by linarith [norm_nonneg wStar])).trans (le_mul_of_one_le_right (by positivity) hμσ1)))
      (Real.sqrt_nonneg _)
  have hterm2 : Λ * R_S ≤ C_R * ((Λ + Λ ^ 2) / α) * (1 + ‖wStar‖) * (μ_norm + σ) *
      Real.sqrt (Real.log (2 / (α * ε))) := by
    have hΛ_sum : Λ * (μ_norm + σ + Λ / α) ≤ ((Λ + Λ ^ 2) / α) * (μ_norm + σ) := by
      have h1 := mul_le_mul_of_nonneg_right (le_div_self hΛ hα hα_lt)
        (by positivity : 0 ≤ μ_norm + σ)
      have h2 := le_mul_of_one_le_right (by positivity : 0 ≤ Λ ^ 2 / α) hμσ1
      linarith [show Λ * (μ_norm + σ + Λ / α) = Λ * (μ_norm + σ) + Λ ^ 2 / α by ring,
        show ((Λ + Λ ^ 2) / α) * (μ_norm + σ) =
          (Λ / α) * (μ_norm + σ) + (Λ ^ 2 / α) * (μ_norm + σ) by ring]
    have := hC_R.le; have := Real.sqrt_le_sqrt hlog_le
    exact (((mul_le_mul_of_nonneg_left hR_S_le hΛ).trans_eq (by ring)).trans
      (by gcongr : C_R * (1 + ‖wStar‖) * (Λ * (μ_norm + σ + Λ / α)) *
        Real.sqrt (Real.log (1 / ε)) ≤ C_R * (1 + ‖wStar‖) *
        (((Λ + Λ ^ 2) / α) * (μ_norm + σ)) * Real.sqrt (Real.log (2 / (α * ε))))).trans_eq
      (by ring)
  exact ((norm_gradPerturbedNLL_wStar_le hS hSStar hSS hmass hmom hR_S hS_bdd hε_pos hε_lt
    hS_close).trans_eq (by ring)).trans ((by gcongr; linarith :
    24 * Real.sqrt d * ε ^ (1 / 6 : ℝ) * (Λ * Real.sqrt ((1 / α) * Real.log (2 / (α * ε))) +
      Λ * R_S) ≤ 24 * Real.sqrt d * ε ^ (1 / 6 : ℝ) * ((1 + C_R) * ((Λ + Λ ^ 2) / α) *
        (1 + ‖wStar‖) * (μ_norm + σ) * Real.sqrt (Real.log (2 / (α * ε))))).trans_eq (by ring))

private lemma gaussianReal_Icc_le_const_mul {μ a b c : ℝ} (hab : a ≤ b)
    (hpt : ∀ z ∈ Set.Icc a b, gaussianPDFReal μ 1 z ≤ c) :
    (gaussianReal μ 1).real (Set.Icc a b) ≤ c * (b - a) := by
  have hmeas : MeasurableSet (Set.Icc a b) := measurableSet_Icc
  rw [gaussianReal_real_eq_integral_indicator μ hmeas]
  have hle := integral_mono ((integrable_gaussianPDFReal μ 1).indicator hmeas)
    ((integrableOn_const (hs := measure_Icc_lt_top.ne) :
      IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc a b)).integrable_indicator hmeas) fun z ↦ by
      by_cases hz : z ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; exact hpt z hz
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  nth_rw 2 [integral_indicator hmeas] at hle
  rwa [setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm] at hle

/-- **Counterexample to `Λ^2` scaling in `lem:gradientNormBound`**: For any constant `C > 0`,
taking `d = 1`, `wStar = 0`, `SStar = [-1, 1]`, `S = [-1, 1] ∪ [4, 5]`, and `D = δ_{Λ e_1}`
with `Λ` sufficiently small violates any bound proportional to `Λ^2 / α` even though all
assumptions of `lem:gradientNormBound` (including `IsSubGaussianFeature D 1` and the support
radius bound with `C_R = 5`, `σ = 1`) hold. -/
theorem counterexample_gradientNormBound_lambda_sq (C : ℝ) (hC : 0 < C) :
    ∃ (D : Measure (EuclideanSpace ℝ (Fin 1))) (_ : IsProbabilityMeasure D)
      (wStar : EuclideanSpace ℝ (Fin 1)) (SStar S : Set ℝ) (α Λ M ρ ε R_S σ C_R : ℝ),
      MeasurableSet S ∧ MeasurableSet SStar ∧ 0 < (gaussianReal 0 1).real (S ∩ SStar) ∧
      HasSurvivalMass D wStar SStar α ∧ HasFeatureMomentBounds D Λ M ∧
      0 < Λ ∧ 0 < M ∧ IsSubGaussianFeature D 1 ∧ HasIdentifiableObsSecondMoment D wStar SStar ρ ∧
      1 ≤ σ ∧ 0 < C_R ∧ 0 ≤ R_S ∧ S ⊆ Set.Icc (-R_S) R_S ∧
      R_S ≤ C_R * (1 + ‖wStar‖) * (‖∫ x, x ∂D‖ + σ + Λ / α) * Real.sqrt (Real.log (1 / ε)) ∧
      0 < ε ∧ ε < α ^ 3 / 8 ∧ responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε ∧
      C * (Λ ^ 2 / α) * (1 + ‖wStar‖) * (‖∫ x, x ∂D‖ + σ) *
        Real.sqrt (1 : ℝ) * ε ^ (1 / 6 : ℝ) * Real.sqrt (Real.log (2 / (α * ε))) <
        ‖gradPerturbedNLL D wStar SStar S wStar‖ := by
  set SStar : Set ℝ := Set.Icc (-1 : ℝ) 1; set T : Set ℝ := Set.Icc (4 : ℝ) 5
  set S : Set ℝ := SStar ∪ T; set α : ℝ := (gaussianReal 0 1).real SStar
  set ε : ℝ := (gaussianReal 0 1).real T; have hα_bds := alpha_Icc_neg_one_one_bounds
  have hSStar_meas : MeasurableSet SStar := measurableSet_Icc
  have hT_meas : MeasurableSet T := measurableSet_Icc; have hS_meas := hSStar_meas.union hT_meas
  have hα_pos : 0 < α := (by norm_num : (0 : ℝ) < 1 / 3).trans_le hα_bds.1
  have hSS_eq : S ∩ SStar = SStar := by ext z; simp [S]
  have hSS_pos : 0 < (gaussianReal 0 1).real (S ∩ SStar) := hSS_eq.symm ▸ hα_pos
  have hε_pos : 0 < ε := (by positivity : 0 < ((Real.sqrt (2 * π))⁻¹ * Real.exp (-25 / 2)) *
    (5 - 4)).trans_le (gaussianReal_Icc_ge_const_mul (by norm_num) fun z ⟨h1, h2⟩ ↦ by
      rw [gaussianPDFReal_zero_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity))
  have hε_le : ε ≤ 1 / 512 := (gaussianReal_Icc_le_const_mul (a := 4) (b := 5) (c := 1 / 512)
    (by norm_num) fun z ⟨h1, _⟩ ↦ by
      rw [gaussianPDFReal_zero_one]
      have hsq := Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi] : (2 : ℝ) ^ 2 ≤ 2 * π)
      have hinv_pi : (Real.sqrt (2 * π))⁻¹ ≤ 1 / 2 :=
        (inv_anti₀ zero_lt_two hsq).trans_eq (by norm_num)
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp8 : (256 : ℝ) ≤ Real.exp 8 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2e 8
        rw [← Real.exp_nat_mul] at h; norm_num at h; exact h
      have hneg8 : -(z ^ 2 / 2) ≤ -8 := by nlinarith [h1]
      have h2 : Real.exp (-(z ^ 2 / 2)) ≤ 1 / 256 := (Real.exp_le_exp.mpr hneg8).trans
        (by rw [Real.exp_neg, show (1 / 256 : ℝ) = (256 : ℝ)⁻¹ by norm_num]
            exact inv_anti₀ (by norm_num) hexp8)
      exact (mul_le_mul hinv_pi h2 (Real.exp_nonneg _) (by norm_num)).trans_eq
        (by norm_num)).trans_eq (by norm_num)
  have hε_lt : ε < α ^ 3 / 8 := by linarith [pow_le_pow_left₀ (by norm_num) hα_bds.1 3]
  have hsqrt_log_ge : 1 ≤ Real.sqrt (Real.log (1 / ε)) := Real.le_sqrt_of_sq_le (by
    have := (le_div_iff₀ hε_pos).mpr (by linarith : 512 * ε ≤ 1)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_three] : Real.exp 1 ≤ 1 / ε))
  have hdisj : Disjoint SStar T := Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hSStar_zero : ∫ z, SStar.indicator (fun z ↦ z * gaussianPDFReal 0 1 z) z = 0 := by
    rw [integral_indicator hSStar_meas, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun z ↦ z * gaussianPDFReal 0 1 z)
    rw [show (fun x : ℝ ↦ -x * gaussianPDFReal 0 1 (-x)) = fun x ↦ -(x * gaussianPDFReal 0 1 x)
      from funext fun x ↦ by simp [gaussianPDFReal_zero_one], neg_neg,
      intervalIntegral.integral_neg] at hneg; linarith
  have hmean_SStar : ∫ z, z ∂(truncatedNormalMeasure 0 1 SStar) = 0 := by
    rw [integral_truncatedNormalMeasure_eq_indicator 0 hSStar_meas, hSStar_zero, mul_zero]
  set mS : ℝ := ∫ z, z ∂(truncatedNormalMeasure 0 1 S)
  have hmS_lb : 4 * ε / (α + ε) ≤ mS := by
    have hprob_S : (gaussianReal 0 1).real S = α + ε := by
      dsimp only [α, ε]; rw [gaussianReal_real_eq_integral_indicator 0 hS_meas,
        gaussianReal_real_eq_integral_indicator 0 hSStar_meas,
        gaussianReal_real_eq_integral_indicator 0 hT_meas]
      simp_rw [Set.indicator_union_of_disjoint hdisj]
      exact integral_add ((integrable_gaussianPDFReal 0 1).indicator hSStar_meas)
        ((integrable_gaussianPDFReal 0 1).indicator hT_meas)
    have hint_id_g : Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) := by
      have h1 := (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
      rw [integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero] at h1
      exact h1.congr (ae_of_all _ fun z ↦ by simp [smul_eq_mul, mul_comm])
    have hnum_ge : 4 * ε ≤ ∫ z, S.indicator (fun z ↦ z * gaussianPDFReal 0 1 z) z := by
      dsimp only [S, ε]; simp_rw [Set.indicator_union_of_disjoint hdisj]
      rw [integral_add (hint_id_g.indicator hSStar_meas) (hint_id_g.indicator hT_meas),
        hSStar_zero, zero_add, gaussianReal_real_eq_integral_indicator 0 hT_meas,
        ← integral_const_mul]
      exact integral_mono ((integrable_gaussianPDFReal 0 1).indicator hT_meas |>.const_mul 4)
        (hint_id_g.indicator hT_meas) fun z ↦ by
          by_cases hz : z ∈ T
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
            exact mul_le_mul_of_nonneg_right hz.1 (gaussianPDFReal_nonneg 0 1 z)
          · simp [hz]
    dsimp only [mS]; rw [integral_truncatedNormalMeasure_eq_indicator 0 hS_meas, hprob_S,
      div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left hnum_ge (inv_nonneg.mpr (by positivity))
  have hmS_pos : 0 < mS := lt_of_lt_of_le (by positivity) hmS_lb
  have hlog2_pos : 0 < Real.log (2 / (α * ε)) :=
    Real.log_pos ((one_lt_div (by positivity : 0 < α * ε)).mpr (by nlinarith [hα_bds.2]))
  set C_eff : ℝ := C * (1 / α) * (3 / 2) * ε ^ (1 / 6 : ℝ) * Real.sqrt (Real.log (2 / (α * ε)))
  have hC_eff_pos : 0 < C_eff := by positivity
  set Λ : ℝ := min (1 / 2) (mS / (2 * C_eff))
  have hΛ_pos : 0 < Λ := lt_min (by norm_num) (by positivity)
  obtain ⟨hprob, _, _, hmass, hmom, hsg, hobs_eq, hcons⟩ :=
    twoDirac1D_setup (p := 1) (K := Λ) zero_lt_one le_rfl hΛ_pos (min_le_left _ _)
  set D := twoDirac1D 1 Λ; set u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀]
  have hD_mean_norm : ‖∫ x, x ∂D‖ = Λ := by
    rw [(twoDirac1D_integral (K := Λ) zero_le_one le_rfl (fun x ↦ x)).2]
    simp [u₀, norm_smul, Real.norm_of_nonneg hΛ_pos.le, hu₀]
  have hsymm : symmDiff SStar S = T := by
    ext z; simp only [S, symmDiff, Set.mem_union, Set.mem_sdiff, SStar, T, Set.mem_Icc]
    exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1 | h1, h2⟩) <;> [exact absurd (Or.inl h1) h2;
      exact absurd h1 h2; exact h1], fun hz ↦ Or.inr ⟨Or.inr hz, fun h1 ↦ by linarith [h1.2, hz.1]⟩⟩
  have hrm : responseMarginalMass D 0 0 SStar (symmDiff SStar S) ≤ ε := by
    rw [responseMarginalMass_def, hsymm, show (fun x : EuclideanSpace ℝ (Fin 1) ↦
        survivalProb x 0 T) = fun _ ↦ ε from funext fun _ ↦ by
      rw [survivalProb_def, inner_zero_left], hobs_eq (fun _ ↦ ε),
      (twoDirac1D_integral (K := Λ) zero_le_one le_rfl (fun _ ↦ ε)).2]; simp
  have hS_bdd : S ⊆ Set.Icc (-5 : ℝ) 5 := fun _ hz ↦ by
    rcases hz with ⟨_, _⟩ | ⟨_, _⟩ <;> exact ⟨by linarith, by linarith⟩
  have hR_le : (5 : ℝ) ≤ 5 * (1 + ‖(0 : EuclideanSpace ℝ (Fin 1))‖) *
      (‖∫ x, x ∂D‖ + 1 + Λ / α) * Real.sqrt (Real.log (1 / ε)) := by
    rw [norm_zero, add_zero, hD_mean_norm]
    have h1 : (1 : ℝ) ≤ Λ + 1 + Λ / α := by linarith [show 0 ≤ Λ / α by positivity]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 5),
      mul_le_mul_of_nonneg_left hsqrt_log_ge (by positivity : 0 ≤ 5 * (Λ + 1 + Λ / α))]
  have hgrad_lb : mS * Λ ≤ ‖gradPerturbedNLL D 0 SStar S 0‖ := by
    set Dobs := obsFeatureMeasure D 0 SStar
    rw [gradPerturbedNLL_def, show (fun x ↦ gradLocalPerturbedNLL 0 0 x SStar S) =
        fun x ↦ mS • x from funext fun x ↦ by
          rw [gradLocalPerturbedNLL_def, inner_zero_left, hSS_eq, hmean_SStar, sub_zero],
      integral_smul, norm_smul, Real.norm_of_nonneg hmS_pos.le]
    have hcomm := (innerSL ℝ u₀).integral_comp_comm
      (integrable_obsFeatureMeasure (wStar := 0) hSStar_meas
        (twoDirac1D_integral (K := Λ) zero_le_one le_rfl id).1)
    simp only [id_eq, innerSL_apply_apply] at hcomm
    have hinner : ⟪∫ x, x ∂Dobs, u₀⟫_ℝ = Λ := by
      rw [real_inner_comm, ← hcomm, show (fun x ↦ ⟪u₀, x⟫_ℝ) = fun x ↦ ⟪x, u₀⟫_ℝ from
          funext fun x ↦ real_inner_comm _ _, hobs_eq (fun x ↦ ⟪x, u₀⟫_ℝ),
        (twoDirac1D_integral (K := Λ) zero_le_one le_rfl (fun x ↦ ⟪x, u₀⟫_ℝ)).2,
        show EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = u₀ from rfl]
      simp only [sub_self, zero_smul, one_smul, zero_add, inner_smul_left, starRingEnd_apply,
        star_trivial, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left ((abs_of_pos hΛ_pos ▸ hinner ▸
      abs_real_inner_le_norm (∫ x, x ∂Dobs) u₀).trans_eq (by rw [hu₀, mul_one])) hmS_pos.le
  have hstrict : C * (Λ ^ 2 / α) * (1 + ‖(0 : EuclideanSpace ℝ (Fin 1))‖) *
      (‖∫ x, x ∂D‖ + 1) * Real.sqrt (1 : ℝ) * ε ^ (1 / 6 : ℝ) *
      Real.sqrt (Real.log (2 / (α * ε))) < ‖gradPerturbedNLL D 0 SStar S 0‖ := by
    rw [norm_zero, add_zero, hD_mean_norm, Real.sqrt_one, mul_one]
    have h1 : C * (Λ ^ 2 / α) * 1 * (Λ + 1) * ε ^ (1 / 6 : ℝ) *
        Real.sqrt (Real.log (2 / (α * ε))) ≤ (Λ * C_eff) * Λ :=
      (by gcongr; linarith [min_le_left (1 / 2) (mS / (2 * C_eff))] : C * (Λ ^ 2 / α) * 1 *
        (Λ + 1) * ε ^ (1 / 6 : ℝ) * Real.sqrt (Real.log (2 / (α * ε))) ≤ C * (Λ ^ 2 / α) * 1 *
        (3 / 2) * ε ^ (1 / 6 : ℝ) * Real.sqrt (Real.log (2 / (α * ε)))).trans_eq
        (by dsimp [C_eff]; ring)
    have h3 : Λ * C_eff ≤ mS / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
      hC_eff_pos.le).trans_eq (by field_simp [hC_eff_pos.ne'])
    exact (h1.trans_lt (mul_lt_mul_of_pos_right (by linarith) hΛ_pos)).trans_le hgrad_lb
  exact ⟨D, hprob, 0, SStar, S, α, Λ, Λ, Λ, ε, 5, 1, 5, hS_meas, hSStar_meas, hSS_pos,
    by simpa using hmass, by simpa using hmom, hΛ_pos, hΛ_pos, hsg, by simpa using hcons, le_rfl,
    by norm_num, by norm_num, hS_bdd, hR_le, hε_pos, hε_lt, hrm, hstrict⟩

end GradientNormBound

/-! ### Section 2: Constrained minimizer uniqueness and closeness (`lem:closeness`) -/

section MinimizerCloseness

private lemma inner_grad_sub_nonneg_of_isMinOn {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {Λ M : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmom : HasFeatureMomentBounds D Λ M)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Convex ℝ s)
    {wMin y : EuclideanSpace ℝ (Fin d)} (hwMin : wMin ∈ s) (hy : y ∈ s)
    (hmin : IsMinOn (perturbedNLL D wStar SStar S) s wMin) :
    0 ≤ ⟪gradPerturbedNLL D wStar SStar S wMin, y - wMin⟫_ℝ := by
  have hp : HasDerivAt (fun t : ℝ ↦ wMin + t • (y - wMin)) (y - wMin) (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - wMin)).const_add wMin
  have hf : HasFDerivAt (perturbedNLL D wStar SStar S)
      (innerSL ℝ (gradPerturbedNLL D wStar SStar S wMin)) (wMin + (0 : ℝ) • (y - wMin)) := by
    rw [zero_smul, add_zero]
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_perturbedNLL (wStar := wStar) hS hSStar hSS hmom wMin)
  have hφ : HasDerivAt (fun t : ℝ ↦ perturbedNLL D wStar SStar S (wMin + t • (y - wMin)))
      ⟪gradPerturbedNLL D wStar SStar S wMin, y - wMin⟫_ℝ (0 : ℝ) := by
    simpa [Function.comp_def] using hf.comp_hasDerivAt (0 : ℝ) hp
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hφ).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ (Set.mem_Ioi.mp ht).ne')) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (by
    simpa using hmin (hs.add_smul_sub_mem hwMin hy (Ioo_subset_Icc_self ht)))) ht.1.le

/-- Existence and uniqueness of the constrained minimizer of `perturbedNLL` on the projection ball
$B = \overline{B}(\hat{w}, 6 \Lambda / (\rho^2 \alpha))$. -/
theorem existsUnique_isMinOn_perturbedNLL_closedBall {d : ℕ}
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
    ∃! wMin, wMin ∈ Metric.closedBall wHat (6 * Λ / (ρ ^ 2 * α)) ∧
      IsMinOn (perturbedNLL D wStar SStar S)
        (Metric.closedBall wHat (6 * Λ / (ρ ^ 2 * α))) wMin := by
  have := hmass.1; have := hcons.1
  set κ : ℝ := (1 / 24 : ℝ) * Real.exp (-4) * (α ^ 5 * ρ ^ 10 / Λ ^ 8) *
    Real.exp (-(1440 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3)))
  have hκ_pos : 0 < κ := by positivity
  obtain ⟨wMin, hwMin_mem, hwMin⟩ := (isCompact_closedBall wHat _).exists_isMinOn ⟨wStar, hwStar⟩
    fun w _ ↦ (hasGradientAt_perturbedNLL hS hSStar hSS hmom w).continuousAt.continuousWithinAt
  refine ⟨wMin, ⟨hwMin_mem, hwMin⟩, fun w' ⟨hw'_mem, hw'_min⟩ ↦ ?_⟩
  have hgrad := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt (convex_closedBall _ _)
    (fun w _ ↦ hasGradientAt_perturbedNLL hS hSStar hSS hmom w)).mp
    (strongConvexOn_perturbedNLL_closedBall hS hSStar hSS hmass hmom hΛ hM hcons hwStar hε
      hS_close hε_le) wMin hwMin_mem w' hw'_mem
  have h1 := inner_grad_sub_nonneg_of_isMinOn hS hSStar hSS hmom (convex_closedBall _ _)
    hwMin_mem hw'_mem hwMin
  have h2 := inner_grad_sub_nonneg_of_isMinOn hS hSStar hSS hmom (convex_closedBall _ _)
    hw'_mem hwMin_mem hw'_min
  rw [show wMin - w' = -(w' - wMin) by abel, inner_neg_right] at h2
  have h0 : κ * ‖w' - wMin‖ ^ 2 ≤ 0 := by dsimp only [κ]; rw [inner_sub_left] at hgrad; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (le_of_mul_le_mul_left (h0.trans_eq (mul_zero κ).symm) hκ_pos) (sq_nonneg _))))

/-- Distance bound from $w^\star$ to any constrained minimizer $w_{\min}$ of a strongly convex
`perturbedNLL` on a convex set containing $w^\star$. -/
theorem norm_wStar_sub_isMinOn_le_div {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {Λ M : ℝ}
    (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmom : HasFeatureMomentBounds D Λ M)
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Convex ℝ s) {κ : ℝ} (hκ : 0 < κ)
    (hsc : StrongConvexOn s κ (perturbedNLL D wStar SStar S))
    {wMin : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ s) (hwMin : wMin ∈ s)
    (hmin : IsMinOn (perturbedNLL D wStar SStar S) s wMin) :
    ‖wStar - wMin‖ ≤ ‖gradPerturbedNLL D wStar SStar S wStar‖ / κ := by
  by_cases h_eq : wStar = wMin
  · subst h_eq; simp only [sub_self, norm_zero]; positivity
  · have h1 := inner_grad_sub_nonneg_of_isMinOn hS hSStar hSS hmom hs hwMin hwStar hmin
    have hsc_in := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt hs
      (fun w _ ↦ hasGradientAt_perturbedNLL hS hSStar hSS hmom w)).mp hsc wMin hwMin wStar hwStar
    have h2 : ⟪gradPerturbedNLL D wStar SStar S wStar - gradPerturbedNLL D wStar SStar S wMin,
        wStar - wMin⟫_ℝ ≤ ‖gradPerturbedNLL D wStar SStar S wStar‖ * ‖wStar - wMin‖ := by
      rw [inner_sub_left]
      exact (sub_le_self _ h1).trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
    exact (le_div_iff₀' hκ).mpr (le_of_mul_le_mul_right ((hsc_in.trans h2).trans_eq' (by ring))
      (norm_pos_iff.mpr (sub_ne_zero.mpr h_eq)))

/-- **Lemma 3.9 (`lem:closeness`)**: The constrained minimizer $w_{\min}$ of
$\widetilde{\mathcal{L}}_S$ over $B = \overline{B}(\hat{w}, 6 \Lambda / (\rho^2 \alpha))$
satisfies the distance bound to $w^\star$ when $w^\star \in B$. -/
theorem norm_wStar_sub_isMinOn_le {d : ℕ}
    {D : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure D]
    {wStar wHat wMin : EuclideanSpace ℝ (Fin d)} {SStar S : Set ℝ} {α Λ M ρ ε R_S σ : ℝ}
    (C_R : ℝ) (hS : MeasurableSet S) (hSStar : MeasurableSet SStar)
    (hSS : 0 < (gaussianReal 0 1).real (S ∩ SStar)) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hΛ : 0 < Λ) (hM : 0 < M)
    (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ) (hσ : 1 ≤ σ) (hC_R : 0 < C_R)
    (hR_S : 0 ≤ R_S) (hS_bdd : S ⊆ Set.Icc (-R_S) R_S)
    (hR_S_le : R_S ≤ C_R * (1 + ‖wStar‖) * (‖∫ x, x ∂D‖ + σ + Λ / α) *
      Real.sqrt (Real.log (1 / ε)))
    (hwStar : wStar ∈ Metric.closedBall wHat (6 * Λ / (ρ ^ 2 * α)))
    (hwMin_mem : wMin ∈ Metric.closedBall wHat (6 * Λ / (ρ ^ 2 * α)))
    (hwMin_min : IsMinOn (perturbedNLL D wStar SStar S)
      (Metric.closedBall wHat (6 * Λ / (ρ ^ 2 * α))) wMin)
    (hε_pos : 0 < ε) (hε_lt : ε < α ^ 3 / 8)
    (hS_close : responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε)
    (hε_le : ε ≤ (1 / 3456 : ℝ) * (α ^ 17 * ρ ^ 30 / (Λ ^ 26 * M ^ 4)) *
      Real.exp (-(4320 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3)))) :
    ‖wStar - wMin‖ ≤
      576 * Real.exp 4 * (1 + C_R) * (Λ ^ 8 * (Λ + Λ ^ 2) / (α ^ 6 * ρ ^ 10)) *
        Real.exp (1440 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3)) * (1 + ‖wStar‖) *
        (‖∫ x, x ∂D‖ + σ) * Real.sqrt d * ε ^ (1 / 6 : ℝ) *
        Real.sqrt (Real.log (2 / (α * ε))) := by
  have := hmass.1; have := hcons.1
  set κ : ℝ := (1 / 24 : ℝ) * Real.exp (-4) * (α ^ 5 * ρ ^ 10 / Λ ^ 8) *
    Real.exp (-(1440 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3)))
  have hκ_pos : 0 < κ := by positivity
  refine (norm_wStar_sub_isMinOn_le_div hS hSStar hSS hmom (convex_closedBall _ _) hκ_pos
    (strongConvexOn_perturbedNLL_closedBall hS hSStar hSS hmass hmom hΛ hM hcons hwStar hε_pos
      hS_close hε_le) hwStar hwMin_mem hwMin_min).trans ((div_le_div_of_nonneg_right
    (norm_gradPerturbedNLL_wStar_le_of_radius_bound C_R hS hSStar hSS hmass hmom hσ hC_R hR_S
      hS_bdd hR_S_le hε_pos hε_lt hS_close) hκ_pos.le).trans_eq ?_)
  dsimp [κ]; rw [Real.exp_neg 4, Real.exp_neg (1440 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3))]
  field_simp [hmass.1.ne', hcons.1.ne', hΛ.ne', Real.exp_ne_zero 4,
    Real.exp_ne_zero (1440 * M ^ 4 * Λ ^ 2 / (ρ ^ 6 * α ^ 3))]; ring

end MinimizerCloseness

end Papers.arxiv_2602_12534
end
