module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irshadullah Khan, Bilal Khan, "A
   Quadratic-Form Representation of the Scalar Casimir Trace from Codimension-Three Riesz
   Reduction", arXiv:2605.06693 (v2), https://arxiv.org/abs/2605.06693. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06693.Defs
public import Papers.arxiv_2605_06693.GaussianOverlap
public import Papers.arxiv_2605_06693.ParallelPlates

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2605_06693.CubeBoxClosedForm
import Papers.arxiv_2605_06693.RieszReduction

/-!
# Aspect-Ratio Monotonicity of Flat Green Energy, Cube Box Integral, and Comparison Coefficient

Formalization of Sections 8.4–8.5 and Appendix B of `arXiv:2605.06693v2` (*A Quadratic-Form
Representation of the Scalar Casimir Trace from Codimension-Three Riesz Reduction*):
- Section 8.4 (`prop:aspect-ratio-green-monotonicity`): Schwinger overlap representation of
  `aspectGreenEnergy` ($\Delta(\alpha)$), involution symmetry
  $\Delta(\alpha) = \Delta(\alpha^{-1})$, strict decrease of $\beta \mapsto \Delta(e^\beta)$ on
  $[0, \infty)$, strict positivity $\Delta(\alpha) > 0$, and unique cubical maximization
  $\Delta(\alpha) \le \Delta(1)$ with equality iff $\alpha = 1$.
- Appendix B (`app:box-integral`): coordinate-difference reduction `cubeBoxIntegral_eq_reduced`
  ($\Delta_3(-1)$) to $[-1, 1]^3$, strict positivity `cubeBoxIntegral_pos`, closed form
  `cubeBoxIntegralClosedForm` (`eq:delta3-closed-form`), and equivalence
  `cubeBoxIntegral_eq_closedForm`.
- Section 8.5 (`prop:expected-theta`): reference-cell scalar comparison coefficients
  `aspectComparisonCoeff` ($\overline{\Theta}_\alpha^{(N)}$) and `cubeComparisonCoeff`
  ($\overline{\Theta}_\Delta^{(N)}$), cubical minimization `expected_theta_cube_min`, and the
  two-channel value $\overline{\Theta}_\Delta^{(2)} = \pi^2 / (720 \Delta_3(-1))$.

## Main declarations

- `Papers.arxiv_2605_06693.flatGreenEnergy_rectCell_eq_integral`,
  `aspectGreenEnergy_eq_integral`, `aspectGreenEnergy_inv`,
  `aspectGreenEnergy_strictAntiOn_exp`, `aspectGreenEnergy_le_cube`, `aspectGreenEnergy_pos`
- `Papers.arxiv_2605_06693.cubeBoxIntegral_eq_reduced`, `cubeBoxIntegral_pos`,
  `cubeBoxIntegralClosedForm`, `cubeBoxIntegral_eq_closedForm`
- `Papers.arxiv_2605_06693.aspectComparisonCoeff`, `cubeComparisonCoeff`,
  `expected_theta_alpha`, `expected_theta_cube_min`, `expected_theta_two_channel`

## Source correspondence

Corresponds to `brane_reisz_v18__1_.tex` (`arXiv:2605.06693v2`):
- Section 8.4:
  `prop:aspect-ratio-green-monotonicity` (`eq:delta-alpha-definition`,
  `eq:delta-alpha-symmetry`, `eq:delta-alpha-cube-max`,
  `eq:delta-alpha-overlap-representation`).
- Section 8.5: `aspectComparisonCoeff`, `cubeComparisonCoeff`,
  `prop:expected-theta`
  (`eq:expected-theta-alpha-N`–`eq:expected-theta-two-channel`).
- Appendix B: `cubeBoxIntegral_eq_reduced`
  (`eq:delta-reduced`), `cubeBoxIntegralClosedForm`, `cubeBoxIntegral_eq_closedForm`
  (`eq:delta3-closed-form`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Papers.arxiv_2605_06693

/-! ### 1. Section 8.4: Aspect-Ratio Representation, Symmetry, and Cubical Maximization -/

private lemma schwinger_one_half {r : ℝ} (hr : 0 < r) :
    r⁻¹ = (Real.sqrt Real.pi)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * Real.exp (-t * r ^ 2) := by
  have h := schwinger_rpow_identity (s := (1 / 2 : ℝ)) (a := r ^ 2) (by norm_num) (sq_pos_of_pos hr)
  have hsq : (r ^ 2) ^ (-(1 / 2 : ℝ)) = r⁻¹ := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    norm_num
    exact Real.rpow_neg_one r
  rw [hsq, Real.Gamma_one_half_eq] at h
  convert h using 4
  norm_num

private noncomputable def fin3ToEuclidean : (ℝ × ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun p ↦ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ![p.1, p.2.1, p.2.2]
    invFun := fun x ↦ (x 0, x 1, x 2)
    left_inv := fun p ↦ by
      rcases p with ⟨x₀, x₁, x₂⟩
      simp
    right_inv := fun x ↦ by
      ext i
      fin_cases i <;> simp
    measurable_toFun := by
      refine (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp ?_
      rw [measurable_pi_iff]
      intro i
      fin_cases i <;> fun_prop
    measurable_invFun := by
      refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
      · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
      · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable
      · exact (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable }

private lemma measurePreserving_fin3ToEuclidean :
    MeasurePreserving fin3ToEuclidean (volume.prod (volume.prod volume))
      (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  let e0 : (ℝ × ℝ × ℝ) ≃ᵐ (ℝ × (Fin 2 → ℝ)) :=
    { toFun := fun p ↦ (p.1, ![p.2.1, p.2.2])
      invFun := fun q ↦ (q.1, q.2 0, q.2 1)
      left_inv := fun p ↦ by rcases p with ⟨a, b, c⟩; rfl
      right_inv := fun q ↦ by
        rcases q with ⟨a, v⟩
        refine Prod.ext rfl (funext fun i ↦ ?_)
        fin_cases i <;> rfl
      measurable_toFun := by
        refine Measurable.prodMk measurable_fst ?_
        rw [measurable_pi_iff]
        intro i
        fin_cases i <;> fun_prop
      measurable_invFun := by
        have hc0 : Continuous (fun v : Fin 2 → ℝ ↦ v 0) := continuous_apply (0 : Fin 2)
        have hc1 : Continuous (fun v : Fin 2 → ℝ ↦ v 1) := continuous_apply (1 : Fin 2)
        exact Measurable.prodMk measurable_fst
          (Measurable.prodMk (hc0.measurable.comp measurable_snd)
            (hc1.measurable.comp measurable_snd)) }
  have he0 : MeasurePreserving e0 (volume.prod (volume.prod volume))
      (volume.prod (volume : Measure (Fin 2 → ℝ))) := by
    have h2 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _).symm
        (volume.prod volume) (volume : Measure (Fin 2 → ℝ)) :=
      (volume_preserving_finTwoArrow ℝ).symm
    exact (MeasurePreserving.id volume).prod h2
  have hsucc : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
      (volume.prod (volume : Measure (Fin 2 → ℝ))) (volume : Measure (Fin 3 → ℝ)) :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  have hlp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hcomp := hlp.comp (hsucc.comp he0)
  have hfun : ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ∘
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm ∘ e0) = fin3ToEuclidean := by
    ext p i
    fin_cases i <;> rfl
  rwa [hfun] at hcomp

private lemma setLIntegral_gaussianOverlap_eq {L t : ℝ} :
    (∫⁻ x in Icc (0 : ℝ) L, ∫⁻ y in Icc (0 : ℝ) L, ENNReal.ofReal (Real.exp (-t * (x - y) ^ 2))) =
      ENNReal.ofReal (gaussianIntervalOverlap L t) := by
  have hint_inner : ∀ x ∈ Icc (0 : ℝ) L,
      IntegrableOn (fun y ↦ Real.exp (-t * (x - y) ^ 2)) (Icc (0 : ℝ) L) := fun x _ ↦
    Continuous.continuousOn (by fun_prop) |>.integrableOn_compact isCompact_Icc
  have heq_inner : ∀ x ∈ Icc (0 : ℝ) L,
      (∫⁻ y in Icc (0 : ℝ) L, ENNReal.ofReal (Real.exp (-t * (x - y) ^ 2))) =
        ENNReal.ofReal (∫ y in Icc (0 : ℝ) L, Real.exp (-t * (x - y) ^ 2)) := fun x hx ↦
    (ofReal_integral_eq_lintegral_ofReal (hint_inner x hx)
      (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).symm
  rw [setLIntegral_congr_fun measurableSet_Icc heq_inner]
  have hint_outer : IntegrableOn
      (fun x ↦ ∫ y in Icc (0 : ℝ) L, Real.exp (-t * (x - y) ^ 2)) (Icc (0 : ℝ) L) := by
    have hcont_prod : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-t * (p.1 - p.2) ^ 2)) := by fun_prop
    have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ Real.exp (-t * (p.1 - p.2) ^ 2))
        (Icc 0 L ×ˢ Icc 0 L) :=
      hcont_prod.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    change Integrable (fun p : ℝ × ℝ ↦ Real.exp (-t * (p.1 - p.2) ^ 2))
      ((volume.prod volume).restrict (Icc 0 L ×ˢ Icc 0 L)) at hint_prod
    rw [← Measure.prod_restrict] at hint_prod
    exact hint_prod.integral_prod_left
  rw [← ofReal_integral_eq_lintegral_ofReal hint_outer
    (Eventually.of_forall fun _ ↦
      setIntegral_nonneg_ae measurableSet_Icc (ae_of_all _ fun _ _ ↦ Real.exp_nonneg _)),
    gaussianIntervalOverlap_def]

private lemma integrableOn_flatGreenEnergy_rectCell {ℓ₁ ℓ₂ ℓ₃ : ℝ}
    (h1 : 0 < ℓ₁) (h2 : 0 < ℓ₂) (h3 : 0 < ℓ₃) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        ‖p.1 - p.2‖⁻¹) (rectCell ℓ₁ ℓ₂ ℓ₃ ×ˢ rectCell ℓ₁ ℓ₂ ℓ₃) := by
  let S : Set (ℝ × ℝ × ℝ) := Icc 0 ℓ₁ ×ˢ (Icc 0 ℓ₂ ×ˢ Icc 0 ℓ₃)
  have hpre : fin3ToEuclidean ⁻¹' rectCell ℓ₁ ℓ₂ ℓ₃ = S := by
    ext ⟨a, b, c⟩
    simp [fin3ToEuclidean, S, mem_rectCell_iff, and_left_comm, and_assoc]
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hpre_symm : fin3ToEuclidean.symm ⁻¹' S = rectCell ℓ₁ ℓ₂ ℓ₃ := by
    ext x
    simp [← hpre]
  have hrect_meas : MeasurableSet (rectCell ℓ₁ ℓ₂ ℓ₃) := by
    rw [← hpre_symm]
    exact hS_meas.preimage fin3ToEuclidean.symm.measurable
  have hsub : rectCell ℓ₁ ℓ₂ ℓ₃ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (ℓ₁ + ℓ₂ + ℓ₃) := by
    intro x hx
    rw [mem_rectCell_iff] at hx
    rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hx0 : ‖x 0‖ ^ 2 ≤ ℓ₁ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, ← sq_abs ℓ₁]
      nlinarith [hx.1.1, hx.1.2, abs_of_nonneg hx.1.1, abs_of_nonneg h1.le]
    have hx1 : ‖x 1‖ ^ 2 ≤ ℓ₂ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, ← sq_abs ℓ₂]
      nlinarith [hx.2.1.1, hx.2.1.2, abs_of_nonneg hx.2.1.1, abs_of_nonneg h2.le]
    have hx2 : ‖x 2‖ ^ 2 ≤ ℓ₃ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, ← sq_abs ℓ₃]
      nlinarith [hx.2.2.1, hx.2.2.2, abs_of_nonneg hx.2.2.1, abs_of_nonneg h3.le]
    nlinarith
  have hR : 0 < 2 * (ℓ₁ + ℓ₂ + ℓ₃) := by positivity
  have hsub' : rectCell ℓ₁ ℓ₂ ℓ₃ ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) ((2 * (ℓ₁ + ℓ₂ + ℓ₃)) / 2) := by
    simpa [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hsub
  have hvol : volume (rectCell ℓ₁ ℓ₂ ℓ₃) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict (rectCell ℓ₁ ℓ₂ ℓ₃)) := ⟨by simpa using hvol⟩
  have hsmeas_fn : StronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖p.1 - p.2‖⁻¹) :=
    ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.inv).stronglyMeasurable
  change Integrable
    (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖p.1 - p.2‖⁻¹)
    ((volume.prod volume).restrict (rectCell ℓ₁ ℓ₂ ℓ₃ ×ˢ rectCell ℓ₁ ℓ₂ ℓ₃))
  rw [← Measure.prod_restrict]
  refine (integrable_prod_iff hsmeas_fn.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · refine ae_restrict_of_forall_mem hrect_meas fun x hx ↦ ?_
    exact (setIntegral_inv_norm_sub_le_of_subset_ball hrect_meas hR hsub' hx).1
  · have hbound : ∀ x ∈ rectCell ℓ₁ ℓ₂ ℓ₃,
        ∫ y in rectCell ℓ₁ ℓ₂ ℓ₃, ‖‖x - y‖⁻¹‖ ≤ 2 * Real.pi * (2 * (ℓ₁ + ℓ₂ + ℓ₃)) ^ 2 := by
      intro x hx
      have heq : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖‖x - y‖⁻¹‖) = fun y ↦ ‖x - y‖⁻¹ := by
        ext y
        exact Real.norm_of_nonneg (by positivity)
      rw [heq]
      exact (setIntegral_inv_norm_sub_le_of_subset_ball hrect_meas hR hsub' hx).2
    refine Integrable.of_mem_Icc (0 : ℝ) (2 * Real.pi * (2 * (ℓ₁ + ℓ₂ + ℓ₃)) ^ 2) ?_ ?_
    · exact (hsmeas_fn.norm.integral_prod_right'
        (ν := volume.restrict (rectCell ℓ₁ ℓ₂ ℓ₃))).aemeasurable
    · refine ae_restrict_of_forall_mem hrect_meas fun x hx ↦ ⟨?_, hbound x hx⟩
      exact setIntegral_nonneg hrect_meas fun _ _ ↦ norm_nonneg _

private lemma setLIntegral_prod_Icc_three {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ}
    (f₁ f₂ f₃ : ℝ → ℝ≥0∞) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) :
    (∫⁻ r in Icc a₁ b₁ ×ˢ (Icc a₂ b₂ ×ˢ Icc a₃ b₃), f₁ r.1 * f₂ r.2.1 * f₃ r.2.2
      ∂(volume.prod (volume.prod volume))) =
    (∫⁻ x in Icc a₁ b₁, f₁ x) * (∫⁻ y in Icc a₂ b₂, f₂ y) * (∫⁻ z in Icc a₃ b₃, f₃ z) := by
  have h1 : (∫⁻ r in Icc a₁ b₁ ×ˢ (Icc a₂ b₂ ×ˢ Icc a₃ b₃), f₁ r.1 * f₂ r.2.1 * f₃ r.2.2
      ∂(volume.prod (volume.prod volume))) =
      ∫⁻ x in Icc a₁ b₁, ∫⁻ q in Icc a₂ b₂ ×ˢ Icc a₃ b₃, f₁ x * f₂ q.1 * f₃ q.2
        ∂(volume.prod volume) :=
    setLIntegral_prod (fun r : ℝ × (ℝ × ℝ) ↦ f₁ r.1 * f₂ r.2.1 * f₃ r.2.2) (by fun_prop)
  rw [h1]
  have h2 : ∀ x : ℝ, (∫⁻ q in Icc a₂ b₂ ×ˢ Icc a₃ b₃, f₁ x * f₂ q.1 * f₃ q.2
      ∂(volume.prod volume)) =
      f₁ x * ((∫⁻ y in Icc a₂ b₂, f₂ y) * (∫⁻ z in Icc a₃ b₃, f₃ z)) := by
    intro x
    rw [setLIntegral_prod (fun q : ℝ × ℝ ↦ f₁ x * f₂ q.1 * f₃ q.2) (by fun_prop)]
    have hinner : ∀ y : ℝ, (∫⁻ z in Icc a₃ b₃, f₁ x * f₂ y * f₃ z) =
        (f₁ x * f₂ y) * ∫⁻ z in Icc a₃ b₃, f₃ z := fun y ↦
      lintegral_const_mul (f₁ x * f₂ y) hf₃
    simp_rw [hinner]
    have hcomm : ∀ y : ℝ, (f₁ x * f₂ y) * (∫⁻ z in Icc a₃ b₃, f₃ z) =
        (f₁ x * (∫⁻ z in Icc a₃ b₃, f₃ z)) * f₂ y := fun y ↦ by
      rw [mul_assoc, mul_comm (f₂ y), ← mul_assoc]
    simp_rw [hcomm, lintegral_const_mul _ hf₂]
    rw [mul_assoc, mul_comm (∫⁻ z in Icc a₃ b₃, f₃ z), ← mul_assoc]
  simp_rw [h2]
  have hcomm2 : ∀ x : ℝ, f₁ x * ((∫⁻ y in Icc a₂ b₂, f₂ y) * (∫⁻ z in Icc a₃ b₃, f₃ z)) =
      ((∫⁻ y in Icc a₂ b₂, f₂ y) * (∫⁻ z in Icc a₃ b₃, f₃ z)) * f₁ x := fun _ ↦ mul_comm _ _
  simp_rw [hcomm2, lintegral_const_mul _ hf₁]
  rw [mul_comm, ← mul_assoc]

private lemma setLIntegral_prod_S_pair {ℓ₁ ℓ₂ ℓ₃ : ℝ}
    (g₁ g₂ g₃ : ℝ → ℝ → ℝ≥0∞)
    (hg₁ : Measurable (Function.uncurry g₁))
    (hg₂ : Measurable (Function.uncurry g₂))
    (hg₃ : Measurable (Function.uncurry g₃)) :
    (∫⁻ p in (Icc 0 ℓ₁ ×ˢ (Icc 0 ℓ₂ ×ˢ Icc 0 ℓ₃)) ×ˢ (Icc 0 ℓ₁ ×ˢ (Icc 0 ℓ₂ ×ˢ Icc 0 ℓ₃)),
      g₁ p.1.1 p.2.1 * g₂ p.1.2.1 p.2.2.1 * g₃ p.1.2.2 p.2.2.2
      ∂((volume.prod (volume.prod volume)).prod (volume.prod (volume.prod volume)))) =
    (∫⁻ x in Icc 0 ℓ₁, ∫⁻ y in Icc 0 ℓ₁, g₁ x y) *
    (∫⁻ x in Icc 0 ℓ₂, ∫⁻ y in Icc 0 ℓ₂, g₂ x y) *
    (∫⁻ x in Icc 0 ℓ₃, ∫⁻ y in Icc 0 ℓ₃, g₃ x y) := by
  let S : Set (ℝ × ℝ × ℝ) := Icc 0 ℓ₁ ×ˢ (Icc 0 ℓ₂ ×ˢ Icc 0 ℓ₃)
  have houter :
      (∫⁻ p in S ×ˢ S, g₁ p.1.1 p.2.1 * g₂ p.1.2.1 p.2.2.1 * g₃ p.1.2.2 p.2.2.2
        ∂((volume.prod (volume.prod volume)).prod (volume.prod (volume.prod volume)))) =
      ∫⁻ x in S, ∫⁻ y in S, g₁ x.1 y.1 * g₂ x.2.1 y.2.1 * g₃ x.2.2 y.2.2
        ∂(volume.prod (volume.prod volume)) ∂(volume.prod (volume.prod volume)) :=
    setLIntegral_prod
      (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦ g₁ p.1.1 p.2.1 * g₂ p.1.2.1 p.2.2.1 * g₃ p.1.2.2 p.2.2.2)
      (by fun_prop)
  rw [houter]
  have hinner : ∀ x : ℝ × ℝ × ℝ,
      (∫⁻ y in S, g₁ x.1 y.1 * g₂ x.2.1 y.2.1 * g₃ x.2.2 y.2.2
        ∂(volume.prod (volume.prod volume))) =
      (∫⁻ v in Icc 0 ℓ₁, g₁ x.1 v) * (∫⁻ v in Icc 0 ℓ₂, g₂ x.2.1 v) *
        (∫⁻ v in Icc 0 ℓ₃, g₃ x.2.2 v) := fun x ↦
    setLIntegral_prod_Icc_three (g₁ x.1) (g₂ x.2.1) (g₃ x.2.2)
      (hg₁.comp (measurable_const.prodMk measurable_id))
      (hg₂.comp (measurable_const.prodMk measurable_id))
      (hg₃.comp (measurable_const.prodMk measurable_id))
  simp_rw [hinner]
  exact setLIntegral_prod_Icc_three
    (fun u ↦ ∫⁻ v in Icc 0 ℓ₁, g₁ u v)
    (fun u ↦ ∫⁻ v in Icc 0 ℓ₂, g₂ u v)
    (fun u ↦ ∫⁻ v in Icc 0 ℓ₃, g₃ u v)
    hg₁.lintegral_prod_right' hg₂.lintegral_prod_right' hg₃.lintegral_prod_right'

private lemma measurable_gaussianIntervalOverlap (L : ℝ) :
    Measurable (fun t : ℝ ↦ gaussianIntervalOverlap L t) := by
  have h1 : StronglyMeasurable (fun p : ℝ × ℝ ↦
      ∫ y in Icc 0 L, Real.exp (-p.1 * (p.2 - y) ^ 2)) :=
    (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ ↦
      Real.exp (-q.1.1 * (q.1.2 - q.2) ^ 2)).stronglyMeasurable.integral_prod_right'
  have h2 : StronglyMeasurable (fun t : ℝ ↦
      ∫ x in Icc 0 L, ∫ y in Icc 0 L, Real.exp (-t * (x - y) ^ 2)) :=
    h1.integral_prod_right'
  simpa [gaussianIntervalOverlap_def] using h2.measurable

private lemma flatGreenEnergy_rectCell_lintegral_eq {ℓ₁ ℓ₂ ℓ₃ : ℝ}
    (h1 : 0 < ℓ₁) (h2 : 0 < ℓ₂) (h3 : 0 < ℓ₃) :
    ENNReal.ofReal (flatGreenEnergy (rectCell ℓ₁ ℓ₂ ℓ₃)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi)⁻¹ *
        (gaussianIntervalOverlap ℓ₁ t * gaussianIntervalOverlap ℓ₂ t *
          gaussianIntervalOverlap ℓ₃ t)) := by
  let S : Set (ℝ × ℝ × ℝ) := Icc 0 ℓ₁ ×ˢ (Icc 0 ℓ₂ ×ˢ Icc 0 ℓ₃)
  have hpre : fin3ToEuclidean ⁻¹' rectCell ℓ₁ ℓ₂ ℓ₃ = S := by
    ext ⟨a, b, c⟩
    simp [fin3ToEuclidean, S, mem_rectCell_iff, and_left_comm, and_assoc]
  have hnorm : ∀ p q : ℝ × ℝ × ℝ,
      ‖fin3ToEuclidean p - fin3ToEuclidean q‖ ^ 2 =
        (p.1 - q.1) ^ 2 + (p.2.1 - q.2.1) ^ 2 + (p.2.2 - q.2.2) ^ 2 := by
    intro p q
    have hsub : fin3ToEuclidean p - fin3ToEuclidean q =
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) ![p.1 - q.1, p.2.1 - q.2.1, p.2.2 - q.2.2] := by
      ext i
      fin_cases i <;> simp [fin3ToEuclidean]
    rw [hsub, MeasurableEquiv.coe_toLp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hpre_symm : fin3ToEuclidean.symm ⁻¹' S = rectCell ℓ₁ ℓ₂ ℓ₃ := by
    ext x
    simp [← hpre]
  have hrect_meas : MeasurableSet (rectCell ℓ₁ ℓ₂ ℓ₃) := by
    rw [← hpre_symm]
    exact hS_meas.preimage fin3ToEuclidean.symm.measurable
  have hint_prod := integrableOn_flatGreenEnergy_rectCell h1 h2 h3
  have hL : ENNReal.ofReal (flatGreenEnergy (rectCell ℓ₁ ℓ₂ ℓ₃)) =
      ∫⁻ p in S ×ˢ S, ENNReal.ofReal ‖fin3ToEuclidean p.1 - fin3ToEuclidean p.2‖⁻¹
        ∂((volume.prod (volume.prod volume)).prod (volume.prod (volume.prod volume))) := by
    rw [flatGreenEnergy_def, ← setIntegral_prod _ hint_prod]
    have hnonneg : 0 ≤ᵐ[(volume.prod volume).restrict (rectCell ℓ₁ ℓ₂ ℓ₃ ×ˢ rectCell ℓ₁ ℓ₂ ℓ₃)]
        fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖p.1 - p.2‖⁻¹ :=
      Eventually.of_forall fun _ ↦ by positivity
    have hint_prod' : IntegrableOn
        (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ‖p.1 - p.2‖⁻¹)
        (rectCell ℓ₁ ℓ₂ ℓ₃ ×ˢ rectCell ℓ₁ ℓ₂ ℓ₃) (volume.prod volume) := hint_prod
    rw [ofReal_integral_eq_lintegral_ofReal hint_prod' hnonneg]
    have hmp2 : MeasurePreserving (Prod.map fin3ToEuclidean fin3ToEuclidean)
        ((volume.prod (volume.prod volume)).prod (volume.prod (volume.prod volume)))
        (volume.prod volume) :=
      measurePreserving_fin3ToEuclidean.prod measurePreserving_fin3ToEuclidean
    have heq_set : (Prod.map fin3ToEuclidean fin3ToEuclidean) ⁻¹'
        (rectCell ℓ₁ ℓ₂ ℓ₃ ×ˢ rectCell ℓ₁ ℓ₂ ℓ₃) = S ×ˢ S := by
      ext ⟨p, q⟩
      simp only [Set.mem_preimage, Prod.map_apply, Set.mem_prod]
      exact and_congr (by rw [← Set.mem_preimage, hpre]) (by rw [← Set.mem_preimage, hpre])
    have hemb : MeasurableEmbedding (Prod.map fin3ToEuclidean fin3ToEuclidean) :=
      (fin3ToEuclidean.prodCongr fin3ToEuclidean).measurableEmbedding
    rw [← hmp2.setLIntegral_comp_preimage_emb hemb
      (fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal ‖x.1 - x.2‖⁻¹)
      (rectCell ℓ₁ ℓ₂ ℓ₃ ×ˢ rectCell ℓ₁ ℓ₂ ℓ₃), heq_set]
    rfl
  let Φ : ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) × ℝ → ℝ := fun z ↦
    (Real.sqrt Real.pi)⁻¹ * z.2 ^ (-(1 / 2 : ℝ)) *
      Real.exp (-z.2 * ((z.1.1.1 - z.1.2.1) ^ 2 + (z.1.1.2.1 - z.1.2.2.1) ^ 2 +
        (z.1.1.2.2 - z.1.2.2.2) ^ 2))
  have hΦ_meas : Measurable Φ := by
    unfold Φ
    fun_prop
  have hdiag_null :
      (∫⁻ p in S ×ˢ S, ENNReal.ofReal ‖fin3ToEuclidean p.1 - fin3ToEuclidean p.2‖⁻¹
        ∂((volume.prod (volume.prod volume)).prod (volume.prod (volume.prod volume)))) =
      ∫⁻ p in S ×ˢ S, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Φ (p, t)))
        ∂((volume.prod (volume.prod volume)).prod (volume.prod (volume.prod volume))) := by
    have hdiag : ∀ᵐ p ∂((volume.prod (volume.prod volume)).prod (volume.prod (volume.prod volume))),
        fin3ToEuclidean p.1 ≠ fin3ToEuclidean p.2 := by
      have hsub_null :
          ((volume.prod (volume.prod volume)).prod (volume.prod (volume.prod volume)))
            {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | fin3ToEuclidean p.1 = fin3ToEuclidean p.2} = 0 := by
        have hdiag_meas : MeasurableSet
            {p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) | fin3ToEuclidean p.1 = fin3ToEuclidean p.2} :=
          measurableSet_eq_fun (fin3ToEuclidean.measurable.comp measurable_fst)
            (fin3ToEuclidean.measurable.comp measurable_snd)
        rw [Measure.prod_apply hdiag_meas]
        refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun p ↦ ?_)
        have hpre_pt : {q : ℝ × ℝ × ℝ | fin3ToEuclidean p = fin3ToEuclidean q} = {p} := by
          ext q
          simp [fin3ToEuclidean.injective.eq_iff, eq_comm]
        change (volume.prod (volume.prod volume)) {q | fin3ToEuclidean p = fin3ToEuclidean q} = 0
        rw [hpre_pt]
        simp [measure_singleton]
      rw [ae_iff]
      simp only [not_not]
      exact hsub_null
    refine setLIntegral_congr_fun_ae (hS_meas.prod hS_meas) ?_
    filter_upwards [hdiag] with p hne _
    have hr_pos : 0 < ‖fin3ToEuclidean p.1 - fin3ToEuclidean p.2‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hr2_pos : 0 < (p.1.1 - p.2.1) ^ 2 + (p.1.2.1 - p.2.2.1) ^ 2 + (p.1.2.2 - p.2.2.2) ^ 2 := by
      rw [← hnorm p.1 p.2]
      exact sq_pos_of_pos hr_pos
    have hint_t : IntegrableOn (fun t : ℝ ↦ Φ (p, t)) (Ioi (0 : ℝ)) := by
      have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := -(1 / 2 : ℝ))
        (b := (p.1.1 - p.2.1) ^ 2 + (p.1.2.1 - p.2.2.1) ^ 2 + (p.1.2.2 - p.2.2.2) ^ 2)
        (by norm_num) zero_lt_one hr2_pos
      refine IntegrableOn.congr_fun (Integrable.const_mul h0 (Real.sqrt Real.pi)⁻¹)
        (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [Φ]
      rw [Real.rpow_one]
      ring_nf
    have hnn_t : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦ Φ (p, t) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        dsimp [Φ]
        positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_t]
    congr 1
    dsimp only [Φ]
    have hschw := schwinger_one_half hr_pos
    rw [hnorm p.1 p.2] at hschw
    rw [hschw, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  rw [hL, hdiag_null]
  let μP : Measure ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
    (volume.prod (volume.prod volume)).prod (volume.prod (volume.prod volume))
  have hswap :
      (∫⁻ p in S ×ˢ S, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Φ (p, t))) ∂μP) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ p in S ×ˢ S, ENNReal.ofReal (Φ (p, t)) ∂μP := by
    rw [← setLIntegral_prod (fun z ↦ ENNReal.ofReal (Φ z))
          (by fun_prop : Measurable fun z ↦ ENNReal.ofReal (Φ z)).aemeasurable,
        setLIntegral_prod_symm (fun z ↦ ENNReal.ofReal (Φ z))
          (by fun_prop : Measurable fun z ↦ ENNReal.ofReal (Φ z)).aemeasurable]
  change (∫⁻ p in S ×ˢ S, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Φ (p, t))) ∂μP) = _
  rw [hswap]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hfactor : ∀ p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      ENNReal.ofReal (Φ (p, t)) =
        ENNReal.ofReal ((Real.sqrt Real.pi)⁻¹ * t ^ (-(1 / 2 : ℝ))) *
          (ENNReal.ofReal (Real.exp (-t * (p.1.1 - p.2.1) ^ 2)) *
            ENNReal.ofReal (Real.exp (-t * (p.1.2.1 - p.2.2.1) ^ 2)) *
            ENNReal.ofReal (Real.exp (-t * (p.1.2.2 - p.2.2.2) ^ 2))) := by
    intro p
    dsimp only [Φ]
    have he12 : ENNReal.ofReal (Real.exp (-t * (p.1.1 - p.2.1) ^ 2)) *
        ENNReal.ofReal (Real.exp (-t * (p.1.2.1 - p.2.2.1) ^ 2)) =
        ENNReal.ofReal (Real.exp (-t * (p.1.1 - p.2.1) ^ 2) *
          Real.exp (-t * (p.1.2.1 - p.2.2.1) ^ 2)) :=
      (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
    have he123 : ENNReal.ofReal (Real.exp (-t * (p.1.1 - p.2.1) ^ 2) *
          Real.exp (-t * (p.1.2.1 - p.2.2.1) ^ 2)) *
        ENNReal.ofReal (Real.exp (-t * (p.1.2.2 - p.2.2.2) ^ 2)) =
        ENNReal.ofReal (Real.exp (-t * (p.1.1 - p.2.1) ^ 2) *
          Real.exp (-t * (p.1.2.1 - p.2.2.1) ^ 2) *
          Real.exp (-t * (p.1.2.2 - p.2.2.2) ^ 2)) :=
      (ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))).symm
    symm
    rw [he12, he123, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  simp_rw [hfactor]
  rw [lintegral_const_mul _ (by fun_prop)]
  have hprod_split :
      (∫⁻ p in S ×ˢ S,
        ENNReal.ofReal (Real.exp (-t * (p.1.1 - p.2.1) ^ 2)) *
          ENNReal.ofReal (Real.exp (-t * (p.1.2.1 - p.2.2.1) ^ 2)) *
          ENNReal.ofReal (Real.exp (-t * (p.1.2.2 - p.2.2.2) ^ 2)) ∂μP) =
      ENNReal.ofReal (gaussianIntervalOverlap ℓ₁ t) *
        ENNReal.ofReal (gaussianIntervalOverlap ℓ₂ t) *
        ENNReal.ofReal (gaussianIntervalOverlap ℓ₃ t) := by
    rw [setLIntegral_prod_S_pair
      (fun x y ↦ ENNReal.ofReal (Real.exp (-t * (x - y) ^ 2)))
      (fun x y ↦ ENNReal.ofReal (Real.exp (-t * (x - y) ^ 2)))
      (fun x y ↦ ENNReal.ofReal (Real.exp (-t * (x - y) ^ 2)))
      (by fun_prop) (by fun_prop) (by fun_prop),
      setLIntegral_gaussianOverlap_eq,
      setLIntegral_gaussianOverlap_eq,
      setLIntegral_gaussianOverlap_eq]
  have h1p := (gaussianIntervalOverlap_pos h1 ht).le
  have h2p := (gaussianIntervalOverlap_pos h2 ht).le
  have hc_nn : 0 ≤ (Real.sqrt Real.pi)⁻¹ * t ^ (-(1 / 2 : ℝ)) := by positivity
  rw [hprod_split, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (mul_nonneg h1p h2p),
    ← ENNReal.ofReal_mul hc_nn]
  congr 1
  ring

private lemma gaussianIntervalOverlap_integrable_Ioi {ℓ₁ ℓ₂ ℓ₃ : ℝ}
    (h1 : 0 < ℓ₁) (h2 : 0 < ℓ₂) (h3 : 0 < ℓ₃) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap ℓ₁ t *
      gaussianIntervalOverlap ℓ₂ t * gaussianIntervalOverlap ℓ₃ t) (Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi)⁻¹ *
    (gaussianIntervalOverlap ℓ₁ t * gaussianIntervalOverlap ℓ₂ t * gaussianIntervalOverlap ℓ₃ t)
  have hg_meas : Measurable g := by
    have hm1 := measurable_gaussianIntervalOverlap ℓ₁
    have hm2 := measurable_gaussianIntervalOverlap ℓ₂
    have hm3 := measurable_gaussianIntervalOverlap ℓ₃
    unfold g
    fun_prop
  have hg_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g t := fun t (ht : 0 < t) ↦ by
    dsimp [g]
    have h1p := (gaussianIntervalOverlap_pos h1 ht).le
    have h2p := (gaussianIntervalOverlap_pos h2 ht).le
    have h3p := (gaussianIntervalOverlap_pos h3 ht).le
    positivity
  have hlint_lt : (∫⁻ t in Ioi (0 : ℝ), ‖g t‖ₑ) < ⊤ := by
    have hcongr : (∫⁻ t in Ioi (0 : ℝ), ‖g t‖ₑ) = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ Real.eNorm_eq_ofReal (hg_nonneg t ht)
    rw [hcongr, ← flatGreenEnergy_rectCell_lintegral_eq h1 h2 h3]
    exact ENNReal.ofReal_lt_top
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) := ⟨hg_meas.aestronglyMeasurable, hlint_lt⟩
  refine (hg_int.const_mul (Real.sqrt Real.pi)).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
  dsimp only [g]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp

/-- Generic Schwinger overlap representation for `flatGreenEnergy (rectCell ℓ₁ ℓ₂ ℓ₃)`. -/
theorem flatGreenEnergy_rectCell_eq_integral {ℓ₁ ℓ₂ ℓ₃ : ℝ}
    (h1 : 0 < ℓ₁) (h2 : 0 < ℓ₂) (h3 : 0 < ℓ₃) :
    flatGreenEnergy (rectCell ℓ₁ ℓ₂ ℓ₃) =
      (Real.sqrt Real.pi)⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap ℓ₁ t *
          gaussianIntervalOverlap ℓ₂ t * gaussianIntervalOverlap ℓ₃ t := by
  let g : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi)⁻¹ *
    (gaussianIntervalOverlap ℓ₁ t * gaussianIntervalOverlap ℓ₂ t * gaussianIntervalOverlap ℓ₃ t)
  have hint_g : IntegrableOn g (Ioi (0 : ℝ)) := by
    refine ((gaussianIntervalOverlap_integrable_Ioi h1 h2 h3).const_mul
      (Real.sqrt Real.pi)⁻¹).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    dsimp only [g]
    ring
  have hg_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] g :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      dsimp [g]
      have h1p := (gaussianIntervalOverlap_pos h1 ht).le
      have h2p := (gaussianIntervalOverlap_pos h2 ht).le
      have h3p := (gaussianIntervalOverlap_pos h3 ht).le
      positivity
  have hofReal : ENNReal.ofReal (flatGreenEnergy (rectCell ℓ₁ ℓ₂ ℓ₃)) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), g t) := by
    rw [flatGreenEnergy_rectCell_lintegral_eq h1 h2 h3,
      ofReal_integral_eq_lintegral_ofReal hint_g hg_nonneg]
  have heq : flatGreenEnergy (rectCell ℓ₁ ℓ₂ ℓ₃) = ∫ t in Ioi (0 : ℝ), g t :=
    (ENNReal.ofReal_eq_ofReal_iff (flatGreenEnergy_nonneg _)
      (setIntegral_nonneg_ae measurableSet_Ioi (ae_of_all _ fun t (ht : 0 < t) ↦ by
        dsimp [g]
        have h1p := (gaussianIntervalOverlap_pos h1 ht).le
        have h2p := (gaussianIntervalOverlap_pos h2 ht).le
        have h3p := (gaussianIntervalOverlap_pos h3 ht).le
        positivity))).mp hofReal
  rw [heq, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp only [g]
  ring

/-- Schwinger overlap representation of `aspectGreenEnergy`
(`eq:delta-alpha-overlap-representation`):
for $\alpha > 0$,
$\Delta(\alpha) = \pi^{-1/2} \int_0^\infty t^{-1/2} I_\alpha(t) I_{\alpha^{-1}}(t) I_1(t)\,dt$. -/
theorem aspectGreenEnergy_eq_integral {α : ℝ} (hα : 0 < α) :
    aspectGreenEnergy α =
      (Real.sqrt Real.pi)⁻¹ * ∫ t in Ioi (0 : ℝ),
        t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap α t *
          gaussianIntervalOverlap α⁻¹ t * gaussianIntervalOverlap 1 t := by
  rw [aspectGreenEnergy_def, aspectCell_def]
  exact flatGreenEnergy_rectCell_eq_integral hα (inv_pos.mpr hα) one_pos

/-- Coordinate-exchange symmetry (`eq:delta-alpha-symmetry`):
$\Delta(\alpha) = \Delta(\alpha^{-1})$ for $\alpha > 0$. -/
theorem aspectGreenEnergy_inv {α : ℝ} (hα : 0 < α) :
    aspectGreenEnergy α = aspectGreenEnergy α⁻¹ := by
  rw [aspectGreenEnergy_eq_integral hα, aspectGreenEnergy_eq_integral (inv_pos.mpr hα), inv_inv]
  refine congrArg ((Real.sqrt Real.pi)⁻¹ * ·) (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_)
  ring

/-- Strict monotonicity (`prop:aspect-ratio-green-monotonicity`): $\beta \mapsto \Delta(e^\beta)$
is strictly decreasing on $[0, \infty)$. -/
theorem aspectGreenEnergy_strictAntiOn_exp :
    StrictAntiOn (fun β : ℝ ↦ aspectGreenEnergy (Real.exp β)) (Ici (0 : ℝ)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have hβ₁_nn : 0 ≤ β₁ := hβ₁
  have hpt : ∀ t ∈ Ioi (0 : ℝ),
      t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap (Real.exp β₂) t *
          gaussianIntervalOverlap (Real.exp β₂)⁻¹ t * gaussianIntervalOverlap 1 t <
        t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap (Real.exp β₁) t *
          gaussianIntervalOverlap (Real.exp β₁)⁻¹ t * gaussianIntervalOverlap 1 t := by
    intro t (ht : 0 < t)
    have hconc := strictConcaveOn_log_gaussianIntervalOverlap ht
    let H : ℝ → ℝ := fun u ↦ Real.log (gaussianIntervalOverlap (Real.exp u) t)
    have h1 : H (-β₂) + H β₂ < H (-β₁) + H β₁ := by
      have hβ₂_pos : 0 < β₂ := lt_of_le_of_lt hβ₁_nn hlt
      have hsum : 0 < 2 * β₂ := by linarith
      set a₁ : ℝ := (β₂ + β₁) / (2 * β₂)
      set b₁ : ℝ := (β₂ - β₁) / (2 * β₂)
      have ha₁ : 0 < a₁ := div_pos (by linarith) hsum
      have hb₁ : 0 < b₁ := div_pos (by linarith) hsum
      have hab₁ : a₁ + b₁ = 1 := by
        dsimp [a₁, b₁]
        field_simp
        ring
      have hneg_lt : -β₂ < β₂ := by linarith
      have hc1 := hconc.2 (mem_univ (-β₂)) (mem_univ β₂) hneg_lt.ne ha₁ hb₁ hab₁
      have hc2 := hconc.2 (mem_univ (-β₂)) (mem_univ β₂) hneg_lt.ne hb₁ ha₁ (by linarith)
      have hx1 : a₁ * (-β₂) + b₁ * β₂ = -β₁ := by
        dsimp [a₁, b₁]
        field_simp
        ring
      have hx2 : b₁ * (-β₂) + a₁ * β₂ = β₁ := by
        dsimp [a₁, b₁]
        field_simp
        ring
      simp only [smul_eq_mul] at hc1 hc2
      rw [hx1] at hc1
      rw [hx2] at hc2
      change a₁ * H (-β₂) + b₁ * H β₂ < H (-β₁) at hc1
      change b₁ * H (-β₂) + a₁ * H β₂ < H β₁ at hc2
      have hadd_c := add_lt_add hc1 hc2
      have hlin_h : a₁ * H (-β₂) + b₁ * H β₂ + (b₁ * H (-β₂) + a₁ * H β₂) =
          (a₁ + b₁) * (H (-β₂) + H β₂) := by ring
      rw [hlin_h, hab₁, one_mul] at hadd_c
      exact hadd_c
    have hlog_lt :
        Real.log (gaussianIntervalOverlap (Real.exp β₂) t *
          gaussianIntervalOverlap (Real.exp β₂)⁻¹ t) <
        Real.log (gaussianIntervalOverlap (Real.exp β₁) t *
          gaussianIntervalOverlap (Real.exp β₁)⁻¹ t) := by
      have hp1 := gaussianIntervalOverlap_pos (Real.exp_pos β₁) ht
      have hp1i := gaussianIntervalOverlap_pos (Real.exp_pos (-β₁)) ht
      have hp2 := gaussianIntervalOverlap_pos (Real.exp_pos β₂) ht
      have hp2i := gaussianIntervalOverlap_pos (Real.exp_pos (-β₂)) ht
      rw [Real.exp_neg] at hp1i hp2i
      rw [Real.log_mul hp2.ne' hp2i.ne', Real.log_mul hp1.ne' hp1i.ne']
      dsimp [H] at h1
      rw [Real.exp_neg β₁, Real.exp_neg β₂] at h1
      linarith [add_comm (Real.log (gaussianIntervalOverlap (Real.exp β₁) t))
          (Real.log (gaussianIntervalOverlap (Real.exp β₁)⁻¹ t)),
        add_comm (Real.log (gaussianIntervalOverlap (Real.exp β₂) t))
          (Real.log (gaussianIntervalOverlap (Real.exp β₂)⁻¹ t)), h1]
    have hprod_lt :
        gaussianIntervalOverlap (Real.exp β₂) t * gaussianIntervalOverlap (Real.exp β₂)⁻¹ t <
          gaussianIntervalOverlap (Real.exp β₁) t * gaussianIntervalOverlap (Real.exp β₁)⁻¹ t :=
      (Real.log_lt_log_iff
        (mul_pos (gaussianIntervalOverlap_pos (Real.exp_pos β₂) ht)
          (gaussianIntervalOverlap_pos (inv_pos.mpr (Real.exp_pos β₂)) ht))
        (mul_pos (gaussianIntervalOverlap_pos (Real.exp_pos β₁) ht)
          (gaussianIntervalOverlap_pos (inv_pos.mpr (Real.exp_pos β₁)) ht))).mp hlog_lt
    have ht_pos : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
    have hI1_pos : 0 < gaussianIntervalOverlap 1 t := gaussianIntervalOverlap_pos one_pos ht
    calc
      t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap (Real.exp β₂) t *
            gaussianIntervalOverlap (Real.exp β₂)⁻¹ t * gaussianIntervalOverlap 1 t
          = (t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap 1 t) *
              (gaussianIntervalOverlap (Real.exp β₂) t *
                gaussianIntervalOverlap (Real.exp β₂)⁻¹ t) := by ring
      _ < (t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap 1 t) *
              (gaussianIntervalOverlap (Real.exp β₁) t *
                gaussianIntervalOverlap (Real.exp β₁)⁻¹ t) :=
          mul_lt_mul_of_pos_left hprod_lt (mul_pos ht_pos hI1_pos)
      _ = t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap (Real.exp β₁) t *
            gaussianIntervalOverlap (Real.exp β₁)⁻¹ t * gaussianIntervalOverlap 1 t := by ring
  change aspectGreenEnergy (Real.exp β₂) < aspectGreenEnergy (Real.exp β₁)
  rw [aspectGreenEnergy_eq_integral (Real.exp_pos β₂),
    aspectGreenEnergy_eq_integral (Real.exp_pos β₁)]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos))
  have hint1 := gaussianIntervalOverlap_integrable_Ioi (Real.exp_pos β₁)
    (inv_pos.mpr (Real.exp_pos β₁)) one_pos
  have hint2 := gaussianIntervalOverlap_integrable_Ioi (Real.exp_pos β₂)
    (inv_pos.mpr (Real.exp_pos β₂)) one_pos
  have hle : ∫ t in Ioi (0 : ℝ),
        t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap (Real.exp β₂) t *
          gaussianIntervalOverlap (Real.exp β₂)⁻¹ t * gaussianIntervalOverlap 1 t ≤
      ∫ t in Ioi (0 : ℝ),
        t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap (Real.exp β₁) t *
          gaussianIntervalOverlap (Real.exp β₁)⁻¹ t * gaussianIntervalOverlap 1 t :=
    setIntegral_mono_on hint2 hint1 measurableSet_Ioi fun t ht ↦ (hpt t ht).le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hdiff_int := hint1.sub hint2
  have hdiff_zero : ∫ t in Ioi (0 : ℝ),
      (t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap (Real.exp β₁) t *
          gaussianIntervalOverlap (Real.exp β₁)⁻¹ t * gaussianIntervalOverlap 1 t -
        t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap (Real.exp β₂) t *
          gaussianIntervalOverlap (Real.exp β₂)⁻¹ t * gaussianIntervalOverlap 1 t) = 0 := by
    rw [integral_sub hint1 hint2]
    linarith
  have hdiff_pos : 0 < ∫ t in Ioi (0 : ℝ),
      (t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap (Real.exp β₁) t *
          gaussianIntervalOverlap (Real.exp β₁)⁻¹ t * gaussianIntervalOverlap 1 t -
        t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap (Real.exp β₂) t *
          gaussianIntervalOverlap (Real.exp β₂)⁻¹ t * gaussianIntervalOverlap 1 t) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Ioi (0 : ℝ) ⊆ Function.support (fun t ↦
          t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap (Real.exp β₁) t *
            gaussianIntervalOverlap (Real.exp β₁)⁻¹ t * gaussianIntervalOverlap 1 t -
          t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap (Real.exp β₂) t *
            gaussianIntervalOverlap (Real.exp β₂)⁻¹ t * gaussianIntervalOverlap 1 t) := by
        intro t ht
        simp only [Function.mem_support, ne_eq]
        exact sub_ne_zero.mpr (hpt t ht).ne'
      rw [inter_eq_right.mpr hsupp, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ sub_nonneg.mpr (hpt t ht).le
    · exact hdiff_int
  linarith

/-- Unique cubical maximization (`eq:delta-alpha-cube-max`):
for $\alpha > 0$, $\Delta(\alpha) \le \Delta(1)$, with equality iff $\alpha = 1$. -/
theorem aspectGreenEnergy_le_cube {α : ℝ} (hα : 0 < α) :
    aspectGreenEnergy α ≤ aspectGreenEnergy 1 ∧
      (aspectGreenEnergy α = aspectGreenEnergy 1 ↔ α = 1) := by
  by_cases h1 : α = 1
  · subst h1
    exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hlt : aspectGreenEnergy α < aspectGreenEnergy 1 := by
      rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
      · rw [aspectGreenEnergy_inv hα]
        have hinv : 1 < α⁻¹ := (one_lt_inv₀ hα).mpr hlt1
        have hlog : 0 < Real.log α⁻¹ := Real.log_pos hinv
        have hstrict := aspectGreenEnergy_strictAntiOn_exp (le_rfl : (0 : ℝ) ∈ Ici 0) hlog.le hlog
        dsimp only at hstrict
        rwa [Real.exp_zero, Real.exp_log (inv_pos.mpr hα)] at hstrict
      · have hlog : 0 < Real.log α := Real.log_pos hgt1
        have hstrict := aspectGreenEnergy_strictAntiOn_exp (le_rfl : (0 : ℝ) ∈ Ici 0) hlog.le hlog
        dsimp only at hstrict
        rwa [Real.exp_zero, Real.exp_log hα] at hstrict
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun h ↦ absurd h h1⟩⟩

/-- Positivity $\Delta(\alpha) > 0$ for all $\alpha > 0$. -/
theorem aspectGreenEnergy_pos {α : ℝ} (hα : 0 < α) : 0 < aspectGreenEnergy α := by
  rw [aspectGreenEnergy_eq_integral hα]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) ?_
  have hint := gaussianIntervalOverlap_integrable_Ioi hα (inv_pos.mpr hα) one_pos
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : Ioi (0 : ℝ) ⊆ Function.support (fun t : ℝ ↦
        t ^ (-(1 / 2 : ℝ)) * gaussianIntervalOverlap α t *
          gaussianIntervalOverlap α⁻¹ t * gaussianIntervalOverlap 1 t) := by
      intro t (ht : 0 < t)
      simp only [Function.mem_support, ne_eq]
      have hpos1 := Real.rpow_pos_of_pos ht (-(1 / 2 : ℝ))
      have hpos2 := gaussianIntervalOverlap_pos hα ht
      have hpos3 := gaussianIntervalOverlap_pos (inv_pos.mpr hα) ht
      have hpos4 := gaussianIntervalOverlap_pos one_pos ht
      positivity
    rw [inter_eq_right.mpr hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
        (gaussianIntervalOverlap_pos hα ht).le)
        (gaussianIntervalOverlap_pos (inv_pos.mpr hα) ht).le)
        (gaussianIntervalOverlap_pos one_pos ht).le
  · exact hint

/-! ### 2. Appendix B: Cube Box Integral Reduction and Closed Form -/

private lemma gaussianIntervalOverlap_one_eq_Icc {t : ℝ} :
    gaussianIntervalOverlap 1 t =
      ∫ s in Icc (-1 : ℝ) 1, (1 - |s|) * Real.exp (-t * s ^ 2) := by
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-t * u ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
  have htri := triangle_kernel_integral_Icc 1 zero_le_one (fun u ↦ Real.exp (-t * u ^ 2)) hcont
  have hcongr : (∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, Real.exp (-t * |x - y| ^ 2)) =
      ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, Real.exp (-t * (x - y) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦
      setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    rw [sq_abs]
  rw [gaussianIntervalOverlap_def, ← hcongr, htri]
  have hcont_abs : Continuous (fun s : ℝ ↦ (1 - |s|) * Real.exp (-t * s ^ 2)) :=
    (continuous_const.sub continuous_abs).mul hcont
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs.intervalIntegrable (-1) 0) (hcont_abs.intervalIntegrable 0 1)]
  have hleft : (∫ s in (-1 : ℝ)..0, (1 - |s|) * Real.exp (-t * s ^ 2)) =
      ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (-t * s ^ 2) := by
    have hc : EqOn (fun s : ℝ ↦ (1 - |s|) * Real.exp (-t * s ^ 2))
        (fun s : ℝ ↦ (1 - (-s)) * Real.exp (-t * (-s) ^ 2)) (uIcc (-1) 0) := by
      intro s hs
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hs
      dsimp only
      rw [abs_of_nonpos hs.2, neg_sq]
    rw [intervalIntegral.integral_congr hc,
      intervalIntegral.integral_comp_neg (fun s ↦ (1 - s) * Real.exp (-t * s ^ 2))]
    norm_num
  have hright : (∫ s in (0 : ℝ)..1, (1 - |s|) * Real.exp (-t * s ^ 2)) =
      ∫ s in (0 : ℝ)..1, (1 - s) * Real.exp (-t * s ^ 2) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [abs_of_nonneg hs.1]
  rw [hleft, hright, two_mul]

/-- Difference-variable reduction of `cubeBoxIntegral` (`eq:delta-reduced`):
$\Delta_3(-1) = \int_{[-1, 1]^3}
\frac{(1 - |r_1|)(1 - |r_2|)(1 - |r_3|)}{\sqrt{r_1^2 + r_2^2 + r_3^2}}\,d^3 r$. -/
theorem cubeBoxIntegral_eq_reduced :
    cubeBoxIntegral =
      ∫ r in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        ((1 - |r.1|) * (1 - |r.2.1|) * (1 - |r.2.2|)) /
          Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2) := by
  let C3 : Set (ℝ × ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hC3_meas : MeasurableSet C3 :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  let Ψ : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun z ↦
    (Real.sqrt Real.pi)⁻¹ * z.2 ^ (-(1 / 2 : ℝ)) *
      (((1 - |z.1.1|) * Real.exp (-z.2 * z.1.1 ^ 2)) *
        ((1 - |z.1.2.1|) * Real.exp (-z.2 * z.1.2.1 ^ 2)) *
        ((1 - |z.1.2.2|) * Real.exp (-z.2 * z.1.2.2 ^ 2)))
  have hΨ_meas : Measurable Ψ := by
    unfold Ψ
    fun_prop
  have hcube_lint : ENNReal.ofReal cubeBoxIntegral =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ r in C3, ENNReal.ofReal (Ψ (r, t))
        ∂(volume.prod (volume.prod volume)) := by
    rw [cubeBoxIntegral_def, unitCubeCell_def,
      flatGreenEnergy_rectCell_lintegral_eq one_pos one_pos one_pos]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have h1D : (∫⁻ s in Icc (-1 : ℝ) 1, ENNReal.ofReal ((1 - |s|) * Real.exp (-t * s ^ 2))) =
        ENNReal.ofReal (gaussianIntervalOverlap 1 t) := by
      have hint1D : IntegrableOn (fun s : ℝ ↦ (1 - |s|) * Real.exp (-t * s ^ 2))
          (Icc (-1 : ℝ) 1) :=
        Continuous.continuousOn (by fun_prop) |>.integrableOn_compact isCompact_Icc
      have hnn1D : 0 ≤ᵐ[volume.restrict (Icc (-1 : ℝ) 1)]
          fun s : ℝ ↦ (1 - |s|) * Real.exp (-t * s ^ 2) :=
        ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
          mul_nonneg (sub_nonneg.mpr (abs_le.mpr hs)) (Real.exp_nonneg _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint1D hnn1D, gaussianIntervalOverlap_one_eq_Icc]
    have hsplit_r : (∫⁻ r in C3, ENNReal.ofReal (Ψ (r, t))
        ∂(volume.prod (volume.prod volume))) =
        ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi)⁻¹) *
          (ENNReal.ofReal (gaussianIntervalOverlap 1 t) *
            ENNReal.ofReal (gaussianIntervalOverlap 1 t) *
            ENNReal.ofReal (gaussianIntervalOverlap 1 t)) := by
      have hcongr_r : (∫⁻ r in C3, ENNReal.ofReal (Ψ (r, t))
          ∂(volume.prod (volume.prod volume))) =
          ∫⁻ r in C3, ENNReal.ofReal (t ^ (-(1 / 2 : ℝ)) * (Real.sqrt Real.pi)⁻¹) *
            (ENNReal.ofReal ((1 - |r.1|) * Real.exp (-t * r.1 ^ 2)) *
              ENNReal.ofReal ((1 - |r.2.1|) * Real.exp (-t * r.2.1 ^ 2)) *
              ENNReal.ofReal ((1 - |r.2.2|) * Real.exp (-t * r.2.2 ^ 2)))
            ∂(volume.prod (volume.prod volume)) := by
        refine setLIntegral_congr_fun hC3_meas fun r hr ↦ ?_
        dsimp only [Ψ]
        have h1 : 0 ≤ (1 - |r.1|) * Real.exp (-t * r.1 ^ 2) :=
          mul_nonneg (sub_nonneg.mpr (abs_le.mpr hr.1)) (Real.exp_nonneg _)
        have h2 : 0 ≤ (1 - |r.2.1|) * Real.exp (-t * r.2.1 ^ 2) :=
          mul_nonneg (sub_nonneg.mpr (abs_le.mpr hr.2.1)) (Real.exp_nonneg _)
        have h3 : 0 ≤ (1 - |r.2.2|) * Real.exp (-t * r.2.2 ^ 2) :=
          mul_nonneg (sub_nonneg.mpr (abs_le.mpr hr.2.2)) (Real.exp_nonneg _)
        have h12 : ENNReal.ofReal ((1 - |r.1|) * Real.exp (-t * r.1 ^ 2)) *
            ENNReal.ofReal ((1 - |r.2.1|) * Real.exp (-t * r.2.1 ^ 2)) =
            ENNReal.ofReal (((1 - |r.1|) * Real.exp (-t * r.1 ^ 2)) *
              ((1 - |r.2.1|) * Real.exp (-t * r.2.1 ^ 2))) :=
          (ENNReal.ofReal_mul h1).symm
        have h123 : ENNReal.ofReal (((1 - |r.1|) * Real.exp (-t * r.1 ^ 2)) *
              ((1 - |r.2.1|) * Real.exp (-t * r.2.1 ^ 2))) *
            ENNReal.ofReal ((1 - |r.2.2|) * Real.exp (-t * r.2.2 ^ 2)) =
            ENNReal.ofReal (((1 - |r.1|) * Real.exp (-t * r.1 ^ 2)) *
              ((1 - |r.2.1|) * Real.exp (-t * r.2.1 ^ 2)) *
              ((1 - |r.2.2|) * Real.exp (-t * r.2.2 ^ 2))) :=
          (ENNReal.ofReal_mul (mul_nonneg h1 h2)).symm
        rw [h12, h123, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      rw [hcongr_r, lintegral_const_mul _ (by fun_prop),
        setLIntegral_prod_Icc_three
          (fun s ↦ ENNReal.ofReal ((1 - |s|) * Real.exp (-t * s ^ 2)))
          (fun s ↦ ENNReal.ofReal ((1 - |s|) * Real.exp (-t * s ^ 2)))
          (fun s ↦ ENNReal.ofReal ((1 - |s|) * Real.exp (-t * s ^ 2)))
          (by fun_prop) (by fun_prop) (by fun_prop), h1D]
    have h1p := (gaussianIntervalOverlap_pos one_pos ht).le
    rw [hsplit_r, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg h1p h1p),
      ← ENNReal.ofReal_mul (by positivity)]
  have hswap : (∫⁻ t in Ioi (0 : ℝ), ∫⁻ r in C3, ENNReal.ofReal (Ψ (r, t))
      ∂(volume.prod (volume.prod volume))) =
      ∫⁻ r in C3, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Ψ (r, t)))
        ∂(volume.prod (volume.prod volume)) := by
    rw [← setLIntegral_prod_symm (fun z ↦ ENNReal.ofReal (Ψ z))
          (by fun_prop : Measurable fun z ↦ ENNReal.ofReal (Ψ z)).aemeasurable,
        setLIntegral_prod (fun z ↦ ENNReal.ofReal (Ψ z))
          (by fun_prop : Measurable fun z ↦ ENNReal.ofReal (Ψ z)).aemeasurable]
  let gR : ℝ × ℝ × ℝ → ℝ := fun r ↦
    ((1 - |r.1|) * (1 - |r.2.1|) * (1 - |r.2.2|)) /
      Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2)
  have hgR_meas : Measurable gR := by
    unfold gR
    fun_prop
  have hr_lint : (∫⁻ r in C3, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Ψ (r, t)))
      ∂(volume.prod (volume.prod volume))) =
      ∫⁻ r in C3, ENNReal.ofReal (gR r) ∂(volume.prod (volume.prod volume)) := by
    have hne0 : ∀ᵐ (r : ℝ × ℝ × ℝ) ∂(volume.prod (volume.prod volume)), r ≠ (0, 0, 0) := by
      have h0_null : (volume.prod (volume.prod volume)) ({(0, 0, 0)} : Set (ℝ × ℝ × ℝ)) = 0 :=
        measure_singleton _
      rw [ae_iff]
      simp only [not_not]
      exact h0_null
    refine setLIntegral_congr_fun_ae hC3_meas ?_
    filter_upwards [hne0] with r hne hrC3
    have hsq_pos : 0 < r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : r.1 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg r.1, sq_nonneg r.2.1, sq_nonneg r.2.2])
      have h2 : r.2.1 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg r.1, sq_nonneg r.2.1, sq_nonneg r.2.2])
      have h3 : r.2.2 = 0 :=
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg r.1, sq_nonneg r.2.1, sq_nonneg r.2.2])
      exact hne (Prod.ext h1 (Prod.ext h2 h3))
    have hρ_pos : 0 < Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2) := Real.sqrt_pos.mpr hsq_pos
    have hnum_nn : 0 ≤ (1 - |r.1|) * (1 - |r.2.1|) * (1 - |r.2.2|) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (abs_le.mpr hrC3.1))
        (sub_nonneg.mpr (abs_le.mpr hrC3.2.1)))
        (sub_nonneg.mpr (abs_le.mpr hrC3.2.2))
    have hint_t : IntegrableOn (fun t : ℝ ↦ Ψ (r, t)) (Ioi (0 : ℝ)) := by
      have h0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := -(1 / 2 : ℝ))
        (b := r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2) (by norm_num) zero_lt_one hsq_pos
      refine IntegrableOn.congr_fun
        (Integrable.const_mul h0 ((Real.sqrt Real.pi)⁻¹ *
          ((1 - |r.1|) * (1 - |r.2.1|) * (1 - |r.2.2|))))
        (fun t _ ↦ ?_) measurableSet_Ioi
      dsimp only [Ψ]
      have hexp : Real.exp (-(r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2) * t) =
          Real.exp (-t * r.1 ^ 2) * Real.exp (-t * r.2.1 ^ 2) * Real.exp (-t * r.2.2 ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
      rw [Real.rpow_one, hexp]
      ring
    have hnn_t : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦ Ψ (r, t) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        dsimp only [Ψ]
        have h1nn : 0 ≤ (1 - |r.1|) * Real.exp (-t * r.1 ^ 2) :=
          mul_nonneg (sub_nonneg.mpr (abs_le.mpr hrC3.1)) (Real.exp_nonneg _)
        have h2nn : 0 ≤ (1 - |r.2.1|) * Real.exp (-t * r.2.1 ^ 2) :=
          mul_nonneg (sub_nonneg.mpr (abs_le.mpr hrC3.2.1)) (Real.exp_nonneg _)
        have h3nn : 0 ≤ (1 - |r.2.2|) * Real.exp (-t * r.2.2 ^ 2) :=
          mul_nonneg (sub_nonneg.mpr (abs_le.mpr hrC3.2.2)) (Real.exp_nonneg _)
        exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Real.rpow_nonneg ht.le _)) (mul_nonneg (mul_nonneg h1nn h2nn) h3nn)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t hnn_t]
    congr 1
    have hrew : (∫ t in Ioi (0 : ℝ), Ψ (r, t)) =
        ((1 - |r.1|) * (1 - |r.2.1|) * (1 - |r.2.2|)) *
          ((Real.sqrt Real.pi)⁻¹ * ∫ t in Ioi (0 : ℝ),
            t ^ (-(1 / 2 : ℝ)) *
              Real.exp (-t * (Real.sqrt (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2)) ^ 2)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [Ψ]
      have hexp : Real.exp (-t * r.1 ^ 2) * Real.exp (-t * r.2.1 ^ 2) * Real.exp (-t * r.2.2 ^ 2) =
          Real.exp (-t * (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        ring_nf
      rw [Real.sq_sqrt hsq_pos.le, ← hexp]
      ring
    dsimp only [gR]
    rw [hrew, ← schwinger_one_half hρ_pos, div_eq_mul_inv]
  have hgR_nonneg : ∀ r ∈ C3, 0 ≤ gR r := fun r hr ↦ by
    dsimp [gR]
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (abs_le.mpr hr.1))
      (sub_nonneg.mpr (abs_le.mpr hr.2.1)))
      (sub_nonneg.mpr (abs_le.mpr hr.2.2))) (Real.sqrt_nonneg _)
  have hgR_int : IntegrableOn gR C3 (volume.prod (volume.prod volume)) := by
    refine ⟨hgR_meas.aestronglyMeasurable, ?_⟩
    dsimp only [HasFiniteIntegral]
    have hcongr : (∫⁻ r in C3, ‖gR r‖ₑ ∂(volume.prod (volume.prod volume))) =
        ∫⁻ r in C3, ENNReal.ofReal (gR r) ∂(volume.prod (volume.prod volume)) :=
      setLIntegral_congr_fun hC3_meas fun r hr ↦ Real.eNorm_eq_ofReal (hgR_nonneg r hr)
    rw [hcongr, ← hr_lint, ← hswap, ← hcube_lint]
    exact ENNReal.ofReal_lt_top
  have hofReal_final : ENNReal.ofReal cubeBoxIntegral =
      ENNReal.ofReal (∫ r in C3, gR r ∂(volume.prod (volume.prod volume))) := by
    rw [hcube_lint, hswap, hr_lint,
      ofReal_integral_eq_lintegral_ofReal hgR_int
        (ae_restrict_of_forall_mem hC3_meas hgR_nonneg)]
  exact (ENNReal.ofReal_eq_ofReal_iff (by rw [cubeBoxIntegral_def]; exact flatGreenEnergy_nonneg _)
    (setIntegral_nonneg_ae hC3_meas
      (ae_of_all _ fun r hr ↦ hgR_nonneg r hr))).mp hofReal_final

/-- Positivity $\Delta_3(-1) > 0$ of the unit-cube box integral. -/
theorem cubeBoxIntegral_pos : 0 < cubeBoxIntegral := by
  have h1 : unitCubeCell = aspectCell 1 := by
    rw [unitCubeCell_def, aspectCell_def, inv_one]
  rw [cubeBoxIntegral_def, h1, ← aspectGreenEnergy_def]
  exact aspectGreenEnergy_pos one_pos

/-- Known closed form of $\Delta_3(-1)$ (`eq:delta3-closed-form`). -/
@[expose] noncomputable def cubeBoxIntegralClosedForm : ℝ :=
  (2 / 5 : ℝ) * (1 + Real.sqrt 2 - 2 * Real.sqrt 3) - 2 * Real.pi / 3 - 6 * Real.log 2 +
    2 * Real.log (1 + Real.sqrt 2) + 12 * Real.log (1 + Real.sqrt 3) -
    4 * Real.log (2 + Real.sqrt 3)

theorem cubeBoxIntegralClosedForm_def :
    cubeBoxIntegralClosedForm =
      (2 / 5 : ℝ) * (1 + Real.sqrt 2 - 2 * Real.sqrt 3) - 2 * Real.pi / 3 - 6 * Real.log 2 +
        2 * Real.log (1 + Real.sqrt 2) + 12 * Real.log (1 + Real.sqrt 3) -
        4 * Real.log (2 + Real.sqrt 3) :=
  rfl

/-- Exact Bailey–Borwein–Crandall closed-form evaluation of `cubeBoxIntegral`
(`eq:delta3-closed-form`). -/
theorem cubeBoxIntegral_eq_closedForm :
    cubeBoxIntegral = cubeBoxIntegralClosedForm := by
  rw [cubeBoxIntegral_eq_reduced, cubeBoxIntegralClosedForm_def]
  exact cubeReducedIntegral_eq_closedForm

/-! ### 3. Section 8.5: Reference-Cell Scalar Comparison Coefficient -/

/-- Aspect-ratio reference-cell comparison coefficient
$\overline{\Theta}_\alpha^{(N)} = \frac{N \pi^2}{1440 \Delta(\alpha)}$
(`eq:expected-theta-alpha-N`). -/
@[expose] noncomputable def aspectComparisonCoeff (N : ℕ) (α : ℝ) : ℝ :=
  (N : ℝ) * Real.pi ^ 2 / (1440 * aspectGreenEnergy α)

theorem aspectComparisonCoeff_def (N : ℕ) (α : ℝ) :
    aspectComparisonCoeff N α = (N : ℝ) * Real.pi ^ 2 / (1440 * aspectGreenEnergy α) :=
  rfl

/-- Cubical reference-cell comparison coefficient
$\overline{\Theta}_\Delta^{(N)} = \overline{\Theta}_1^{(N)}$
(`eq:expected-theta-N`). -/
@[expose] noncomputable def cubeComparisonCoeff (N : ℕ) : ℝ :=
  aspectComparisonCoeff N 1

theorem cubeComparisonCoeff_def (N : ℕ) :
    cubeComparisonCoeff N = aspectComparisonCoeff N 1 :=
  rfl

/-- Finite-part ratio identity (`eq:expected-theta-alpha-N`):
$-\frac{a}{n^2 \hbar c \Delta(\alpha)} \cdot
\left(-\frac{n^2}{a} \frac{N \pi^2 \hbar c}{1440}\right) = \overline{\Theta}_\alpha^{(N)}$. -/
theorem expected_theta_alpha (N : ℕ) {a n hbar c α : ℝ}
    (ha : a ≠ 0) (hn : n ≠ 0) (hhbar : hbar ≠ 0) (hc : c ≠ 0) (hΔ : aspectGreenEnergy α ≠ 0) :
    -(a / (n ^ 2 * hbar * c * aspectGreenEnergy α)) *
        (-(n ^ 2 / a) * ((N : ℝ) * Real.pi ^ 2 * hbar * c / 1440)) =
      aspectComparisonCoeff N α := by
  rw [aspectComparisonCoeff_def]
  field_simp

/-- Cubical minimization of the comparison coefficient (`eq:expected-theta-N`):
for $N \ge 1$ and $\alpha > 0$, $\overline{\Theta}_\Delta^{(N)} \le \overline{\Theta}_\alpha^{(N)}$
with equality iff $\alpha = 1$, and
$\overline{\Theta}_\Delta^{(N)} = \frac{N \pi^2}{1440 \Delta_3(-1)}$. -/
theorem expected_theta_cube_min {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    cubeComparisonCoeff N ≤ aspectComparisonCoeff N α ∧
      (cubeComparisonCoeff N = aspectComparisonCoeff N α ↔ α = 1) ∧
      cubeComparisonCoeff N = (N : ℝ) * Real.pi ^ 2 / (1440 * cubeBoxIntegral) := by
  have hcube_eq : cubeComparisonCoeff N = (N : ℝ) * Real.pi ^ 2 / (1440 * cubeBoxIntegral) := by
    rw [cubeComparisonCoeff_def, aspectComparisonCoeff_def, aspectGreenEnergy_def,
      aspectCell_def, inv_one, ← unitCubeCell_def, ← cubeBoxIntegral_def]
  have h1_pos : 0 < aspectGreenEnergy 1 := aspectGreenEnergy_pos one_pos
  have hα_pos : 0 < aspectGreenEnergy α := aspectGreenEnergy_pos hα
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hN
  have hnum_pos : 0 < (N : ℝ) * Real.pi ^ 2 := mul_pos hN_pos (sq_pos_of_pos Real.pi_pos)
  obtain ⟨hle, heq⟩ := aspectGreenEnergy_le_cube hα
  refine ⟨?_, ?_, hcube_eq⟩
  · rw [cubeComparisonCoeff_def, aspectComparisonCoeff_def, aspectComparisonCoeff_def]
    exact div_le_div_of_nonneg_left hnum_pos.le (by positivity) (by linarith)
  · constructor
    · intro h
      rw [cubeComparisonCoeff_def, aspectComparisonCoeff_def, aspectComparisonCoeff_def] at h
      have hinv : (1440 * aspectGreenEnergy 1)⁻¹ = (1440 * aspectGreenEnergy α)⁻¹ := by
        simpa [div_eq_mul_inv, mul_left_cancel_iff_of_pos hnum_pos] using h
      have hden : 1440 * aspectGreenEnergy 1 = 1440 * aspectGreenEnergy α :=
        inv_injective hinv
      exact heq.mp (by linarith)
    · intro hα1
      subst hα1
      exact cubeComparisonCoeff_def N

/-- Two-channel cubical comparison coefficient (`eq:expected-theta-two-channel`):
$\overline{\Theta}_\Delta^{(2)} = \frac{\pi^2}{720 \Delta_3(-1)}$. -/
theorem expected_theta_two_channel :
    cubeComparisonCoeff 2 = Real.pi ^ 2 / (720 * cubeBoxIntegral) := by
  rw [cubeComparisonCoeff_def, aspectComparisonCoeff_def, aspectGreenEnergy_def,
    aspectCell_def, inv_one, ← unitCubeCell_def, ← cubeBoxIntegral_def]
  push_cast
  ring

end Papers.arxiv_2605_06693
