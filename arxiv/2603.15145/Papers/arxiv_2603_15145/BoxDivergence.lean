module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander G. Huisman, "The moment of inertia
   tensor of an oloid", arXiv:2603.15145, https://arxiv.org/abs/2603.15145. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_15145.EllipticIntegrals
public import Papers.arxiv_2603_15145.SolidReduction

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Box Divergence Theorem Limit and Fubini Swap on the Oloid Parameter Domain

This module isolates the analytic box-divergence limit theorem (`piola_divergence_limit`) and the
weighted Fubini swap theorem (`swap_double_integral_oloid`) on the parameter domain
$(s, m, t) \in [-1, 1] \times [0, 1] \times (-2\pi/3, 2\pi/3)$ used to bridge 3D volume
integrals over `unitOloid` to 2D boundary surface integrals.

## Main declarations

* `Papers.arxiv_2603_15145.swap_double_integral_oloid`: Fubini theorem justifying interchange of
  $\int_0^1 \int_{-2\pi/3}^{2\pi/3}$ and $\int_{-2\pi/3}^{2\pi/3} \int_0^1$ under the integrable
  $(2\cos t + 1)^{-1/2}$ envelope.
* `Papers.arxiv_2603_15145.piola_divergence_limit`: divergence theorem on exhausting sub-boxes
  $[-1, 1] \times [0, 1] \times [-b_n, b_n]$ with $b_n \uparrow 2\pi/3$ and dominated convergence.

## Source correspondence

* `paper.tex`:
  - Section 1 (`\eqref{eq:intixx}`, `\eqref{eq:intiyy}`, lines 81--90, 111--124): analytic box
    exhaustion justifying the divergence-theorem conversion and Fubini interchange.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_15145

open Filter MeasureTheory Set

private lemma cos_two_pi_div_three_box : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private lemma cos_ge_neg_half_box {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) : -1 / 2 ≤ Real.cos t := by
  rw [← cos_two_pi_div_three_box]
  rcases le_total 0 t with ht0 | ht0
  · exact Real.cos_le_cos_of_nonneg_of_le_pi ht0 (by linarith [Real.pi_pos]) ht.2
  · rw [← Real.cos_neg t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.mpr ht0) (by linarith [Real.pi_pos])
      (by linarith [ht.1])

private lemma cos_add_one_pos_box {t : ℝ}
    (ht : t ∈ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) : 0 < Real.cos t + 1 := by
  linarith [cos_ge_neg_half_box ht]

private lemma face0_to_iterated {g : ℝ → ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-b) b)) :
    (∫ y in Icc (![-1, 0, -b] ∘ (0 : Fin 3).succAbove) (![1, 1, b] ∘ (0 : Fin 3).succAbove),
      g (y 0) (y 1)) =
      ∫ m in (0 : ℝ)..1, ∫ t in (-b)..b, g m t := by
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hemp : MeasurePreserving e2 volume volume := volume_preserving_finTwoArrow ℝ
  have hpre : e2 ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (-b) b) =
      Icc (![-1, 0, -b] ∘ (0 : Fin 3).succAbove) (![1, 1, b] ∘ (0 : Fin 3).succAbove) := by
    ext y
    simp only [e2, MeasurableEquiv.finTwoArrow, Set.mem_preimage, Set.mem_prod,
      Set.mem_Icc, Pi.le_def, Function.comp_apply]
    constructor
    · rintro ⟨⟨hm0, hm1⟩, ⟨ht0, ht1⟩⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simpa using ‹_›
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0 0, h1 0⟩, ⟨h0 1, h1 1⟩⟩
  have hcov :
      (∫ y in Icc (![-1, 0, -b] ∘ (0 : Fin 3).succAbove) (![1, 1, b] ∘ (0 : Fin 3).succAbove),
        g (y 0) (y 1)) =
        ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (-b) b, g p.1 p.2 := by
    rw [← hpre]
    exact hemp.setIntegral_preimage_emb e2.measurableEmbedding (fun p ↦ g p.1 p.2) _
  rw [hcov]
  have hint : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (-b) b))) := by
    have hcomp : IntegrableOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (-b) b) :=
      hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hcomp
  have hprod : ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (-b) b, g p.1 p.2 =
      ∫ m in Icc (0 : ℝ) 1, ∫ t in Icc (-b) b, g m t := by
    simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using
      integral_prod (fun p : ℝ × ℝ ↦ g p.1 p.2) hint
  rw [hprod]
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun m _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma box_to_iterated {H : ℝ → ℝ → ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hH : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2.1 p.2.2)
      (Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-b) b))) :
    (∫ x in Icc ![-1, 0, -b] ![1, 1, b], H (x 0) (x 1) (x 2)) =
      ∫ t in (-b)..b, ∫ m in (0 : ℝ)..1, ∫ s in (-1 : ℝ)..1, H s m t := by
  let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)
  have he3 : MeasurePreserving e3 volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))
  have hpre : e3 ⁻¹' (Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-b) b)) =
      Icc ![-1, 0, -b] ![1, 1, b] := by
    ext x
    simp only [e3, MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_apply,
      MeasurableEquiv.finTwoArrow, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Pi.le_def]
    constructor
    · rintro ⟨⟨hs0, hs1⟩, ⟨hm0, hm1⟩, ⟨ht0, ht1⟩⟩
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> simpa using ‹_›
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0 0, h1 0⟩, ⟨h0 1, h1 1⟩, ⟨h0 2, h1 2⟩⟩
  have hcov :
      (∫ x in Icc ![-1, 0, -b] ![1, 1, b], H (x 0) (x 1) (x 2)) =
        ∫ p in Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-b) b), H p.1 p.2.1 p.2.2 := by
    rw [← hpre]
    exact he3.setIntegral_preimage_emb e3.measurableEmbedding (fun p ↦ H p.1 p.2.1 p.2.2) _
  rw [hcov]
  let Kc : Set (ℝ × ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-b) b)
  have hint : Integrable (fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2.1 p.2.2)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod
        ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (-b) b)))) := by
    have hcomp : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2.1 p.2.2) Kc :=
      hH.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    simpa only [Kc, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hcomp
  have h1 : Integrable (fun q : ℝ × ℝ ↦ ∫ s in Icc (-1 : ℝ) 1, H s q.1 q.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (-b) b))) := by
    simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using hint.integral_prod_right
  have hfub1 : ∫ p in Kc, H p.1 p.2.1 p.2.2 =
      ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-b) b, ∫ s in Icc (-1 : ℝ) 1, H s q.1 q.2 := by
    simpa only [Kc, Measure.volume_eq_prod, ← Measure.prod_restrict] using
      integral_prod_symm (fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2.1 p.2.2) hint
  have hfub2 : ∫ q in Icc (0 : ℝ) 1 ×ˢ Icc (-b) b, ∫ s in Icc (-1 : ℝ) 1, H s q.1 q.2 =
      ∫ t in Icc (-b) b, ∫ m in Icc (0 : ℝ) 1, ∫ s in Icc (-1 : ℝ) 1, H s m t := by
    simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using
      integral_prod_symm (fun q : ℝ × ℝ ↦ ∫ s in Icc (-1 : ℝ) 1, H s q.1 q.2) h1
  rw [hfub1, hfub2]
  rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun m _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by norm_num), ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma integrable_prod_div_bound (C : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ C * (1 / Real.sqrt (2 * Real.cos p.2 + 1)))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod
        (volume.restrict (Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)))) := by
  have h1 : Integrable (fun _ : ℝ ↦ C) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have h2 : Integrable (fun t : ℝ ↦ 1 / Real.sqrt (2 * Real.cos t + 1))
      (volume.restrict (Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3))) :=
    integrableOn_inv_sqrt_two_cos_add_one.mono_set Ioo_subset_Ioc_self
  exact h1.mul_prod h2

/-- Fubini interchange for functions continuous on $(0, 1) \times (-2\pi/3, 2\pi/3)$ and dominated
by a constant multiple of $(2\cos t + 1)^{-1/2}$. -/
theorem swap_double_integral_oloid {G : ℝ → ℝ → ℝ} {C : ℝ}
    (hcont : ContinuousOn (Function.uncurry G)
      (Ioo (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)))
    (hbnd : ∀ m ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3),
      |G m t| ≤ C * (1 / Real.sqrt (2 * Real.cos t + 1))) :
    (∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), G m t) =
      ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), ∫ m in (0 : ℝ)..1, G m t := by
  let M : Set ℝ := Ioo 0 1
  let T : Set ℝ := Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let F : ℝ × ℝ → ℝ := Function.uncurry G
  have hm_int : Integrable F ((volume.restrict M).prod (volume.restrict T)) := by
    refine (integrable_prod_div_bound C).mono' ?_ ?_
    · have hae : AEStronglyMeasurable F (volume.restrict (M ×ˢ T)) :=
        hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
      simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using hae
    · have hmem : ∀ᵐ p ∂((volume.restrict M).prod (volume.restrict T)), p ∈ M ×ˢ T := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hmem] with p hp
      exact hbnd p.1 hp.1 p.2 hp.2
  have hsym : (∫ m in M, ∫ t in T, G m t) = ∫ t in T, ∫ m in M, G m t :=
    (integral_prod F hm_int).symm.trans (integral_prod_symm F hm_int)
  have hle_t : -2 * Real.pi / 3 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [intervalIntegral.integral_of_le hle_t, integral_Ioc_eq_integral_Ioo]
  have h_lhs : ∫ m in M, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), G m t =
      ∫ m in M, ∫ t in T, G m t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun m _ ↦ ?_
    rw [intervalIntegral.integral_of_le hle_t, integral_Ioc_eq_integral_Ioo]
  have h_rhs : ∫ t in T, ∫ m in (0 : ℝ)..1, G m t = ∫ t in T, ∫ m in M, G m t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [h_lhs, h_rhs, hsym]

private lemma insertNth_zero_fin2 (a : ℝ) (x : Fin 2 → ℝ) :
    Fin.insertNth 0 a x = ![a, x 0, x 1] := by
  ext j
  fin_cases j <;> rfl

private lemma insertNth_one_fin2 (a : ℝ) (x : Fin 2 → ℝ) :
    Fin.insertNth 1 a x = ![x 0, a, x 1] := by
  ext j
  fin_cases j <;> rfl

private lemma insertNth_two_fin2 (a : ℝ) (x : Fin 2 → ℝ) :
    Fin.insertNth 2 a x = ![x 0, x 1, a] := by
  ext j
  fin_cases j <;> rfl

/-- Exhausting box divergence theorem on `[-1, 1] × [0, 1] × [-b_n, b_n]` converting a 3D set
integral over `unitOloid` into a 2D parametric surface integral over `(m, t) ∈ [0, 1] × [-2π/3,
2π/3]` for a Piola-transformed vector field `f`. -/
theorem piola_divergence_limit {f : Fin 3 → (Fin 3 → ℝ) → ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {G : ℝ → ℝ → ℝ} {C_G C_2 : ℝ}
    (hφ_cont : Continuous φ)
    (hf_diff : ∀ x : Fin 3 → ℝ, x 2 ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3) →
      ∀ i, DifferentiableAt ℝ (f i) x)
    (hsum : ∀ x : Fin 3 → ℝ, x 2 ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3) →
      (∑ i : Fin 3, fderiv ℝ (f i) x (Pi.single i 1)) =
        oloidSolidJac (x 1) (x 2) * φ (oloidSolidParam (x 0) (x 1) (x 2)))
    (hface0 : ∀ m : ℝ, ∀ t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3),
      f 0 ![1, m, t] - f 0 ![-1, m, t] = G m t)
    (hface1_0 : ∀ s t : ℝ, f 1 ![s, 0, t] = 0)
    (hface1_1 : ∀ s t : ℝ, f 1 ![s, 1, t] = 0)
    (hface2 : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ m ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3),
      |f 2 ![s, m, t]| ≤ C_2 * Real.sqrt (2 * Real.cos t + 1))
    (hG_cont : ContinuousOn (Function.uncurry G)
      (Icc (0 : ℝ) 1 ×ˢ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)))
    (hG_bnd : ∀ m ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3),
      |G m t| ≤ C_G * (1 / Real.sqrt (2 * Real.cos t + 1))) :
    (∫ p in unitOloid, φ p) =
      ∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), G m t := by
  let M : Set ℝ := Ioo 0 1
  let T : Set ℝ := Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)
  let H : ℝ → ℝ → ℝ → ℝ := fun s m t ↦ oloidSolidJac m t * φ (oloidSolidParam s m t)
  let Kc : Set (ℝ × ℝ × ℝ) :=
    Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-2 * Real.pi / 3) (2 * Real.pi / 3))
  have hKc_compact : IsCompact Kc :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hH_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2.1 p.2.2) Kc := by
    have hjac : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ oloidSolidJac p.2.1 p.2.2) Kc := by
      simp_rw [oloidSolidJac_def]
      have hnum : Continuous (fun p : ℝ × ℝ × ℝ ↦
          p.2.1 * Real.sqrt (2 * Real.cos p.2.2 + 1) *
            ((2 - 3 * p.2.1) * Real.cos p.2.2 + 1)) := by
        fun_prop
      have hden : Continuous (fun p : ℝ × ℝ × ℝ ↦ (Real.cos p.2.2 + 1) ^ 2) := by
        fun_prop
      exact hnum.continuousOn.div hden.continuousOn fun p hp ↦
        pow_ne_zero 2 (cos_add_one_pos_box hp.2.2).ne'
    have hparam : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ oloidSolidParam p.1 p.2.1 p.2.2) Kc := by
      let e : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
      have heq : (fun p : ℝ × ℝ × ℝ ↦ oloidSolidParam p.1 p.2.1 p.2.2) =
          fun p ↦ e ![-1 / 2 + p.2.1 / (Real.cos p.2.2 + 1) + (p.2.1 - 1) * Real.cos p.2.2,
            (1 - p.2.1) * Real.sin p.2.2,
            p.1 * (p.2.1 * Real.sqrt (2 * Real.cos p.2.2 + 1) / (Real.cos p.2.2 + 1))] := by
        ext p i
        fin_cases i <;> simp [e, oloidSolidParam_apply, oloidZRadius_apply]
      rw [heq]
      refine e.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
      have hs : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
      have hm : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
      have hc : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.cos p.2.2) :=
        Real.continuous_cos.comp (continuous_snd.comp continuous_snd)
      have hsin : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.sin p.2.2) :=
        Real.continuous_sin.comp (continuous_snd.comp continuous_snd)
      have hsq : Continuous (fun p : ℝ × ℝ × ℝ ↦ Real.sqrt (2 * Real.cos p.2.2 + 1)) :=
        Real.continuous_sqrt.comp ((continuous_const.mul hc).add continuous_const)
      have hne : ∀ p ∈ Kc, Real.cos p.2.2 + 1 ≠ 0 := fun p hp ↦ (cos_add_one_pos_box hp.2.2).ne'
      fin_cases i <;> dsimp
      · exact (continuousOn_const.add
          (hm.continuousOn.div (hc.add continuous_const).continuousOn hne)).add
          ((hm.sub continuous_const).mul hc).continuousOn
      · exact ((continuous_const.sub hm).mul hsin).continuousOn
      · exact hs.continuousOn.mul
          ((hm.mul hsq).continuousOn.div (hc.add continuous_const).continuousOn hne)
    exact hjac.mul (hφ_cont.comp_continuousOn hparam)
  let bseq : ℕ → ℝ := fun n ↦ (2 * Real.pi / 3) * (1 - 1 / ((n : ℝ) + 2))
  have hb_mem : ∀ n : ℕ, bseq n ∈ Ioo 0 (2 * Real.pi / 3) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by rw [sub_pos, div_lt_one hn]; linarith
    have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [show 0 < 1 / ((n : ℝ) + 2) by positivity]
    have hpi : 0 < 2 * Real.pi / 3 := by positivity [Real.pi_pos]
    dsimp only [bseq]
    exact ⟨mul_pos hpi h1, by nlinarith⟩
  have hdiv_n : ∀ n : ℕ,
      (∫ t in (-bseq n)..(bseq n), ∫ m in (0 : ℝ)..1, ∫ s in (-1 : ℝ)..1, H s m t) =
        (∫ m in (0 : ℝ)..1, ∫ t in (-bseq n)..(bseq n), G m t) +
          ((∫ y in Icc (![-1, 0, -bseq n] ∘ (2 : Fin 3).succAbove)
              (![1, 1, bseq n] ∘ (2 : Fin 3).succAbove),
              f 2 (Fin.insertNth 2 (bseq n) y)) -
            ∫ y in Icc (![-1, 0, -bseq n] ∘ (2 : Fin 3).succAbove)
              (![1, 1, bseq n] ∘ (2 : Fin 3).succAbove),
              f 2 (Fin.insertNth 2 (-bseq n) y)) := by
    intro n
    set b := bseq n
    have hb0 : 0 < b := (hb_mem n).1
    have hb_lt : b < 2 * Real.pi / 3 := (hb_mem n).2
    let aV : Fin 3 → ℝ := ![-1, 0, -b]
    let bV : Fin 3 → ℝ := ![1, 1, b]
    have hle : aV ≤ bV := fun i ↦ by fin_cases i <;> simp [aV, bV]; linarith
    have hbox_mem : ∀ x ∈ Icc aV bV, x 2 ∈ T := fun x hx ↦
      ⟨by have := hx.1 2; simp only [aV, Matrix.cons_val] at this; linarith,
       by have := hx.2 2; simp only [bV, Matrix.cons_val] at this; linarith⟩
    have hHc : ∀ i, ContinuousOn (f i) (Icc aV bV) := fun i x hx ↦
      (hf_diff x (hbox_mem x hx) i).continuousAt.continuousWithinAt
    have hHd : ∀ x ∈ (Set.pi Set.univ fun i ↦ Ioo (aV i) (bV i)) \ ∅,
        ∀ i, HasFDerivAt (f i) (fderiv ℝ (f i) x) x := fun x hx i ↦
      (hf_diff x (hbox_mem x ⟨fun j ↦ (hx.1 j trivial).1.le,
        fun j ↦ (hx.1 j trivial).2.le⟩) i).hasFDerivAt
    have hKc_sub : Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-b) b) ⊆ Kc :=
      Set.prod_mono Subset.rfl (Set.prod_mono Subset.rfl
        (Set.Icc_subset_Icc (by linarith) (by linarith)))
    have hH_sub : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2.1 p.2.2)
        (Icc (-1 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-b) b)) :=
      hH_cont.mono hKc_sub
    have hHi : IntegrableOn (fun x ↦ ∑ i : Fin 3, fderiv ℝ (f i) x (Pi.single i 1))
        (Icc aV bV) := by
      have hcont_div : ContinuousOn
          (fun x : Fin 3 → ℝ ↦ ∑ i : Fin 3, fderiv ℝ (f i) x (Pi.single i 1)) (Icc aV bV) := by
        refine ContinuousOn.congr ?_ fun x hx ↦ hsum x (hbox_mem x hx)
        let e3 : (Fin 3 → ℝ) → (ℝ × ℝ × ℝ) := fun x ↦ (x 0, x 1, x 2)
        have he3_cont : Continuous e3 :=
          (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
        refine hH_cont.comp he3_cont.continuousOn fun x hx ↦ ?_
        have hxt := hbox_mem x hx
        exact ⟨⟨hx.1 0, hx.2 0⟩, ⟨hx.1 1, hx.2 1⟩, ⟨hxt.1.le, hxt.2.le⟩⟩
      exact hcont_div.integrableOn_compact isCompact_Icc
    have hdiv := integral_divergence_of_hasFDerivAt_off_countable' aV bV hle f
      (fun i x ↦ fderiv ℝ (f i) x) ∅ Set.countable_empty hHc hHd hHi
    have hlhs : ∫ x in Icc aV bV, ∑ i : Fin 3, fderiv ℝ (f i) x (Pi.single i 1) =
        ∫ x in Icc aV bV, H (x 0) (x 1) (x 2) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ hsum x (hbox_mem x hx)
    rw [hlhs, box_to_iterated hb0 hH_sub, Fin.sum_univ_three] at hdiv
    have hface1_zero :
        (∫ x in Icc (aV ∘ (1 : Fin 3).succAbove) (bV ∘ (1 : Fin 3).succAbove),
          f 1 (Fin.insertNth 1 (bV 1) x)) -
        (∫ x in Icc (aV ∘ (1 : Fin 3).succAbove) (bV ∘ (1 : Fin 3).succAbove),
          f 1 (Fin.insertNth 1 (aV 1) x)) = 0 := by
      have hi1 : ∀ x : Fin 2 → ℝ, f 1 (Fin.insertNth 1 (bV 1) x) = 0 := fun x ↦ by
        rw [show bV 1 = 1 from rfl, insertNth_one_fin2]
        exact hface1_1 (x 0) (x 1)
      have hi0 : ∀ x : Fin 2 → ℝ, f 1 (Fin.insertNth 1 (aV 1) x) = 0 := fun x ↦ by
        rw [show aV 1 = 0 from rfl, insertNth_one_fin2]
        exact hface1_0 (x 0) (x 1)
      simp_rw [hi1, hi0, setIntegral_const, smul_zero, sub_self]
    have hface0_eq :
        (∫ x in Icc (aV ∘ (0 : Fin 3).succAbove) (bV ∘ (0 : Fin 3).succAbove),
          f 0 (Fin.insertNth 0 (bV 0) x)) -
        (∫ x in Icc (aV ∘ (0 : Fin 3).succAbove) (bV ∘ (0 : Fin 3).succAbove),
          f 0 (Fin.insertNth 0 (aV 0) x)) =
        ∫ m in (0 : ℝ)..1, ∫ t in (-b)..b, G m t := by
      have hf1 : ∀ x : Fin 2 → ℝ,
          f 0 (Fin.insertNth 0 (bV 0) x) = f 0 ![1, x 0, x 1] := fun x ↦ by
        rw [show bV 0 = 1 from rfl, insertNth_zero_fin2]
      have hf0 : ∀ x : Fin 2 → ℝ,
          f 0 (Fin.insertNth 0 (aV 0) x) = f 0 ![-1, x 0, x 1] := fun x ↦ by
        rw [show aV 0 = -1 from rfl, insertNth_zero_fin2]
      have hsucc1 : (0 : Fin 3).succAbove 1 = 2 := rfl
      have ha1 : (aV ∘ (0 : Fin 3).succAbove) 1 = -b := rfl
      have hb1 : (bV ∘ (0 : Fin 3).succAbove) 1 = b := rfl
      have hx_mem_T : ∀ x ∈ Icc (aV ∘ (0 : Fin 3).succAbove) (bV ∘ (0 : Fin 3).succAbove),
          x 1 ∈ T := fun x hx ↦ by
        have hlo : -b ≤ x 1 := ha1 ▸ hx.1 1
        have hhi : x 1 ≤ b := hb1 ▸ hx.2 1
        exact ⟨by linarith, by linarith⟩
      have hdiff_int : IntegrableOn
          (fun x : Fin 2 → ℝ ↦ f 0 (Fin.insertNth 0 (bV 0) x))
          (Icc (aV ∘ (0 : Fin 3).succAbove) (bV ∘ (0 : Fin 3).succAbove)) ∧
          IntegrableOn
          (fun x : Fin 2 → ℝ ↦ f 0 (Fin.insertNth 0 (aV 0) x))
          (Icc (aV ∘ (0 : Fin 3).succAbove) (bV ∘ (0 : Fin 3).succAbove)) := by
        have hc_face : ∀ s0 ∈ ({-1, 1} : Set ℝ), ContinuousOn
            (fun x : Fin 2 → ℝ ↦ f 0 ![s0, x 0, x 1])
            (Icc (aV ∘ (0 : Fin 3).succAbove) (bV ∘ (0 : Fin 3).succAbove)) := by
          intro s0 _ x hx
          have hmem : ![s0, x 0, x 1] 2 ∈ T := hx_mem_T x hx
          have hd : ContinuousAt (f 0) ((fun y : Fin 2 → ℝ ↦ ![s0, y 0, y 1]) x) :=
            (hf_diff ![s0, x 0, x 1] hmem 0).continuousAt
          have hc_map : Continuous (fun y : Fin 2 → ℝ ↦ ![s0, y 0, y 1]) :=
            continuous_pi fun j ↦ by fin_cases j <;> fun_prop
          exact (ContinuousAt.comp (g := f 0) (f := fun y : Fin 2 → ℝ ↦ ![s0, y 0, y 1])
            hd hc_map.continuousAt).continuousWithinAt
        refine ⟨((hc_face 1 (by simp)).congr fun x _ ↦ hf1 x).integrableOn_compact
            isCompact_Icc,
          ((hc_face (-1) (by simp)).congr fun x _ ↦ hf0 x).integrableOn_compact isCompact_Icc⟩
      rw [← integral_sub hdiff_int.1 hdiff_int.2]
      have hcongr : Set.EqOn
          (fun x : Fin 2 → ℝ ↦ f 0 (Fin.insertNth 0 (bV 0) x) - f 0 (Fin.insertNth 0 (aV 0) x))
          (fun x : Fin 2 → ℝ ↦ G (x 0) (x 1))
          (Icc (aV ∘ (0 : Fin 3).succAbove) (bV ∘ (0 : Fin 3).succAbove)) := by
        intro x hx
        dsimp only
        rw [hf1, hf0]
        exact hface0 (x 0) (x 1) (hx_mem_T x hx)
      rw [setIntegral_congr_fun measurableSet_Icc hcongr]
      refine face0_to_iterated hb0 ?_
      refine hG_cont.mono (Set.prod_mono Subset.rfl fun t ht ↦ ?_)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hface0_eq, hface1_zero, add_zero] at hdiv
    exact hdiv
  have hb_tend : Tendsto bseq atTop (nhds (2 * Real.pi / 3)) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden
    have hmul : Tendsto (fun n : ℕ ↦ (2 * Real.pi / 3) * (1 - 1 / ((n : ℝ) + 2)))
        atTop (nhds ((2 * Real.pi / 3) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
    simpa [bseq] using hmul
  have hneg_b_tend : Tendsto (fun n : ℕ ↦ -bseq n) atTop (nhds (-2 * Real.pi / 3)) := by
    have h := hb_tend.neg
    rwa [show -(2 * Real.pi / 3) = -2 * Real.pi / 3 by ring] at h
  let gLHS : ℝ → ℝ := fun t ↦ ∫ m in (0 : ℝ)..1, ∫ s in (-1 : ℝ)..1, H s m t
  have hlhs_tend : Tendsto (fun n : ℕ ↦ ∫ t in (-bseq n)..(bseq n), gLHS t) atTop
      (nhds (∫ p in unitOloid, φ p)) := by
    have hH_int : Integrable (fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2.1 p.2.2)
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod
          ((volume.restrict (Icc (0 : ℝ) 1)).prod
            (volume.restrict (Icc (-2 * Real.pi / 3) (2 * Real.pi / 3))))) := by
      have hcomp : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ H p.1 p.2.1 p.2.2) Kc :=
        hH_cont.integrableOn_compact hKc_compact
      simpa only [Kc, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hcomp
    have hgLHS_int_icc :
        IntegrableOn (fun t ↦ ∫ m in Icc (0 : ℝ) 1, ∫ s in Icc (-1 : ℝ) 1, H s m t)
          (Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) := by
      have h1 : Integrable (fun q : ℝ × ℝ ↦ ∫ s in Icc (-1 : ℝ) 1, H s q.1 q.2)
          ((volume.restrict (Icc (0 : ℝ) 1)).prod
            (volume.restrict (Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)))) := by
        simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict] using
          hH_int.integral_prod_right
      simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using
        h1.integral_prod_right
    have hgLHS_eq : Set.EqOn
        (fun t ↦ ∫ m in Icc (0 : ℝ) 1, ∫ s in Icc (-1 : ℝ) 1, H s m t)
        gLHS (Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) := by
      intro t _
      dsimp only [gLHS]
      rw [intervalIntegral.integral_of_le zero_le_one,
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine setIntegral_congr_fun measurableSet_Icc fun m _ ↦ ?_
      rw [intervalIntegral.integral_of_le (by norm_num),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hgLHS_int : IntegrableOn gLHS (Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :=
      (hgLHS_int_icc.congr_fun hgLHS_eq measurableSet_Icc).mono_set Ioc_subset_Icc_self
    let FL : ℕ → ℝ → ℝ := fun n t ↦ (Ioc (-bseq n) (bseq n)).indicator gLHS t
    have hFL_meas : ∀ n : ℕ, AEStronglyMeasurable (FL n)
        (volume.restrict (Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3))) :=
      fun n ↦ hgLHS_int.aestronglyMeasurable.indicator measurableSet_Ioc
    have hFL_bound : ∀ n : ℕ,
        ∀ᵐ t ∂(volume.restrict (Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3))),
          ‖FL n t‖ ≤ ‖gLHS t‖ := by
      intro n
      refine Eventually.of_forall fun t ↦ ?_
      exact norm_indicator_le_norm_self _ _
    have hFL_lim : ∀ᵐ t ∂(volume.restrict (Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3))),
        Tendsto (fun n ↦ FL n t) atTop (nhds (gLHS t)) := by
      have hae_ne : ∀ᵐ t ∂volume, t ≠ 2 * Real.pi / 3 := Measure.ae_ne volume (2 * Real.pi / 3)
      have hae_mem : ∀ᵐ t ∂(volume.restrict (Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3))),
          t ∈ Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3) := ae_restrict_mem measurableSet_Ioc
      filter_upwards [ae_restrict_of_ae hae_ne, hae_mem] with t hne ht
      have ht_ioo : t ∈ T := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
      have h_ev1 : ∀ᶠ n in atTop, -bseq n < t :=
        hneg_b_tend.eventually (eventually_lt_nhds ht_ioo.1)
      have h_ev2 : ∀ᶠ n in atTop, t ≤ bseq n :=
        (hb_tend.eventually (eventually_gt_nhds ht_ioo.2)).mono fun _ h ↦ h.le
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h_ev1, h_ev2] with n hn1 hn2
      dsimp only [FL]
      rw [Set.indicator_of_mem (show t ∈ Ioc (-bseq n) (bseq n) from ⟨hn1, hn2⟩)]
    have htend := tendsto_integral_of_dominated_convergence (fun t ↦ ‖gLHS t‖) hFL_meas
      hgLHS_int.norm hFL_bound hFL_lim
    have hFL_eq : ∀ n : ℕ,
        (∫ t in Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3), FL n t) =
          ∫ t in (-bseq n)..(bseq n), gLHS t := by
      intro n
      have hsub : Ioc (-bseq n) (bseq n) ⊆ Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3) :=
        Set.Ioc_subset_Ioc (by linarith [(hb_mem n).2]) (hb_mem n).2.le
      dsimp only [FL]
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub,
        ← intervalIntegral.integral_of_le (by linarith [(hb_mem n).1])]
    have hlim_eq :
        (∫ t in Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3), gLHS t) = ∫ p in unitOloid, φ p := by
      rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      exact (setIntegral_unitOloid_eq_iterated hφ_cont).symm
    simpa only [hFL_eq, hlim_eq] using htend
  have hrhs1_tend :
      Tendsto (fun n : ℕ ↦ ∫ m in (0 : ℝ)..1, ∫ t in (-bseq n)..(bseq n), G m t) atTop
        (nhds (∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), G m t)) := by
    let μMT : Measure (ℝ × ℝ) := (volume.restrict M).prod (volume.restrict T)
    have hG_meas : AEStronglyMeasurable (Function.uncurry G) μMT := by
      have hae : AEStronglyMeasurable (Function.uncurry G) (volume.restrict (M ×ˢ T)) :=
        (hG_cont.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)).aestronglyMeasurable
          (measurableSet_Ioo.prod measurableSet_Ioo)
      simpa only [μMT, Measure.volume_eq_prod, ← Measure.prod_restrict] using hae
    have hG_int : Integrable (Function.uncurry G) μMT := by
      refine (integrable_prod_div_bound C_G).mono' hG_meas ?_
      have hmem : ∀ᵐ p ∂μMT, p ∈ M ×ˢ T := by
        dsimp only [μMT]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hmem] with p hp
      exact hG_bnd p.1 hp.1 p.2 hp.2
    let FR : ℕ → ℝ × ℝ → ℝ := fun n p ↦
      (Set.univ ×ˢ Ioo (-bseq n) (bseq n)).indicator (Function.uncurry G) p
    have hFR_meas : ∀ n : ℕ, AEStronglyMeasurable (FR n) μMT := fun n ↦
      hG_meas.indicator (MeasurableSet.univ.prod measurableSet_Ioo)
    have hFR_bound : ∀ n : ℕ,
        ∀ᵐ p ∂μMT, ‖FR n p‖ ≤ C_G * (1 / Real.sqrt (2 * Real.cos p.2 + 1)) := by
      intro n
      have hmem : ∀ᵐ p ∂μMT, p ∈ M ×ˢ T := by
        dsimp only [μMT]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hmem] with p hp
      exact (norm_indicator_le_norm_self _ _).trans (hG_bnd p.1 hp.1 p.2 hp.2)
    have hFR_lim : ∀ᵐ p ∂μMT, Tendsto (fun n ↦ FR n p) atTop (nhds (Function.uncurry G p)) := by
      have hmem : ∀ᵐ p ∂μMT, p ∈ M ×ˢ T := by
        dsimp only [μMT]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)
      filter_upwards [hmem] with p hp
      have h_ev1 : ∀ᶠ n in atTop, -bseq n < p.2 :=
        hneg_b_tend.eventually (eventually_lt_nhds hp.2.1)
      have h_ev2 : ∀ᶠ n in atTop, p.2 < bseq n :=
        hb_tend.eventually (eventually_gt_nhds hp.2.2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h_ev1, h_ev2] with n hn1 hn2
      dsimp only [FR]
      rw [Set.indicator_of_mem
        (show p ∈ Set.univ ×ˢ Ioo (-bseq n) (bseq n) from ⟨Set.mem_univ _, hn1, hn2⟩)]
    have htend := tendsto_integral_of_dominated_convergence
      (fun p : ℝ × ℝ ↦ C_G * (1 / Real.sqrt (2 * Real.cos p.2 + 1)))
      hFR_meas (integrable_prod_div_bound C_G) hFR_bound hFR_lim
    have hFR_eq : ∀ n : ℕ,
        (∫ p, FR n p ∂μMT) = ∫ m in (0 : ℝ)..1, ∫ t in (-bseq n)..(bseq n), G m t := by
      intro n
      have hFR_int : Integrable (FR n) μMT :=
        (integrable_prod_div_bound C_G).mono' (hFR_meas n) (hFR_bound n)
      rw [integral_prod (FR n) hFR_int]
      have hsub : Ioo (-bseq n) (bseq n) ⊆ T :=
        Set.Ioo_subset_Ioo (by linarith [(hb_mem n).2]) (hb_mem n).2.le
      have hinner : ∀ m : ℝ, (∫ t in T, FR n (m, t)) = ∫ t in (-bseq n)..(bseq n), G m t := by
        intro m
        have heq_ind : (fun t ↦ FR n (m, t)) = (Ioo (-bseq n) (bseq n)).indicator (G m) := by
          ext t
          by_cases ht : t ∈ Ioo (-bseq n) (bseq n)
          · simp [FR, ht, Function.uncurry]
          · simp [FR, ht]
        rw [heq_ind, setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_self_of_subset_right hsub, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [(hb_mem n).1])]
      simp_rw [hinner]
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hlim_eq :
        (∫ p, Function.uncurry G p ∂μMT) =
          ∫ m in (0 : ℝ)..1, ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), G m t := by
      rw [integral_prod (Function.uncurry G) hG_int]
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun m _ ↦ ?_
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
      rfl
    simpa only [hFR_eq, hlim_eq] using htend
  have hrhs2_tend :
      Tendsto (fun n : ℕ ↦
        (∫ y in Icc (![-1, 0, -bseq n] ∘ (2 : Fin 3).succAbove)
            (![1, 1, bseq n] ∘ (2 : Fin 3).succAbove),
            f 2 (Fin.insertNth 2 (bseq n) y)) -
          ∫ y in Icc (![-1, 0, -bseq n] ∘ (2 : Fin 3).succAbove)
            (![1, 1, bseq n] ∘ (2 : Fin 3).succAbove),
            f 2 (Fin.insertNth 2 (-bseq n) y)) atTop (nhds 0) := by
    let F2 : Set (Fin 2 → ℝ) := Icc ![-1, 0] ![1, 1]
    have hF2_eq : ∀ n : ℕ,
        Icc (![-1, 0, -bseq n] ∘ (2 : Fin 3).succAbove)
          (![1, 1, bseq n] ∘ (2 : Fin 3).succAbove) = F2 := by
      intro n
      have hlo : ![-1, 0, -bseq n] ∘ (2 : Fin 3).succAbove = (![-1, 0] : Fin 2 → ℝ) := by
        ext j; fin_cases j <;> rfl
      have hhi : ![1, 1, bseq n] ∘ (2 : Fin 3).succAbove = (![1, 1] : Fin 2 → ℝ) := by
        ext j; fin_cases j <;> rfl
      rw [hlo, hhi]
    have hF2_vol : volume F2 < ⊤ := isCompact_Icc.measure_lt_top
    have hface_bnd : ∀ (n : ℕ) (s_t : ℝ), s_t = bseq n ∨ s_t = -bseq n →
        ‖∫ y in F2, f 2 (Fin.insertNth 2 s_t y)‖ ≤
          volume.real F2 * (max C_2 0 * Real.sqrt (2 * Real.cos (bseq n) + 1)) := by
      intro n s_t hs_t
      refine (norm_setIntegral_le_of_norm_le_const hF2_vol fun y hy ↦ ?_).trans_eq
        (mul_comm _ _)
      rw [insertNth_two_fin2]
      have hy0 : y 0 ∈ Icc (-1 : ℝ) 1 := ⟨hy.1 0, hy.2 0⟩
      have hy1 : y 1 ∈ Icc (0 : ℝ) 1 := ⟨hy.1 1, hy.2 1⟩
      have hst_mem : s_t ∈ T := by
        rcases hs_t with rfl | rfl
        · exact ⟨by linarith [(hb_mem n).1, Real.pi_pos], (hb_mem n).2⟩
        · exact ⟨by linarith [(hb_mem n).2], by linarith [(hb_mem n).1, Real.pi_pos]⟩
      have hcos_eq : Real.cos s_t = Real.cos (bseq n) := by
        rcases hs_t with rfl | rfl
        · rfl
        · exact Real.cos_neg (bseq n)
      calc
        ‖f 2 ![y 0, y 1, s_t]‖ = |f 2 ![y 0, y 1, s_t]| := Real.norm_eq_abs _
        _ ≤ C_2 * Real.sqrt (2 * Real.cos s_t + 1) := hface2 (y 0) hy0 (y 1) hy1 s_t hst_mem
        _ ≤ max C_2 0 * Real.sqrt (2 * Real.cos (bseq n) + 1) := by
            rw [hcos_eq]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    have hsqrt_tend : Tendsto (fun n : ℕ ↦
        2 * (volume.real F2 * (max C_2 0 * Real.sqrt (2 * Real.cos (bseq n) + 1))))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (2 * Real.cos (bseq n) + 1)) atTop
          (nhds (Real.sqrt (2 * Real.cos (2 * Real.pi / 3) + 1))) :=
        ((Real.continuous_sqrt.comp ((continuous_const.mul Real.continuous_cos).add
          continuous_const)).continuousAt).tendsto.comp hb_tend
      rw [cos_two_pi_div_three_box] at h1
      have h0 : Real.sqrt (2 * (-1 / 2 : ℝ) + 1) = 0 := by norm_num
      rw [h0] at h1
      simpa using ((h1.const_mul (max C_2 0)).const_mul (volume.real F2)).const_mul 2
    have hnorm_tend : Tendsto (fun n : ℕ ↦
        ‖(∫ y in F2, f 2 (Fin.insertNth 2 (bseq n) y)) -
          ∫ y in F2, f 2 (Fin.insertNth 2 (-bseq n) y)‖) atTop (nhds 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsqrt_tend
      have htri := norm_sub_le
        (∫ y in F2, f 2 (Fin.insertNth 2 (bseq n) y))
        (∫ y in F2, f 2 (Fin.insertNth 2 (-bseq n) y))
      have hb1 := hface_bnd n (bseq n) (Or.inl rfl)
      have hb2 := hface_bnd n (-bseq n) (Or.inr rfl)
      linarith
    simp_rw [hF2_eq]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
  have hrhs_tend := hrhs1_tend.add hrhs2_tend
  rw [add_zero] at hrhs_tend
  have hLHS_eq : (fun n : ℕ ↦ ∫ t in (-bseq n)..(bseq n), gLHS t) =
      fun n : ℕ ↦ (∫ m in (0 : ℝ)..1, ∫ t in (-bseq n)..(bseq n), G m t) +
        ((∫ y in Icc (![-1, 0, -bseq n] ∘ (2 : Fin 3).succAbove)
            (![1, 1, bseq n] ∘ (2 : Fin 3).succAbove),
            f 2 (Fin.insertNth 2 (bseq n) y)) -
          ∫ y in Icc (![-1, 0, -bseq n] ∘ (2 : Fin 3).succAbove)
            (![1, 1, bseq n] ∘ (2 : Fin 3).succAbove),
            f 2 (Fin.insertNth 2 (-bseq n) y)) :=
    funext hdiv_n
  rw [← hLHS_eq] at hrhs_tend
  exact tendsto_nhds_unique hlhs_tend hrhs_tend

end Papers.arxiv_2603_15145
