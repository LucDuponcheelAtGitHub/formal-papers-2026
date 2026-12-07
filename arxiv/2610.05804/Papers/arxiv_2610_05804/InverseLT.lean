module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Conrad J. Burden,
"Multi-type branching diffusions with small mutation rates", arXiv:2610.05804,
https://arxiv.org/abs/2610.05804. Original paper copyright (c) 2026 Conrad J. Burden,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_05804.BoundaryProfiles
public import Papers.arxiv_2610_05804.PerturbativeLT

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Papers.arxiv_2610_05804.SpecialIntegrals

/-!
# Inversion of the Single-Ancestor Laplace Transform

This module formalizes the termwise Laplace transform inversions, algebraic cancellation of
exponentially growing terms, product integrability of the two-allele segregating surface density,
continuity extension to the closed nonnegative orthant, and the first-order small-mutation-rate
Laplace transform inversion theorem for Conrad J. Burden, *Multi-type branching diffusions with
small mutation rates* (`arXiv:2610.05804`), under standard Lean axioms.

## Main declarations

* `laplace_T1_eq_tildeT1`, `laplace_T2_eq_tildeT2`, `isBigO_laplace_T3Part1`,
  `isBigO_laplace_T3_sub_tildeT3`:
  termwise Laplace transform inversions for $\tilde{T}_1$, $\tilde{T}_2$, the regularized
  two-dimensional logarithmic transform, and $\tilde{T}_3$.
* `appendixC_origin_delta_cancel`, `appendixC_orderZero_assembly`,
  `appendixC_linePar_assembly`, `appendixC_linePerp_assembly`, `appendixC_surface_assembly`:
  exact algebraic assembly and cancellation of origin atoms and $e^{a u_j}$ terms producing
  `ancestralZeroProfile`, `lineParProfile`, `linePerpProfile`, and `surfaceProfile`.
* `integrable_exp_neg_sum_mul_surfaceProfile`:
  product Lebesgue integrability on $(0, \infty) \times (0, \infty)$ of exponentially weighted
  surface profiles for all $\theta > 0$ and $\forall k, -1 < s_k$.
* `laplace_ancestralZeroProfile`, `laplace_lineParProfile`, `laplace_linePerpProfile`,
  `laplace_surfaceProfile`, `boundaryFirstOrderLT`, `boundaryFirstOrderLT_def`:
  exact component Laplace transforms and the first-order coefficient $L_1(\mathbf{s})$.
* `isBigO_oneAncestorUBoundaryIntegral_sub_boundaryFirstOrderLT`,
  `boundaryFirstOrderLT_eq_tildeFOne_of_pos_ne`, `continuousAt_boundaryFirstOrderLT`,
  `continuousAt_tildeFOne`, `boundaryFirstOrderLT_eq_tildeFOne`:
  identification of the first-order boundary Laplace transform with $\tilde{F}^{(1)}(\mathbf{s})$
  for all $\mathbf{s} \ge 0$ via continuity.
* `isBigO_oneAncestorUBoundaryIntegral_sub_firstOrder`,
  `isBigO_oneAncestorZBoundaryIntegral_sub_zetaOneAncestorExact`,
  `isBigO_oneAncestorZBoundaryIntegral_const_one_sub_one`:
  first-order Laplace transform inversion theorem in rescaled $\mathbf{s}$- and unrescaled
  $\bm{\phi}$-variables, and unit total-mass normalization.
* `inverseZeta_finTwoAsymmGenerator_witness`:
  concrete intended-domain non-vacuity instantiation on `finTwoAsymmGenerator`.
* `not_integrableOn_surfaceProfile_of_id`:
  counterexample showing that mere positivity and real analyticity of $\lambda_{ij}$ on
  $(0, \infty)$ do not suffice for integrability of `surfaceProfile`.

## Source correspondence

`Multitype_branching_paper_ArXiv.tex`:
* Section 4.2 (Theorem 1,
  lines 435–462): `isBigO_oneAncestorUBoundaryIntegral_sub_firstOrder`,
  `isBigO_oneAncestorZBoundaryIntegral_sub_zetaOneAncestorExact`,
  `isBigO_oneAncestorZBoundaryIntegral_const_one_sub_one`,
  `not_integrableOn_surfaceProfile_of_id`.
* Appendix C (lines 873–1053): `laplace_T1_eq_tildeT1`,
  `laplace_T2_eq_tildeT2`,
  `isBigO_laplace_T3Part1`, `isBigO_laplace_T3_sub_tildeT3`,
  `appendixC_origin_delta_cancel`, `appendixC_orderZero_assembly`,
  `appendixC_linePar_assembly`, `appendixC_linePerp_assembly`, `appendixC_surface_assembly`,
  `integrable_exp_neg_sum_mul_surfaceProfile`, `boundaryFirstOrderLT`,
  `boundaryFirstOrderLT_eq_tildeFOne`.

## Formalization Notes

In `arXiv:2610.05804` Section 4.2 (Theorem 1, line 461), the undetermined off-diagonal exponents
$\lambda_{ij}(u_i) > 0$ are described informally as finite, analytic functions on $\mathbb{R}_{>0}$.
Because $\lambda_{ij}(u_i) = e^{-2u_i}$ causes `ancestralZeroProfile` to diverge on $(0, \infty)$
(`not_integrableOn_ancestralZero_exp_neg_two` in `BoundaryProfiles.lean`) and
$\lambda_{ij}(u_i) = u_i$ causes `surfaceProfile` to diverge on $(0, \infty)$
(`not_integrableOn_surface_rpow_of_id`, `not_integrableOn_surfaceProfile_of_id`), the inversion
theorems explicitly require `IsUniformPosBounded lam i` ($0 < c_1 \le \lambda_{ij}(u_i) \le c_2$
and measurability on $(0, \infty)$).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2610_05804

/-! ## Private Measure-Theoretic and Coordinate Helpers -/

section Helpers

private lemma integrableOn_exp_neg_one_add_Ioi {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * Real.exp (-s * u)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (by linarith : -(1 + s) < 0) 0)
    (fun _ _ ↦ by rw [← Real.exp_add]; congr 1; ring) measurableSet_Ioi

private lemma integral_exp_neg_one_add_Ioi {s : ℝ} (hs : -1 < s) :
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * Real.exp (-s * u) = (1 + s)⁻¹ := by
  have hcongr : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * Real.exp (-s * u) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 + s) * u) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [← Real.exp_add]; congr 1; ring
  rw [hcongr, integral_exp_mul_Ioi (by linarith : -(1 + s) < 0) 0, mul_zero, Real.exp_zero]
  field_simp [show 1 + s ≠ 0 by linarith]

private lemma integrableOn_mul_exp_neg_one_add_Ioi {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ (u * Real.exp (-u)) * Real.exp (-s * u)) (Set.Ioi 0) := by
  refine IntegrableOn.congr_fun
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 2) (by norm_num)
      (by linarith : 0 < 1 + s) le_rfl) (fun u _ ↦ ?_) measurableSet_Ioi
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma integrableOn_affine_exp_neg_one_add_Ioi (c₀ c₁ : ℝ) {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ ((c₀ + c₁ * u) * Real.exp (-u)) * Real.exp (-s * u)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    (((integrableOn_exp_neg_one_add_Ioi hs).const_mul c₀).add
      ((integrableOn_mul_exp_neg_one_add_Ioi hs).const_mul c₁))
    (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi

private lemma integral_Ioi_rpow_sub_one_exp_neg_mul_exp_neg {h s : ℝ} (hh : 0 < h) (hs : -1 < s) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (h - 1) * Real.exp (-u) * Real.exp (-s * u) =
      Real.Gamma h * (1 + s) ^ (-h) := by
  have hcongr : ∫ u in Set.Ioi (0 : ℝ), u ^ (h - 1) * Real.exp (-u) * Real.exp (-s * u) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (h - 1) * Real.exp (-((1 + s) * u)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hcongr, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hh (by linarith : 0 < 1 + s), mul_comm]

private lemma integrableOn_rpow_sub_one_exp_neg_mul_exp_neg {h s : ℝ} (hh : 0 < h) (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ u ^ (h - 1) * Real.exp (-u) * Real.exp (-s * u)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hh (by linarith : 0 < 1 + s) le_rfl)
    (fun _ _ ↦ by rw [mul_assoc, ← Real.exp_add]; congr 2; ring) measurableSet_Ioi

private lemma integrableOn_expIntegralE1_mul_exp_Ioi {c s : ℝ} (hc : 0 < c) (hs : -1 < s) :
    IntegrableOn
      (fun u : ℝ ↦ (Real.expIntegralE1 (c * u) * Real.exp ((c - 1) * u)) * Real.exp (-s * u))
      (Set.Ioi 0) := by
  refine IntegrableOn.congr_fun
    (integrableOn_pow_mul_exp_mul_expIntegralE1_Ioi_of_gt_neg_one 0 hc hs)
    (fun _ _ ↦ ?_) measurableSet_Ioi
  simp only [pow_zero, one_mul]; ring

private lemma integrableOn_expIntegralE1_mul_exp_neg_Ioi {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ Real.expIntegralE1 u * Real.exp (-s * u)) (Set.Ioi 0) := by
  refine IntegrableOn.congr_fun (integrableOn_expIntegralE1_mul_exp_Ioi zero_lt_one hs)
    (fun _ _ ↦ ?_) measurableSet_Ioi
  simp only [one_mul, sub_self, zero_mul, Real.exp_zero, mul_one]

private lemma integrableOn_mul_exp_neg_div_lam {si c₁ c₂ : ℝ} (hsi : -1 < si) (hc₁ : 0 < c₁)
    {lam_fn : ℝ → ℝ} (hmeas : Measurable lam_fn) (hbound : ∀ u > 0, lam_fn u ∈ Set.Icc c₁ c₂) :
    IntegrableOn (fun ui : ℝ ↦ (ui * Real.exp (-ui)) * Real.exp (-si * ui) / lam_fn ui)
      (Set.Ioi 0) := by
  have hm : Measurable (fun ui : ℝ ↦ (ui * Real.exp (-ui)) * Real.exp (-si * ui) / lam_fn ui) :=
    (by fun_prop : Measurable fun ui : ℝ ↦ (ui * Real.exp (-ui)) * Real.exp (-si * ui)).div hmeas
  refine ((integrableOn_mul_exp_neg_one_add_Ioi hsi).const_mul c₁⁻¹).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ui (hui : 0 < ui)
  have hlam_pos : 0 < lam_fn ui := lt_of_lt_of_le hc₁ (hbound ui hui).1
  rw [Real.norm_of_nonneg (div_nonneg (by positivity) hlam_pos.le),
    div_eq_mul_inv, mul_comm c₁⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hc₁ (hbound ui hui).1) (by positivity)

private lemma sum_mul_piSingle {d : ℕ} (i : Fin d) (s : Fin d → ℝ) (ui : ℝ) :
    ∑ k, s k * (Pi.single i ui : Fin d → ℝ) k = s i * ui := by
  rw [Finset.sum_eq_single i
    (fun k _ hki ↦ by simp [Pi.single_eq_of_ne hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same]

private lemma sum_mul_piSingle_add {d : ℕ} {i j : Fin d} (hij : j ≠ i) (s : Fin d → ℝ)
    (ui uj : ℝ) :
    ∑ k, s k * (Pi.single i ui + Pi.single j uj : Fin d → ℝ) k = s i * ui + s j * uj := by
  rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin d)))
    (fun k _ hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [piSingle_add_apply_of_ne hk.1 hk.2, mul_zero]),
    Finset.sum_pair hij.symm, piSingle_add_apply_left hij, piSingle_add_apply_right hij]

private lemma sum_erase_eq_neg_diag {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsMarkovGenerator) (i : Fin d) :
    ∑ j ∈ Finset.univ.erase i, Q i j = -Q i i := by
  have hrow := hQ.row_sum i
  rw [← Finset.add_sum_erase _ (fun j ↦ Q i j) (Finset.mem_univ i)] at hrow
  linarith

private lemma exp_sub_one_ne_zero {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    Real.exp (α * t) - 1 ≠ 0 := by
  rcases lt_or_gt_of_ne hα with h | h
  · exact sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos h ht)).ne
  · exact sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (mul_pos h ht)).ne'

private lemma integrable_prod_rpow_weight {si sj c₁ c₂ θ : ℝ} (hsi : -1 < si) (hsj : -1 < sj)
    (hc₁ : 0 < c₁) (hθ : 0 < θ) {lam_fn : ℝ → ℝ} (hmeas : Measurable lam_fn)
    (hbound : ∀ u > 0, lam_fn u ∈ Set.Icc c₁ c₂) :
    Integrable
      (fun p : ℝ × ℝ ↦
        (p.1 * Real.exp (-p.1) * Real.exp (-si * p.1)) *
          (p.2 ^ (lam_fn p.1 * θ - 1) * Real.exp (-p.2) * Real.exp (-sj * p.2)))
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
        (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := by
  have hsj1 : 0 < 1 + sj := by linarith
  have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦
      (p.1 * Real.exp (-p.1) * Real.exp (-si * p.1)) *
        (p.2 ^ (lam_fn p.1 * θ - 1) * Real.exp (-p.2) * Real.exp (-sj * p.2))) := by
    have h1 : Measurable (fun p : ℝ × ℝ ↦ p.1 * Real.exp (-p.1) * Real.exp (-si * p.1)) := by
      fun_prop
    have h2 : Measurable (fun p : ℝ × ℝ ↦ p.2 ^ (lam_fn p.1 * θ - 1)) :=
      continuous_snd.measurable.pow
        (((hmeas.comp continuous_fst.measurable).mul_const θ).sub_const 1)
    exact h1.mul ((h2.mul (by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.exp (-p.2))).mul
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ Real.exp (-sj * p.2)))
  have hcont_G : ContinuousOn (fun h : ℝ ↦ Real.Gamma h * (1 + sj) ^ (-h))
      (Set.Icc (c₁ * θ) (c₂ * θ)) := fun h hh ↦ by
    have hh_pos : 0 < h := lt_of_lt_of_le (mul_pos hc₁ hθ) hh.1
    have hG : ContinuousAt Real.Gamma h :=
      (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
    have hrpow : ContinuousAt (fun x : ℝ ↦ (1 + sj) ^ (-x)) h :=
      continuousAt_const.rpow continuousAt_id.neg (Or.inl hsj1.ne')
    exact (hG.mul hrpow).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_G
  rw [integrable_prod_iff hmeas_prod.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ui (hui : 0 < ui)
    have hh_pos : 0 < lam_fn ui * θ := mul_pos (lt_of_lt_of_le hc₁ (hbound ui hui).1) hθ
    exact (integrableOn_rpow_sub_one_exp_neg_mul_exp_neg hh_pos hsj).const_mul _
  · refine ((integrableOn_mul_exp_neg_one_add_Ioi hsi).const_mul (max M 0)).mono'
      hmeas_prod.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ui (hui : 0 < ui)
    have hh_Icc : lam_fn ui * θ ∈ Set.Icc (c₁ * θ) (c₂ * θ) :=
      ⟨mul_le_mul_of_nonneg_right (hbound ui hui).1 hθ.le,
       mul_le_mul_of_nonneg_right (hbound ui hui).2 hθ.le⟩
    have hh_pos : 0 < lam_fn ui * θ := lt_of_lt_of_le (mul_pos hc₁ hθ) hh_Icc.1
    have hcoeff_nn : 0 ≤ ui * Real.exp (-ui) * Real.exp (-si * ui) := by positivity
    have hfiber : ∫ uj in Set.Ioi (0 : ℝ),
          ‖(ui * Real.exp (-ui) * Real.exp (-si * ui)) *
            (uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj))‖ =
        (ui * Real.exp (-ui) * Real.exp (-si * ui)) *
          (Real.Gamma (lam_fn ui * θ) * (1 + sj) ^ (-(lam_fn ui * θ))) := by
      have hcongr : ∫ uj in Set.Ioi (0 : ℝ),
            ‖(ui * Real.exp (-ui) * Real.exp (-si * ui)) *
              (uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj))‖ =
          ∫ uj in Set.Ioi (0 : ℝ),
            (ui * Real.exp (-ui) * Real.exp (-si * ui)) *
              (uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)) :=
        setIntegral_congr_fun measurableSet_Ioi fun uj (huj : 0 < uj) ↦
          Real.norm_of_nonneg (mul_nonneg hcoeff_nn
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg huj.le _) (Real.exp_nonneg _))
              (Real.exp_nonneg _)))
      rw [hcongr, integral_const_mul,
        integral_Ioi_rpow_sub_one_exp_neg_mul_exp_neg hh_pos hsj]
    have hG_nn : 0 ≤ Real.Gamma (lam_fn ui * θ) * (1 + sj) ^ (-(lam_fn ui * θ)) :=
      mul_nonneg (Real.Gamma_pos_of_pos hh_pos).le (Real.rpow_nonneg hsj1.le _)
    have hG_le : Real.Gamma (lam_fn ui * θ) * (1 + sj) ^ (-(lam_fn ui * θ)) ≤ max M 0 := by
      have h1 := hM (lam_fn ui * θ) hh_Icc
      rw [Real.norm_of_nonneg hG_nn] at h1
      exact h1.trans (le_max_left M 0)
    rw [hfiber, Real.norm_of_nonneg (mul_nonneg hcoeff_nn hG_nn)]
    calc (ui * Real.exp (-ui) * Real.exp (-si * ui)) *
          (Real.Gamma (lam_fn ui * θ) * (1 + sj) ^ (-(lam_fn ui * θ)))
      _ ≤ (ui * Real.exp (-ui) * Real.exp (-si * ui)) * max M 0 :=
        mul_le_mul_of_nonneg_left hG_le hcoeff_nn
      _ = max M 0 * (ui * Real.exp (-ui) * Real.exp (-si * ui)) := mul_comm _ _

private lemma integrableOn_rpow_iterated {si sj c₁ c₂ θ : ℝ} (hsi : -1 < si) (hsj : -1 < sj)
    (hc₁ : 0 < c₁) (hθ : 0 < θ) {lam_fn : ℝ → ℝ} (hmeas : Measurable lam_fn)
    (hbound : ∀ u > 0, lam_fn u ∈ Set.Icc c₁ c₂) :
    IntegrableOn (fun ui : ℝ ↦ (ui * Real.exp (-ui)) * Real.exp (-si * ui) *
        ∫ uj in Set.Ioi (0 : ℝ),
          uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj))
      (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    (integrable_prod_rpow_weight hsi hsj hc₁ hθ hmeas hbound).integral_prod_left
    (fun _ _ ↦ by dsimp only; rw [integral_const_mul]) measurableSet_Ioi

private lemma continuousAt_finsetSum {X ι : Type*} [TopologicalSpace X] (t : Finset ι)
    {f : ι → X → ℝ} {x : X} (hf : ∀ j ∈ t, ContinuousAt (f j) x) :
    ContinuousAt (fun y ↦ ∑ j ∈ t, f j y) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end Helpers

/-! ## Section 1: Appendix C Termwise Inversions and Algebraic Assembly -/

section AppendixC

/-- Laplace transform verification for the diagonal component $T_1(u_i)$ matching
`tildeT1 a t si` for all $s_i > -1$. -/
theorem laplace_T1_eq_tildeT1 (a t : ℝ) {si : ℝ} (hsi : -1 < si) :
    (t / (2 * a)) *
      ((∫ ui in Set.Ioi (0 : ℝ),
          ((1 + a) * ui - a - 2) * Real.exp (-ui) * Real.exp (-si * ui)) + 1) =
      tildeT1 a t si := by
  have hneg : ∫ ui in Set.Ioi (0 : ℝ),
        ((1 + a) * ui - a - 2) * Real.exp (-ui) * Real.exp (-si * ui) =
      -(∫ ui in Set.Ioi (0 : ℝ),
        ((a + 2 - (1 + a) * ui) * Real.exp (-ui)) * Real.exp (-si * ui)) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hneg, tildeT1_def]
  have hrow := laplace_linear_exp_neg_sub_one a hsi
  linear_combination -(t / (2 * a)) * hrow

/-- Laplace transform verification for the off-diagonal component $T_2(u_i, u_j)$ matching
`tildeT2 a t si sj` for $s_i > -1$ and $a < s_j$. -/
theorem laplace_T2_eq_tildeT2 {a t si sj : ℝ} (hsi : -1 < si) (hsj : a < sj) :
    (t / (2 * a)) *
      ((∫ ui in Set.Ioi (0 : ℝ),
          (1 + a) * ((1 + a) * ui - 2) * Real.exp (-ui) * Real.exp (-si * ui)) + 1) *
      ((∫ uj in Set.Ioi (0 : ℝ), (a * Real.exp (a * uj)) * Real.exp (-sj * uj)) + 1) =
      tildeT2 a t si sj := by
  have hrow2 := laplace_scaled_linear_exp_neg_add_one a hsi
  have hrow3 := laplace_neg_mul_exp_sub_one hsj
  have hneg : ∫ uj in Set.Ioi (0 : ℝ), (a * Real.exp (a * uj)) * Real.exp (-sj * uj) =
      -(∫ uj in Set.Ioi (0 : ℝ), (-a * Real.exp (a * uj)) * Real.exp (-sj * uj)) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hrow2, hneg, tildeT2_def]
  have hj : -(∫ uj in Set.Ioi (0 : ℝ), (-a * Real.exp (a * uj)) * Real.exp (-sj * uj)) + 1 =
      -(sj / (a - sj)) := by linarith
  rw [hj]; ring

/-- Regularized two-dimensional Laplace transform of the boundary-power term for $s_i > -1$,
$s_j > -1$, and uniformly bounded measurable positive exponent $\lambda : \mathbb{R} \to \mathbb{R}$
taking values in $[c_1, c_2]$ on $(0, \infty)$: as $\theta \to 0^+$, the iterated Laplace
transform equals $\log(1 + s_j) / (1 + s_i)^2 + \mathcal{O}(\theta)$. -/
theorem isBigO_laplace_T3Part1 {si sj c₁ c₂ : ℝ} (hsi : -1 < si) (hsj : -1 < sj)
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) {lam_fn : ℝ → ℝ} (hmeas : Measurable lam_fn)
    (hbound : ∀ u > 0, lam_fn u ∈ Set.Icc c₁ c₂) :
    (fun θ : ℝ ↦
      (∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-si * ui) *
        ((1 / (lam_fn ui * θ) - Real.eulerMascheroniConstant) -
          ∫ uj in Set.Ioi (0 : ℝ),
            uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj))) -
      Real.log (1 + sj) / (1 + si) ^ 2) =O[𝓝[>] 0] id := by
  have hc₂ : 0 < c₂ := hc₁.trans_le hc
  obtain ⟨C, hC0, hC⟩ := exists_laplace_regularized_rpow_exp_neg_sub_log_le hsj
  refine IsBigO.of_bound (C * c₂ / (1 + si) ^ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hc₂)] with θ hθ
  have hθ0 : 0 < θ := hθ.1
  have hlog_int : Real.log (1 + sj) / (1 + si) ^ 2 =
      ∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-si * ui) * Real.log (1 + sj) := by
    rw [integral_mul_const, laplace_mul_exp_neg hsi]; ring
  have hint_rpow := integrableOn_rpow_iterated hsi hsj hc₁ hθ0 hmeas hbound
  have hint_inv : IntegrableOn
      (fun ui : ℝ ↦ (ui * Real.exp (-ui)) * Real.exp (-si * ui) *
        (1 / (lam_fn ui * θ) - Real.eulerMascheroniConstant))
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun
      (((integrableOn_mul_exp_neg_div_lam hsi hc₁ hmeas hbound).const_mul θ⁻¹).sub
        ((integrableOn_mul_exp_neg_one_add_Ioi hsi).const_mul Real.eulerMascheroniConstant))
      (fun _ _ ↦ by dsimp only [Pi.sub_apply]; rw [div_eq_mul_inv, one_div, mul_inv_rev]; ring)
      measurableSet_Ioi
  have hint_lhs : IntegrableOn
      (fun ui : ℝ ↦ (ui * Real.exp (-ui)) * Real.exp (-si * ui) *
        ((1 / (lam_fn ui * θ) - Real.eulerMascheroniConstant) -
          ∫ uj in Set.Ioi (0 : ℝ),
            uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)))
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_inv.sub hint_rpow)
      (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hint_log : IntegrableOn
      (fun ui : ℝ ↦ (ui * Real.exp (-ui)) * Real.exp (-si * ui) * Real.log (1 + sj))
      (Set.Ioi 0) :=
    (integrableOn_mul_exp_neg_one_add_Ioi hsi).mul_const (Real.log (1 + sj))
  have hint_diff : IntegrableOn
      (fun ui : ℝ ↦ (ui * Real.exp (-ui)) * Real.exp (-si * ui) *
        (((1 / (lam_fn ui * θ) - Real.eulerMascheroniConstant) -
          ∫ uj in Set.Ioi (0 : ℝ),
            uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)) -
          Real.log (1 + sj))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (hint_lhs.sub hint_log)
      (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
  have hsub_eq :
      (∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-si * ui) *
        ((1 / (lam_fn ui * θ) - Real.eulerMascheroniConstant) -
          ∫ uj in Set.Ioi (0 : ℝ),
            uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj))) -
      Real.log (1 + sj) / (1 + si) ^ 2 =
      ∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-si * ui) *
        (((1 / (lam_fn ui * θ) - Real.eulerMascheroniConstant) -
          ∫ uj in Set.Ioi (0 : ℝ),
            uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)) -
          Real.log (1 + sj)) := by
    rw [hlog_int, ← integral_sub hint_lhs hint_log]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hsub_eq, id_eq, Real.norm_of_nonneg hθ0.le]
  calc ‖∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-si * ui) *
        (((1 / (lam_fn ui * θ) - Real.eulerMascheroniConstant) -
          ∫ uj in Set.Ioi (0 : ℝ),
            uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)) -
          Real.log (1 + sj))‖
    _ ≤ ∫ ui in Set.Ioi (0 : ℝ), ‖(ui * Real.exp (-ui)) * Real.exp (-si * ui) *
          (((1 / (lam_fn ui * θ) - Real.eulerMascheroniConstant) -
            ∫ uj in Set.Ioi (0 : ℝ),
              uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)) -
            Real.log (1 + sj))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ui in Set.Ioi (0 : ℝ),
          ((ui * Real.exp (-ui)) * Real.exp (-si * ui)) * (C * c₂ * θ) := by
      refine setIntegral_mono_on hint_diff.norm
        ((integrableOn_mul_exp_neg_one_add_Ioi hsi).mul_const (C * c₂ * θ))
        measurableSet_Ioi fun ui (hui : 0 < ui) ↦ ?_
      have hh_Ioo : lam_fn ui * θ ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
        ⟨mul_pos (lt_of_lt_of_le hc₁ (hbound ui hui).1) hθ0,
         (mul_le_mul_of_nonneg_right (hbound ui hui).2 hθ0.le).trans_lt
           ((lt_div_iff₀' hc₂).mp hθ.2)⟩
      have hC_step : C * (lam_fn ui * θ) ≤ C * (c₂ * θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hbound ui hui).2 hθ0.le) hC0
      have hpt : |((1 / (lam_fn ui * θ) - Real.eulerMascheroniConstant) -
          ∫ uj in Set.Ioi (0 : ℝ),
            uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)) -
          Real.log (1 + sj)| ≤ C * c₂ * θ := by
        linarith [hC (lam_fn ui * θ) hh_Ioo]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
        0 ≤ (ui * Real.exp (-ui)) * Real.exp (-si * ui))]
      exact mul_le_mul_of_nonneg_left hpt (by positivity)
    _ = (C * c₂ / (1 + si) ^ 2) * θ := by
      rw [integral_mul_const, laplace_mul_exp_neg hsi]; ring

/-- Asymptotic Laplace transform verification for the logarithmic off-diagonal component
$T_3(u_i, u_j)$ matching `tildeT3 α a si sj` up to $\mathcal{O}(\theta)$ as $\theta \to 0^+$
for $a \ne 0$, $1 + a > 0$, $s_i > -1$, $\max(a, -1) < s_j$, and $s_j \ne 0$. -/
theorem isBigO_laplace_T3_sub_tildeT3 (α : ℝ) {a si sj c₁ c₂ : ℝ} (ha : a ≠ 0) (ha1 : 0 < 1 + a)
    (hsi : -1 < si) (hsj : max a (-1) < sj) (hsj0 : sj ≠ 0) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    {lam_fn : ℝ → ℝ} (hmeas : Measurable lam_fn) (hbound : ∀ u > 0, lam_fn u ∈ Set.Icc c₁ c₂) :
    (fun θ : ℝ ↦
      (-(a / (2 * α)) *
        (∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-si * ui) *
          ((1 / (lam_fn ui * θ) - Real.eulerMascheroniConstant) -
            ∫ uj in Set.Ioi (0 : ℝ),
              uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj))) -
      (1 / (2 * α)) *
        (((∫ ui in Set.Ioi (0 : ℝ),
            ((1 + a) * ((1 + a) * ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui)) + 1) *
          (∫ uj in Set.Ioi (0 : ℝ),
            ((Real.expIntegralE1 ((1 + a) * uj) + Real.log (1 + a)) * Real.exp (a * uj)) *
              Real.exp (-sj * uj)) -
         ((∫ ui in Set.Ioi (0 : ℝ), ((ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui)) + 1) *
          (∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-sj * uj)))) -
      tildeT3 α a si sj) =O[𝓝[>] 0] id := by
  have hsj_gt : -1 < sj := (le_max_right a (-1)).trans_lt hsj
  have hsja : sj ≠ a := ((le_max_left a (-1)).trans_lt hsj).ne'
  have hpart1 := (isBigO_laplace_T3Part1 hsi hsj_gt hc₁ hc hmeas hbound).const_mul_left
    (-(a / (2 * α)))
  refine hpart1.congr_left fun θ ↦ ?_
  set I : ℝ := ∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-si * ui) *
    ((1 / (lam_fn ui * θ) - Real.eulerMascheroniConstant) -
      ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam_fn ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj))
  rw [laplace_scaled_linear_exp_neg_add_one a hsi, laplace_expIntegralE1_add_log_mul_exp ha1 hsj,
    laplace_sub_two_mul_exp_neg_add_one hsi, laplace_expIntegralE1_of_gt_neg_one hsj_gt hsj0,
    tildeT3_eq_partialFractions α ha hsi hsj0 hsja]
  by_cases hα : α = 0
  · subst hα; simp
  · have h1si : 1 + si ≠ 0 := by linarith
    have hsja' : sj - a ≠ 0 := sub_ne_zero.mpr hsja
    field_simp; ring

/-- Cancellation of the origin atom coefficient $\prod_{l = 1}^d \delta(u_l)$ when combining
$Q_{ii} T_1$ and $\sum_{j \ne i} Q_{ij} T_2$ via the Markov generator row-sum identity
$\sum_j Q_{ij} = 0$. -/
theorem appendixC_origin_delta_cancel {d : ℕ} (a t : ℝ) {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q.IsMarkovGenerator) (i : Fin d) :
    Q i i * (t / (2 * a)) + ∑ j ∈ Finset.univ.erase i, Q i j * (t / (2 * a)) = 0 := by
  rw [← Finset.sum_mul, sum_erase_eq_neg_diag hQ i]; ring

/-- Assembly of the $\mathcal{O}(\theta^0)$ ancestral line profile `ancestralZeroProfile` from
$e^{-u_i}$ and the $\theta \cdot \theta^{-1}$ contribution of $T_3$ for $\alpha \ne 0$ and
$\theta \ne 0$. -/
theorem appendixC_orderZero_assembly {d : ℕ} {α : ℝ} (hα : α ≠ 0) (t : ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i : Fin d) (ui : ℝ) :
    Real.exp (-ui) +
      θ * ∑ j ∈ Finset.univ.erase i,
        Q i j * (-((Real.exp (α * t) - 1) / (2 * α)) *
          (1 / (lam i j ui * θ)) * ui * Real.exp (-ui)) =
      ancestralZeroProfile α t Q lam i ui := by
  rw [ancestralZeroProfile_apply, fellerBeta_of_ne_zero hα, Finset.mul_sum, Finset.mul_sum]
  rw [show Real.exp (-ui) -
      ∑ x ∈ Finset.univ.erase i,
        (Real.exp (α * t) - 1) / (2 * α) * ui * Real.exp (-ui) * (Q i x / lam i x ui) =
      Real.exp (-ui) +
        ∑ x ∈ Finset.univ.erase i,
          -((Real.exp (α * t) - 1) / (2 * α) * ui * Real.exp (-ui) * (Q i x / lam i x ui)) by
    rw [Finset.sum_neg_distrib, sub_eq_add_neg]]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hlam : lam i j ui = 0
  · simp [hlam]
  · field_simp

/-- Assembly of the parallel ancestral line profile `lineParProfile` from the $u_i$-axis
contributions of $Q_{ii} T_1$, $\sum_{j \ne i} Q_{ij} T_2$, and the Euler–Mascheroni part of
$\sum_{j \ne i} Q_{ij} T_3$ for $\alpha \ne 0$, $t > 0$, and a Markov generator $Q$. -/
theorem appendixC_linePar_assembly {d : ℕ} {α : ℝ} (hα : α ≠ 0) {t : ℝ} (ht : 0 < t)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) (i : Fin d) (ui : ℝ) :
    let a : ℝ := Real.exp (α * t) - 1
    Q i i * ((t / (2 * a)) * ((1 + a) * ui - a - 2) * Real.exp (-ui)) +
      (∑ j ∈ Finset.univ.erase i,
        Q i j * ((t / (2 * a)) * (1 + a) * ((1 + a) * ui - 2) * Real.exp (-ui))) +
      (∑ j ∈ Finset.univ.erase i,
        Q i j * ((a / (2 * α)) * Real.eulerMascheroniConstant * ui * Real.exp (-ui))) =
      lineParProfile α t Q i ui := by
  intro a
  have ha : a ≠ 0 := exp_sub_one_ne_zero hα ht
  have hE : Real.exp (α * t) = 1 + a := by dsimp only [a]; ring
  rw [← Finset.sum_mul, ← Finset.sum_mul, sum_erase_eq_neg_diag hQ i, lineParProfile_apply, hE]
  field_simp; ring

/-- Exact cancellation of the growing $e^{a u_j}$ terms on the perpendicular mutant coordinate
axis $u_j$ between $T_2$ and $T_3$, yielding `linePerpProfile` for $\alpha \ne 0$ and $t > 0$. -/
theorem appendixC_linePerp_assembly {d : ℕ} {α : ℝ} (hα : α ≠ 0) {t : ℝ} (ht : 0 < t)
    (Q : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) (uj : ℝ) :
    let a : ℝ := Real.exp (α * t) - 1
    Q i j * ((t / (2 * a)) * (a * Real.exp (a * uj))) +
      Q i j * (-(1 / (2 * α)) *
        ((Real.expIntegralE1 ((1 + a) * uj) + Real.log (1 + a)) * Real.exp (a * uj) -
          Real.expIntegralE1 uj)) =
      linePerpProfile α t Q i j uj := by
  intro a
  have ha : a ≠ 0 := exp_sub_one_ne_zero hα ht
  have h1a : 1 + a = Real.exp (α * t) := by dsimp only [a]; ring
  rw [h1a, Real.log_exp, mul_comm (Real.exp (α * t)) uj, linePerpProfile_apply]
  change Q i j * ((t / (2 * a)) * (a * Real.exp (a * uj))) +
    Q i j * (-(1 / (2 * α)) *
      ((Real.expIntegralE1 (uj * Real.exp (α * t)) + α * t) * Real.exp (a * uj) -
        Real.expIntegralE1 uj)) =
    (1 / (2 * α)) * Q i j *
      (Real.expIntegralE1 uj -
        Real.expIntegralE1 (uj * Real.exp (α * t)) * Real.exp (a * uj))
  field_simp; ring

/-- Exact cancellation of the growing $e^{a u_j}$ terms on the two-allele coordinate quadrant
$(u_i, u_j)$ between $T_2$ and $T_3$, yielding `surfaceProfile` for $\alpha \ne 0$ and $t > 0$. -/
theorem appendixC_surface_assembly {d : ℕ} {α : ℝ} (hα : α ≠ 0) {t : ℝ} (ht : 0 < t) (θ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → Fin d → ℝ → ℝ) (i j : Fin d) (ui uj : ℝ) :
    let a : ℝ := Real.exp (α * t) - 1
    Q i j * ((t / (2 * a)) * ((1 + a) * ((1 + a) * ui - 2) * Real.exp (-ui)) *
        (a * Real.exp (a * uj))) +
      Q i j * (-(1 / (2 * α)) *
        (-a * uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * ui +
          (1 + a) * ((1 + a) * ui - 2) *
            (Real.expIntegralE1 ((1 + a) * uj) + Real.log (1 + a)) * Real.exp (a * uj) -
          (ui - 2) * Real.expIntegralE1 uj) * Real.exp (-ui)) =
      surfaceProfile α t θ Q lam i j ui uj := by
  intro a
  have ha : a ≠ 0 := exp_sub_one_ne_zero hα ht
  have h1a : 1 + a = Real.exp (α * t) := by dsimp only [a]; ring
  rw [surfaceProfile_apply]
  set E1s : ℝ := Real.expIntegralE1 (uj * Real.exp (α * t))
  have hE1_arg : Real.expIntegralE1 ((1 + a) * uj) = E1s := by rw [h1a, mul_comm]
  have hlog : Real.log (1 + a) = α * t := by rw [h1a, Real.log_exp]
  have ha_eq : Real.exp (α * t) - 1 = a := rfl
  rw [hE1_arg, hlog, ha_eq, ← h1a]
  field_simp; ring

end AppendixC

/-! ## Section 2: Product Integrability of the Surface Profile with Exponential Weights -/

section SurfaceIntegrability

/-- Product Lebesgue integrability on $(0, \infty) \times (0, \infty)$ of the exponentially
weighted two-allele surface density `surfaceProfile` for every $\theta > 0$, off-diagonal
$j \ne i$, uniformly positive bounded exponents `lam`, and $\forall k, -1 < s_k$. -/
theorem integrable_exp_neg_sum_mul_surfaceProfile {d : ℕ} (α t : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (Q : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → Fin d → ℝ → ℝ} {i j : Fin d}
    (hij : j ≠ i) (hlam : IsUniformPosBounded lam i) {s : Fin d → ℝ} (hs : ∀ k, -1 < s k) :
    Integrable
      (fun p : ℝ × ℝ ↦
        Real.exp (-∑ k, s k * (Pi.single i p.1 + Pi.single j p.2 : Fin d → ℝ) k) *
          surfaceProfile α t θ Q lam i j p.1 p.2)
      ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
        (Measure.restrict volume (Set.Ioi (0 : ℝ)))) := by
  obtain ⟨c₁, c₂, hc₁, _, hlam_all⟩ := (isUniformPosBounded_iff).mp hlam
  obtain ⟨hmeas, hbound⟩ := hlam_all j hij
  set μ₀ : Measure ℝ := Measure.restrict volume (Set.Ioi (0 : ℝ))
  have hterm1 : Integrable (fun p : ℝ × ℝ ↦
      (p.1 * Real.exp (-p.1) * Real.exp (-s i * p.1)) *
        (p.2 ^ (lam i j p.1 * θ - 1) * Real.exp (-p.2) * Real.exp (-s j * p.2))) (μ₀.prod μ₀) :=
    integrable_prod_rpow_weight (hs i) (hs j) hc₁ hθ hmeas hbound
  have hterm2 : Integrable (fun p : ℝ × ℝ ↦
      (((-2 : ℝ) + Real.exp (α * t) * p.1) * Real.exp (-p.1) * Real.exp (-s i * p.1)) *
        ((Real.expIntegralE1 (Real.exp (α * t) * p.2) *
          Real.exp ((Real.exp (α * t) - 1) * p.2)) * Real.exp (-s j * p.2))) (μ₀.prod μ₀) :=
    (integrableOn_affine_exp_neg_one_add_Ioi (-2) (Real.exp (α * t)) (hs i)).mul_prod
      (integrableOn_expIntegralE1_mul_exp_Ioi (Real.exp_pos (α * t)) (hs j))
  have hterm3 : Integrable (fun p : ℝ × ℝ ↦
      (((-2 : ℝ) + 1 * p.1) * Real.exp (-p.1) * Real.exp (-s i * p.1)) *
        (Real.expIntegralE1 p.2 * Real.exp (-s j * p.2))) (μ₀.prod μ₀) :=
    (integrableOn_affine_exp_neg_one_add_Ioi (-2) 1 (hs i)).mul_prod
      (integrableOn_expIntegralE1_mul_exp_neg_Ioi (hs j))
  have hcomb := (((hterm1.const_mul (Real.exp (α * t) - 1)).sub
      (hterm2.const_mul (Real.exp (α * t)))).add hterm3).const_mul ((1 / (2 * α)) * Q i j)
  refine hcomb.congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [sum_mul_piSingle_add hij, surfaceProfile_apply,
    show -(s i * p.1 + s j * p.2) = -s i * p.1 + -s j * p.2 by ring, Real.exp_add,
    mul_comm p.2 (Real.exp (α * t))]
  dsimp only [Pi.add_apply, Pi.sub_apply]
  ring

end SurfaceIntegrability

/-! ## Section 3: Component Laplace Transforms and Continuity Identification with `tildeFOne` -/

section ComponentLaplaceAndContinuity

/-- Exact Laplace transform of the order-zero ancestral line profile `ancestralZeroProfile` for
$\alpha \ne 0$, uniformly positive bounded exponents `lam`, and $s_i > -1$. -/
theorem laplace_ancestralZeroProfile {d : ℕ} {α : ℝ} (hα : α ≠ 0) (t : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → Fin d → ℝ → ℝ} {i : Fin d}
    (hlam : IsUniformPosBounded lam i) {si : ℝ} (hsi : -1 < si) :
    ∫ ui in Set.Ioi (0 : ℝ), Real.exp (-si * ui) * ancestralZeroProfile α t Q lam i ui =
      (1 + si)⁻¹ - ((Real.exp (α * t) - 1) / (2 * α)) *
        ∑ j ∈ Finset.univ.erase i,
          Q i j *
            ∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-si * ui) / lam i j ui := by
  obtain ⟨c₁, c₂, hc₁, _, hlam_all⟩ := (isUniformPosBounded_iff).mp hlam
  have hint_j : ∀ j ∈ Finset.univ.erase i,
      IntegrableOn (fun ui : ℝ ↦
        Q i j * ((ui * Real.exp (-ui)) * Real.exp (-si * ui) / lam i j ui)) (Set.Ioi 0) :=
    fun j hj ↦
      let ⟨hmeas, hbound⟩ := hlam_all j (Finset.ne_of_mem_erase hj)
      (integrableOn_mul_exp_neg_div_lam hsi hc₁ hmeas hbound).const_mul (Q i j)
  have hcongr : ∫ ui in Set.Ioi (0 : ℝ),
        Real.exp (-si * ui) * ancestralZeroProfile α t Q lam i ui =
      ∫ ui in Set.Ioi (0 : ℝ), (Real.exp (-ui) * Real.exp (-si * ui) -
        ((Real.exp (α * t) - 1) / (2 * α)) *
          ∑ j ∈ Finset.univ.erase i,
            Q i j * ((ui * Real.exp (-ui)) * Real.exp (-si * ui) / lam i j ui)) :=
    setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦ by
      rw [ancestralZeroProfile_apply, fellerBeta_of_ne_zero hα, mul_sub,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcongr, integral_sub (integrableOn_exp_neg_one_add_Ioi hsi)
      ((integrable_finsetSum _ hint_j).const_mul _),
    integral_exp_neg_one_add_Ioi hsi, integral_const_mul, integral_finsetSum _ hint_j]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

/-- Exact Laplace transform of the parallel ancestral line profile `lineParProfile` for $s_i > -1$.
-/
theorem laplace_lineParProfile {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    {si : ℝ} (hsi : -1 < si) :
    ∫ ui in Set.Ioi (0 : ℝ), Real.exp (-si * ui) * lineParProfile α t Q i ui =
      (1 / (2 * α)) * Q i i *
        (α * t * (si - (Real.exp (α * t) - 1)) +
          (1 - Real.exp (α * t)) * Real.eulerMascheroniConstant) / (1 + si) ^ 2 := by
  have hcongr : ∫ ui in Set.Ioi (0 : ℝ), Real.exp (-si * ui) * lineParProfile α t Q i ui =
      ∫ ui in Set.Ioi (0 : ℝ), ((1 / (2 * α)) * Q i i) *
        ((α * t) * (Real.exp (-ui) * Real.exp (-si * ui)) +
          (-(α * t * Real.exp (α * t)) + (1 - Real.exp (α * t)) * Real.eulerMascheroniConstant) *
            ((ui * Real.exp (-ui)) * Real.exp (-si * ui))) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [lineParProfile_apply]; ring
  rw [hcongr, integral_const_mul,
    integral_add ((integrableOn_exp_neg_one_add_Ioi hsi).const_mul _)
      ((integrableOn_mul_exp_neg_one_add_Ioi hsi).const_mul _),
    integral_const_mul, integral_const_mul, integral_exp_neg_one_add_Ioi hsi,
    laplace_mul_exp_neg hsi]
  have h1si : 1 + si ≠ 0 := by linarith
  by_cases hα : α = 0
  · subst hα; simp
  · field_simp; ring

/-- Exact Laplace transform of the perpendicular mutant line profile `linePerpProfile` for
$s_j > -1$. -/
theorem laplace_linePerpProfile {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d)
    {sj : ℝ} (hsj : -1 < sj) :
    ∫ uj in Set.Ioi (0 : ℝ), Real.exp (-sj * uj) * linePerpProfile α t Q i j uj =
      (1 / (2 * α)) * Q i j *
        ((∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-sj * uj)) -
         (∫ uj in Set.Ioi (0 : ℝ),
           (Real.expIntegralE1 (Real.exp (α * t) * uj) *
             Real.exp ((Real.exp (α * t) - 1) * uj)) * Real.exp (-sj * uj))) := by
  have hcongr : ∫ uj in Set.Ioi (0 : ℝ), Real.exp (-sj * uj) * linePerpProfile α t Q i j uj =
      ∫ uj in Set.Ioi (0 : ℝ), ((1 / (2 * α)) * Q i j) *
        (Real.expIntegralE1 uj * Real.exp (-sj * uj) -
          (Real.expIntegralE1 (Real.exp (α * t) * uj) *
            Real.exp ((Real.exp (α * t) - 1) * uj)) * Real.exp (-sj * uj)) :=
    setIntegral_congr_fun measurableSet_Ioi fun uj _ ↦ by
      rw [linePerpProfile_apply, mul_comm uj (Real.exp (α * t))]; ring
  rw [hcongr, integral_const_mul,
    integral_sub (integrableOn_expIntegralE1_mul_exp_neg_Ioi hsj)
      (integrableOn_expIntegralE1_mul_exp_Ioi (Real.exp_pos (α * t)) hsj)]

/-- Exact iterated Laplace transform of the two-allele segregating surface profile `surfaceProfile`
for $\theta > 0$, $j \ne i$, uniformly positive bounded exponents `lam`, and $s_i, s_j > -1$. -/
theorem laplace_surfaceProfile {d : ℕ} (α t : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (Q : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → Fin d → ℝ → ℝ} {i j : Fin d}
    (hij : j ≠ i) (hlam : IsUniformPosBounded lam i) {si sj : ℝ} (hsi : -1 < si) (hsj : -1 < sj) :
    ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
        (Real.exp (-si * ui) * Real.exp (-sj * uj)) * surfaceProfile α t θ Q lam i j ui uj =
      (1 / (2 * α)) * Q i j *
        ((Real.exp (α * t) - 1) *
          (∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-si * ui) *
            ∫ uj in Set.Ioi (0 : ℝ),
              uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)) -
         (((Real.exp (α * t) - 1 - si) ^ 2 / (1 + si) ^ 2 - 1) *
           ∫ uj in Set.Ioi (0 : ℝ),
             (Real.expIntegralE1 (Real.exp (α * t) * uj) *
               Real.exp ((Real.exp (α * t) - 1) * uj)) * Real.exp (-sj * uj)) +
         ((si ^ 2 / (1 + si) ^ 2 - 1) *
           ∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-sj * uj))) := by
  obtain ⟨c₁, c₂, hc₁, _, hlam_all⟩ := (isUniformPosBounded_iff).mp hlam
  obtain ⟨hmeas, hbound⟩ := hlam_all j hij
  set a : ℝ := Real.exp (α * t) - 1
  have h1a : 1 + a = Real.exp (α * t) := by dsimp only [a]; ring
  set E_shift : ℝ := ∫ uj in Set.Ioi (0 : ℝ),
    (Real.expIntegralE1 (Real.exp (α * t) * uj) * Real.exp (a * uj)) * Real.exp (-sj * uj)
  set E_base : ℝ := ∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-sj * uj)
  have hint1 : IntegrableOn (fun ui : ℝ ↦
      a * ((ui * Real.exp (-ui)) * Real.exp (-si * ui) *
        ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)))
      (Set.Ioi 0) :=
    (integrableOn_rpow_iterated hsi hsj hc₁ hθ hmeas hbound).const_mul a
  have hint2 : IntegrableOn (fun ui : ℝ ↦
      ((1 + a) * ((1 + a) * ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui) * E_shift)
      (Set.Ioi 0) :=
    (IntegrableOn.congr_fun
      (integrableOn_affine_exp_neg_one_add_Ioi (-2 * (1 + a)) ((1 + a) ^ 2) hsi)
      (fun _ _ ↦ by ring) measurableSet_Ioi).mul_const E_shift
  have hint3 : IntegrableOn (fun ui : ℝ ↦
      ((ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui) * E_base) (Set.Ioi 0) :=
    (IntegrableOn.congr_fun
      (integrableOn_affine_exp_neg_one_add_Ioi (-2) 1 hsi)
      (fun _ _ ↦ by ring) measurableSet_Ioi).mul_const E_base
  have hinner : ∀ ui ∈ Set.Ioi (0 : ℝ),
      ∫ uj in Set.Ioi (0 : ℝ),
          (Real.exp (-si * ui) * Real.exp (-sj * uj)) * surfaceProfile α t θ Q lam i j ui uj =
        ((1 / (2 * α)) * Q i j) *
          (a * ((ui * Real.exp (-ui)) * Real.exp (-si * ui) *
            ∫ uj in Set.Ioi (0 : ℝ),
              uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)) -
           ((1 + a) * ((1 + a) * ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui) * E_shift +
           ((ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui) * E_base) := by
    intro ui (hui : 0 < ui)
    have hh_pos : 0 < lam i j ui * θ := mul_pos (lt_of_lt_of_le hc₁ (hbound ui hui).1) hθ
    have hA : IntegrableOn (fun uj : ℝ ↦ (a * ((ui * Real.exp (-ui)) * Real.exp (-si * ui))) *
        (uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj))) (Set.Ioi 0) :=
      (integrableOn_rpow_sub_one_exp_neg_mul_exp_neg hh_pos hsj).const_mul _
    have hB : IntegrableOn (fun uj : ℝ ↦
        (((1 + a) * ((1 + a) * ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui)) *
          ((Real.expIntegralE1 (Real.exp (α * t) * uj) * Real.exp (a * uj)) *
            Real.exp (-sj * uj))) (Set.Ioi 0) :=
      (integrableOn_expIntegralE1_mul_exp_Ioi (Real.exp_pos (α * t)) hsj).const_mul _
    have hC : IntegrableOn (fun uj : ℝ ↦
        (((ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui)) *
          (Real.expIntegralE1 uj * Real.exp (-sj * uj))) (Set.Ioi 0) :=
      (integrableOn_expIntegralE1_mul_exp_neg_Ioi hsj).const_mul _
    have hAB : IntegrableOn (fun uj : ℝ ↦
        (a * ((ui * Real.exp (-ui)) * Real.exp (-si * ui))) *
          (uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)) -
        (((1 + a) * ((1 + a) * ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui)) *
          ((Real.expIntegralE1 (Real.exp (α * t) * uj) * Real.exp (a * uj)) *
            Real.exp (-sj * uj))) (Set.Ioi 0) := hA.sub hB
    have hsplit : ∫ uj in Set.Ioi (0 : ℝ),
          (Real.exp (-si * ui) * Real.exp (-sj * uj)) * surfaceProfile α t θ Q lam i j ui uj =
        ∫ uj in Set.Ioi (0 : ℝ), ((1 / (2 * α)) * Q i j) *
          ((a * ((ui * Real.exp (-ui)) * Real.exp (-si * ui))) *
              (uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)) -
           (((1 + a) * ((1 + a) * ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui)) *
              ((Real.expIntegralE1 (Real.exp (α * t) * uj) * Real.exp (a * uj)) *
                Real.exp (-sj * uj)) +
           (((ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui)) *
              (Real.expIntegralE1 uj * Real.exp (-sj * uj))) :=
      setIntegral_congr_fun measurableSet_Ioi fun uj _ ↦ by
        rw [surfaceProfile_apply, h1a, mul_comm uj (Real.exp (α * t))]; dsimp only [a]; ring
    rw [hsplit, integral_const_mul, integral_add hAB hC, integral_sub hA hB,
      integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [E_shift, E_base]; ring
  have hint12 : IntegrableOn (fun ui : ℝ ↦
      a * ((ui * Real.exp (-ui)) * Real.exp (-si * ui) *
        ∫ uj in Set.Ioi (0 : ℝ),
          uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * Real.exp (-sj * uj)) -
      ((1 + a) * ((1 + a) * ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui) * E_shift)
      (Set.Ioi 0) := hint1.sub hint2
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul,
    integral_add hint12 hint3, integral_sub hint1 hint2,
    integral_const_mul, integral_mul_const, integral_mul_const]
  have hrow2 := laplace_scaled_linear_exp_neg_add_one a hsi
  have hrow9 := laplace_sub_two_mul_exp_neg_add_one hsi
  have hi2 : ∫ ui in Set.Ioi (0 : ℝ),
        ((1 + a) * ((1 + a) * ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui) =
      (a - si) ^ 2 / (1 + si) ^ 2 - 1 := by linarith
  have hi3 : ∫ ui in Set.Ioi (0 : ℝ), ((ui - 2) * Real.exp (-ui)) * Real.exp (-si * ui) =
      si ^ 2 / (1 + si) ^ 2 - 1 := by linarith
  rw [hi2, hi3]

/-- First-order small-mutation Laplace transform coefficient $L_1(\mathbf{s})$ of the boundary
line and surface density profiles, defined for all $\mathbf{s}$ with $\forall k, -1 < s_k$. -/
noncomputable def boundaryFirstOrderLT {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) (s : Fin d → ℝ) : ℝ :=
  let a : ℝ := Real.exp (α * t) - 1
  Q i i * t * (s i - a) / (2 * (1 + s i) ^ 2) +
    (1 / (2 * α * (1 + s i) ^ 2)) *
      ∑ j ∈ Finset.univ.erase i,
        Q i j *
          (-a * Real.log (1 + s j) -
            (a - s i) ^ 2 *
              (∫ uj in Set.Ioi (0 : ℝ),
                (Real.expIntegralE1 (Real.exp (α * t) * uj) * Real.exp (a * uj)) *
                  Real.exp (-s j * uj)) +
            (s i) ^ 2 *
              (∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-s j * uj)))

/-- Definitional expansion of `boundaryFirstOrderLT`. -/
theorem boundaryFirstOrderLT_def {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (s : Fin d → ℝ) :
    boundaryFirstOrderLT α t Q i s =
      let a : ℝ := Real.exp (α * t) - 1
      Q i i * t * (s i - a) / (2 * (1 + s i) ^ 2) +
        (1 / (2 * α * (1 + s i) ^ 2)) *
          ∑ j ∈ Finset.univ.erase i,
            Q i j *
              (-a * Real.log (1 + s j) -
                (a - s i) ^ 2 *
                  (∫ uj in Set.Ioi (0 : ℝ),
                    (Real.expIntegralE1 (Real.exp (α * t) * uj) * Real.exp (a * uj)) *
                      Real.exp (-s j * uj)) +
                (s i) ^ 2 *
                  (∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-s j * uj))) := by rfl

/-- First-order small-mutation expansion of the rescaled boundary Laplace transform in terms of
`boundaryFirstOrderLT` on the entire domain $\{ \mathbf{s} \mid \forall k, -1 < s_k \}$. -/
theorem isBigO_oneAncestorUBoundaryIntegral_sub_boundaryFirstOrderLT {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    (t : ℝ) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator)
    {lam : Fin d → Fin d → ℝ → ℝ} {i : Fin d} (hlam : IsUniformPosBounded lam i)
    {s : Fin d → ℝ} (hs : ∀ k, -1 < s k) :
    (fun θ : ℝ ↦
      oneAncestorUBoundaryIntegral α t θ Q lam i (fun u ↦ Real.exp (-∑ k, s k * u k)) -
        ((1 + s i)⁻¹ + θ * boundaryFirstOrderLT α t Q i s)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) := by
  obtain ⟨c₁, c₂, hc₁, hc, hlam_all⟩ := (isUniformPosBounded_iff).mp hlam
  set a : ℝ := Real.exp (α * t) - 1
  let R : Fin d → ℝ → ℝ := fun j θ ↦
    (∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-s i * ui) *
      ((1 / (lam i j ui * θ) - Real.eulerMascheroniConstant) -
        ∫ uj in Set.Ioi (0 : ℝ),
          uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * Real.exp (-s j * uj))) -
    Real.log (1 + s j) / (1 + s i) ^ 2
  have hsum_O : (fun θ : ℝ ↦ -(a / (2 * α)) * ∑ j ∈ Finset.univ.erase i, Q i j * R j θ)
      =O[𝓝[>] 0] id := by
    have hS : (∑ j ∈ Finset.univ.erase i, fun θ ↦ Q i j * R j θ) =O[𝓝[>] 0] id :=
      IsBigO.sum fun j hj ↦
        let ⟨hmeas, hbound⟩ := hlam_all j (Finset.ne_of_mem_erase hj)
        (isBigO_laplace_T3Part1 (hs i) (hs j) hc₁ hc hmeas hbound).const_mul_left (Q i j)
    exact (hS.congr_left fun θ ↦ Finset.sum_apply θ _ _).const_mul_left (-(a / (2 * α)))
  have hsq : (fun θ : ℝ ↦ θ * (-(a / (2 * α)) * ∑ j ∈ Finset.univ.erase i, Q i j * R j θ))
      =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) :=
    ((isBigO_refl (id : ℝ → ℝ) (𝓝[>] 0)).mul hsum_O).congr_right fun θ ↦ by simp only [id_eq, sq]
  refine hsq.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  have hsurf_int : ∀ j ∈ Finset.univ.erase i,
      Integrable (fun p : ℝ × ℝ ↦
        Real.exp (-∑ k, s k * (Pi.single i p.1 + Pi.single j p.2 : Fin d → ℝ) k) *
          surfaceProfile α t θ Q lam i j p.1 p.2)
        ((Measure.restrict volume (Set.Ioi (0 : ℝ))).prod
          (Measure.restrict volume (Set.Ioi (0 : ℝ)))) :=
    fun j hj ↦ integrable_exp_neg_sum_mul_surfaceProfile α t hθ Q
      (Finset.ne_of_mem_erase hj) hlam hs
  rw [oneAncestorUBoundaryIntegral_eq_setIntegrals α t θ Q lam i hsurf_int]
  let I_inv : Fin d → ℝ := fun j ↦
    ∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-s i * ui) / lam i j ui
  let I_rpow : Fin d → ℝ := fun j ↦
    ∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-s i * ui) *
      ∫ uj in Set.Ioi (0 : ℝ), uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * Real.exp (-s j * uj)
  let E_shift : Fin d → ℝ := fun j ↦
    ∫ uj in Set.Ioi (0 : ℝ),
      (Real.expIntegralE1 (Real.exp (α * t) * uj) * Real.exp (a * uj)) * Real.exp (-s j * uj)
  let E_base : Fin d → ℝ := fun j ↦
    ∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-s j * uj)
  have hzero : ∫ ui in Set.Ioi (0 : ℝ),
        Real.exp (-∑ k, s k * (Pi.single i ui : Fin d → ℝ) k) *
          ancestralZeroProfile α t Q lam i ui =
      (1 + s i)⁻¹ - (a / (2 * α)) * ∑ j ∈ Finset.univ.erase i, Q i j * I_inv j := by
    have heq : ∫ ui in Set.Ioi (0 : ℝ),
          Real.exp (-∑ k, s k * (Pi.single i ui : Fin d → ℝ) k) *
            ancestralZeroProfile α t Q lam i ui =
        ∫ ui in Set.Ioi (0 : ℝ), Real.exp (-s i * ui) * ancestralZeroProfile α t Q lam i ui :=
      setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦ by
        rw [sum_mul_piSingle, show -(s i * ui) = -s i * ui by ring]
    rw [heq, laplace_ancestralZeroProfile hα t Q hlam (hs i)]
  have hpar : ∫ ui in Set.Ioi (0 : ℝ),
        Real.exp (-∑ k, s k * (Pi.single i ui : Fin d → ℝ) k) * lineParProfile α t Q i ui =
      (1 / (2 * α)) * Q i i *
        (α * t * (s i - a) - a * Real.eulerMascheroniConstant) / (1 + s i) ^ 2 := by
    have heq : ∫ ui in Set.Ioi (0 : ℝ),
          Real.exp (-∑ k, s k * (Pi.single i ui : Fin d → ℝ) k) * lineParProfile α t Q i ui =
        ∫ ui in Set.Ioi (0 : ℝ), Real.exp (-s i * ui) * lineParProfile α t Q i ui :=
      setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦ by
        rw [sum_mul_piSingle, show -(s i * ui) = -s i * ui by ring]
    rw [heq, laplace_lineParProfile α t Q i (hs i)]; dsimp only [a]; ring
  have hperp : (∑ j ∈ Finset.univ.erase i,
        ∫ uj in Set.Ioi (0 : ℝ),
          Real.exp (-∑ k, s k * (Pi.single j uj : Fin d → ℝ) k) *
            linePerpProfile α t Q i j uj) =
      ∑ j ∈ Finset.univ.erase i, (1 / (2 * α)) * Q i j * (E_base j - E_shift j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      have heq : ∫ uj in Set.Ioi (0 : ℝ),
            Real.exp (-∑ k, s k * (Pi.single j uj : Fin d → ℝ) k) *
              linePerpProfile α t Q i j uj =
          ∫ uj in Set.Ioi (0 : ℝ), Real.exp (-s j * uj) * linePerpProfile α t Q i j uj :=
        setIntegral_congr_fun measurableSet_Ioi fun uj _ ↦ by
          rw [sum_mul_piSingle, show -(s j * uj) = -s j * uj by ring]
      rw [heq, laplace_linePerpProfile α t Q i j (hs j)]
  have hsurf : (∑ j ∈ Finset.univ.erase i,
        ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
          Real.exp (-∑ k, s k * (Pi.single i ui + Pi.single j uj : Fin d → ℝ) k) *
            surfaceProfile α t θ Q lam i j ui uj) =
      ∑ j ∈ Finset.univ.erase i, (1 / (2 * α)) * Q i j *
        (a * I_rpow j - (((a - s i) ^ 2 / (1 + s i) ^ 2 - 1) * E_shift j) +
          (((s i) ^ 2 / (1 + s i) ^ 2 - 1) * E_base j)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hij := Finset.ne_of_mem_erase hj
      have heq : ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
            Real.exp (-∑ k, s k * (Pi.single i ui + Pi.single j uj : Fin d → ℝ) k) *
              surfaceProfile α t θ Q lam i j ui uj =
          ∫ ui in Set.Ioi (0 : ℝ), ∫ uj in Set.Ioi (0 : ℝ),
            (Real.exp (-s i * ui) * Real.exp (-s j * uj)) *
              surfaceProfile α t θ Q lam i j ui uj :=
        setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦
          setIntegral_congr_fun measurableSet_Ioi fun uj _ ↦ by
            rw [sum_mul_piSingle_add hij,
              show -(s i * ui + s j * uj) = -s i * ui + -s j * uj by ring, Real.exp_add]
      rw [heq, laplace_surfaceProfile α t hθ Q hij hlam (hs i) (hs j)]
  have hR_split : ∀ j ∈ Finset.univ.erase i,
      R j θ = θ⁻¹ * I_inv j - Real.eulerMascheroniConstant / (1 + s i) ^ 2 -
        I_rpow j - Real.log (1 + s j) / (1 + s i) ^ 2 := by
    intro j hj
    obtain ⟨hmeas, hbound⟩ := hlam_all j (Finset.ne_of_mem_erase hj)
    have hA : IntegrableOn (fun ui : ℝ ↦
        θ⁻¹ * ((ui * Real.exp (-ui)) * Real.exp (-s i * ui) / lam i j ui)) (Set.Ioi 0) :=
      (integrableOn_mul_exp_neg_div_lam (hs i) hc₁ hmeas hbound).const_mul θ⁻¹
    have hB : IntegrableOn (fun ui : ℝ ↦
        Real.eulerMascheroniConstant * ((ui * Real.exp (-ui)) * Real.exp (-s i * ui)))
        (Set.Ioi 0) :=
      (integrableOn_mul_exp_neg_one_add_Ioi (hs i)).const_mul _
    have hAB : IntegrableOn (fun ui : ℝ ↦
        θ⁻¹ * ((ui * Real.exp (-ui)) * Real.exp (-s i * ui) / lam i j ui) -
        Real.eulerMascheroniConstant * ((ui * Real.exp (-ui)) * Real.exp (-s i * ui)))
        (Set.Ioi 0) := hA.sub hB
    have hC := integrableOn_rpow_iterated (hs i) (hs j) hc₁ hθ hmeas hbound
    have hcongr : ∫ ui in Set.Ioi (0 : ℝ), (ui * Real.exp (-ui)) * Real.exp (-s i * ui) *
          ((1 / (lam i j ui * θ) - Real.eulerMascheroniConstant) -
            ∫ uj in Set.Ioi (0 : ℝ),
              uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * Real.exp (-s j * uj)) =
        ∫ ui in Set.Ioi (0 : ℝ),
          ((θ⁻¹ * ((ui * Real.exp (-ui)) * Real.exp (-s i * ui) / lam i j ui) -
            Real.eulerMascheroniConstant * ((ui * Real.exp (-ui)) * Real.exp (-s i * ui))) -
            ((ui * Real.exp (-ui)) * Real.exp (-s i * ui) *
              ∫ uj in Set.Ioi (0 : ℝ),
                uj ^ (lam i j ui * θ - 1) * Real.exp (-uj) * Real.exp (-s j * uj))) :=
      setIntegral_congr_fun measurableSet_Ioi fun ui _ ↦ by
        rw [one_div, mul_inv_rev, div_eq_mul_inv]; ring
    dsimp only [R]
    rw [hcongr, integral_sub hAB hC, integral_sub hA hB, integral_const_mul, integral_const_mul,
      laplace_mul_exp_neg (hs i)]
    dsimp only [I_inv, I_rpow]; ring
  rw [hzero, hpar, hperp, hsurf, boundaryFirstOrderLT_def,
    Finset.sum_congr rfl fun j hj ↦ by rw [hR_split j hj]]
  have h1si : 1 + s i ≠ 0 := by linarith [hs i]
  have hθ_ne : θ ≠ 0 := hθ.ne'
  have hQgam : Q i i * (-a * Real.eulerMascheroniConstant) =
      ∑ j ∈ Finset.univ.erase i, Q i j * (a * Real.eulerMascheroniConstant) := by
    rw [← Finset.sum_mul, sum_erase_eq_neg_diag hQ i]; ring
  have hpar_eq :
      (1 / (2 * α)) * Q i i * (α * t * (s i - a) - a * Real.eulerMascheroniConstant) /
          (1 + s i) ^ 2 =
        Q i i * t * (s i - a) / (2 * (1 + s i) ^ 2) +
          ∑ j ∈ Finset.univ.erase i,
            Q i j * (a * Real.eulerMascheroniConstant / (2 * α * (1 + s i) ^ 2)) := by
    rw [show (1 / (2 * α)) * Q i i * (α * t * (s i - a) - a * Real.eulerMascheroniConstant) /
        (1 + s i) ^ 2 =
        Q i i * t * (s i - a) / (2 * (1 + s i) ^ 2) +
          (Q i i * (-a * Real.eulerMascheroniConstant)) / (2 * α * (1 + s i) ^ 2) by
      field_simp; ring, hQgam, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpar_eq]
  change _ = ((1 + s i)⁻¹ - (a / (2 * α)) * ∑ j ∈ Finset.univ.erase i, Q i j * I_inv j) +
    θ * (Q i i * t * (s i - a) / (2 * (1 + s i) ^ 2) +
      ∑ j ∈ Finset.univ.erase i,
        Q i j * (a * Real.eulerMascheroniConstant / (2 * α * (1 + s i) ^ 2)) +
      ∑ j ∈ Finset.univ.erase i, (1 / (2 * α)) * Q i j * (E_base j - E_shift j) +
      ∑ j ∈ Finset.univ.erase i, (1 / (2 * α)) * Q i j *
        (a * I_rpow j - (((a - s i) ^ 2 / (1 + s i) ^ 2 - 1) * E_shift j) +
          (((s i) ^ 2 / (1 + s i) ^ 2 - 1) * E_base j))) -
    ((1 + s i)⁻¹ + θ * (Q i i * t * (s i - a) / (2 * (1 + s i) ^ 2) +
      (1 / (2 * α * (1 + s i) ^ 2)) *
        ∑ j ∈ Finset.univ.erase i,
          Q i j * (-a * Real.log (1 + s j) - (a - s i) ^ 2 * E_shift j + (s i) ^ 2 * E_base j)))
  have hcombine :
      θ * (-(a / (2 * α)) * ∑ j ∈ Finset.univ.erase i,
        Q i j * (θ⁻¹ * I_inv j - Real.eulerMascheroniConstant / (1 + s i) ^ 2 -
          I_rpow j - Real.log (1 + s j) / (1 + s i) ^ 2)) =
      (-(a / (2 * α)) * ∑ j ∈ Finset.univ.erase i, Q i j * I_inv j) +
      θ * (∑ j ∈ Finset.univ.erase i,
            Q i j * (a * Real.eulerMascheroniConstant / (2 * α * (1 + s i) ^ 2)) +
          ∑ j ∈ Finset.univ.erase i, (1 / (2 * α)) * Q i j * (E_base j - E_shift j) +
          ∑ j ∈ Finset.univ.erase i, (1 / (2 * α)) * Q i j *
            (a * I_rpow j - (((a - s i) ^ 2 / (1 + s i) ^ 2 - 1) * E_shift j) +
              (((s i) ^ 2 / (1 + s i) ^ 2 - 1) * E_base j)) -
          (1 / (2 * α * (1 + s i) ^ 2)) *
            ∑ j ∈ Finset.univ.erase i,
              Q i j * (-a * Real.log (1 + s j) - (a - s i) ^ 2 * E_shift j +
                (s i) ^ 2 * E_base j)) := by
    simp only [mul_add, mul_sub, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp; ring
  linarith [hcombine]

/-- Algebraic identification `boundaryFirstOrderLT α t Q i s = tildeFOne α Q i t s` for all
strictly positive $\mathbf{s}$ avoiding the removable singularity $s_k = e^{\alpha t} - 1$. -/
theorem boundaryFirstOrderLT_eq_tildeFOne_of_pos_ne {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) (i : Fin d) {t : ℝ} (ht : 0 < t)
    {s : Fin d → ℝ} (hs : ∀ k, 0 < s k ∧ s k ≠ Real.exp (α * t) - 1) :
    boundaryFirstOrderLT α t Q i s = tildeFOne α Q i t s := by
  set a : ℝ := Real.exp (α * t) - 1
  have ha : a ≠ 0 := exp_sub_one_ne_zero hα ht
  have h1a : 1 + a = Real.exp (α * t) := by dsimp only [a]; ring
  have ha1 : 0 < 1 + a := by rw [h1a]; exact Real.exp_pos _
  have h1si : 1 + s i ≠ 0 := by linarith [(hs i).1]
  rw [boundaryFirstOrderLT_def, tildeFOne_eq_parts hα hQ i ht hs]
  change Q i i * t * (s i - a) / (2 * (1 + s i) ^ 2) +
    (1 / (2 * α * (1 + s i) ^ 2)) *
      ∑ j ∈ Finset.univ.erase i,
        Q i j *
          (-a * Real.log (1 + s j) -
            (a - s i) ^ 2 *
              (∫ uj in Set.Ioi (0 : ℝ),
                (Real.expIntegralE1 (Real.exp (α * t) * uj) * Real.exp (a * uj)) *
                  Real.exp (-s j * uj)) +
            (s i) ^ 2 *
              (∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-s j * uj))) =
    Q i i * tildeT1 a t (s i) +
      ∑ j ∈ Finset.univ.erase i, Q i j * (tildeT2 a t (s i) (s j) + tildeT3 α a (s i) (s j))
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (1 / (2 * α * (1 + s i) ^ 2)) *
        (Q i j *
          (-a * Real.log (1 + s j) -
            (a - s i) ^ 2 *
              (∫ uj in Set.Ioi (0 : ℝ),
                (Real.expIntegralE1 (Real.exp (α * t) * uj) * Real.exp (a * uj)) *
                  Real.exp (-s j * uj)) +
            (s i) ^ 2 *
              (∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-s j * uj)))) =
      Q i j * (tildeT2 a t (s i) (s j) + tildeT3 α a (s i) (s j)) -
        Q i j * (t * (a - s i) ^ 2 / (2 * a * (1 + s i) ^ 2)) := by
    intro j _
    have hsj_gt : -1 < s j := by linarith [(hs j).1]
    have hsj0 : s j ≠ 0 := (hs j).1.ne'
    have hsja : s j ≠ a := (hs j).2
    have he1_shift : ∫ uj in Set.Ioi (0 : ℝ),
          (Real.expIntegralE1 (Real.exp (α * t) * uj) * Real.exp (a * uj)) *
            Real.exp (-s j * uj) =
        (Real.log (1 + s j) - α * t) / (s j - a) := by
      rw [← h1a, laplace_expIntegralE1_mul_exp ha1 hsj_gt hsja, h1a, Real.log_exp]
    have he1_base : ∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-s j * uj) =
        Real.log (1 + s j) / s j :=
      laplace_expIntegralE1_of_gt_neg_one hsj_gt hsj0
    rw [he1_shift, he1_base, tildeT2_def, tildeT3_eq_partialFractions α ha (by linarith [(hs i).1])
      hsj0 hsja]
    have hasj : a - s j ≠ 0 := sub_ne_zero.mpr hsja.symm
    have hsja' : s j - a ≠ 0 := sub_ne_zero.mpr hsja
    field_simp; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_erase_eq_neg_diag hQ i, tildeT1_def]
  have hdiag : Q i i * t * (s i - a) / (2 * (1 + s i) ^ 2) -
      -Q i i * (t * (a - s i) ^ 2 / (2 * a * (1 + s i) ^ 2)) =
      Q i i * (-(t / (2 * a)) * (s i * (a - s i) / (1 + s i) ^ 2)) := by
    field_simp; ring
  linarith

private lemma continuousAt_laplace_expIntegralE1_mul_exp {c x₀ : ℝ} (hc : 0 < c)
    (hx₀ : -1 < x₀) :
    ContinuousAt
      (fun x : ℝ ↦ ∫ u in Set.Ioi (0 : ℝ),
        (Real.expIntegralE1 (c * u) * Real.exp ((c - 1) * u)) * Real.exp (-x * u))
      x₀ := by
  let r : ℝ := (x₀ - 1) / 2
  have hr_gt : -1 < r := by dsimp only [r]; linarith
  have hr_lt : r < x₀ := by dsimp only [r]; linarith
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun u : ℝ ↦
      (Real.expIntegralE1 (c * u) * Real.exp ((c - 1) * u)) * Real.exp (-r * u))
    ?_ ?_ (integrableOn_expIntegralE1_mul_exp_Ioi hc hr_gt) ?_
  · filter_upwards [Ioi_mem_nhds hr_lt] with x (hx : r < x)
    exact (integrableOn_expIntegralE1_mul_exp_Ioi hc (hr_gt.trans hx)).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds hr_lt] with x (hx : r < x)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hE1_pos : 0 < Real.expIntegralE1 (c * u) := Real.expIntegralE1_pos (mul_pos hc hu)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hE1_pos.le (Real.exp_nonneg _))
      (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) (mul_nonneg hE1_pos.le (Real.exp_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    fun_prop

/-- Continuity of `boundaryFirstOrderLT α t Q i` at every point $\mathbf{s}$ with
$\forall k, -1 < s_k$. -/
theorem continuousAt_boundaryFirstOrderLT {d : ℕ} (α t : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ)
    (i : Fin d) {s : Fin d → ℝ} (hs : ∀ k, -1 < s k) :
    ContinuousAt (boundaryFirstOrderLT α t Q i) s := by
  have hfun : boundaryFirstOrderLT α t Q i = fun x : Fin d → ℝ ↦
      let a : ℝ := Real.exp (α * t) - 1
      Q i i * t * (x i - a) / (2 * (1 + x i) ^ 2) +
        (1 / (2 * α * (1 + x i) ^ 2)) *
          ∑ j ∈ Finset.univ.erase i,
            Q i j *
              (-a * Real.log (1 + x j) -
                (a - x i) ^ 2 *
                  (∫ uj in Set.Ioi (0 : ℝ),
                    (Real.expIntegralE1 (Real.exp (α * t) * uj) * Real.exp (a * uj)) *
                      Real.exp (-x j * uj)) +
                (x i) ^ 2 *
                  (∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-x j * uj))) :=
    funext fun x ↦ boundaryFirstOrderLT_def α t Q i x
  rw [hfun]
  have h1si : 1 + s i ≠ 0 := by linarith [hs i]
  have hpart1 : ContinuousAt
      (fun x : Fin d → ℝ ↦ Q i i * t * (x i - (Real.exp (α * t) - 1)) / (2 * (1 + x i) ^ 2)) s :=
    ((continuousAt_const.mul ((continuous_apply i).continuousAt.sub continuousAt_const)).div
      (continuousAt_const.mul ((continuousAt_const.add (continuous_apply i).continuousAt).pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1si)))
  have hpref : ContinuousAt (fun x : Fin d → ℝ ↦ 1 / (2 * α * (1 + x i) ^ 2)) s := by
    by_cases hα : α = 0
    · subst hα; simp only [mul_zero, zero_mul, div_zero]; exact continuousAt_const
    · exact continuousAt_const.div
        (continuousAt_const.mul ((continuousAt_const.add (continuous_apply i).continuousAt).pow 2))
        (mul_ne_zero (mul_ne_zero two_ne_zero hα) (pow_ne_zero 2 h1si))
  have hsum : ContinuousAt (fun x : Fin d → ℝ ↦
      ∑ j ∈ Finset.univ.erase i,
        Q i j *
          (-(Real.exp (α * t) - 1) * Real.log (1 + x j) -
            (Real.exp (α * t) - 1 - x i) ^ 2 *
              (∫ uj in Set.Ioi (0 : ℝ),
                (Real.expIntegralE1 (Real.exp (α * t) * uj) *
                  Real.exp ((Real.exp (α * t) - 1) * uj)) * Real.exp (-x j * uj)) +
            (x i) ^ 2 *
              (∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-x j * uj)))) s := by
    refine continuousAt_finsetSum _ fun j _ ↦ continuousAt_const.mul ?_
    have hlog : ContinuousAt (fun x : Fin d → ℝ ↦
        -(Real.exp (α * t) - 1) * Real.log (1 + x j)) s :=
      continuousAt_const.mul
        ((continuousAt_const.add (continuous_apply j).continuousAt).log (by linarith [hs j]))
    have hE1_shift : ContinuousAt (fun x : Fin d → ℝ ↦
        ∫ uj in Set.Ioi (0 : ℝ),
          (Real.expIntegralE1 (Real.exp (α * t) * uj) *
            Real.exp ((Real.exp (α * t) - 1) * uj)) * Real.exp (-x j * uj)) s :=
      (continuousAt_laplace_expIntegralE1_mul_exp (Real.exp_pos (α * t)) (hs j)).comp
        (f := fun x : Fin d → ℝ ↦ x j) (continuous_apply j).continuousAt
    have hE1_base : ContinuousAt (fun x : Fin d → ℝ ↦
        ∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj * Real.exp (-x j * uj)) s := by
      have h0 := (continuousAt_laplace_expIntegralE1_mul_exp zero_lt_one (hs j)).comp
        (f := fun x : Fin d → ℝ ↦ x j) (continuous_apply j).continuousAt
      refine h0.congr (Eventually.of_forall fun x ↦ ?_)
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
    exact (hlog.sub (((continuousAt_const.sub (continuous_apply i).continuousAt).pow 2).mul
      hE1_shift)).add (((continuous_apply i).continuousAt.pow 2).mul hE1_base)
  exact hpart1.add (hpref.mul hsum)

private lemma continuous_driftGap_left' (α t : ℝ) : Continuous (fun τ : ℝ ↦ driftGap α τ t) := by
  by_cases hα : α = 0
  · subst hα; simp_rw [driftGap_zero_alpha]; fun_prop
  · simp_rw [driftGap_of_ne_zero hα]; fun_prop

private lemma driftGap_le_zero_left (α : ℝ) {τ t : ℝ} (hτ : 0 ≤ τ) :
    driftGap α τ t ≤ driftGap α 0 t := by
  have hsub : driftGap α 0 t - driftGap α τ t = driftGap α 0 τ := by
    by_cases hα : α = 0
    · subst hα; simp only [driftGap_zero_alpha]; ring
    · simp only [driftGap_of_ne_zero hα, mul_zero, Real.exp_zero]; ring
  linarith [driftGap_nonneg α hτ]

/-- Continuity of `tildeFOne α Q i t` at every point $\mathbf{s}$ with $\forall k, -1 < s_k$
for $t > 0$. -/
theorem continuousAt_tildeFOne {d : ℕ} (α : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    {t : ℝ} (ht : 0 < t) {s : Fin d → ℝ} (hs : ∀ k, -1 < s k) :
    ContinuousAt (tildeFOne α Q i t) s := by
  set μ : ℝ := fellerMu α t
  have hμ_pos : 0 < μ := fellerMu_pos α ht
  have hfun : tildeFOne α Q i t = fun x : Fin d → ℝ ↦
      -((1 / (2 * (1 + x i) ^ 2)) *
        ∑ j : Fin d, Q i j * (μ * x j) *
          ∫ τ in (0 : ℝ)..t,
            (1 + (μ * x i) * driftGap α τ t) ^ 2 / (1 + (μ * x j) * driftGap α τ t)) / μ := by
    ext x
    rw [tildeFOne_def, xiOne_apply]
    have hd0 : (μ * x i) * driftGap α 0 t = x i := by
      rw [driftGap_zero_left α ht, show fellerMu α t = μ from rfl]
      field_simp [hμ_pos.ne']
    change -(1 / (2 * (1 + (μ * x i) * driftGap α 0 t) ^ 2) *
      ∑ j : Fin d, Q i j * (μ * x j) *
        ∫ τ in (0 : ℝ)..t,
          (1 + (μ * x i) * driftGap α τ t) ^ 2 / (1 + (μ * x j) * driftGap α τ t)) / μ = _
    rw [hd0]
  rw [hfun]
  have h1si : 1 + s i ≠ 0 := by linarith [hs i]
  have hpref : ContinuousAt (fun x : Fin d → ℝ ↦ 1 / (2 * (1 + x i) ^ 2)) s :=
    continuousAt_const.div
      (continuousAt_const.mul ((continuousAt_const.add (continuous_apply i).continuousAt).pow 2))
      (mul_ne_zero two_ne_zero (pow_ne_zero 2 h1si))
  have hsum : ContinuousAt (fun x : Fin d → ℝ ↦
      ∑ j : Fin d, Q i j * (μ * x j) *
        ∫ τ in (0 : ℝ)..t,
          (1 + (μ * x i) * driftGap α τ t) ^ 2 / (1 + (μ * x j) * driftGap α τ t)) s := by
    refine continuousAt_finsetSum _ fun j _ ↦ ?_
    refine (continuousAt_const.mul
      (continuousAt_const.mul (continuous_apply j).continuousAt)).mul ?_
    let U : Set (Fin d → ℝ) := Set.pi Set.univ fun k ↦ Set.Ioo ((s k - 1) / 2) (s k + 1)
    have hU_mem : U ∈ 𝓝 s :=
      (isOpen_set_pi Set.finite_univ fun k _ ↦ isOpen_Ioo).mem_nhds fun k _ ↦
        ⟨by linarith [hs k], by linarith⟩
    let δ : ℝ := min 1 ((s j + 1) / 2)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by linarith [hs j])
    let M : ℝ := 1 + max |(s i - 1) / 2| |s i + 1|
    have hden_ge : ∀ x ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) t, δ ≤ 1 + (μ * x j) * driftGap α τ t := by
      intro x hx τ hτ
      have hdg0 : 0 ≤ μ * driftGap α τ t := mul_nonneg hμ_pos.le (driftGap_nonneg α hτ.2)
      have hdg1 : μ * driftGap α τ t ≤ 1 := by
        have hle := driftGap_le_zero_left α (t := t) hτ.1
        rw [driftGap_zero_left α ht] at hle
        exact (mul_le_mul_of_nonneg_left hle hμ_pos.le).trans_eq (mul_inv_cancel₀ hμ_pos.ne')
      have hxj_gt : (s j - 1) / 2 < x j := (hx j (Set.mem_univ j)).1
      rw [show (μ * x j) * driftGap α τ t = x j * (μ * driftGap α τ t) by ring]
      rcases le_or_gt (x j) 0 with hle | hgt
      · have hmul : (s j - 1) / 2 * (μ * driftGap α τ t) ≤ x j * (μ * driftGap α τ t) :=
          mul_le_mul_of_nonneg_right hxj_gt.le hdg0
        have hmul2 : (s j - 1) / 2 ≤ (s j - 1) / 2 * (μ * driftGap α τ t) := by
          rcases le_or_gt ((s j - 1) / 2) 0 with hneg | hpos
          · nlinarith
          · linarith
        exact (min_le_right 1 ((s j + 1) / 2)).trans (by linarith)
      · exact (min_le_left 1 ((s j + 1) / 2)).trans (by nlinarith)
    have hnum_le : ∀ x ∈ U, ∀ τ ∈ Set.Icc (0 : ℝ) t, |1 + (μ * x i) * driftGap α τ t| ≤ M := by
      intro x hx τ hτ
      have hdg0 : 0 ≤ μ * driftGap α τ t := mul_nonneg hμ_pos.le (driftGap_nonneg α hτ.2)
      have hdg1 : μ * driftGap α τ t ≤ 1 := by
        have hle := driftGap_le_zero_left α (t := t) hτ.1
        rw [driftGap_zero_left α ht] at hle
        exact (mul_le_mul_of_nonneg_left hle hμ_pos.le).trans_eq (mul_inv_cancel₀ hμ_pos.ne')
      have hxi_mem : x i ∈ Set.Ioo ((s i - 1) / 2) (s i + 1) := hx i (Set.mem_univ i)
      have hxi_abs : |x i| ≤ max |(s i - 1) / 2| |s i + 1| := by
        rw [abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _))
            (by linarith [hxi_mem.1, neg_abs_le ((s i - 1) / 2)]),
          le_trans hxi_mem.2.le ((le_abs_self _).trans (le_max_right _ _))⟩
      rw [show (μ * x i) * driftGap α τ t = x i * (μ * driftGap α τ t) by ring]
      calc |1 + x i * (μ * driftGap α τ t)|
        _ ≤ |1| + |x i * (μ * driftGap α τ t)| := abs_add_le _ _
        _ = 1 + |x i| * (μ * driftGap α τ t) := by
          rw [abs_one, abs_mul, abs_of_nonneg hdg0]
        _ ≤ 1 + |x i| * 1 := by gcongr
        _ ≤ M := by dsimp only [M]; linarith
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ : ℝ ↦ M ^ 2 / δ) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hU_mem] with x _
      have hc_dg := (continuous_driftGap_left' α t).measurable
      exact (Measurable.div (by fun_prop) (by fun_prop)).aestronglyMeasurable
    · filter_upwards [hU_mem] with x hx
      filter_upwards with τ hτ
      rw [Set.uIoc_of_le ht.le] at hτ
      have hτ_Icc : τ ∈ Set.Icc 0 t := ⟨hτ.1.le, hτ.2⟩
      have hd := hden_ge x hx τ hτ_Icc
      have hn := hnum_le x hx τ hτ_Icc
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hδ_pos.trans_le hd).le)]
      have hsq : (1 + (μ * x i) * driftGap α τ t) ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (1 + (μ * x i) * driftGap α τ t)]) hn
      exact div_le_div₀ (sq_nonneg M) hsq hδ_pos hd
    · filter_upwards with τ hτ
      rw [Set.uIoc_of_le ht.le] at hτ
      have hd : 1 + (μ * s j) * driftGap α τ t ≠ 0 :=
        (hδ_pos.trans_le (hden_ge s (mem_of_mem_nhds hU_mem) τ ⟨hτ.1.le, hτ.2⟩)).ne'
      exact (((continuousAt_const.add
        ((continuousAt_const.mul (continuous_apply i).continuousAt).mul continuousAt_const)).pow
        2).div
        (continuousAt_const.add
          ((continuousAt_const.mul (continuous_apply j).continuousAt).mul continuousAt_const))
        hd)
  exact (hpref.mul hsum).neg.div_const μ

/-- Identification `boundaryFirstOrderLT α t Q i s = tildeFOne α Q i t s` for every nonnegative
$\mathbf{s}$ ($\forall k, 0 \le s_k$), proved by continuity extension from the dense open locus
$\{ \mathbf{s} \mid \forall k, 0 < s_k \land s_k \ne e^{\alpha t} - 1 \}$. -/
theorem boundaryFirstOrderLT_eq_tildeFOne {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator) (i : Fin d) {t : ℝ} (ht : 0 < t)
    {s : Fin d → ℝ} (hs : ∀ k, 0 ≤ s k) :
    boundaryFirstOrderLT α t Q i s = tildeFOne α Q i t s := by
  set a : ℝ := Real.exp (α * t) - 1
  let S : Finset ℝ :=
    insert (1 : ℝ) (Finset.univ.image fun k : Fin d ↦ if 0 < a - s k then a - s k else 1)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  let ε₀ : ℝ := S.min' hS_ne
  have hε₀_pos : 0 < ε₀ := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hx' with ⟨k, _, rfl⟩
      split_ifs with h <;> [exact h; exact zero_lt_one]
  let curve : ℝ → (Fin d → ℝ) := fun δ k ↦ s k + δ
  have hcurve_tendsto : Tendsto curve (𝓝[>] 0) (𝓝 s) := by
    have hcont : ContinuousAt curve 0 :=
      continuousAt_pi.mpr fun k ↦ continuousAt_const.add continuousAt_id
    have h0 : curve 0 = s := funext fun k ↦ add_zero (s k)
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hL1_tendsto : Tendsto (fun δ ↦ boundaryFirstOrderLT α t Q i (curve δ)) (𝓝[>] 0)
      (𝓝 (boundaryFirstOrderLT α t Q i s)) :=
    (continuousAt_boundaryFirstOrderLT α t Q i (fun k ↦ by linarith [hs k])).tendsto.comp
      hcurve_tendsto
  have hF1_tendsto : Tendsto (fun δ ↦ tildeFOne α Q i t (curve δ)) (𝓝[>] 0)
      (𝓝 (tildeFOne α Q i t s)) :=
    (continuousAt_tildeFOne α Q i ht (fun k ↦ by linarith [hs k])).tendsto.comp hcurve_tendsto
  have hev : (fun δ ↦ boundaryFirstOrderLT α t Q i (curve δ)) =ᶠ[𝓝[>] 0]
      fun δ ↦ tildeFOne α Q i t (curve δ) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with δ hδ
    refine boundaryFirstOrderLT_eq_tildeFOne_of_pos_ne hα hQ i ht fun k ↦ ⟨?_, ?_⟩
    · dsimp only [curve]; linarith [hs k, hδ.1]
    · dsimp only [curve]
      intro heq
      by_cases hpos : 0 < a - s k
      · have hmem : a - s k ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by simp [hpos]⟩)
        have hle : ε₀ ≤ a - s k := Finset.min'_le S _ hmem
        linarith [hδ.2]
      · linarith [hδ.1]
  exact tendsto_nhds_unique (hL1_tendsto.congr' hev) hF1_tendsto

end ComponentLaplaceAndContinuity

/-! ## Section 4: First-Order Inversion Theorem and Non-Vacuity Witness -/

section MainInversionTheorems

/-- Rescaled single-ancestor Laplace transform inversion theorem: for $\alpha \ne 0$, $t > 0$,
Markov generator $Q$, uniformly positive bounded off-diagonal exponents `lam`, and every
$\mathbf{s} \ge 0$, the Laplace transform of the boundary line-and-surface density agrees with
$(1 + s_i)^{-1} + \theta \tilde{F}^{(1)}(\mathbf{s})$ to $\mathcal{O}(\theta^2)$ as
$\theta \to 0^+$. -/
theorem isBigO_oneAncestorUBoundaryIntegral_sub_firstOrder {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    {t : ℝ} (ht : 0 < t) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator)
    {lam : Fin d → Fin d → ℝ → ℝ} {i : Fin d} (hlam : IsUniformPosBounded lam i)
    {s : Fin d → ℝ} (hs : ∀ k, 0 ≤ s k) :
    (fun θ : ℝ ↦
      oneAncestorUBoundaryIntegral α t θ Q lam i (fun u ↦ Real.exp (-∑ k, s k * u k)) -
        ((1 + s i)⁻¹ + θ * tildeFOne α Q i t s)) =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) := by
  rw [← boundaryFirstOrderLT_eq_tildeFOne hα hQ i ht hs]
  exact isBigO_oneAncestorUBoundaryIntegral_sub_boundaryFirstOrderLT hα t hQ hlam
    fun k ↦ by linarith [hs k]

/-- Single-ancestor Laplace transform inversion theorem in unrescaled $\bm{\phi}$-variables: for
$\alpha \ne 0$, $t > 0$, Markov generator $Q$, uniformly positive bounded off-diagonal exponents
`lam`, and every $\bm{\phi} \ge 0$, the Laplace transform of the boundary density
$f^{\mathrm{1\text{-}ancestor}}(t, \mathbf{z}) = \mu(t)^d F(\mu(t)\mathbf{z})$ agrees with
the exact single-ancestor conditional survival Laplace transform
`zetaOneAncestorExact α (mutationRateMatrix θ Q) i t φ` up to $\mathcal{O}(\theta^2)$ as
$\theta \to 0^+$. -/
theorem isBigO_oneAncestorZBoundaryIntegral_sub_zetaOneAncestorExact {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    {t : ℝ} (ht : 0 < t) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator)
    {lam : Fin d → Fin d → ℝ → ℝ} {i : Fin d} (hlam : IsUniformPosBounded lam i)
    {φ : EuclideanSpace ℝ (Fin d)} (hφ : ∀ k, 0 ≤ φ k) :
    (fun θ : ℝ ↦
      oneAncestorZBoundaryIntegral α t θ Q lam i (fun z ↦ Real.exp (-∑ k, φ k * z k)) -
        zetaOneAncestorExact α (mutationRateMatrix θ Q) i t φ) =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) := by
  set μ : ℝ := fellerMu α t
  have hμ_pos : 0 < μ := fellerMu_pos α ht
  let s : Fin d → ℝ := fun k ↦ φ k / μ
  have hs : ∀ k, 0 ≤ s k := fun k ↦ div_nonneg (hφ k) hμ_pos.le
  have hU := isBigO_oneAncestorUBoundaryIntegral_sub_firstOrder hα ht hQ hlam hs
  have hZ := isBigO_zetaOneAncestorExact_sub_firstOrder α hQ i ht hφ
  have htilde : tildeFOne α Q i t s = -xiOne α Q t φ i / μ := by
    rw [tildeFOne_def]
    have htoLp : (WithLp.toLp 2 fun k : Fin d ↦ fellerMu α t * s k) = φ := by
      ext k; simp only [s]; exact mul_div_cancel₀ (φ k) hμ_pos.ne'
    rw [htoLp]
  refine (hU.sub hZ).congr_left fun θ ↦ ?_
  rw [oneAncestorZBoundaryIntegral_exp_neg_sum α t θ Q lam i (fun k ↦ φ k), htilde]
  dsimp only [s]
  ring

/-- Unit total-mass normalization of the single-ancestor boundary distribution up to
$\mathcal{O}(\theta^2)$ as $\theta \to 0^+$. -/
theorem isBigO_oneAncestorZBoundaryIntegral_const_one_sub_one {d : ℕ} {α : ℝ} (hα : α ≠ 0)
    {t : ℝ} (ht : 0 < t) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.IsMarkovGenerator)
    {lam : Fin d → Fin d → ℝ → ℝ} {i : Fin d} (hlam : IsUniformPosBounded lam i) :
    (fun θ : ℝ ↦
      oneAncestorZBoundaryIntegral α t θ Q lam i (fun _ ↦ 1) - 1) =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) := by
  have h0 := isBigO_oneAncestorUBoundaryIntegral_sub_firstOrder hα ht hQ hlam
    (s := fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ le_rfl)
  have htilde0 : tildeFOne α Q i t (fun _ ↦ 0) = 0 := by
    rw [tildeFOne_def]
    have hconst : (WithLp.toLp 2 fun _ : Fin d ↦ fellerMu α t * (0 : ℝ)) =
        WithLp.toLp 2 fun _ : Fin d ↦ (0 : ℝ) := by ext k; simp
    rw [hconst, xiOne_const α hQ t 0]; simp
  refine h0.congr_left fun θ ↦ ?_
  rw [oneAncestorZBoundaryIntegral_const_one, htilde0]
  simp only [zero_mul, Finset.sum_const_zero, neg_zero, Real.exp_zero, add_zero, inv_one, mul_zero]

/-- Non-vacuity witness: instantiation of the single-ancestor Laplace transform inversion theorem
on `finTwoAsymmGenerator`, unit boundary exponents, $\alpha = 1$, $t = 1$, ancestral type $i = 0$,
and strictly positive Laplace parameter $\bm{\phi} = (1, 2)$. -/
theorem inverseZeta_finTwoAsymmGenerator_witness :
    (fun θ : ℝ ↦
      oneAncestorZBoundaryIntegral 1 1 θ finTwoAsymmGenerator (fun _ _ _ ↦ 1) (0 : Fin 2)
        (fun z ↦ Real.exp (-∑ k, (WithLp.toLp 2 ![(1 : ℝ), 2]) k * z k)) -
        zetaOneAncestorExact 1 (mutationRateMatrix θ finTwoAsymmGenerator) (0 : Fin 2) 1
          (WithLp.toLp 2 ![(1 : ℝ), 2])) =O[𝓝[>] 0] (fun θ ↦ θ ^ 2) := by
  refine isBigO_oneAncestorZBoundaryIntegral_sub_zetaOneAncestorExact one_ne_zero zero_lt_one
    (isNormalizedMutationGenerator_iff.mp finTwoAsymmGenerator_witness.1).1
    (isUniformPosBounded_const (0 : Fin 2) zero_lt_one) fun k ↦ ?_
  fin_cases k <;> norm_num

/-- Counterexample showing that mere positivity and real analyticity of $\lambda_{ij}$ on
`(0, ∞)` without an upper bound do not guarantee iterated integrability of `surfaceProfile`:
for `lam _ _ u = u`, `finTwoAsymmGenerator`, `α ≠ 0`, `0 < t`, and `0 < θ`, the function
`ui ↦ ∫ uj in Set.Ioi 0, surfaceProfile α t θ finTwoAsymmGenerator lam 0 1 ui uj` is not
integrable on `(0, ∞)`. -/
theorem not_integrableOn_surfaceProfile_of_id {α t θ : ℝ} (hα : α ≠ 0) (ht : 0 < t)
    (hθ : 0 < θ) :
    let lam : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ u ↦ u
    (∀ i j u, 0 < u → 0 < lam i j u) ∧
      (∀ i j, AnalyticOnNhd ℝ (lam i j) (Set.Ioi 0)) ∧
      ¬ IntegrableOn (fun ui : ℝ ↦
          ∫ uj in Set.Ioi (0 : ℝ),
            surfaceProfile α t θ finTwoAsymmGenerator lam 0 1 ui uj)
        (Set.Ioi 0) := by
  intro lam
  refine ⟨fun _ _ _ hu ↦ hu, fun _ _ _ _ ↦ analyticAt_id, fun hint ↦ ?_⟩
  let E_shift : ℝ := ∫ uj in Set.Ioi (0 : ℝ),
    Real.expIntegralE1 (uj * Real.exp (α * t)) * Real.exp ((Real.exp (α * t) - 1) * uj)
  let E_base : ℝ := ∫ uj in Set.Ioi (0 : ℝ), Real.expIntegralE1 uj
  have hE_shift_int : IntegrableOn (fun uj : ℝ ↦
      Real.expIntegralE1 (uj * Real.exp (α * t)) * Real.exp ((Real.exp (α * t) - 1) * uj))
      (Set.Ioi 0) :=
    (integrableOn_expIntegralE1_mul_exp_Ioi (Real.exp_pos (α * t))
      (by norm_num : (-1 : ℝ) < 0)).congr_fun
      (fun uj _ ↦ by simp [mul_comm uj]) measurableSet_Ioi
  have hE_base_int : IntegrableOn Real.expIntegralE1 (Set.Ioi 0) :=
    (integrableOn_expIntegralE1_mul_exp_neg_Ioi (by norm_num : (-1 : ℝ) < 0)).congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hsurf_eq : ∀ ui : ℝ, 0 < ui →
      (∫ uj in Set.Ioi (0 : ℝ), surfaceProfile α t θ finTwoAsymmGenerator lam 0 1 ui uj) =
        (1 / (2 * α)) * (1 / 3 : ℝ) *
          ((Real.exp (α * t) - 1) * (ui * Real.exp (-ui)) *
              (∫ uj in Set.Ioi (0 : ℝ), uj ^ (ui * θ - 1) * Real.exp (-uj)) -
           Real.exp (α * t) * ((ui * Real.exp (α * t) - 2) * Real.exp (-ui)) * E_shift +
           ((ui - 2) * Real.exp (-ui)) * E_base) := fun ui hui ↦ by
    have hrpow : IntegrableOn (fun uj : ℝ ↦ uj ^ (ui * θ - 1) * Real.exp (-uj)) (Set.Ioi 0) :=
      (integrableOn_rpow_sub_one_exp_neg_mul_exp_neg (mul_pos hui hθ)
        (by norm_num : (-1 : ℝ) < 0)).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi
    let c1 := (Real.exp (α * t) - 1) * (ui * Real.exp (-ui))
    let c2 := Real.exp (α * t) * ((ui * Real.exp (α * t) - 2) * Real.exp (-ui))
    let c3 := (ui - 2) * Real.exp (-ui)
    have h1 := hrpow.const_mul c1
    have h2 := hE_shift_int.const_mul c2
    have h3 := hE_base_int.const_mul c3
    have hfun : (fun uj : ℝ ↦ surfaceProfile α t θ finTwoAsymmGenerator lam 0 1 ui uj) =
        fun uj ↦ (1 / (2 * α)) * (1 / 3 : ℝ) *
          ((c1 * (uj ^ (ui * θ - 1) * Real.exp (-uj)) -
            c2 * (Real.expIntegralE1 (uj * Real.exp (α * t)) *
              Real.exp ((Real.exp (α * t) - 1) * uj))) +
           c3 * Real.expIntegralE1 uj) := by
      ext uj; rw [surfaceProfile_apply]
      simp only [lam, c1, c2, c3, finTwoAsymmGenerator_apply]; norm_num; ring
    rw [hfun, integral_const_mul]; erw [integral_add (h1.sub h2) h3, integral_sub h1 h2]
    rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have haff2 : IntegrableOn (fun ui : ℝ ↦
      Real.exp (α * t) * ((ui * Real.exp (α * t) - 2) * Real.exp (-ui)) * E_shift) (Set.Ioi 0) :=
    (((integrableOn_affine_exp_neg_one_add_Ioi (-2) (Real.exp (α * t))
      (by norm_num : (-1 : ℝ) < 0)).congr_fun (fun ui _ ↦ by simp; ring)
      measurableSet_Ioi).const_mul (Real.exp (α * t))).mul_const E_shift
  have haff3 : IntegrableOn (fun ui : ℝ ↦ ((ui - 2) * Real.exp (-ui)) * E_base) (Set.Ioi 0) :=
    ((integrableOn_affine_exp_neg_one_add_Ioi (-2) 1
      (by norm_num : (-1 : ℝ) < 0)).congr_fun (fun ui _ ↦ by simp; ring)
      measurableSet_Ioi).mul_const E_base
  refine (not_integrableOn_surface_rpow_of_id hθ).2.2 (IntegrableOn.congr_fun
    ((((hint.const_mul ((1 / (2 * α)) * (1 / 3 : ℝ))⁻¹).add haff2).sub haff3).const_mul
      (Real.exp (α * t) - 1)⁻¹) (fun ui (hui : 0 < ui) ↦ ?_) measurableSet_Ioi)
  have hpre_ne : (1 / (2 * α)) * (1 / 3 : ℝ) ≠ 0 := by simp [hα]
  dsimp only [Pi.sub_apply, Pi.add_apply]; rw [hsurf_eq ui hui]
  field_simp [hpre_ne, exp_sub_one_ne_zero hα ht]; ring
end MainInversionTheorems
end Papers.arxiv_2610_05804
