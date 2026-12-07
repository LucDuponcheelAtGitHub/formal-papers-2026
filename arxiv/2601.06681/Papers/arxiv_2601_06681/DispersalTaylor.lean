module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Tadej, Ricardo Martinez-Garcia,
   Michael Hecht, "Extinction and persistence criteria in non-local Klausmeier model of
   vegetation dynamics on flat landscapes", arXiv:2601.06681 (v2),
   https://arxiv.org/abs/2601.06681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2601_06681.DispersalOperator
public import Papers.arxiv_2601_06681.Model

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# 1D Non-Local Dispersal Taylor Expansion (`arXiv:2601.06681v2`)

This module formalizes the second-order Taylor asymptotic limit and quantitative $C^3$ remainder
bounds for the 1D non-local dispersal operator and equal-variance benchmark kernels $J_1$, $J_2$
from Section 5 of Tadej, Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`),
proved under standard Lean axioms:

- **Rescaled second-order Taylor limit**: for any `IsKlausmeierKernel J` on $\mathbb{R}$ and any
  $u \in C^2(\mathbb{R})$ with bounded second derivative,
  $\varepsilon^{-2} \int_{\mathbb{R}} J(z) (u(x - \varepsilon z_0) - u(x))\,dz \to
  \frac{1}{2} \left(\int_{\mathbb{R}} J(z) \|z\|^2\,dz\right) u''(x)$ as $\varepsilon \to 0^+$.
- **Quantitative $C^3$ remainder bound**: explicit third-moment error bound for $u \in C^3$ with
  bounded third derivative.
- **Equal-variance benchmark kernels $J_1$, $J_2$**: finite third moments and specialized
  $\frac{1}{2} u''(x)$ limits and $C^3$ remainder bounds for `kernelJ1` and `kernelJ2`.

## Main declarations

- `tendsto_rescaled_dispersal_secondDeriv`
- `abs_dispersal_sub_half_variance_secondDeriv_le`
- `integrable_kernelJ1_mul_norm_cube`, `integrable_kernelJ2_mul_norm_cube`
- `tendsto_rescaled_dispersal_secondDeriv_kernelJ1`,
  `tendsto_rescaled_dispersal_secondDeriv_kernelJ2`
- `abs_dispersal_sub_half_secondDeriv_le_kernelJ1`,
  `abs_dispersal_sub_half_secondDeriv_le_kernelJ2`

## Source correspondence

- `main.tex` Section 5 (`main.tex:1027-1035`,
  `\label{eq:dispersal_op_taylor_expansion}`, `\label{eq:experiment_kernels_equal_variance}`):
  `tendsto_rescaled_dispersal_secondDeriv`, `abs_dispersal_sub_half_variance_secondDeriv_le`,
  `integrable_kernelJ1_mul_norm_cube`, `integrable_kernelJ2_mul_norm_cube`,
  `tendsto_rescaled_dispersal_secondDeriv_kernelJ1`,
  `tendsto_rescaled_dispersal_secondDeriv_kernelJ2`,
  `abs_dispersal_sub_half_secondDeriv_le_kernelJ1`,
  `abs_dispersal_sub_half_secondDeriv_le_kernelJ2`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Real Topology

namespace Papers.arxiv_2601_06681

/-! ### Private 1D coordinate and even-integrability helpers -/

section PrivateHelpers

private def lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private lemma lineEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : lineEquiv.symm x = x 0 := by
  rw [LinearIsometryEquiv.symm_apply_eq]; ext i; fin_cases i
  exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (x 0) 0).symm

private lemma lineEquiv_apply_zero (t : ℝ) : lineEquiv t 0 = t := by
  rw [← lineEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply]

private lemma norm_fin_one (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| := by
  have hsq : ‖z‖ ^ 2 = |z 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg z, abs_nonneg (z 0)]

private lemma integrable_comp_lineEquiv_iff_even {g : ℝ → ℝ} (hg_even : ∀ t, g (-t) = g t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) ↔ IntegrableOn g (Ioi 0) := by
  have hmp1 : MeasurePreserving lineEquiv volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  have hmp2 : MeasurePreserving lineEquiv.symm volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr_symm
  have hmp : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) ↔ Integrable g :=
    ⟨fun h ↦ (hmp1.integrable_comp_of_integrable h).congr
      (Eventually.of_forall fun _ ↦ by simp [lineEquiv_apply_zero]),
      fun h ↦ (hmp2.integrable_comp_of_integrable h).congr
        (Eventually.of_forall fun _ ↦ by simp [lineEquiv_symm_apply])⟩
  rw [hmp]
  refine ⟨fun h ↦ h.integrableOn, fun h ↦ ?_⟩
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, h⟩
  have href : MeasurePreserving (fun t : ℝ ↦ -t) (volume.restrict (Iio (0 : ℝ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    simpa [show (fun t : ℝ ↦ -t) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) by ext t; simp] using
      (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
        (s := Ioi (0 : ℝ)) measurableSet_Ioi
  exact (href.integrable_comp_of_integrable h).congr (Eventually.of_forall fun t ↦ hg_even t)

end PrivateHelpers

/-! ### Second-order Taylor expansion of the 1D non-local dispersal operator -/

section DispersalTaylorExpansion

private lemma lagrange_order_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x h : ℝ) (hh : h ≠ 0) :
    ∃ ξ ∈ uIoo x (x + h), u (x + h) - u x - deriv u x * h = deriv (deriv u) ξ * h ^ 2 / 2 := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hne : x ≠ x + h := fun heq ↦ hh (by linarith)
  obtain ⟨ξ, hξ, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := u) (x := x + h)
    (x₀ := x) (n := 1) hne (hu.contDiffOn (s := uIcc x (x + h)))
  have hd1 : iteratedDerivWithin 1 u (uIcc x (x + h)) x = deriv u x := by
    rw [iteratedDerivWithin_one]; exact (hu1 x).derivWithin (uniqueDiffOn_uIcc hne x left_mem_uIcc)
  have ht : taylorWithinEval u 1 (uIcc x (x + h)) x (x + h) = u x + deriv u x * h := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, hd1]
    simp [Nat.factorial, add_sub_cancel_left]; ring
  rw [ht, iteratedDeriv_succ, iteratedDeriv_one, add_sub_cancel_left] at heq
  simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, mul_one] at heq
  exact ⟨ξ, hξ, by linarith⟩

private lemma symmetric_second_diff_bound {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) {M₂ : ℝ}
    (hM₂ : ∀ y, |deriv (deriv u) y| ≤ M₂) (x h : ℝ) :
    |u (x + h) + u (x - h) - 2 * u x| ≤ M₂ * h ^ 2 := by
  by_cases hh : h = 0
  · subst hh; simp [show u x + u x - 2 * u x = 0 by ring]
  obtain ⟨ξ₁, _, heq₁⟩ := lagrange_order_two hu x h hh
  obtain ⟨ξ₂, _, heq₂⟩ := lagrange_order_two hu x (-h) (neg_ne_zero.2 hh)
  rw [← sub_eq_add_neg, neg_sq] at heq₂
  rw [show u (x + h) + u (x - h) - 2 * u x =
      (deriv (deriv u) ξ₁ + deriv (deriv u) ξ₂) * h ^ 2 / 2 by linarith,
    abs_div, abs_mul, abs_of_nonneg (sq_nonneg h), abs_two, div_le_iff₀ two_pos]
  have : |deriv (deriv u) ξ₁ + deriv (deriv u) ξ₂| ≤ 2 * M₂ := by
    linarith [abs_add_le (deriv (deriv u) ξ₁) (deriv (deriv u) ξ₂), hM₂ ξ₁, hM₂ ξ₂]
  nlinarith [sq_nonneg h]

private lemma symmetric_second_diff_tendsto {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (x t : ℝ) :
    Tendsto (fun ε : ℝ ↦ (u (x + ε * t) + u (x - ε * t) - 2 * u x) / ε ^ 2)
      (𝓝[>] 0) (𝓝 (deriv (deriv u) x * t ^ 2)) := by
  by_cases ht : t = 0
  · subst ht; simp only [mul_zero, add_zero, sub_zero, zero_pow two_ne_zero]
    simp [show ∀ ε : ℝ, (u x + u x - 2 * u x) / ε ^ 2 = 0 from fun _ ↦ by ring]
  rw [Metric.tendsto_nhds]; intro δ hδ
  have h1 : ContDiff ℝ 1 (deriv u) := by simpa using ((contDiff_succ_iff_deriv (n := 1)).1 hu).2.2
  obtain ⟨r, hr, hr_close⟩ := Metric.continuousAt_iff.1
    ((h1.continuous_deriv le_rfl).continuousAt (x := x)) (δ / t ^ 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr (abs_pos.2 ht))] with ε ⟨hε_pos, hε_lt⟩
  have hεt : ε * t ≠ 0 := mul_ne_zero hε_pos.ne' ht
  have hεt_abs : |ε * t| < r := by
    rw [abs_mul, abs_of_pos hε_pos]; exact (lt_div_iff₀ (abs_pos.2 ht)).1 hε_lt
  obtain ⟨ξ₁, hξ₁, heq₁⟩ := lagrange_order_two hu x (ε * t) hεt
  obtain ⟨ξ₂, hξ₂, heq₂⟩ := lagrange_order_two hu x (-(ε * t)) (neg_ne_zero.2 hεt)
  rw [← sub_eq_add_neg, neg_sq] at heq₂
  have hquot : (u (x + ε * t) + u (x - ε * t) - 2 * u x) / ε ^ 2 =
      ((deriv (deriv u) ξ₁ + deriv (deriv u) ξ₂) / 2) * t ^ 2 := by
    rw [show u (x + ε * t) + u (x - ε * t) - 2 * u x =
        (deriv (deriv u) ξ₁ + deriv (deriv u) ξ₂) * (ε * t) ^ 2 / 2 by linarith]
    field_simp [hε_pos.ne']
  have hdist_uIoo : ∀ {h ξ : ℝ}, |h| < r → ξ ∈ uIoo x (x + h) → dist ξ x < r :=
    fun {h ξ} hh hξ ↦ by
      rw [Real.dist_eq]; have hm := uIoo_subset_uIcc_self hξ
      rcases le_or_gt 0 h with hp | hn
      · rw [uIcc_of_le (by linarith)] at hm; rw [abs_of_nonneg (by linarith [hm.1])]
        have : h < r := by rwa [abs_of_nonneg hp] at hh
        linarith [hm.2]
      · rw [uIcc_of_ge (by linarith)] at hm; rw [abs_of_nonpos (by linarith [hm.2])]
        have : -h < r := by rwa [abs_of_neg hn] at hh
        linarith [hm.1]
  have hd1 : |deriv (deriv u) ξ₁ - deriv (deriv u) x| < δ / t ^ 2 := by
    simpa only [Real.dist_eq] using hr_close (hdist_uIoo hεt_abs hξ₁)
  have hd2 : |deriv (deriv u) ξ₂ - deriv (deriv u) x| < δ / t ^ 2 := by
    simpa only [Real.dist_eq] using hr_close (hdist_uIoo (by rwa [abs_neg]) hξ₂)
  rw [Real.dist_eq, hquot, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
  have havg : |(deriv (deriv u) ξ₁ + deriv (deriv u) ξ₂) / 2 - deriv (deriv u) x| < δ / t ^ 2 := by
    rw [show (deriv (deriv u) ξ₁ + deriv (deriv u) ξ₂) / 2 - deriv (deriv u) x =
        ((deriv (deriv u) ξ₁ - deriv (deriv u) x) +
          (deriv (deriv u) ξ₂ - deriv (deriv u) x)) / 2 by ring, abs_div, abs_two]
    linarith [abs_add_le (deriv (deriv u) ξ₁ - deriv (deriv u) x)
      (deriv (deriv u) ξ₂ - deriv (deriv u) x)]
  exact (mul_lt_mul_of_pos_right havg (sq_pos_of_ne_zero ht)).trans_eq
    (div_mul_cancel₀ δ (sq_pos_of_ne_zero ht).ne')

private lemma integrable_kernel_mul_norm {J : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hJ : IsKlausmeierKernel J) : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ J z * ‖z‖) :=
  (hJ.integrable.add hJ.integrable_mul_norm_sq).mono'
    (hJ.continuous.mul continuous_norm).aestronglyMeasurable <| Eventually.of_forall fun z ↦ by
      change ‖J z * ‖z‖‖ ≤ J z + J z * ‖z‖ ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg (hJ.nonneg z) (norm_nonneg z))]
      nlinarith [sq_nonneg (‖z‖ - 1), hJ.nonneg z]

private lemma half_var_mul_eq (J : EuclideanSpace ℝ (Fin 1) → ℝ) (c : ℝ) :
    (1 / 2 : ℝ) * (∫ z : EuclideanSpace ℝ (Fin 1), J z * ‖z‖ ^ 2) * c =
      (1 / 2 : ℝ) * ∫ z : EuclideanSpace ℝ (Fin 1), J z * (c * (z 0) ^ 2) := by
  rw [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ J z * (c * (z 0) ^ 2)) =
      fun z ↦ c * (J z * ‖z‖ ^ 2) from funext fun z ↦ by rw [norm_fin_one z, sq_abs]; ring,
    integral_const_mul]; ring

private lemma symmetrize_even_kernel_integral {J : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hJ : IsKlausmeierKernel J) {u : ℝ → ℝ} (x ε : ℝ)
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ J z * (u (x - ε * z 0) - u x))) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ J z * (u (x + ε * z 0) - u x)) ∧
    ∫ z : EuclideanSpace ℝ (Fin 1), J z * (u (x - ε * z 0) - u x) =
      (1 / 2 : ℝ) *
        ∫ z : EuclideanSpace ℝ (Fin 1), J z * (u (x + ε * z 0) + u (x - ε * z 0) - 2 * u x) := by
  let negE : EuclideanSpace ℝ (Fin 1) ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (Homeomorph.neg _).toMeasurableEquiv
  have hmp : MeasurePreserving negE volume volume := Measure.measurePreserving_neg volume
  have hflip : ∀ z : EuclideanSpace ℝ (Fin 1),
      J (-z) * (u (x - ε * (-z) 0) - u x) = J z * (u (x + ε * z 0) - u x) := fun z ↦ by
    rw [hJ.symm z, PiLp.neg_apply, mul_neg, sub_neg_eq_add]
  have hint_pos : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ J z * (u (x + ε * z 0) - u x)) :=
    (hmp.integrable_comp_of_integrable hint).congr (Eventually.of_forall hflip)
  have hneg_eq : ∫ z : EuclideanSpace ℝ (Fin 1), J z * (u (x - ε * z 0) - u x) =
      ∫ z : EuclideanSpace ℝ (Fin 1), J z * (u (x + ε * z 0) - u x) := by
    rw [← hmp.integral_comp' (fun z : EuclideanSpace ℝ (Fin 1) ↦ J z * (u (x - ε * z 0) - u x))]
    exact integral_congr_ae (Eventually.of_forall hflip)
  have hadd : (∫ z : EuclideanSpace ℝ (Fin 1), J z * (u (x + ε * z 0) - u x)) +
      (∫ z : EuclideanSpace ℝ (Fin 1), J z * (u (x - ε * z 0) - u x)) =
      ∫ z : EuclideanSpace ℝ (Fin 1), J z * (u (x + ε * z 0) + u (x - ε * z 0) - 2 * u x) := by
    rw [← integral_add hint_pos hint]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  exact ⟨hint_pos, by linarith⟩

/-- Second-order Taylor limit of the rescaled 1D non-local dispersal operator: for any
`IsKlausmeierKernel J` and $C^2$ function $u$ with bounded $u''$,
$\varepsilon^{-2} \int_{\mathbb{R}} J(z) (u(x - \varepsilon z_0) - u(x))\,dz \to
\frac{1}{2} \left(\int_{\mathbb{R}} J(z) \|z\|^2\,dz\right) u''(x)$ as $\varepsilon \to 0^+$. -/
theorem tendsto_rescaled_dispersal_secondDeriv {J : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hJ : IsKlausmeierKernel J) {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) {M₂ : ℝ}
    (hM₂ : ∀ y, |deriv (deriv u) y| ≤ M₂) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ ^ 2 *
        ∫ z : EuclideanSpace ℝ (Fin 1), J z * (u (x - ε * z 0) - u x))
      (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * (∫ z : EuclideanSpace ℝ (Fin 1), J z * ‖z‖ ^ 2) *
        deriv (deriv u) x)) := by
  have hint_diff : ∀ ε : ℝ, Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦
      J z * (u (x - ε * z 0) - u x)) := fun ε ↦ by
    refine (((integrable_kernel_mul_norm hJ).const_mul (|deriv u x| * |ε|)).add
      (hJ.integrable_mul_norm_sq.const_mul ((M₂ / 2) * ε ^ 2))).mono'
      (hJ.continuous.mul ((hu.continuous.comp (continuous_const.sub
        (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous))).sub
          continuous_const)).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    change ‖J z * (u (x - ε * z 0) - u x)‖ ≤
      (|deriv u x| * |ε|) * (J z * ‖z‖) + ((M₂ / 2) * ε ^ 2) * (J z * ‖z‖ ^ 2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg z)]
    have hbd : |u (x - ε * z 0) - u x| ≤ |deriv u x| * |ε * z 0| + (M₂ / 2) * (ε * z 0) ^ 2 := by
      by_cases h0 : ε * z 0 = 0
      · rw [h0]; simp
      obtain ⟨ξ, _, heq⟩ := lagrange_order_two hu x (-(ε * z 0)) (neg_ne_zero.2 h0)
      rw [← sub_eq_add_neg, neg_sq] at heq
      rw [show u (x - ε * z 0) - u x =
          -(deriv u x * (ε * z 0)) + deriv (deriv u) ξ * (ε * z 0) ^ 2 / 2 by linarith]
      have ht1 : |-(deriv u x * (ε * z 0))| = |deriv u x| * |ε * z 0| := by rw [abs_neg, abs_mul]
      have ht2 : |deriv (deriv u) ξ * (ε * z 0) ^ 2 / 2| =
          |deriv (deriv u) ξ| * (ε * z 0) ^ 2 / 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (ε * z 0)), abs_two]
      linarith [abs_add_le (-(deriv u x * (ε * z 0))) (deriv (deriv u) ξ * (ε * z 0) ^ 2 / 2),
        mul_le_mul_of_nonneg_right (hM₂ ξ) (sq_nonneg (ε * z 0))]
    rw [abs_mul, mul_pow, ← norm_fin_one z,
      show (z 0) ^ 2 = ‖z‖ ^ 2 by rw [norm_fin_one z, sq_abs]] at hbd
    linarith [mul_le_mul_of_nonneg_left hbd (hJ.nonneg z)]
  have hrew : ∀ ε : ℝ, ε⁻¹ ^ 2 *
      (∫ z : EuclideanSpace ℝ (Fin 1), J z * (u (x - ε * z 0) - u x)) =
      (1 / 2 : ℝ) * ∫ z : EuclideanSpace ℝ (Fin 1),
        J z * ((u (x + ε * z 0) + u (x - ε * z 0) - 2 * u x) / ε ^ 2) := fun ε ↦ by
    rw [(symmetrize_even_kernel_integral hJ x ε (hint_diff ε)).2, ← mul_assoc,
      mul_comm (ε⁻¹ ^ 2) (1 / 2 : ℝ), mul_assoc, ← integral_const_mul]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  simp_rw [hrew]; rw [half_var_mul_eq]
  refine (tendsto_integral_filter_of_dominated_convergence
    (bound := fun z : EuclideanSpace ℝ (Fin 1) ↦ M₂ * (J z * ‖z‖ ^ 2)) ?_ ?_
    (hJ.integrable_mul_norm_sq.const_mul M₂) ?_).const_mul (1 / 2 : ℝ)
  · exact Eventually.of_forall fun ε ↦
      (hJ.continuous.mul ((((hu.continuous.comp (continuous_const.add
        (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous))).add
        (hu.continuous.comp (continuous_const.sub
          (continuous_const.mul (EuclideanSpace.proj (0 : Fin 1)).continuous)))).sub
        continuous_const).div_const (ε ^ 2))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg z), abs_div,
      abs_of_nonneg (sq_nonneg ε)]
    have hbd := symmetric_second_diff_bound hu hM₂ x (ε * z 0)
    rw [mul_pow, show (z 0) ^ 2 = ‖z‖ ^ 2 by rw [norm_fin_one z, sq_abs]] at hbd
    have hdiv : |u (x + ε * z 0) + u (x - ε * z 0) - 2 * u x| / ε ^ 2 ≤ M₂ * ‖z‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hε)).2 (by linarith)
    exact (mul_le_mul_of_nonneg_left hdiv (hJ.nonneg z)).trans_eq (by ring)
  · exact Eventually.of_forall fun z ↦ (symmetric_second_diff_tendsto hu x (z 0)).const_mul (J z)

/-- Quantitative $C^3$ Taylor remainder bound for the 1D non-local dispersal operator. -/
theorem abs_dispersal_sub_half_variance_secondDeriv_le {J : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hJ : IsKlausmeierKernel J)
    (hJ3 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ J z * ‖z‖ ^ 3))
    {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) {M₃ : ℝ}
    (hM₃ : ∀ y, |iteratedDeriv 3 u y| ≤ M₃) (x : ℝ) :
    |(∫ z : EuclideanSpace ℝ (Fin 1), J z * (u (x - z 0) - u x)) -
        (1 / 2 : ℝ) * (∫ z : EuclideanSpace ℝ (Fin 1), J z * ‖z‖ ^ 2) * deriv (deriv u) x| ≤
      (M₃ / 6) * ∫ z : EuclideanSpace ℝ (Fin 1), J z * ‖z‖ ^ 3 := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu'1 : Differentiable ℝ (deriv u) := by
    have h1 : ContDiff ℝ 1 (deriv u) := by
      simpa using ((contDiff_succ_iff_deriv (n := 1)).1 hu2).2.2
    exact h1.differentiable one_ne_zero
  have hpt : ∀ t : ℝ,
      |(u (x - t) - u x) - (-deriv u x * t + (1 / 2 : ℝ) * deriv (deriv u) x * t ^ 2)| ≤
        (M₃ / 6) * |t| ^ 3 := fun t ↦ by
    by_cases ht0 : t = 0
    · subst ht0; simp
    have hne : x ≠ x - t := fun heq ↦ ht0 (by linarith)
    obtain ⟨ξ, _, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := u) (x := x - t)
      (x₀ := x) (n := 2) hne (hu.contDiffOn (s := uIcc x (x - t)))
    have huniq : UniqueDiffOn ℝ (uIcc x (x - t)) := uniqueDiffOn_uIcc hne
    have hd1 : iteratedDerivWithin 1 u (uIcc x (x - t)) x = deriv u x := by
      rw [iteratedDerivWithin_one]; exact (hu1 x).derivWithin (huniq x left_mem_uIcc)
    have hd2 : iteratedDerivWithin 2 u (uIcc x (x - t)) x = deriv (deriv u) x := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      have hfun : Set.EqOn (derivWithin u (uIcc x (x - t))) (deriv u) (uIcc x (x - t)) :=
        fun y hy ↦ (hu1 y).derivWithin (huniq y hy)
      rw [derivWithin_congr hfun (hfun left_mem_uIcc)]
      exact (hu'1 x).derivWithin (huniq x left_mem_uIcc)
    have htl : taylorWithinEval u 2 (uIcc x (x - t)) x (x - t) =
        u x - deriv u x * t + (1 / 2 : ℝ) * deriv (deriv u) x * t ^ 2 := by
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, hd1, hd2]
      simp [Nat.factorial, sub_sub_cancel_left]; ring
    rw [htl, sub_sub_cancel_left] at heq
    simp only [Nat.factorial, Nat.cast_mul, Nat.cast_one, mul_one] at heq
    rw [show (u (x - t) - u x) - (-deriv u x * t + (1 / 2 : ℝ) * deriv (deriv u) x * t ^ 2) =
        iteratedDeriv 3 u ξ * (-t) ^ 3 / 6 by linarith,
      abs_div, abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith [mul_le_mul_of_nonneg_right (hM₃ ξ) (pow_nonneg (abs_nonneg t) 3)]
  have hsym_pt : ∀ t : ℝ,
      |(u (x + t) + u (x - t) - 2 * u x) - deriv (deriv u) x * t ^ 2| ≤
        (M₃ / 3) * |t| ^ 3 := fun t ↦ by
    have h1 := hpt t; have h2 := hpt (-t); rw [sub_neg_eq_add, neg_sq, abs_neg] at h2
    rw [show (u (x + t) + u (x - t) - 2 * u x) - deriv (deriv u) x * t ^ 2 =
        ((u (x + t) - u x) - (-deriv u x * (-t) + (1 / 2 : ℝ) * deriv (deriv u) x * t ^ 2)) +
        ((u (x - t) - u x) - (-deriv u x * t + (1 / 2 : ℝ) * deriv (deriv u) x * t ^ 2)) by ring]
    linarith [abs_add_le
      ((u (x + t) - u x) - (-deriv u x * (-t) + (1 / 2 : ℝ) * deriv (deriv u) x * t ^ 2))
      ((u (x - t) - u x) - (-deriv u x * t + (1 / 2 : ℝ) * deriv (deriv u) x * t ^ 2))]
  have hint_diff : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ J z * (u (x - z 0) - u x)) := by
    refine ((((integrable_kernel_mul_norm hJ).const_mul |deriv u x|).add
      (hJ.integrable_mul_norm_sq.const_mul ((1 / 2 : ℝ) * |deriv (deriv u) x|))).add
      (hJ3.const_mul (M₃ / 6))).mono'
      (hJ.continuous.mul ((hu.continuous.comp (continuous_const.sub
        (EuclideanSpace.proj (0 : Fin 1)).continuous)).sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    change ‖J z * (u (x - z 0) - u x)‖ ≤
      |deriv u x| * (J z * ‖z‖) + ((1 / 2 : ℝ) * |deriv (deriv u) x|) * (J z * ‖z‖ ^ 2) +
        (M₃ / 6) * (J z * ‖z‖ ^ 3)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hJ.nonneg z)]
    have habs : |u (x - z 0) - u x| ≤ |deriv u x| * |z 0| +
        (1 / 2 : ℝ) * |deriv (deriv u) x| * (z 0) ^ 2 + (M₃ / 6) * |z 0| ^ 3 := by
      have htri := abs_sub_abs_le_abs_sub (u (x - z 0) - u x)
        (-deriv u x * z 0 + (1 / 2 : ℝ) * deriv (deriv u) x * (z 0) ^ 2)
      have h2 := abs_add_le (-deriv u x * z 0) ((1 / 2 : ℝ) * deriv (deriv u) x * (z 0) ^ 2)
      rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg (z 0))] at h2
      linarith [hpt (z 0)]
    rw [← norm_fin_one z, show (z 0) ^ 2 = ‖z‖ ^ 2 by rw [norm_fin_one z, sq_abs]] at habs
    linarith [mul_le_mul_of_nonneg_left habs (hJ.nonneg z)]
  have hsym_pair := symmetrize_even_kernel_integral hJ x 1 (by simpa [one_mul] using hint_diff)
  simp only [one_mul] at hsym_pair; obtain ⟨hint_pos, hsym⟩ := hsym_pair
  have hint_sym : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦
      J z * (u (x + z 0) + u (x - z 0) - 2 * u x)) :=
    (hint_pos.add hint_diff).congr (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  have hint_sq : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦
      J z * (deriv (deriv u) x * (z 0) ^ 2)) :=
    (hJ.integrable_mul_norm_sq.const_mul (deriv (deriv u) x)).congr
      (Eventually.of_forall fun z ↦ by dsimp only; rw [norm_fin_one z, sq_abs]; ring)
  rw [hsym, half_var_mul_eq, ← mul_sub, ← integral_sub hint_sym hint_sq, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hint_bd : |∫ z : EuclideanSpace ℝ (Fin 1),
      (J z * (u (x + z 0) + u (x - z 0) - 2 * u x) - J z * (deriv (deriv u) x * (z 0) ^ 2))| ≤
      (M₃ / 3) * ∫ z : EuclideanSpace ℝ (Fin 1), J z * ‖z‖ ^ 3 :=
    calc |∫ z, (J z * (u (x + z 0) + u (x - z 0) - 2 * u x) -
            J z * (deriv (deriv u) x * (z 0) ^ 2))|
        ≤ ∫ z, ‖J z * (u (x + z 0) + u (x - z 0) - 2 * u x) -
            J z * (deriv (deriv u) x * (z 0) ^ 2)‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ z, (M₃ / 3) * (J z * ‖z‖ ^ 3) :=
          integral_mono (hint_sym.sub hint_sq).norm (hJ3.const_mul (M₃ / 3)) fun z ↦ by
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hJ.nonneg z)]
            have h := hsym_pt (z 0); rw [← norm_fin_one z] at h
            exact (mul_le_mul_of_nonneg_left h (hJ.nonneg z)).trans_eq (by ring)
      _ = (M₃ / 3) * ∫ z, J z * ‖z‖ ^ 3 := integral_const_mul _ _
  linarith

/-- Finite third moment for the Laplace dispersal kernel `kernelJ1`. -/
theorem integrable_kernelJ1_mul_norm_cube :
    Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ kernelJ1 z * ‖z‖ ^ 3) := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  let g : ℝ → ℝ := fun t ↦ (1 / Real.sqrt 2) *
    (|t| ^ (3 : ℝ) * Real.exp (-Real.sqrt 2 * |t| ^ (1 : ℝ)))
  have h1 := (integrable_comp_lineEquiv_iff_even (g := g) (fun t ↦ by simp [g, abs_neg])).2 <|
    IntegrableOn.congr_fun
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 3) (b := Real.sqrt 2)
        (by norm_num) one_pos hsqrt2).const_mul (1 / Real.sqrt 2))
      (fun t ht ↦ by simp [g, abs_of_pos ht]) measurableSet_Ioi
  refine h1.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only [g]
  rw [kernelJ1_apply, norm_fin_one z, Real.rpow_one,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring

/-- Finite third moment for the quartic-Gaussian dispersal kernel `kernelJ2`. -/
theorem integrable_kernelJ2_mul_norm_cube :
    Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ kernelJ2 z * ‖z‖ ^ 3) := by
  have hG14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  let c₂ : ℝ := 2 * (Real.Gamma (3 / 4) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 4) ^ (3 / 2 : ℝ))
  let b₂ : ℝ := (Real.Gamma (3 / 4) / Real.Gamma (1 / 4)) ^ 2
  let g : ℝ → ℝ := fun t ↦ c₂ * (|t| ^ (3 : ℝ) * Real.exp (-b₂ * |t| ^ (4 : ℝ)))
  have h1 := (integrable_comp_lineEquiv_iff_even (g := g) (fun t ↦ by simp [g, abs_neg])).2 <|
    IntegrableOn.congr_fun
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := 4) (s := 3) (b := b₂)
        (by norm_num) (by norm_num) (by positivity)).const_mul c₂)
      (fun t ht ↦ by simp [g, abs_of_pos ht]) measurableSet_Ioi
  refine h1.congr (Eventually.of_forall fun z ↦ ?_)
  dsimp only [g, c₂, b₂]
  rw [kernelJ2_apply, norm_fin_one z, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]; ring

/-- Second-order Taylor limit specialized to the unit-variance Laplace kernel `kernelJ1`. -/
theorem tendsto_rescaled_dispersal_secondDeriv_kernelJ1 {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    {M₂ : ℝ} (hM₂ : ∀ y, |deriv (deriv u) y| ≤ M₂) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ ^ 2 *
        ∫ z : EuclideanSpace ℝ (Fin 1), kernelJ1 z * (u (x - ε * z 0) - u x))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * deriv (deriv u) x)) := by
  simpa only [integral_kernelJ1_mul_norm_sq, mul_one] using
    tendsto_rescaled_dispersal_secondDeriv isKlausmeierKernel_kernelJ1 hu hM₂ x

/-- Second-order Taylor limit specialized to the unit-variance quartic-Gaussian kernel
`kernelJ2`. -/
theorem tendsto_rescaled_dispersal_secondDeriv_kernelJ2 {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    {M₂ : ℝ} (hM₂ : ∀ y, |deriv (deriv u) y| ≤ M₂) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε⁻¹ ^ 2 *
        ∫ z : EuclideanSpace ℝ (Fin 1), kernelJ2 z * (u (x - ε * z 0) - u x))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * deriv (deriv u) x)) := by
  simpa only [integral_kernelJ2_mul_norm_sq, mul_one] using
    tendsto_rescaled_dispersal_secondDeriv isKlausmeierKernel_kernelJ2 hu hM₂ x

/-- Quantitative $C^3$ Taylor remainder bound specialized to `kernelJ1`. -/
theorem abs_dispersal_sub_half_secondDeriv_le_kernelJ1 {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    {M₃ : ℝ} (hM₃ : ∀ y, |iteratedDeriv 3 u y| ≤ M₃) (x : ℝ) :
    |(∫ z : EuclideanSpace ℝ (Fin 1), kernelJ1 z * (u (x - z 0) - u x)) -
        (1 / 2 : ℝ) * deriv (deriv u) x| ≤
      (M₃ / 6) * ∫ z : EuclideanSpace ℝ (Fin 1), kernelJ1 z * ‖z‖ ^ 3 := by
  simpa only [integral_kernelJ1_mul_norm_sq, mul_one] using
    abs_dispersal_sub_half_variance_secondDeriv_le isKlausmeierKernel_kernelJ1
      integrable_kernelJ1_mul_norm_cube hu hM₃ x

/-- Quantitative $C^3$ Taylor remainder bound specialized to `kernelJ2`. -/
theorem abs_dispersal_sub_half_secondDeriv_le_kernelJ2 {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u)
    {M₃ : ℝ} (hM₃ : ∀ y, |iteratedDeriv 3 u y| ≤ M₃) (x : ℝ) :
    |(∫ z : EuclideanSpace ℝ (Fin 1), kernelJ2 z * (u (x - z 0) - u x)) -
        (1 / 2 : ℝ) * deriv (deriv u) x| ≤
      (M₃ / 6) * ∫ z : EuclideanSpace ℝ (Fin 1), kernelJ2 z * ‖z‖ ^ 3 := by
  simpa only [integral_kernelJ2_mul_norm_sq, mul_one] using
    abs_dispersal_sub_half_variance_secondDeriv_le isKlausmeierKernel_kernelJ2
      integrable_kernelJ2_mul_norm_cube hu hM₃ x

end DispersalTaylorExpansion

end Papers.arxiv_2601_06681
