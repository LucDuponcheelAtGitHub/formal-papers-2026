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

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2601_06681.DispersalOperator
public import Papers.arxiv_2601_06681.FunctionSpaces
public import Papers.arxiv_2601_06681.SpectralTheory
public import TauCeti.Analysis.PDE.Spectrum.Interval

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.PDE.Spectrum.Sequence

/-!
# 1D Benchmark Domain and Equal-Variance Kernels (`arXiv:2601.06681v2`)

This module formalizes the one-dimensional benchmark habitat and equal-variance dispersal kernels
from Tadej, Martinez-Garcia, and Hecht (`arXiv:2601.06681v2`), proved under standard Lean axioms:

- `intervalHalfWidthDomain L`: the symmetric interval domain $\Omega = (-L, L) \subset
  \mathbb{R}$, verifying boundedness, nonemptiness, $C^{2,\alpha}$ and $C^{1,1}$ boundary
  regularity (`IsC2AlphaDomain`, `IsC11Domain`), and `HasUniformDirichletEigenbasis` with
  uniform $L^\infty$ bound $1/\sqrt{L}$.
- `kernelJ1` and `kernelJ2`: the benchmark sub-Gaussian (Laplace) kernel
  $J_1(x) = \frac{1}{\sqrt{2}} e^{-\sqrt{2}|x|}$ and super-Gaussian (quartic-Gaussian) kernel
  $J_2(x) = 2 \frac{\Gamma(3/4)^{1/2}}{\Gamma(1/4)^{3/2}}
  \exp\!\left(-\left(\frac{\Gamma(3/4)}{\Gamma(1/4)}\right)^2 x^4\right)$, both verified to
  satisfy `IsKlausmeierKernel` with unit variance $\int_{\mathbb{R}} J(z) z^2\, dz = 1$.

## Main declarations

- `intervalHalfWidthDomain`, `isBounded_intervalHalfWidthDomain`,
  `nonempty_intervalHalfWidthDomain`, `isC2AlphaDomain_intervalHalfWidthDomain`,
  `isC11Domain_intervalHalfWidthDomain`, `hasUniformDirichletEigenbasis_intervalHalfWidthDomain`
- `kernelJ1`, `kernelJ1_apply`, `isKlausmeierKernel_kernelJ1`, `integral_kernelJ1_mul_norm_sq`
- `kernelJ2`, `kernelJ2_apply`, `isKlausmeierKernel_kernelJ2`, `integral_kernelJ2_mul_norm_sq`

## Source correspondence

- `main.tex:177-187` (`\label{assumptions_domain}`):
  `intervalHalfWidthDomain`, `isBounded_intervalHalfWidthDomain`,
  `nonempty_intervalHalfWidthDomain`, `isC2AlphaDomain_intervalHalfWidthDomain`,
  `isC11Domain_intervalHalfWidthDomain`, `hasUniformDirichletEigenbasis_intervalHalfWidthDomain`.
- `main.tex:1020-1035` (`\label{eq:1dGaussian_PDF}`,
  `\label{eq:experiment_kernels_equal_variance}`): `kernelJ1`, `kernelJ1_apply`,
  `isKlausmeierKernel_kernelJ1`, `integral_kernelJ1_mul_norm_sq`, `kernelJ2`, `kernelJ2_apply`,
  `isKlausmeierKernel_kernelJ2`, `integral_kernelJ2_mul_norm_sq`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2601_06681

/-! ### Analytical 1D domain `(-L, L)` and kernels `J₁`, `J₂` -/

section OneDimBenchmarks

/-- The symmetric one-dimensional interval domain $\Omega = (-L, L) \subset \mathbb{R}$. -/
@[expose]
def intervalHalfWidthDomain (L : ℝ) : Opens (EuclideanSpace ℝ (Fin 1)) :=
  TauCeti.PDE.intervalDomain (-L) L

/-- Boundedness of the symmetric one-dimensional interval domain $(-L, L)$. -/
theorem isBounded_intervalHalfWidthDomain (L : ℝ) :
    IsBounded (intervalHalfWidthDomain L : Set (EuclideanSpace ℝ (Fin 1))) :=
  TauCeti.PDE.isBounded_intervalDomain

/-- Nonemptiness of $(-L, L)$ when $L > 0$. -/
theorem nonempty_intervalHalfWidthDomain {L : ℝ} (hL : 0 < L) :
    (intervalHalfWidthDomain L : Set (EuclideanSpace ℝ (Fin 1))).Nonempty :=
  TauCeti.PDE.nonempty_intervalDomain_iff.2 (by linarith)

/-- The symmetric interval $(-L, L)$ is a $C^{2,\alpha}$ regular domain for $L > 0$ and
$0 \le \alpha \le 1$. -/
theorem isC2AlphaDomain_intervalHalfWidthDomain {L : ℝ} (hL : 0 < L) {α : ℝ≥0} (hα : α ≤ 1) :
    TauCeti.PDE.IsC2AlphaDomain zero_lt_one
      (intervalHalfWidthDomain L : Set (EuclideanSpace ℝ (Fin 1))) α := by
  have hset : (intervalHalfWidthDomain L : Set (EuclideanSpace ℝ (Fin 1))) =
      {x : EuclideanSpace ℝ (Fin 1) | -L < x 0 ∧ x 0 < L} := by
    ext x; simp [intervalHalfWidthDomain, TauCeti.PDE.mem_intervalDomain]
  rw [hset]
  exact TauCeti.PDE.isC2AlphaDomain_Ioo_oneDim (by linarith) hα

/-- The symmetric interval $(-L, L)$ is a $C^{1,1}$ regular domain for $L > 0$. -/
theorem isC11Domain_intervalHalfWidthDomain {L : ℝ} (hL : 0 < L) :
    TauCeti.PDE.IsC11Domain zero_lt_one
      (intervalHalfWidthDomain L : Set (EuclideanSpace ℝ (Fin 1))) :=
  (isC2AlphaDomain_intervalHalfWidthDomain hL le_rfl).isC11Domain

private def lineEquiv : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private def lineMeasEquiv : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  lineEquiv.toHomeomorph.toMeasurableEquiv

private theorem lineEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : lineEquiv.symm x = x 0 := by
  rw [LinearIsometryEquiv.symm_apply_eq]; ext i; fin_cases i
  exact (OrthonormalBasis.singleton_repr (ι := Fin 1) (𝕜 := ℝ) (x 0) 0).symm

private theorem lineEquiv_apply_zero (t : ℝ) : lineEquiv t 0 = t := by
  rw [← lineEquiv_symm_apply, LinearIsometryEquiv.symm_apply_apply]

private theorem measurePreserving_lineEquiv : MeasurePreserving lineEquiv volume volume :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr

private theorem measurePreserving_lineEquiv_symm :
    MeasurePreserving lineEquiv.symm volume volume :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr_symm

private theorem isFiniteMeasure_restrict_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hΩb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).1 hΩb
  exact isFiniteMeasure_restrict.2
    ((measure_mono hR).trans_lt (isCompact_closedBall 0 R).measure_lt_top).ne

private theorem interval_cos_intCast_mul (m : ℤ) :
    ∫ θ in (0 : ℝ)..π, Real.cos ((m : ℝ) * θ) = if m = 0 then π else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hm]
    have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    have hderiv : ∀ θ ∈ uIcc (0 : ℝ) π,
        HasDerivAt (fun t ↦ Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * θ)) θ :=
      fun θ _ ↦ by
        have h := (((hasDerivAt_id' θ).const_mul (m : ℝ)).sin).div_const (m : ℝ)
        convert h using 1; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp [Real.sin_int_mul_pi]

private theorem interval_sin_mul_sin_pi (j k : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.sin (((j + 1 : ℕ) : ℝ) * θ) * Real.sin (((k + 1 : ℕ) : ℝ) * θ) =
      if j = k then π / 2 else 0 := by
  have hexp : (fun θ ↦ Real.sin (((j + 1 : ℕ) : ℝ) * θ) * Real.sin (((k + 1 : ℕ) : ℝ) * θ)) =
      fun θ ↦ (Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) -
        Real.cos ((((j + k + 2 : ℕ) : ℤ) : ℝ) * θ)) / 2 := by
    ext θ
    have h := Real.two_mul_sin_mul_sin (((j + 1 : ℕ) : ℝ) * θ) (((k + 1 : ℕ) : ℝ) * θ)
    have h1 : (((j + 1 : ℕ) : ℝ) * θ - ((k + 1 : ℕ) : ℝ) * θ) =
        (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ := by push_cast; ring
    have h2 : (((j + 1 : ℕ) : ℝ) * θ + ((k + 1 : ℕ) : ℝ) * θ) =
        (((j + k + 2 : ℕ) : ℤ) : ℝ) * θ := by push_cast; ring
    rw [h1, h2] at h; linarith
  have hsub : ∫ θ in (0 : ℝ)..π,
      (Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ) -
        Real.cos ((((j + k + 2 : ℕ) : ℤ) : ℝ) * θ)) / 2 =
      ((∫ θ in (0 : ℝ)..π, Real.cos ((((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * θ)) -
        ∫ θ in (0 : ℝ)..π, Real.cos ((((j + k + 2 : ℕ) : ℤ) : ℝ) * θ)) / 2 := by
    rw [intervalIntegral.integral_div]
    congr 1
    exact intervalIntegral.integral_sub
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
  rw [hexp, hsub, interval_cos_intCast_mul ((j : ℤ) - (k : ℤ)),
    interval_cos_intCast_mul ((j + k + 2 : ℕ) : ℤ),
    ite_eq_right_iff.2 (fun (h : ((j + k + 2 : ℕ) : ℤ) = 0) ↦ by omega), sub_zero]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : (j : ℤ) - (k : ℤ) ≠ 0 := by omega
    simp [hjk, hne]

private def sineBasisFun {L : ℝ} (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / Real.sqrt L) * Real.sin (((k + 1 : ℕ) : ℝ) * π * (x 0 + L) / (2 * L))

private theorem sineBasisFun_memLp {L : ℝ} (k : ℕ) :
    MemLp (sineBasisFun (L := L) k) 2
      (volume.restrict (TauCeti.PDE.intervalDomain (-L) L : Set (EuclideanSpace ℝ (Fin 1)))) := by
  have : IsFiniteMeasure
      (volume.restrict (TauCeti.PDE.intervalDomain (-L) L : Set (EuclideanSpace ℝ (Fin 1)))) :=
    isFiniteMeasure_restrict_of_isBounded TauCeti.PDE.isBounded_intervalDomain
  have hc : Continuous (sineBasisFun (L := L) k) := by unfold sineBasisFun; fun_prop
  exact (eLpNorm_le_of_ae_bound hc.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
    unfold sineBasisFun
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (measure_lt_top _ univ).ne) ENNReal.ofReal_lt_top)

private theorem sineBasisVec_orthonormal {L : ℝ} (hL : 0 < L) :
    Orthonormal ℝ (fun k ↦ (sineBasisFun_memLp (L := L) k).toLp (sineBasisFun (L := L) k)) := by
  have hpre : lineEquiv ⁻¹' (TauCeti.PDE.intervalDomain (-L) L : Set (EuclideanSpace ℝ (Fin 1))) =
      Ioo (-L) L := by
    ext t; simp [TauCeti.PDE.mem_intervalDomain, lineEquiv_apply_zero]
  rw [orthonormal_iff_ite]; intro j k
  rw [L2.inner_def]
  have h1 : ∫ x in (TauCeti.PDE.intervalDomain (-L) L : Set _),
      ⟪(sineBasisFun_memLp (L := L) j).toLp (sineBasisFun (L := L) j) x,
        (sineBasisFun_memLp (L := L) k).toLp (sineBasisFun (L := L) k) x⟫_ℝ =
      ∫ x in (TauCeti.PDE.intervalDomain (-L) L : Set _),
        sineBasisFun (L := L) j x * sineBasisFun (L := L) k x := by
    refine integral_congr_ae ?_
    filter_upwards [(sineBasisFun_memLp (L := L) j).coeFn_toLp,
      (sineBasisFun_memLp (L := L) k).coeFn_toLp] with x hxj hxk
    rw [hxj, hxk, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  rw [h1, ← measurePreserving_lineEquiv.setIntegral_preimage_emb
    lineEquiv.toHomeomorph.measurableEmbedding
    (fun x ↦ sineBasisFun (L := L) j x * sineBasisFun (L := L) k x)
    (TauCeti.PDE.intervalDomain (-L) L : Set _), hpre, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfactor : ∫ t in (-L)..L,
      sineBasisFun (L := L) j (lineEquiv t) * sineBasisFun (L := L) k (lineEquiv t) =
      (1 / L) * ∫ t in (-L)..L,
        Real.sin (((j + 1 : ℕ) : ℝ) * ((π / (2 * L)) * t + π / 2)) *
        Real.sin (((k + 1 : ℕ) : ℝ) * ((π / (2 * L)) * t + π / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [sineBasisFun]; rw [lineEquiv_apply_zero]
    have harg : ∀ m : ℕ, ((m : ℝ) * π * (t + L) / (2 * L)) =
        (m : ℝ) * ((π / (2 * L)) * t + π / 2) := fun m ↦ by field_simp
    rw [harg (j + 1), harg (k + 1)]
    calc (1 / Real.sqrt L) * Real.sin (((j + 1 : ℕ) : ℝ) * ((π / (2 * L)) * t + π / 2)) *
          ((1 / Real.sqrt L) * Real.sin (((k + 1 : ℕ) : ℝ) * ((π / (2 * L)) * t + π / 2)))
        = ((1 / Real.sqrt L) * (1 / Real.sqrt L)) *
            (Real.sin (((j + 1 : ℕ) : ℝ) * ((π / (2 * L)) * t + π / 2)) *
              Real.sin (((k + 1 : ℕ) : ℝ) * ((π / (2 * L)) * t + π / 2))) := by ring
      _ = (1 / L) *
            (Real.sin (((j + 1 : ℕ) : ℝ) * ((π / (2 * L)) * t + π / 2)) *
              Real.sin (((k + 1 : ℕ) : ℝ) * ((π / (2 * L)) * t + π / 2))) := by
          rw [one_div_mul_one_div, Real.mul_self_sqrt hL.le]
  have hsub := intervalIntegral.mul_integral_comp_mul_add
    (f := fun θ ↦ Real.sin (((j + 1 : ℕ) : ℝ) * θ) * Real.sin (((k + 1 : ℕ) : ℝ) * θ))
    (a := -L) (b := L) (π / (2 * L)) (π / 2)
  rw [show (π / (2 * L)) * (-L) + π / 2 = 0 by field_simp; ring,
    show (π / (2 * L)) * L + π / 2 = π by field_simp; ring,
    interval_sin_mul_sin_pi j k] at hsub
  have hint_val : ∫ t in (-L)..L, Real.sin (((j + 1 : ℕ) : ℝ) * ((π / (2 * L)) * t + π / 2)) *
      Real.sin (((k + 1 : ℕ) : ℝ) * ((π / (2 * L)) * t + π / 2)) =
      (2 * L / π) * (if j = k then π / 2 else 0) := by
    have h2 := congrArg (fun x ↦ (2 * L / π) * x) hsub
    rwa [← mul_assoc, show (2 * L / π) * (π / (2 * L)) = 1 by field_simp, one_mul] at h2
  rw [hfactor, hint_val]
  by_cases hjk : j = k
  · simp [hjk]; field_simp
  · simp [hjk]

private theorem sineBasisVec_orthogonal_eq_bot {L : ℝ} (hL : 0 < L) :
    (Submodule.span ℝ (Set.range fun k ↦
      (sineBasisFun_memLp (L := L) k).toLp (sineBasisFun (L := L) k)))ᗮ = ⊥ := by
  have hpre : lineEquiv ⁻¹' (TauCeti.PDE.intervalDomain (-L) L : Set (EuclideanSpace ℝ (Fin 1))) =
      Ioo (-L) L := by
    ext t; simp [TauCeti.PDE.mem_intervalDomain, lineEquiv_apply_zero]
  rw [Submodule.eq_bot_iff]; intro f hf
  have hcoe : (TauCeti.PDE.intervalDomain (-L) L : Set (EuclideanSpace ℝ (Fin 1))) =
      lineEquiv.symm ⁻¹' Ioo (-L) L := by
    ext x; simp [TauCeti.PDE.mem_intervalDomain, lineEquiv_symm_apply]
  have hmpΩ : MeasurePreserving lineEquiv (volume.restrict (Ioo (-L) L))
      (volume.restrict (TauCeti.PDE.intervalDomain (-L) L : Set (EuclideanSpace ℝ (Fin 1)))) := by
    have := measurePreserving_lineEquiv.restrict_preimage
      (TauCeti.PDE.intervalDomain (-L) L).isOpen.measurableSet
    rwa [hpre] at this
  have hmpΩ' : MeasurePreserving lineEquiv.symm
      (volume.restrict (TauCeti.PDE.intervalDomain (-L) L : Set (EuclideanSpace ℝ (Fin 1))))
      (volume.restrict (Ioo (-L) L)) := by
    have := measurePreserving_lineEquiv_symm.restrict_preimage
      (measurableSet_Ioo (a := -L) (b := L))
    rwa [← hcoe] at this
  have hg : MemLp (fun t ↦ f (lineEquiv t)) 2 (volume.restrict (Ioc (-L) L)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (Lp.memLp f).comp_measurePreserving hmpΩ
  have : IsFiniteMeasure (volume.restrict (Ioc (-L) L)) :=
    isFiniteMeasure_restrict.2 (by simp [Real.volume_Ioc])
  have hg_int : IntegrableOn (fun t ↦ f (lineEquiv t)) (Ioc (-L) L) volume :=
    (hg.integrable_mul (memLp_const (1 : ℝ) : MemLp _ 2 _)).congr
      (Eventually.of_forall fun _ ↦ mul_one _)
  have hg0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hg_int fun k hk ↦ by
    have horth := (Submodule.mem_orthogonal' _ f).1 hf
      ((sineBasisFun_memLp (L := L) (k - 1)).toLp (sineBasisFun (L := L) (k - 1)))
      (Submodule.subset_span ⟨k - 1, rfl⟩)
    rw [real_inner_comm, L2.inner_def] at horth
    have horth' : ∫ x in (TauCeti.PDE.intervalDomain (-L) L : Set _),
        f x * sineBasisFun (L := L) (k - 1) x = 0 := by
      refine (integral_congr_ae ?_).symm.trans horth
      filter_upwards [(sineBasisFun_memLp (L := L) (k - 1)).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
    rw [← measurePreserving_lineEquiv.setIntegral_preimage_emb
      lineEquiv.toHomeomorph.measurableEmbedding
      (fun x ↦ f x * sineBasisFun (L := L) (k - 1) x)
      (TauCeti.PDE.intervalDomain (-L) L : Set _), hpre, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith)] at horth'
    have hsub : (fun t ↦ f (lineEquiv t) * sineBasisFun (L := L) (k - 1) (lineEquiv t)) =
        fun t ↦ (1 / Real.sqrt L) * (f (lineEquiv t) *
          Real.sin ((k : ℝ) * π * (t - (-L)) / (L - (-L)))) := by
      ext t; dsimp only [sineBasisFun]
      rw [lineEquiv_apply_zero, show k - 1 + 1 = k by omega]
      simp_rw [sub_neg_eq_add, show L + L = 2 * L by ring]; ring
    rw [hsub, intervalIntegral.integral_const_mul] at horth'
    exact (mul_eq_zero.1 horth').resolve_left (by positivity)
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hg0
  refine Lp.ext ?_
  filter_upwards [hmpΩ'.quasiMeasurePreserving.ae_eq_comp hg0,
    Lp.coeFn_zero ℝ 2 (volume.restrict
      (TauCeti.PDE.intervalDomain (-L) L : Set (EuclideanSpace ℝ (Fin 1))))] with x h1 h2
  dsimp only [Function.comp_apply] at h1
  rw [lineEquiv.apply_symm_apply] at h1
  rw [h2, h1]; rfl

private def sineHilbertBasis {L : ℝ} (hL : 0 < L) :
    HilbertBasis ℕ ℝ (Lp ℝ 2
      (volume.restrict (TauCeti.PDE.intervalDomain (-L) L : Set (EuclideanSpace ℝ (Fin 1))))) :=
  HilbertBasis.mkOfOrthogonalEqBot (sineBasisVec_orthonormal hL)
    (sineBasisVec_orthogonal_eq_bot hL)

private theorem sineHilbertBasis_apply {L : ℝ} (hL : 0 < L) (k : ℕ) :
    sineHilbertBasis hL k = (sineBasisFun_memLp (L := L) k).toLp (sineBasisFun (L := L) k) := by
  unfold sineHilbertBasis
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot (sineBasisVec_orthonormal hL)
    (sineBasisVec_orthogonal_eq_bot hL)]

private def sineModeRaw {L : ℝ} (hL : 0 < L) (k : ℕ) :
    TauCeti.W1p0 volume (TauCeti.PDE.intervalDomain (-L) L) 2 :=
  (TauCeti.PDE.exists_value_ae_eq_sin_and_energyFormH1_eq (by linarith : -L < L) (k + 1)).choose

private theorem sineModeRaw_ae_eq {L : ℝ} (hL : 0 < L) (k : ℕ) :
    TauCeti.W1p.value (sineModeRaw hL k :
      TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2) =ᵐ[volume.restrict
        (TauCeti.PDE.intervalDomain (-L) L : Set (EuclideanSpace ℝ (Fin 1)))]
      fun x ↦ Real.sin (((k + 1 : ℕ) : ℝ) * π * (x 0 - (-L)) / (L - (-L))) :=
  (TauCeti.PDE.exists_value_ae_eq_sin_and_energyFormH1_eq
    (by linarith : -L < L) (k + 1)).choose_spec.1

private theorem sineModeRaw_energyFormH1 {L : ℝ} (hL : 0 < L) (k : ℕ)
    (v : TauCeti.W1p0 volume (TauCeti.PDE.intervalDomain (-L) L) 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (sineModeRaw hL k : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)
        (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2) =
      (((k + 1 : ℕ) : ℝ) * π / (L - (-L))) ^ 2 *
        ⟪TauCeti.W1p.value (sineModeRaw hL k :
          TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2),
          TauCeti.W1p.value
            (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)⟫_ℝ :=
  (TauCeti.PDE.exists_value_ae_eq_sin_and_energyFormH1_eq
    (by linarith : -L < L) (k + 1)).choose_spec.2 v

private def sineW1p0 {L : ℝ} (hL : 0 < L) (k : ℕ) :
    TauCeti.W1p0 volume (TauCeti.PDE.intervalDomain (-L) L) 2 :=
  (1 / Real.sqrt L) • sineModeRaw hL k

private theorem sineW1p0_value {L : ℝ} (hL : 0 < L) (k : ℕ) :
    TauCeti.W1p.value (sineW1p0 hL k :
      TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2) = sineHilbertBasis hL k := by
  refine Lp.ext ?_
  rw [sineHilbertBasis_apply hL k, ← TauCeti.W1p0.valueL_apply]
  unfold sineW1p0
  rw [map_smul, TauCeti.W1p0.valueL_apply]
  filter_upwards [Lp.coeFn_smul (1 / Real.sqrt L)
    (TauCeti.W1p.value (sineModeRaw hL k :
      TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)),
    sineModeRaw_ae_eq hL k, (sineBasisFun_memLp (L := L) k).coeFn_toLp] with x hx1 hx2 hx3
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, hx3]
  unfold sineBasisFun
  simp_rw [sub_neg_eq_add, show L + L = 2 * L by ring]

private theorem sineW1p0_energyFormH1 {L : ℝ} (hL : 0 < L) (k : ℕ)
    (v : TauCeti.W1p0 volume (TauCeti.PDE.intervalDomain (-L) L) 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (sineW1p0 hL k : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)
        (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2) =
      (((k + 1 : ℕ) : ℝ) * π / (2 * L)) ^ 2 *
        ⟪sineHilbertBasis hL k,
          TauCeti.W1p.value
            (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)⟫_ℝ := by
  have hek : sineHilbertBasis hL k = (1 / Real.sqrt L) • TauCeti.W1p.value
      (sineModeRaw hL k : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2) := by
    rw [← sineW1p0_value hL k, ← TauCeti.W1p0.valueL_apply]
    unfold sineW1p0
    rw [map_smul, TauCeti.W1p0.valueL_apply]
  have hinner : ⟪sineHilbertBasis hL k,
        TauCeti.W1p.value
          (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)⟫_ℝ =
      (1 / Real.sqrt L) * ⟪TauCeti.W1p.value (sineModeRaw hL k :
        TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2),
        TauCeti.W1p.value
          (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)⟫_ℝ := by
    exact (congrArg (⟪·, TauCeti.W1p.value
      (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)⟫_ℝ) hek).trans
      (real_inner_smul_left _ _ _)
  calc TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (sineW1p0 hL k : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)
        (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)
      = TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
          ((1 / Real.sqrt L) • (sineModeRaw hL k :
            TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2))
          (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2) := by
        unfold sineW1p0
        exact congrArg (fun x ↦ TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0 x
          (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2))
          (Submodule.coe_smul (1 / Real.sqrt L) (sineModeRaw hL k))
    _ = (1 / Real.sqrt L) * TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
          (sineModeRaw hL k : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)
          (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2) :=
        TauCeti.PDE.energyFormH1_smul_left _ _ _ _ _ _
    _ = (1 / Real.sqrt L) * ((((k + 1 : ℕ) : ℝ) * π / (L - (-L))) ^ 2 *
          ⟪TauCeti.W1p.value (sineModeRaw hL k :
            TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2),
            TauCeti.W1p.value
              (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)⟫_ℝ) :=
        congrArg ((1 / Real.sqrt L) * ·) (sineModeRaw_energyFormH1 hL k v)
    _ = (((k + 1 : ℕ) : ℝ) * π / (2 * L)) ^ 2 *
          ⟪sineHilbertBasis hL k,
            TauCeti.W1p.value
              (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain (-L) L) 2)⟫_ℝ := by
        rw [hinner, show L - (-L) = 2 * L by ring]; ring

/-- The symmetric interval $(-L, L)$ admits a uniform Dirichlet eigenbasis with uniform
eigenfunction bound $1 / \sqrt{L}$. -/
theorem hasUniformDirichletEigenbasis_intervalHalfWidthDomain {L : ℝ} (hL : 0 < L) :
    HasUniformDirichletEigenbasis (intervalHalfWidthDomain L) := by
  change HasUniformDirichletEigenbasis (TauCeti.PDE.intervalDomain (-L) L)
  rw [hasUniformDirichletEigenbasis_def]
  refine ⟨TauCeti.PDE.isBounded_intervalDomain,
    TauCeti.PDE.nonempty_intervalDomain_iff.2 (by linarith),
    sineHilbertBasis hL, fun k ↦ (((k + 1 : ℕ) : ℝ) * π / (2 * L)) ^ 2, sineW1p0 hL,
    1 / Real.sqrt L, by positivity, sineW1p0_value hL, sineW1p0_energyFormH1 hL, fun k ↦ ?_⟩
  rw [sineHilbertBasis_apply hL k]
  filter_upwards [(sineBasisFun_memLp (L := L) k).coeFn_toLp] with x hx
  rw [hx]; unfold sineBasisFun; rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-! #### Benchmark kernels $J_1$ and $J_2$ -/

private theorem integrable_comp_lineEquiv_iff_even {g : ℝ → ℝ} (hg_even : ∀ t, g (-t) = g t) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) ↔ IntegrableOn g (Ioi 0) := by
  have hmp : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) ↔ Integrable g :=
    ⟨fun h ↦ (measurePreserving_lineEquiv.integrable_comp_of_integrable h).congr
      (Eventually.of_forall fun t ↦ by simp [lineEquiv_apply_zero]),
      fun h ↦ (measurePreserving_lineEquiv_symm.integrable_comp_of_integrable h).congr
        (Eventually.of_forall fun x ↦ by simp [lineEquiv_symm_apply])⟩
  rw [hmp]
  refine ⟨fun h ↦ h.integrableOn, fun h ↦ ?_⟩
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, h⟩
  have href : MeasurePreserving (fun t : ℝ ↦ -t) (volume.restrict (Iio (0 : ℝ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hpre : (fun t : ℝ ↦ -t) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext t; simp
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Ioi (0 : ℝ)) measurableSet_Ioi
    simpa [hpre] using this
  exact (href.integrable_comp_of_integrable h).congr (Eventually.of_forall fun t ↦ hg_even t)

private theorem integral_comp_lineEquiv_of_even {g : ℝ → ℝ} (hg_even : ∀ t, g (-t) = g t) :
    ∫ x : EuclideanSpace ℝ (Fin 1), g (x 0) = 2 * ∫ t in Ioi (0 : ℝ), g t := by
  have h1 : ∫ x : EuclideanSpace ℝ (Fin 1), g (x 0) = ∫ t : ℝ, g t := by
    have hmp : MeasurePreserving lineMeasEquiv volume volume := measurePreserving_lineEquiv
    rw [← hmp.integral_comp' (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0))]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      simp [lineMeasEquiv, lineEquiv_apply_zero])
  rw [h1]
  by_cases hg : IntegrableOn g (Ioi 0)
  · have h_all : Integrable g :=
      (measurePreserving_lineEquiv.integrable_comp_of_integrable
        ((integrable_comp_lineEquiv_iff_even hg_even).2 hg)).congr
        (Eventually.of_forall fun t ↦ by simp [lineEquiv_apply_zero])
    rw [← setIntegral_univ, ← Iio_union_Ici (a := (0 : ℝ)), setIntegral_union
      (Iio_disjoint_Ici le_rfl) measurableSet_Ici h_all.integrableOn h_all.integrableOn,
      setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    have hneg : ∫ t in Iio (0 : ℝ), g t = ∫ t in Ioi (0 : ℝ), g t := by
      let negEquiv : ℝ ≃ᵐ ℝ := (Homeomorph.neg ℝ).toMeasurableEquiv
      have hneg_eq : (negEquiv : ℝ → ℝ) = Neg.neg := rfl
      have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext t; simp
      have href : MeasurePreserving negEquiv (volume.restrict (Iio (0 : ℝ)))
          (volume.restrict (Ioi (0 : ℝ))) := by
        have := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
          (s := Ioi (0 : ℝ)) measurableSet_Ioi
        rwa [hpre, ← hneg_eq] at this
      have hcomp : ∫ t in Iio (0 : ℝ), g t = ∫ t in Iio (0 : ℝ), g (negEquiv t) :=
        integral_congr_ae (Eventually.of_forall fun t ↦ by
          change g t = g (-t); exact (hg_even t).symm)
      rw [hcomp, href.integral_comp' g]
    rw [hneg, two_mul]
  · rw [integral_undef fun h ↦ hg h.integrableOn, integral_undef hg, mul_zero]

private theorem norm_sq_fin_one (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ ^ 2 = (z 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private theorem integrable_and_integral_rpow_exp_even {c b p q : ℝ}
    (hb : 0 < b) (hp : 0 < p) (hq : -1 < q) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * (|x 0| ^ q * Real.exp (-b * |x 0| ^ p))) ∧
      ∫ x : EuclideanSpace ℝ (Fin 1), c * (|x 0| ^ q * Real.exp (-b * |x 0| ^ p)) =
        2 * (c * (b ^ (-(q + 1) / p) * (1 / p) * Real.Gamma ((q + 1) / p))) := by
  let g : ℝ → ℝ := fun t ↦ c * (|t| ^ q * Real.exp (-b * |t| ^ p))
  have heven : ∀ t, g (-t) = g t := fun t ↦ by simp [g, abs_neg]
  have hint_Ioi : IntegrableOn g (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_rpow_mul_exp_neg_mul_rpow hq hp hb).const_mul c)
      (fun t ht ↦ by simp [g, abs_of_pos ht]) measurableSet_Ioi
  refine ⟨(integrable_comp_lineEquiv_iff_even heven).2 hint_Ioi, ?_⟩
  change ∫ x : EuclideanSpace ℝ (Fin 1), g (x 0) = _
  have heq_Ioi : ∫ t in Ioi (0 : ℝ), g t =
      ∫ t in Ioi (0 : ℝ), c * (t ^ q * Real.exp (-b * t ^ p)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [g, abs_of_pos ht]
  rw [integral_comp_lineEquiv_of_even heven, heq_Ioi, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow hp hq hb]

/-- The Laplace dispersal kernel $J_1(x) = \frac{1}{\sqrt{2}} e^{-\sqrt{2}|x_0|}$ in 1D. -/
@[expose]
def kernelJ1 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / Real.sqrt 2) * Real.exp (-Real.sqrt 2 * |x 0|)

/-- Pointwise evaluation formula for `kernelJ1`. -/
theorem kernelJ1_apply (x : EuclideanSpace ℝ (Fin 1)) :
    kernelJ1 x = (1 / Real.sqrt 2) * Real.exp (-Real.sqrt 2 * |x 0|) := rfl

/-- The Laplace kernel `kernelJ1` satisfies all `IsKlausmeierKernel` standing assumptions. -/
theorem isKlausmeierKernel_kernelJ1 : IsKlausmeierKernel kernelJ1 := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have h0 := integrable_and_integral_rpow_exp_even (c := 1 / Real.sqrt 2) (b := Real.sqrt 2)
    (p := 1) (q := 0) hsqrt2 one_pos (by norm_num)
  have h2 := integrable_and_integral_rpow_exp_even (c := 1 / Real.sqrt 2) (b := Real.sqrt 2)
    (p := 1) (q := 2) hsqrt2 one_pos (by norm_num)
  refine
    { continuous := by unfold kernelJ1; fun_prop
      nonneg z := by unfold kernelJ1; positivity
      pos_zero := by simp [kernelJ1]
      symm z := by simp [kernelJ1, abs_neg]
      tendsto_zero := ?_
      integrable_mul_norm_sq := ?_
      integrable := ?_
      integral_eq_one := ?_ }
  · have hnorm : Tendsto (fun z : EuclideanSpace ℝ (Fin 1) ↦ |z 0|)
        (cocompact (EuclideanSpace ℝ (Fin 1))) atTop :=
      tendsto_norm_cocompact_atTop.congr fun z ↦ by
        rw [← Real.sqrt_sq (abs_nonneg (z 0)), sq_abs (z 0), ← norm_sq_fin_one,
          Real.sqrt_sq (norm_nonneg z)]
    have hJ1_eq : kernelJ1 = fun z : EuclideanSpace ℝ (Fin 1) ↦
        (1 / Real.sqrt 2) * Real.exp (-Real.sqrt 2 * |z 0|) := rfl
    rw [hJ1_eq]
    simpa only [Function.comp_apply, mul_zero] using
      ((Real.tendsto_exp_atBot.comp (hnorm.const_mul_atTop_of_neg (neg_lt_zero.2 hsqrt2)))
        |>.const_mul (1 / Real.sqrt 2))
  · convert h2.1 using 2 with z
    rw [kernelJ1, norm_sq_fin_one, ← sq_abs (z 0), Real.rpow_two, Real.rpow_one]; ring
  · convert h0.1 using 2 with z
    simp [kernelJ1]
  · have heq : kernelJ1 = fun z : EuclideanSpace ℝ (Fin 1) ↦
        (1 / Real.sqrt 2) * (|z 0| ^ (0 : ℝ) * Real.exp (-Real.sqrt 2 * |z 0| ^ (1 : ℝ))) :=
      funext fun z ↦ by simp [kernelJ1]
    rw [heq, h0.2]
    simp only [zero_add, div_one, Real.Gamma_one, mul_one, Real.rpow_neg hsqrt2.le, Real.rpow_one]
    field_simp; norm_num

/-- The Laplace kernel `kernelJ1` has unit second moment
$\int_{\mathbb{R}} J_1(z)\|z\|^2\,dz = 1$. -/
theorem integral_kernelJ1_mul_norm_sq : ∫ z, kernelJ1 z * ‖z‖ ^ 2 = 1 := by
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have h2 := (integrable_and_integral_rpow_exp_even (c := 1 / Real.sqrt 2) (b := Real.sqrt 2)
    (p := 1) (q := 2) hsqrt2 one_pos (by norm_num)).2
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ kernelJ1 z * ‖z‖ ^ 2) =
      fun z ↦ (1 / Real.sqrt 2) * (|z 0| ^ (2 : ℝ) * Real.exp (-Real.sqrt 2 * |z 0| ^ (1 : ℝ))) :=
    funext fun z ↦ by
      rw [kernelJ1, norm_sq_fin_one, ← sq_abs (z 0), Real.rpow_two, Real.rpow_one]; ring
  have hpow : (Real.sqrt 2) ^ (-(3 : ℝ)) = (2 * Real.sqrt 2)⁻¹ := by
    rw [Real.rpow_neg hsqrt2.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (Real.sqrt 2) ^ 3 = (Real.sqrt 2) ^ 2 * Real.sqrt 2 by ring, Real.sq_sqrt zero_le_two]
  rw [heq, h2, show -((2 : ℝ) + 1) / 1 = -(3 : ℝ) by norm_num, hpow,
    show ((2 : ℝ) + 1) / 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]
  field_simp
  exact (Real.sq_sqrt zero_le_two).symm

/-- The quartic-Gaussian equal-variance dispersal kernel
$J_2(x) = 2 \frac{\Gamma(3/4)^{1/2}}{\Gamma(1/4)^{3/2}}
\exp\!\left(-\left(\frac{\Gamma(3/4)}{\Gamma(1/4)}\right)^2 x_0^4\right)$ in 1D. -/
@[expose]
def kernelJ2 (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  2 * (Real.Gamma (3 / 4) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 4) ^ (3 / 2 : ℝ)) *
    Real.exp (-((Real.Gamma (3 / 4) / Real.Gamma (1 / 4)) ^ 2) * (x 0) ^ 4)

/-- Pointwise evaluation formula for `kernelJ2`. -/
theorem kernelJ2_apply (x : EuclideanSpace ℝ (Fin 1)) :
    kernelJ2 x = 2 * (Real.Gamma (3 / 4) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 4) ^ (3 / 2 : ℝ)) *
      Real.exp (-((Real.Gamma (3 / 4) / Real.Gamma (1 / 4)) ^ 2) * (x 0) ^ 4) := rfl

private theorem abs_pow_four (t : ℝ) : |t| ^ (4 : ℝ) = t ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]

/-- The quartic-Gaussian kernel `kernelJ2` satisfies all `IsKlausmeierKernel` standing
assumptions. -/
theorem isKlausmeierKernel_kernelJ2 : IsKlausmeierKernel kernelJ2 := by
  have hG14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  let c₂ : ℝ := 2 * (Real.Gamma (3 / 4) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 4) ^ (3 / 2 : ℝ))
  let b₂ : ℝ := (Real.Gamma (3 / 4) / Real.Gamma (1 / 4)) ^ 2
  have hb₂ : 0 < b₂ := by positivity
  have h0 := integrable_and_integral_rpow_exp_even (c := c₂) (b := b₂) (p := 4) (q := 0)
    hb₂ (by norm_num) (by norm_num)
  have h2 := integrable_and_integral_rpow_exp_even (c := c₂) (b := b₂) (p := 4) (q := 2)
    hb₂ (by norm_num) (by norm_num)
  refine
    { continuous := by unfold kernelJ2; fun_prop
      nonneg z := by unfold kernelJ2; positivity
      pos_zero := by unfold kernelJ2; positivity
      symm z := by simp [kernelJ2, show (-z 0) ^ 4 = z 0 ^ 4 by ring]
      tendsto_zero := ?_
      integrable_mul_norm_sq := ?_
      integrable := ?_
      integral_eq_one := ?_ }
  · have hnorm : Tendsto (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ 4)
        (cocompact (EuclideanSpace ℝ (Fin 1))) atTop :=
      ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp tendsto_norm_cocompact_atTop).congr
        fun z ↦ by
          dsimp only [Function.comp_apply]
          rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, norm_sq_fin_one]; ring
    have hJ2_eq : kernelJ2 = fun z : EuclideanSpace ℝ (Fin 1) ↦ c₂ * Real.exp (-b₂ * (z 0) ^ 4) :=
      rfl
    rw [hJ2_eq]
    simpa only [Function.comp_apply, mul_zero] using
      ((Real.tendsto_exp_atBot.comp (hnorm.const_mul_atTop_of_neg (neg_lt_zero.2 hb₂)))
        |>.const_mul c₂)
  · convert h2.1 using 2 with z
    rw [kernelJ2, norm_sq_fin_one, ← sq_abs (z 0), Real.rpow_two, abs_pow_four]; ring
  · convert h0.1 using 2 with z
    rw [kernelJ2, Real.rpow_zero, one_mul, abs_pow_four]
  · have heq : kernelJ2 = fun z ↦ c₂ * (|z 0| ^ (0 : ℝ) * Real.exp (-b₂ * |z 0| ^ (4 : ℝ))) :=
      funext fun z ↦ by rw [kernelJ2, Real.rpow_zero, one_mul, abs_pow_four]
    rw [heq, h0.2]
    have hb_pow : b₂ ^ (-(0 + 1) / 4 : ℝ) = Real.Gamma (1 / 4) ^ (1 / 2 : ℝ) /
        Real.Gamma (3 / 4) ^ (1 / 2 : ℝ) := by
      dsimp only [b₂]
      rw [← Real.rpow_two, ← Real.rpow_mul (div_pos hG34 hG14).le,
        show (2 : ℝ) * (-(0 + 1) / 4) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (div_pos hG34 hG14).le, Real.div_rpow hG34.le hG14.le, inv_div]
    have hG_split : Real.Gamma (1 / 4) ^ (3 / 2 : ℝ) =
        Real.Gamma (1 / 4) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 4) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hG14, Real.rpow_one]
    rw [hb_pow, zero_add]; dsimp only [c₂]; rw [hG_split]; field_simp; norm_num

/-- The quartic-Gaussian kernel `kernelJ2` has unit second moment
$\int_{\mathbb{R}} J_2(z)\|z\|^2\,dz = 1$. -/
theorem integral_kernelJ2_mul_norm_sq : ∫ z, kernelJ2 z * ‖z‖ ^ 2 = 1 := by
  have hG14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  let c₂ : ℝ := 2 * (Real.Gamma (3 / 4) ^ (1 / 2 : ℝ) / Real.Gamma (1 / 4) ^ (3 / 2 : ℝ))
  let b₂ : ℝ := (Real.Gamma (3 / 4) / Real.Gamma (1 / 4)) ^ 2
  have hb₂ : 0 < b₂ := by positivity
  have h2 := (integrable_and_integral_rpow_exp_even (c := c₂) (b := b₂) (p := 4) (q := 2)
    hb₂ (by norm_num) (by norm_num)).2
  have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ kernelJ2 z * ‖z‖ ^ 2) =
      fun z ↦ c₂ * (|z 0| ^ (2 : ℝ) * Real.exp (-b₂ * |z 0| ^ (4 : ℝ))) := funext fun z ↦ by
    rw [kernelJ2, norm_sq_fin_one, ← sq_abs (z 0), Real.rpow_two, abs_pow_four]; ring
  rw [heq, h2]
  have hb_pow : b₂ ^ (-(2 + 1) / 4 : ℝ) = Real.Gamma (1 / 4) ^ (3 / 2 : ℝ) /
      Real.Gamma (3 / 4) ^ (3 / 2 : ℝ) := by
    dsimp only [b₂]
    rw [← Real.rpow_two, ← Real.rpow_mul (div_pos hG34 hG14).le,
      show (2 : ℝ) * (-(2 + 1) / 4) = -(3 / 2 : ℝ) by ring,
      Real.rpow_neg (div_pos hG34 hG14).le, Real.div_rpow hG34.le hG14.le, inv_div]
  have hG_split : Real.Gamma (3 / 4) ^ (3 / 2 : ℝ) =
      Real.Gamma (3 / 4) ^ (1 / 2 : ℝ) * Real.Gamma (3 / 4) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hG34, Real.rpow_one]
  rw [hb_pow, show ((2 : ℝ) + 1) / 4 = 3 / 4 by norm_num]
  dsimp only [c₂]; rw [hG_split]; field_simp; norm_num

end OneDimBenchmarks

end Papers.arxiv_2601_06681
