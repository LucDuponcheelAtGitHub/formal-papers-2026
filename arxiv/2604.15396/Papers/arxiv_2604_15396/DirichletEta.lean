/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benito J. González, Emilio R. Negrín, "A
   new equivalence to the Riemann Hypothesis by means of the Salem integral equation",
   arXiv:2604.15396 (v1), https://arxiv.org/abs/2604.15396. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.AbelSummation
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.NumberTheory.LSeries.Convergence
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.LSeries.SumCoeff

/-!
# The Entire Dirichlet Eta Function and the Fermi–Mellin Kernel

This module provides self-contained analytic foundations for the Dirichlet eta function
$\eta(s) = (1 - 2^{1-s})\,\zeta(s)$ and the exponential pullback kernel
$K_\delta(u) = \frac{e^{\delta u}}{e^{e^u} + 1}$ used in the formalization of
Benito J. González and Emilio R. Negrín, *"A new equivalence to the Riemann Hypothesis by means of
the Salem integral equation"* (`arXiv:2604.15396v1`, 2026):

* `Papers.arxiv_2604_15396.dirichletEta`: entire analytic continuation of the Dirichlet eta
  function to all of $\mathbb{C}$.
* `Papers.arxiv_2604_15396.dirichletEta_of_ne_one` and
  `Papers.arxiv_2604_15396.dirichletEta_eq_zero_iff_riemannZeta_eq_zero`: continuation identity
  $\eta(s) = (1 - 2^{1-s})\,\zeta(s)$ away from $s = 1$ and equivalence of zeros on
  $\mathrm{Re} s < 1$.
* `Papers.arxiv_2604_15396.tendsto_dirichletEta_sum_range_of_re_pos`: conditional convergence of
  the alternating series $\sum_{n=0}^{N-1} (-1)^n (n+1)^{-s} \to \eta(s)$ on $\mathrm{Re} s > 0$.
* `Papers.arxiv_2604_15396.integral_Ioi_cpow_sub_one_div_exp_add_one`: Mellin transform identity
  $\int_0^\infty \frac{t^{s-1}}{e^{xt} + 1}\,\mathrm{d}t = x^{-s}\,\Gamma(s)\,\eta(s)$ for
  $\mathrm{Re} s > 0$ and $x > 0$.
* `Papers.arxiv_2604_15396.fermiMellinKernel`,
  `Papers.arxiv_2604_15396.integrable_fermiMellinKernel`,
  `Papers.arxiv_2604_15396.fourier_fermiMellinKernel`, and
  `Papers.arxiv_2604_15396.contDiff_fourier_fermiMellinKernel`: integrability, explicit Fourier
  transform, and $C^\infty$ smoothness of the Fourier transform of the logarithmic pullback kernel.
-/

public section

open Filter Finset MeasureTheory Set Topology
open scoped ContDiff FourierTransform

namespace Papers.arxiv_2604_15396

/-! ### Entire Dirichlet Eta Function -/

/-- The entire Dirichlet eta function $\eta(s)$, defined on all of $\mathbb{C}$ by removing the
apparent singularity at $s = 1$ in $(1 - 2^{1-s})\,\zeta(s)$. -/
@[expose] noncomputable def dirichletEta (s : ℂ) : ℂ :=
  dslope (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z)) 1 s * riemannZeta₁ s

/-- Away from $s = 1$, $\eta(s) = (1 - 2^{1-s})\,\zeta(s)$. -/
theorem dirichletEta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  rw [dirichletEta, dslope_of_ne _ hs, slope_def_field, riemannZeta_eq_inv_sub_mul hs]
  simp only [sub_self, Complex.cpow_zero, sub_zero, div_eq_inv_mul]
  ring

/-- The Dirichlet eta function is entire. -/
theorem differentiable_dirichletEta : Differentiable ℂ dirichletEta := by
  have h1 : Differentiable ℂ (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z)) := by
    refine (differentiable_const 1).sub ?_
    exact (differentiable_const (1 : ℂ)).sub differentiable_id |>.const_cpow (Or.inl two_ne_zero)
  have hd : Differentiable ℂ (dslope (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z)) 1) := by
    rw [← differentiableOn_univ]
    exact (Complex.differentiableOn_dslope (s := univ) Filter.univ_mem).mpr h1.differentiableOn
  exact hd.mul differentiable_riemannZeta₁

/-- On $\mathrm{Re} s < 1$, $\eta(s) = 0$ if and only if $\zeta(s) = 0$. -/
theorem dirichletEta_eq_zero_iff_riemannZeta_eq_zero {s : ℂ} (hs : s.re < 1) :
    dirichletEta s = 0 ↔ riemannZeta s = 0 := by
  have hs1 : s ≠ 1 := by
    intro h
    rw [h, Complex.one_re] at hs
    exact lt_irrefl 1 hs
  rw [dirichletEta_of_ne_one hs1, mul_eq_zero]
  have hfac : 1 - (2 : ℂ) ^ (1 - s) ≠ 0 := by
    intro h
    have heq : (2 : ℂ) ^ (1 - s) = 1 := sub_eq_zero.mp h |>.symm
    have hnorm : ‖(2 : ℂ) ^ (1 - s)‖ = (2 : ℝ) ^ (1 - s.re) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two]
      simp
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 - s.re) :=
      Real.one_lt_rpow one_lt_two (by linarith)
    rw [heq, norm_one] at hnorm
    linarith
  exact or_iff_right hfac

/-! ### Integral Representation and Partial-Sum Convergence on $\mathrm{Re} s > 0$ -/

private lemma dirichletEta_eq_mul_integral {s : ℂ} (hs : 0 < s.re) :
    dirichletEta s = s * ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Icc 1 ⌊t⌋₊, (-1 : ℂ) ^ (k + 1)) * (t : ℂ) ^ (-(s + 1)) := by
  set G : ℂ → ℂ := fun z ↦ z * ∫ t in Set.Ioi (1 : ℝ),
    (∑ k ∈ Icc 1 ⌊t⌋₊, (-1 : ℂ) ^ (k + 1)) * (t : ℂ) ^ (-(z + 1))
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (-1 : ℂ) ^ (k + 1)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (0 : ℝ) :=
    Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ by
      simpa using TauCeti.LSeries.norm_sum_Icc_neg_one_pow_add_one_le (R := ℂ) n⟩
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} :=
    (TauCeti.LSeries.differentiableOn_mul_integral_of_isBigO _ hO).analyticOnNhd hopen
  have hη : AnalyticOnNhd ℂ dirichletEta {z : ℂ | 0 < z.re} :=
    differentiable_dirichletEta.differentiableOn.analyticOnNhd hopen
  have heq : dirichletEta =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz0 : 0 < z.re := zero_lt_one.trans hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    rw [dirichletEta_of_ne_one hz1]
    exact TauCeti.one_sub_two_cpow_mul_riemannZeta_eq_mul_integral hz0 hz1
  exact hη.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs

/-- For $\mathrm{Re} s > 0$, the partial sums $\sum_{n=0}^{N-1} (-1)^n (n+1)^{-s}$ converge
to `dirichletEta s` as $N \to \infty$. -/
theorem tendsto_dirichletEta_sum_range_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s)
      atTop (𝓝 (dirichletEta s)) := by
  let f : ℕ → ℂ := fun k ↦ if k = 0 then 0 else (-1 : ℂ) ^ (k + 1)
  have hf0 : f 0 = 0 := by simp [f]
  have hsum_eq (n : ℕ) : ∑ k ∈ Icc 0 n, f k = ∑ k ∈ Icc 1 n, (-1 : ℂ) ^ (k + 1) := by
    rw [← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by simp)]
    simp only [hf0, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by
      have : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      omega
    simp [f, hk0]
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 0 n, f k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ) :=
    Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ by
      rw [hsum_eq n]
      simpa using TauCeti.LSeries.norm_sum_Icc_neg_one_pow_add_one_le (R := ℂ) n⟩
  set g : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-s) with hg
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hderiv : ∀ t : ℝ, t ≠ 0 → HasDerivAt g (-s * (t : ℂ) ^ (-s - 1)) t :=
    fun t ht ↦ hasDerivAt_ofReal_cpow_const ht (neg_ne_zero.mpr hs0)
  have hg_int : LocallyIntegrableOn (deriv g) (Set.Ici 1) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ici
    refine ContinuousOn.congr (f := fun t : ℝ ↦ -s * (t : ℂ) ^ (-s - 1)) ?_
      fun t ht ↦ (hderiv t (zero_lt_one.trans_le ht).ne').deriv
    exact fun t ht ↦ (continuousAt_const.mul
      (Complex.continuousAt_ofReal_cpow_const t (-s - 1)
        (Or.inr (zero_lt_one.trans_le ht).ne'))).continuousWithinAt
  have h_lim : Tendsto (fun n : ℕ ↦ g n * ∑ k ∈ Icc 0 n, f k) atTop (𝓝 0) :=
    (Asymptotics.IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow (-s.re) 0 _
      (Asymptotics.isBigO_norm_left.mp
        (Complex.norm_ofReal_cpow_eventually_eq_atTop _).isBigO.natCast_atTop) hO
      (by linarith)).trans_tendsto
      ((tendsto_rpow_neg_atTop hs).comp tendsto_natCast_atTop_atTop)
  have key := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ f hf0
    (fun t ht ↦ (hderiv t (zero_lt_one.trans_le ht).ne').differentiableAt) hg_int h_lim
    ((isBigO_deriv_ofReal_cpow_const_atTop (-s)).mul_atTop_rpow_of_isBigO_rpow _ 0
      (0 - s.re - 1) hO.comp_natFloor_rpow (by rw [Complex.neg_re]; linarith))
    (integrableAtFilter_rpow_atTop_iff.mpr (by linarith))
  have htarget : 0 - ∫ t in Set.Ioi (1 : ℝ), deriv g t * (∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
      dirichletEta s := by
    rw [zero_sub, dirichletEta_eq_mul_integral hs, ← integral_const_mul, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht).ne'
    rw [hsum_eq, (hderiv t ht0).deriv, show (-s - 1 : ℂ) = -(s + 1) by ring]
    ring
  rw [htarget] at key
  refine key.congr fun N ↦ ?_
  rw [← insert_Icc_add_one_left_eq_Icc N.zero_le, sum_insert (by simp), hf0, mul_zero, zero_add]
  have hbi : ∑ k ∈ Icc 1 N, g k * f k = ∑ n ∈ Finset.range N, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← ih]
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
      congr 1
      simp only [f, g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
        Nat.cast_one]
      rw [show N + 1 + 1 = N + 2 by omega, pow_add, show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one,
        Complex.cpow_neg, div_eq_mul_inv, mul_comm]
      push_cast
      rfl
  exact hbi

/-! ### Mellin Transform Identity for $(e^{xt} + 1)^{-1}$ -/

private lemma integral_Ioi_cpow_sub_one_mul_exp_neg_mul {s : ℂ} (hs : 0 < s.re)
    {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-((a : ℂ) * t)) =
      (a : ℂ) ^ (-s) * Complex.Gamma s := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * Complex.exp (-(u : ℂ))) (0 : ℝ) ha
  simp only [mul_zero] at hsub
  have hlhs : ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-((a : ℂ) * t)) =
      (a : ℂ) ^ (1 - s) * ∫ t : ℝ in Ioi 0,
        ((a * t : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-((a * t : ℝ) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le ht.le]
    have hpow : (a : ℂ) ^ (1 - s) * (a : ℂ) ^ (s - 1) = 1 := by
      rw [← Complex.cpow_add _ _ ha_ne, show (1 - s) + (s - 1) = 0 by ring, Complex.cpow_zero]
    calc
      (t : ℂ) ^ (s - 1) * Complex.exp (-((a : ℂ) * (t : ℂ)))
        = 1 * ((t : ℂ) ^ (s - 1) * Complex.exp (-((a : ℂ) * (t : ℂ)))) := (one_mul _).symm
      _ = ((a : ℂ) ^ (1 - s) * (a : ℂ) ^ (s - 1)) *
            ((t : ℂ) ^ (s - 1) * Complex.exp (-((a : ℂ) * (t : ℂ)))) := by rw [hpow]
      _ = (a : ℂ) ^ (1 - s) *
            ((a : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1) * Complex.exp (-((a : ℂ) * (t : ℂ)))) := by
          ring
  rw [hlhs, hsub, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc]
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hcoef : (a : ℂ) ^ (1 - s) * (a : ℂ)⁻¹ = (a : ℂ) ^ (-s) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ ha_ne]
    congr 1
    ring
  rw [hcoef]
  congr 1
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

private lemma integrableOn_cpow_sub_one_mul_exp_neg_mul {s : ℂ} (hs : 0 < s.re)
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-((a : ℂ) * t))) (Ioi 0) := by
  let h : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (s - 1) * Complex.exp (-(u : ℂ))
  have hconv : IntegrableOn h (Ioi 0) := by
    refine (Complex.GammaIntegral_convergent hs).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only [h]
    rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
  have himg_eq : (fun t : ℝ ↦ a * t) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact mul_pos ha ht
    · intro hy
      exact ⟨y / a, div_pos hy ha, mul_div_cancel₀ y ha.ne'⟩
  have hmul : IntegrableOn (fun t : ℝ ↦ |a| • h (a * t)) (Set.Ioi 0) := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Set.Ioi (0 : ℝ))
      (f := fun t : ℝ ↦ a * t) (f' := fun _ ↦ a) (g := h) measurableSet_Ioi
      (fun t _ ↦ by simpa using (hasDerivAt_id t).const_mul a |>.hasDerivWithinAt)
      ((mul_right_injective₀ ha.ne').injOn)).mp
    rw [himg_eq] at h1
    exact h1 hconv
  have hcomp : IntegrableOn (fun t : ℝ ↦ h (a * t)) (Ioi 0) := by
    have h2 : IntegrableOn (fun t : ℝ ↦ (a⁻¹ : ℝ) • (|a| • h (a * t))) (Ioi 0) :=
      hmul.smul a⁻¹
    refine h2.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos ha, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hscaled : IntegrableOn (fun t : ℝ ↦ (a : ℂ) ^ (1 - s) * h (a * t)) (Ioi 0) :=
    hcomp.const_mul ((a : ℂ) ^ (1 - s))
  refine hscaled.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only [h]
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le ht.le]
  have hpow : (a : ℂ) ^ (1 - s) * (a : ℂ) ^ (s - 1) = 1 := by
    rw [← Complex.cpow_add _ _ ha_ne, show (1 - s) + (s - 1) = 0 by ring, Complex.cpow_zero]
  calc
    (a : ℂ) ^ (1 - s) *
        ((a : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1) * Complex.exp (-((a : ℂ) * (t : ℂ))))
      = ((a : ℂ) ^ (1 - s) * (a : ℂ) ^ (s - 1)) *
          ((t : ℂ) ^ (s - 1) * Complex.exp (-((a : ℂ) * (t : ℂ)))) := by ring
    _ = (t : ℂ) ^ (s - 1) * Complex.exp (-((a : ℂ) * (t : ℂ))) := by rw [hpow, one_mul]

private lemma integral_Ioi_cpow_sub_one_div_exp_add_one_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) / (Complex.exp (t : ℂ) + 1) =
      Complex.Gamma s * dirichletEta s := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (-1 : ℂ) ^ n * ((t : ℂ) ^ (s - 1) * Complex.exp (-((((n : ℝ) + 1 : ℝ) : ℂ) * t)))
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi 0)) := fun n ↦
    (integrableOn_cpow_sub_one_mul_exp_neg_mul hs0
      (by positivity : (0 : ℝ) < (n : ℝ) + 1)).const_mul ((-1 : ℂ) ^ n)
  have hnorm_eq : ∀ n : ℕ, ∫ t : ℝ in Ioi 0, ‖F n t‖ =
      ((n : ℝ) + 1) ^ (-s.re) * Real.Gamma s.re := by
    intro n
    have ha : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpt : Set.EqOn (fun t : ℝ ↦ ‖F n t‖)
        (fun t : ℝ ↦ t ^ (s.re - 1) * Real.exp (-(((n : ℝ) + 1) * t))) (Ioi 0) := by
      intro t ht
      simp only [F, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re, Complex.norm_exp]
      congr 2
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hC := integral_Ioi_cpow_sub_one_mul_exp_neg_mul (s := (s.re : ℂ)) (by simpa using hs0) ha
    have hre := congr_arg Complex.re hC
    have hL : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((s.re : ℂ) - 1) *
        Complex.exp (-((((n : ℝ) + 1 : ℝ) : ℂ) * t))).re =
        ∫ t : ℝ in Ioi 0, t ^ (s.re - 1) * Real.exp (-(((n : ℝ) + 1) * t)) := by
      rw [← Complex.reCLM_apply,
        ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
          (integrableOn_cpow_sub_one_mul_exp_neg_mul (s := (s.re : ℂ)) (by simpa using hs0) ha)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      change ((t : ℂ) ^ ((s.re : ℂ) - 1) *
        Complex.exp (-((((n : ℝ) + 1 : ℝ) : ℂ) * t))).re = _
      rw [show ((s.re : ℂ) - 1) = ((s.re - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
        ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hR : ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (-(s.re : ℂ)) * Complex.Gamma (s.re : ℂ)).re =
        ((n : ℝ) + 1) ^ (-s.re) * Real.Gamma s.re := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow ha.le, Complex.Gamma_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith
  have hF_sum : Summable fun n : ℕ ↦ ∫ t : ℝ in Ioi 0, ‖F n t‖ := by
    simp_rw [hnorm_eq]
    have hp : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s.re) := by
      simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -s.re < -1))
    exact hp.mul_right (Real.Gamma s.re)
  have hpt_sum : Set.EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) / (Complex.exp (t : ℂ) + 1))
      (fun t : ℝ ↦ ∑' n : ℕ, F n t) (Ioi 0) := by
    intro t ht
    have hnorm : ‖-Complex.exp (-(t : ℂ))‖ < 1 := by
      rw [norm_neg, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have hgeom : (1 - (-Complex.exp (-(t : ℂ))))⁻¹ = ∑' n : ℕ, (-Complex.exp (-(t : ℂ))) ^ n :=
      (tsum_geometric_of_norm_lt_one hnorm).symm
    have hinv : (Complex.exp (t : ℂ) + 1)⁻¹ =
        Complex.exp (-(t : ℂ)) * (1 - (-Complex.exp (-(t : ℂ))))⁻¹ := by
      have hexp_ne : Complex.exp (t : ℂ) ≠ 0 := Complex.exp_ne_zero _
      have hden : Complex.exp (t : ℂ) + 1 ≠ 0 := by
        rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr (by positivity)
      rw [sub_neg_eq_add]
      field_simp [hexp_ne, hden]
      rw [Complex.exp_neg]
      field_simp [hexp_ne]
    dsimp only
    rw [div_eq_mul_inv, hinv, hgeom, ← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [F]
    rw [neg_pow, ← Complex.exp_nat_mul]
    have hexp_comb : Complex.exp (-(t : ℂ)) * Complex.exp ((n : ℂ) * -(t : ℂ)) =
        Complex.exp (-((((n : ℝ) + 1 : ℝ) : ℂ) * (t : ℂ))) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      (t : ℂ) ^ (s - 1) * Complex.exp (-(t : ℂ)) *
          ((-1 : ℂ) ^ n * Complex.exp ((n : ℂ) * -(t : ℂ)))
        = (-1 : ℂ) ^ n * ((t : ℂ) ^ (s - 1) *
            (Complex.exp (-(t : ℂ)) * Complex.exp ((n : ℂ) * -(t : ℂ)))) := by ring
      _ = (-1 : ℂ) ^ n * ((t : ℂ) ^ (s - 1) *
            Complex.exp (-((((n : ℝ) + 1 : ℝ) : ℂ) * (t : ℂ)))) := by rw [hexp_comb]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt_sum,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ n : ℕ, ∫ t : ℝ in Ioi 0, F n t =
      Complex.Gamma s * ((-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s) := by
    intro n
    simp only [F]
    rw [integral_const_mul,
      integral_Ioi_cpow_sub_one_mul_exp_neg_mul hs0 (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hcast : (((n : ℝ) + 1 : ℝ) : ℂ) = (n : ℂ) + 1 := by push_cast; rfl
    rw [hcast, Complex.cpow_neg, div_eq_mul_inv]
    ring
  simp_rw [hterm, tsum_mul_left]
  congr 1
  have hsum_abs : Summable fun n : ℕ ↦ (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s := by
    refine Summable.of_norm ?_
    have hp : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s.re) := by
      simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -s.re < -1))
    refine hp.congr fun n ↦ ?_
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, hcast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      one_div, Real.rpow_neg (by positivity)]
  exact tendsto_nhds_unique hsum_abs.hasSum.tendsto_sum_nat
    (tendsto_dirichletEta_sum_range_of_re_pos hs0)

private lemma integral_Ioi_cpow_sub_one_div_exp_add_one_one {s : ℂ} (hs : 0 < s.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) / (Complex.exp (t : ℂ) + 1) =
      Complex.Gamma s * dirichletEta s := by
  let g : ℝ → ℂ := fun t ↦ (Complex.exp (t : ℂ) + 1)⁻¹
  have hg_cont : ContinuousOn g (Ioi 0) := by
    refine ContinuousOn.inv₀ ?_ fun t _ ↦ ?_
    · exact ((Complex.continuous_exp.comp Complex.continuous_ofReal).add
        continuous_const).continuousOn
    · rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hg_loc : LocallyIntegrableOn g (Ioi 0) := hg_cont.locallyIntegrableOn measurableSet_Ioi
  have hg_top : g =O[atTop] fun t : ℝ ↦ Real.exp (-1 * t) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
    simp only [g, norm_inv, one_mul, neg_one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < Real.exp t + 1), Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos t) (by linarith)
  have hg_bot : g =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 (eventually_nhdsWithin_of_forall fun t _ ↦ ?_)
    simp only [g, norm_inv, neg_zero, Real.rpow_zero, norm_one, mul_one]
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < Real.exp t + 1)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos t])
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hM_diff : DifferentiableOn ℂ (mellin g) {z : ℂ | 0 < z.re} :=
    fun z hz ↦ (mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one hg_loc hg_top hg_bot
      hz).differentiableWithinAt
  have hR_diff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma z * dirichletEta z)
      {z : ℂ | 0 < z.re} := by
    intro z hz
    have hΓ : DifferentiableAt ℂ Complex.Gamma z := by
      refine Complex.differentiableAt_Gamma z fun m hm ↦ ?_
      have hre : z.re = -(m : ℝ) := by simpa using congr_arg Complex.re hm
      have hz' : 0 < z.re := hz
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact (hΓ.mul (differentiable_dirichletEta z)).differentiableWithinAt
  have heq : mellin g =ᶠ[𝓝 (2 : ℂ)] fun z : ℂ ↦ Complex.Gamma z * dirichletEta z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    rw [mellin]
    have hpt : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) • g t)
        (fun t : ℝ ↦ (t : ℂ) ^ (z - 1) / (Complex.exp (t : ℂ) + 1)) (Ioi 0) :=
      fun t _ ↦ by simp [g, smul_eq_mul, div_eq_mul_inv]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    exact integral_Ioi_cpow_sub_one_div_exp_add_one_of_one_lt_re hz
  have hres := (hM_diff.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hR_diff.analyticOnNhd hopen) (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs
  dsimp only at hres
  rw [← hres, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp [g, smul_eq_mul, div_eq_mul_inv]

/-- Mellin transform evaluation (Eq. `(1.1)` of the paper): for $\mathrm{Re} s > 0$ and $x > 0$,
$$\int_0^\infty \frac{t^{s - 1}}{e^{xt} + 1}\,\mathrm{d}t
  = x^{-s}\,\Gamma(s)\,\eta(s).$$ -/
theorem integral_Ioi_cpow_sub_one_div_exp_add_one {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) / (Complex.exp ((x : ℂ) * t) + 1) =
      (x : ℂ) ^ (-s) * Complex.Gamma s * dirichletEta s := by
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) / (Complex.exp (u : ℂ) + 1)) (0 : ℝ) hx
  simp only [mul_zero] at hsub
  have hlhs : ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) / (Complex.exp ((x : ℂ) * t) + 1) =
      (x : ℂ) ^ (1 - s) * ∫ t : ℝ in Ioi 0,
        ((x * t : ℝ) : ℂ) ^ (s - 1) / (Complex.exp ((x * t : ℝ) : ℂ) + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le ht.le]
    have hpow : (x : ℂ) ^ (1 - s) * (x : ℂ) ^ (s - 1) = 1 := by
      rw [← Complex.cpow_add _ _ hx_ne, show (1 - s) + (s - 1) = 0 by ring, Complex.cpow_zero]
    calc
      (t : ℂ) ^ (s - 1) / (Complex.exp ((x : ℂ) * (t : ℂ)) + 1)
        = 1 * ((t : ℂ) ^ (s - 1) / (Complex.exp ((x : ℂ) * (t : ℂ)) + 1)) := (one_mul _).symm
      _ = ((x : ℂ) ^ (1 - s) * (x : ℂ) ^ (s - 1)) *
            ((t : ℂ) ^ (s - 1) / (Complex.exp ((x : ℂ) * (t : ℂ)) + 1)) := by rw [hpow]
      _ = (x : ℂ) ^ (1 - s) *
            ((x : ℂ) ^ (s - 1) * (t : ℂ) ^ (s - 1) / (Complex.exp ((x : ℂ) * (t : ℂ)) + 1)) := by
          ring
  rw [hlhs, hsub, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    integral_Ioi_cpow_sub_one_div_exp_add_one_one hs]
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hcoef : (x : ℂ) ^ (1 - s) * (x : ℂ)⁻¹ = (x : ℂ) ^ (-s) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hx_ne]
    congr 1
    ring
  rw [hcoef, mul_assoc]

/-! ### The Exponential Pullback Kernel $K_\delta(u) = \frac{e^{\delta u}}{e^{e^u} + 1}$ -/

/-- The logarithmic pullback kernel of the Salem integral equation at parameter
$\delta \in \mathbb{R}$, $K_\delta(u) = \frac{e^{\delta u}}{e^{e^u} + 1}$. -/
@[expose] noncomputable def fermiMellinKernel (δ u : ℝ) : ℂ :=
  ((Real.exp (δ * u) / (Real.exp (Real.exp u) + 1) : ℝ) : ℂ)

/-- Unfolding lemma for `fermiMellinKernel`. -/
theorem fermiMellinKernel_def (δ u : ℝ) :
    fermiMellinKernel δ u = ((Real.exp (δ * u) / (Real.exp (Real.exp u) + 1) : ℝ) : ℂ) := rfl

/-- For every $\delta > 0$, `fermiMellinKernel δ` is integrable on $\mathbb{R}$. -/
theorem integrable_fermiMellinKernel {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fermiMellinKernel δ) volume := by
  let g : ℝ → ℝ := fun t ↦ t ^ (δ - 1) / (Real.exp t + 1)
  have hIoi : IntegrableOn g (Ioi 0) := by
    refine (Real.GammaIntegral_convergent hδ).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.div ?_ ?_ fun t _ ↦ by positivity
      · exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.ne'
      · exact (Real.continuous_exp.add continuous_const).continuousOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hpos : 0 ≤ g t := div_nonneg (Real.rpow_nonneg ht.le _) (by positivity)
      rw [Real.norm_of_nonneg hpos]
      dsimp only [g]
      rw [div_eq_mul_inv, mul_comm (Real.exp (-t)), Real.exp_neg]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos t) (by linarith))
        (Real.rpow_nonneg ht.le _)
  have hreal : Integrable (fun u : ℝ ↦ Real.exp (δ * u) / (Real.exp (Real.exp u) + 1)) volume := by
    rw [← integrableOn_univ]
    have himg : IntegrableOn (fun u : ℝ ↦ |Real.exp u| • g (Real.exp u)) univ volume := by
      have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul (f := Real.exp)
        (f' := Real.exp) (g := g) MeasurableSet.univ
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn).mp
      rw [Set.image_univ, Real.range_exp] at h1
      exact h1 hIoi
    refine himg.congr_fun (fun u _ ↦ ?_) MeasurableSet.univ
    dsimp only [g]
    rw [abs_of_pos (Real.exp_pos u), smul_eq_mul, ← mul_div_assoc,
      ← Real.exp_mul, ← Real.exp_add]
    congr 2
    ring
  exact Complex.ofRealCLM.integrable_comp hreal

/-- Explicit Fourier transform of `fermiMellinKernel δ` for $\delta > 0$:
$$\mathcal{F}(K_\delta)(\xi) = \Gamma(\delta - 2\pi i\xi)\,\eta(\delta - 2\pi i\xi).$$ -/
theorem fourier_fermiMellinKernel {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    𝓕 (fermiMellinKernel δ) ξ =
      Complex.Gamma ((δ : ℂ) - 2 * Real.pi * ξ * Complex.I) *
        dirichletEta ((δ : ℂ) - 2 * Real.pi * ξ * Complex.I) := by
  set s : ℂ := (δ : ℂ) - 2 * Real.pi * ξ * Complex.I
  have hs : 0 < s.re := by simp [s, hδ]
  rw [Real.fourier_eq']
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
    (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) / (Complex.exp (t : ℂ) + 1))
  rw [Set.image_univ, Real.range_exp, setIntegral_univ] at hchg
  rw [← integral_Ioi_cpow_sub_one_div_exp_add_one_one hs, hchg]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have hexp_ne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul, smul_eq_mul, fermiMellinKernel_def]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_exp, Complex.ofReal_one]
  rw [← mul_div_assoc, ← mul_div_assoc]
  congr 1
  rw [← Complex.ofReal_exp (x := u), Complex.cpow_def_of_ne_zero hexp_ne,
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp,
    Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [s]
  push_cast
  ring

/-- For every $\delta > 0$, the Fourier transform $\mathcal{F}(K_\delta)$ is $C^\infty$ on
$\mathbb{R}$. -/
theorem contDiff_fourier_fermiMellinKernel {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ ∞ (𝓕 (fermiMellinKernel δ)) := by
  have heq : 𝓕 (fermiMellinKernel δ) =
      fun ξ : ℝ ↦ Complex.Gamma ((δ : ℂ) - 2 * Real.pi * (ξ : ℂ) * Complex.I) *
        dirichletEta ((δ : ℂ) - 2 * Real.pi * (ξ : ℂ) * Complex.I) :=
    funext (fourier_fermiMellinKernel hδ)
  rw [heq]
  let γ : ℝ → ℂ := fun ξ ↦ (δ : ℂ) - 2 * Real.pi * (ξ : ℂ) * Complex.I
  have hγ : ContDiff ℝ ∞ γ := by
    refine contDiff_const.sub ?_
    exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const)
  have hη : ContDiff ℝ ∞ dirichletEta :=
    (differentiable_dirichletEta.contDiff (n := ∞)).restrict_scalars ℝ
  have hΓ_on : ContDiffOn ℝ ∞ Complex.Gamma {z : ℂ | 0 < z.re} := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hdiff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
      intro z hz
      refine (Complex.differentiableAt_Gamma z fun m hm ↦ ?_).differentiableWithinAt
      have hre : z.re = -(m : ℝ) := by simpa using congr_arg Complex.re hm
      have hz' : 0 < z.re := hz
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ((hdiff.analyticOnNhd hopen).contDiffOn hopen.uniqueDiffOn).restrict_scalars ℝ
  have hΓ_comp : ContDiff ℝ ∞ (fun ξ : ℝ ↦ Complex.Gamma (γ ξ)) :=
    hΓ_on.comp_contDiff hγ fun ξ ↦ by simp [γ, hδ]
  exact hΓ_comp.mul (hη.comp hγ)

end Papers.arxiv_2604_15396
