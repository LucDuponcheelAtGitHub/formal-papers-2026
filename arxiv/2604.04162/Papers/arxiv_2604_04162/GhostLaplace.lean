module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Fontinha, Jorge Buescu, Jaouen
   Ramalho, "Laplace measure transitions and ghosts for meromorphic functions",
   arXiv:2604.04162, https://arxiv.org/abs/2604.04162. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04162.GhostKernel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bilateral Laplace Representations for `ghostEntire`

This module defines the left and right determining functions `ghostLeftFn` and `ghostRightFn`
from Theorem `thm:ghost` (Section 6, L1066–1094) of Fontinha–Buescu–Ramalho (`arXiv:2604.04162`)
and proves via Fubini's theorem that they form an absolutely continuous Laplace pair for
`ghostEntire` over $\mathbb{C}$ with separatrix $\mathrm{Re}\,s = 0$:
- `ghostRightFn` and `ghostLeftFn`: supported on $[0, \infty)$ and $(-\infty, 0)$, with
  everywhere difference `ghostRightFn t - ghostLeftFn t = ghostKernel t`,
- `locallyIntegrable_ghostRightFn` and `locallyIntegrable_ghostLeftFn`,
- `ghostEntire_hasBilateralLaplace_right`, `ghostEntire_hasBilateralLaplace_left`, and
  `isAbsContLaplacePair_ghostEntire`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- `Revised_Laplace_ghosts.tex`:
  - Theorem 6.4 (L1066–1094): `ghostRightFn`, `ghostLeftFn`,
    `ghostRightFn_sub_ghostLeftFn`, `locallyIntegrable_ghostRightFn`,
    `locallyIntegrable_ghostLeftFn`, `ghostEntire_hasBilateralLaplace_right`,
    `ghostEntire_hasBilateralLaplace_left`, `isAbsContLaplacePair_ghostEntire`.
-/

public section

namespace Papers.arxiv_2604_04162

open Filter MeasureTheory Set
open scoped Topology

private lemma complex_mul_ofReal_re (w : ℂ) (t : ℝ) : (w * (t : ℂ)).re = w.re * t := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma neg_pi_div_two_mul_le {M : ℝ} (hM : 0 < M) :
    -Real.pi / (2 * M) ≤ Real.pi / (2 * M) := by
  have hp : 0 ≤ Real.pi / (2 * M) := div_nonneg Real.pi_pos.le (by positivity)
  rw [neg_div]; linarith

/-! ### Left and Right Determining Functions and Bilateral Laplace Representations -/

/-- The right determining function $f_r(t) = f(t) H(t)$ (`thm:ghost`, L1087). -/
noncomputable def ghostRightFn (t : ℝ) : ℂ :=
  if 0 ≤ t then ghostKernel t else 0

/-- Function-level unfolding of `ghostRightFn`. -/
theorem ghostRightFn_def : ghostRightFn = fun t : ℝ ↦ if 0 ≤ t then ghostKernel t else 0 := by
  unfold ghostRightFn; rfl

/-- Pointwise unfolding of `ghostRightFn`. -/
@[simp, grind =]
theorem ghostRightFn_apply (t : ℝ) : ghostRightFn t = if 0 ≤ t then ghostKernel t else 0 := by
  unfold ghostRightFn; rfl

/-- Value of `ghostRightFn` on `[0, ∞)`. -/
theorem ghostRightFn_of_nonneg {t : ℝ} (ht : 0 ≤ t) : ghostRightFn t = ghostKernel t := by
  rw [ghostRightFn_apply, ite_eq_left_iff]
  intro h; exact absurd ht h

/-- Value of `ghostRightFn` on `(-∞, 0)`. -/
theorem ghostRightFn_of_neg {t : ℝ} (ht : t < 0) : ghostRightFn t = 0 := by
  rw [ghostRightFn_apply, ite_eq_right_iff]
  intro h; exact absurd h (not_le.2 ht)

/-- The left determining function $f_l(t) = f(t) (H(t) - 1)$ (`thm:ghost`, L1091). -/
noncomputable def ghostLeftFn (t : ℝ) : ℂ :=
  if t < 0 then -ghostKernel t else 0

/-- Function-level unfolding of `ghostLeftFn`. -/
theorem ghostLeftFn_def : ghostLeftFn = fun t : ℝ ↦ if t < 0 then -ghostKernel t else 0 := by
  unfold ghostLeftFn; rfl

/-- Pointwise unfolding of `ghostLeftFn`. -/
@[simp, grind =]
theorem ghostLeftFn_apply (t : ℝ) : ghostLeftFn t = if t < 0 then -ghostKernel t else 0 := by
  unfold ghostLeftFn; rfl

/-- Value of `ghostLeftFn` on `(-∞, 0)`. -/
theorem ghostLeftFn_of_neg {t : ℝ} (ht : t < 0) : ghostLeftFn t = -ghostKernel t := by
  rw [ghostLeftFn_apply, ite_eq_left_iff]
  intro h; exact absurd ht h

/-- Value of `ghostLeftFn` on `[0, ∞)`. -/
theorem ghostLeftFn_of_nonneg {t : ℝ} (ht : 0 ≤ t) : ghostLeftFn t = 0 := by
  rw [ghostLeftFn_apply, ite_eq_right_iff]
  intro h; exact absurd h (not_lt.2 ht)

/-- Everywhere difference identity $f_r(t) - f_l(t) = f(t)$ (`thm:ghost`, L1095). -/
theorem ghostRightFn_sub_ghostLeftFn (t : ℝ) : ghostRightFn t - ghostLeftFn t = ghostKernel t := by
  by_cases ht : 0 ≤ t
  · rw [ghostRightFn_of_nonneg ht, ghostLeftFn_of_nonneg ht, sub_zero]
  · have hlt : t < 0 := lt_of_not_ge ht
    rw [ghostRightFn_of_neg hlt, ghostLeftFn_of_neg hlt, zero_sub, neg_neg]

private lemma locallyIntegrable_ite_of_continuous {g : ℝ → ℂ} (hg : Continuous g)
    (p : ℝ → Prop) [DecidablePred p] (hp : MeasurableSet {t : ℝ | p t}) :
    LocallyIntegrable (fun t : ℝ ↦ if p t then g t else 0) volume := by
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ if p t then g t else 0) (volume.restrict K) :=
    (hg.stronglyMeasurable.ite hp stronglyMeasurable_const).aestronglyMeasurable
  obtain ⟨C, hC⟩ := hK.bddAbove_image hg.norm.continuousOn
  have hbd : ∀ t ∈ K, ‖if p t then g t else 0‖ ≤ max C 0 := fun t ht ↦ by
    split_ifs
    · exact (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _
  exact (integrableOn_const (C := max C 0) hK.measure_lt_top.ne).mono' hmeas
    ((ae_restrict_mem hK.measurableSet).mono hbd)

/-- `ghostRightFn` is locally integrable on `ℝ`. -/
theorem locallyIntegrable_ghostRightFn : LocallyIntegrable ghostRightFn volume := by
  rw [ghostRightFn_def]
  exact locallyIntegrable_ite_of_continuous continuous_ghostKernel (fun t ↦ 0 ≤ t)
    measurableSet_Ici

/-- `ghostLeftFn` is locally integrable on `ℝ`. -/
theorem locallyIntegrable_ghostLeftFn : LocallyIntegrable ghostLeftFn volume := by
  rw [ghostLeftFn_def]
  exact locallyIntegrable_ite_of_continuous continuous_ghostKernel.neg (fun t ↦ t < 0)
    measurableSet_Iio

private lemma integrable_cexp_mul_ghostRightFn {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * ghostRightFn t) volume := by
  obtain ⟨C, hC, hbd⟩ := norm_ghostKernel_le (half_pos hs)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-s * t) * ghostRightFn t) volume :=
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).stronglyMeasurable.mul
      (continuous_ghostKernel.stronglyMeasurable.ite measurableSet_Ici
        stronglyMeasurable_const)).aestronglyMeasurable
  have hint_pos : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * ghostRightFn t) (Ici 0) := by
    have hIoi : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(s.re / 2) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(s.re / 2) < 0) 0).const_mul C
    have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(s.re / 2) * t)) (Ici 0) :=
      hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 0 ≤ t)
    rw [ghostRightFn_of_nonneg ht, norm_mul, Complex.norm_exp, complex_mul_ofReal_re]
    have hkt := hbd t
    rw [abs_of_nonneg ht] at hkt
    calc
      Real.exp ((-s).re * t) * ‖ghostKernel t‖
        ≤ Real.exp (-s.re * t) * (C * Real.exp (s.re / 2 * t)) := by
          simpa using mul_le_mul_of_nonneg_left hkt (Real.exp_pos _).le
      _ = C * Real.exp (-(s.re / 2) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hint_neg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * ghostRightFn t) (Iio 0) := by
    have hzero : IntegrableOn (fun _ : ℝ ↦ (0 : ℂ)) (Iio 0) := integrableOn_zero
    refine hzero.congr_fun (fun t (ht : t < 0) ↦ ?_) measurableSet_Iio
    rw [ghostRightFn_of_neg ht, mul_zero]
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ))]
  exact hint_neg.union hint_pos

private lemma integrable_cexp_mul_ghostLeftFn {s : ℂ} (hs : s.re < 0) :
    Integrable (fun t : ℝ ↦ Complex.exp (-s * t) * ghostLeftFn t) volume := by
  have hpos : 0 < (-s.re) / 2 := by linarith
  obtain ⟨C, hC, hbd⟩ := norm_ghostKernel_le hpos
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-s * t) * ghostLeftFn t) volume :=
    ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-s * t)).stronglyMeasurable.mul
      (continuous_ghostKernel.neg.stronglyMeasurable.ite measurableSet_Iio
        stronglyMeasurable_const)).aestronglyMeasurable
  have hint_neg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * ghostLeftFn t) (Iic 0) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp ((-s.re / 2) * t)) (Iic 0) :=
      (integrableOn_exp_mul_Iic hpos 0).const_mul C
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t (ht : t ≤ 0)
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [ghostLeftFn_of_nonneg le_rfl, mul_zero, norm_zero]
      positivity
    · rw [ghostLeftFn_of_neg hlt, norm_mul, norm_neg, Complex.norm_exp, complex_mul_ofReal_re]
      have hkt := hbd t
      rw [abs_of_neg hlt] at hkt
      calc
        Real.exp ((-s).re * t) * ‖ghostKernel t‖
          ≤ Real.exp (-s.re * t) * (C * Real.exp (-s.re / 2 * -t)) := by
            simpa using mul_le_mul_of_nonneg_left hkt (Real.exp_pos _).le
        _ = C * Real.exp ((-s.re / 2) * t) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hint_pos : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * ghostLeftFn t) (Ioi 0) := by
    have hzero : IntegrableOn (fun _ : ℝ ↦ (0 : ℂ)) (Ioi 0) := integrableOn_zero
    refine hzero.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    rw [ghostLeftFn_of_nonneg ht.le, mul_zero]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hint_neg.union hint_pos

private lemma inv_eq_integral_cexp_Ioi {w : ℂ} (hw : 0 < w.re) :
    w⁻¹ = ∫ t in Ioi (0 : ℝ), Complex.exp (-w * t) := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -w⁻¹ * Complex.exp (-w * x)) (Complex.exp (-w * t)) t := fun t _ ↦ by
    have hexp := (((hasDerivAt_id t).ofReal_comp.const_mul (-w)).cexp).const_mul (-w⁻¹)
    convert hexp using 1
    · ext x; simp
    · simp only [id_eq, Complex.ofReal_one, mul_one]; field_simp [hw_ne]
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * t)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hw) 0).mono'
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-w * t)).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Complex.norm_exp, complex_mul_ofReal_re, Complex.neg_re]
  have htend : Tendsto (fun t : ℝ ↦ -w⁻¹ * Complex.exp (-w * t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ ↦ ‖w⁻¹‖ * Real.exp (-w.re * t)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-w.re * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hw))
      simpa using h0.const_mul ‖w⁻¹‖
    refine h1.congr fun t ↦ ?_
    rw [norm_mul, norm_neg, Complex.norm_exp, complex_mul_ofReal_re, Complex.neg_re]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_sub, neg_neg] at hftc
  exact hftc.symm

private lemma inv_eq_neg_integral_cexp_Iic {w : ℂ} (hw : w.re < 0) :
    w⁻¹ = -∫ t in Iic (0 : ℝ), Complex.exp (-w * t) := by
  have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw
  have hderiv : ∀ t ∈ Iic (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ -w⁻¹ * Complex.exp (-w * x)) (Complex.exp (-w * t)) t := fun t _ ↦ by
    have hexp := (((hasDerivAt_id t).ofReal_comp.const_mul (-w)).cexp).const_mul (-w⁻¹)
    convert hexp using 1
    · ext x; simp
    · simp only [id_eq, Complex.ofReal_one, mul_one]; field_simp [hw_ne]
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-w * t)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (neg_pos.2 hw) 0).mono'
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-w * t)).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Complex.norm_exp, complex_mul_ofReal_re, Complex.neg_re]
  have htend : Tendsto (fun t : ℝ ↦ -w⁻¹ * Complex.exp (-w * t)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ ↦ ‖w⁻¹‖ * Real.exp (-w.re * t)) atBot (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ Real.exp (-w.re * t)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atBot (neg_pos.2 hw))
      simpa using h0.const_mul ‖w⁻¹‖
    refine h1.congr fun t ↦ ?_
    rw [norm_mul, norm_neg, Complex.norm_exp, complex_mul_ofReal_re, Complex.neg_re]
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_zero] at hftc
  rw [hftc, neg_neg]

private lemma ghostBot_laplace_fubini {M : ℝ} (hM : 0 < M) {s : ℂ} {S : Set ℝ}
    (hS : MeasurableSet S) (c : ℂ) {α : ℝ} (hα : IntegrableOn (fun t : ℝ ↦ Real.exp (α * t)) S)
    (hinv : ∀ σ ∈ Icc (-Real.pi / (2 * M)) (Real.pi / (2 * M)),
      (s - ghostBottomPoint M σ)⁻¹ =
        c * ∫ t in S, Complex.exp (-(s - ghostBottomPoint M σ) * t))
    (hre_le : ∀ σ ∈ Icc (-Real.pi / (2 * M)) (Real.pi / (2 * M)), ∀ t ∈ S,
      (-(s - ghostBottomPoint M σ) * (t : ℂ)).re ≤ α * t) :
    (∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
      ghostExp (ghostBottomPoint M σ) / (s - ghostBottomPoint M σ)) =
      c * ∫ t in S, Complex.exp (-s * t) *
        ∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
          ghostExp (ghostBottomPoint M σ) * Complex.exp (ghostBottomPoint M σ * t) ∧
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) *
      ∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
        ghostExp (ghostBottomPoint M σ) * Complex.exp (ghostBottomPoint M σ * t)) S := by
  let a : ℝ := -Real.pi / (2 * M)
  let b : ℝ := Real.pi / (2 * M)
  have hab : a ≤ b := neg_pi_div_two_mul_le hM
  have hpt : (∫ σ in a..b, ghostExp (ghostBottomPoint M σ) / (s - ghostBottomPoint M σ)) =
      c * ∫ σ in a..b, ∫ t in S, ghostExp (ghostBottomPoint M σ) *
        (Complex.exp (-s * t) * Complex.exp (ghostBottomPoint M σ * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [uIcc_of_le hab] at hσ
    rw [div_eq_mul_inv, hinv σ hσ, mul_left_comm, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun hS fun t _ ↦ ?_
    rw [← Complex.exp_add]
    congr 2; ring
  have hint_prod : Integrable (Function.uncurry fun σ t : ℝ ↦
      ghostExp (ghostBottomPoint M σ) *
        (Complex.exp (-s * t) * Complex.exp (ghostBottomPoint M σ * t)))
      ((volume.restrict (uIoc a b)).prod (volume.restrict S)) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦
        ghostExp (ghostBottomPoint M p.1) *
          (Complex.exp (-s * p.2) * Complex.exp (ghostBottomPoint M p.1 * p.2))) :=
      (ghostExp_continuous.comp ((continuous_ghostBottomPoint M).comp continuous_fst)).mul
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Complex.exp (-s * p.2)).mul
          (((continuous_ghostBottomPoint M).comp continuous_fst).mul
            (Complex.continuous_ofReal.comp continuous_snd)).cexp)
    have hdom_σ : ContinuousOn (fun σ : ℝ ↦ ‖ghostExp (ghostBottomPoint M σ)‖) (Icc a b) :=
      (ghostExp_continuous.comp (continuous_ghostBottomPoint M)).norm.continuousOn
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image hdom_σ
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ (max B₀ 0) * Real.exp (α * p.2))
        ((volume.restrict (uIoc a b)).prod (volume.restrict S)) :=
      (integrableOn_const (C := max B₀ 0)
        (measure_Ioc_lt_top (a := min a b) (b := max a b)).ne).integrable.mul_prod
        hα.integrable
    refine hprod_int.mono' hc.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod hS)] with ⟨σ, t⟩ ⟨hσ, ht⟩
    have hσIcc : σ ∈ Icc a b := by rw [uIoc_of_le hab] at hσ; exact Ioc_subset_Icc_self hσ
    have hB : ‖ghostExp (ghostBottomPoint M σ)‖ ≤ max B₀ 0 :=
      (hB₀ ⟨σ, hσIcc, rfl⟩).trans (le_max_left _ _)
    rw [Function.uncurry_apply_pair, norm_mul, ← Complex.exp_add, Complex.norm_exp,
      show (-s * (t : ℂ) + ghostBottomPoint M σ * (t : ℂ)) =
        -(s - ghostBottomPoint M σ) * (t : ℂ) by ring]
    exact mul_le_mul hB (Real.exp_le_exp.2 (hre_le σ hσIcc t ht))
      (Real.exp_pos _).le (le_max_right _ _)
  refine ⟨?_, ?_⟩
  · rw [hpt, intervalIntegral_integral_swap hint_prod]
    congr 1
    refine setIntegral_congr_fun hS fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    ring
  · refine hint_prod.integral_prod_right.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [uIoc_of_le hab, ← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    dsimp [Function.uncurry]; ring

private lemma ghostBranch_laplace_fubini {M : ℝ} (_hM : 0 < M) (curve deriv : ℝ → ℂ)
    (hcur_cont : ∀ τ ∈ Ici M, ContinuousAt curve τ)
    (hder_cont : ∀ τ ∈ Ici M, ContinuousAt deriv τ)
    (hnorm_int : IntegrableOn (fun τ : ℝ ↦ ‖deriv τ * ghostExp (curve τ)‖) (Ioi M))
    {s : ℂ} {S : Set ℝ} (hS : MeasurableSet S) (c : ℂ)
    {α : ℝ} (hα : IntegrableOn (fun t : ℝ ↦ Real.exp (α * t)) S)
    (hinv : ∀ τ : ℝ, M < τ →
      (s - curve τ)⁻¹ = c * ∫ t in S, Complex.exp (-(s - curve τ) * t))
    (hre_le : ∀ τ : ℝ, M < τ → ∀ t ∈ S, (-(s - curve τ) * (t : ℂ)).re ≤ α * t) :
    (∫ τ in Ioi M, deriv τ * (ghostExp (curve τ) / (s - curve τ))) =
      c * ∫ t in S, Complex.exp (-s * t) *
        ∫ τ in Ioi M, deriv τ * (ghostExp (curve τ) * Complex.exp (curve τ * t)) ∧
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) *
      ∫ τ in Ioi M, deriv τ * (ghostExp (curve τ) * Complex.exp (curve τ * t))) S := by
  have hpt : (∫ τ in Ioi M, deriv τ * (ghostExp (curve τ) / (s - curve τ))) =
      c * ∫ τ in Ioi M, ∫ t in S, (deriv τ * ghostExp (curve τ)) *
        (Complex.exp (-s * t) * Complex.exp (curve τ * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ (hτ : M < τ) ↦ ?_
    rw [div_eq_mul_inv, hinv τ hτ]
    have hpull : c * ∫ t in S, (deriv τ * ghostExp (curve τ)) *
        (Complex.exp (-s * t) * Complex.exp (curve τ * t)) =
        deriv τ * (ghostExp (curve τ) *
          (c * ∫ t in S, Complex.exp (-(s - curve τ) * t))) := by
      rw [← integral_const_mul]
      have h2 : deriv τ * (ghostExp (curve τ) *
          (c * ∫ t in S, Complex.exp (-(s - curve τ) * t))) =
          (c * (deriv τ * ghostExp (curve τ))) *
            ∫ t in S, Complex.exp (-(s - curve τ) * t) := by ring
      rw [h2, ← integral_const_mul]
      refine setIntegral_congr_fun hS fun t _ ↦ ?_
      rw [← Complex.exp_add,
        show (-s * (t : ℂ) + curve τ * (t : ℂ)) = -(s - curve τ) * (t : ℂ) by ring]
      ring
    exact hpull.symm
  have hint_prod : Integrable (Function.uncurry fun τ t : ℝ ↦
      (deriv τ * ghostExp (curve τ)) * (Complex.exp (-s * t) * Complex.exp (curve τ * t)))
      ((volume.restrict (Ioi M)).prod (volume.restrict S)) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦
        (deriv p.1 * ghostExp (curve p.1)) *
          (Complex.exp (-s * p.2) * Complex.exp (curve p.1 * p.2))) (Ioi M ×ˢ S) :=
      fun ⟨τ, t⟩ ⟨hτ, _⟩ ↦ by
        have hca := hcur_cont τ hτ.le
        have hf1 : ContinuousAt (fun p : ℝ × ℝ ↦ deriv p.1) (τ, t) :=
          (hder_cont τ hτ.le).comp (f := Prod.fst) continuousAt_fst
        have hf2 : ContinuousAt (fun p : ℝ × ℝ ↦ ghostExp (curve p.1)) (τ, t) :=
          ghostExp_continuous.continuousAt.comp (hca.comp (f := Prod.fst) continuousAt_fst)
        have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ deriv p.1 * ghostExp (curve p.1)) (τ, t) :=
          hf1.mul hf2
        have h2 : ContinuousAt
            (fun p : ℝ × ℝ ↦ Complex.exp (-s * p.2) * Complex.exp (curve p.1 * p.2)) (τ, t) :=
          ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-s * x)).continuousAt.comp
            (f := Prod.snd) continuousAt_snd).mul
            (((hca.comp (f := Prod.fst) continuousAt_fst).mul
              (Complex.continuous_ofReal.continuousAt.comp
                (f := Prod.snd) continuousAt_snd)).cexp)
        exact (h1.mul h2).continuousWithinAt
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        ‖deriv p.1 * ghostExp (curve p.1)‖ * Real.exp (α * p.2))
        ((volume.restrict (Ioi M)).prod (volume.restrict S)) :=
      hnorm_int.integrable.mul_prod hα.integrable
    rw [Measure.prod_restrict] at hprod_int ⊢
    refine hprod_int.mono' (hc.aestronglyMeasurable (measurableSet_Ioi.prod hS)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod hS)] with ⟨τ, t⟩ ⟨hτ, ht⟩
    rw [Function.uncurry_apply_pair, norm_mul, ← Complex.exp_add, Complex.norm_exp,
      show (-s * (t : ℂ) + curve τ * (t : ℂ)) = -(s - curve τ) * (t : ℂ) by ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hre_le τ hτ t ht)) (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [hpt, integral_integral_swap hint_prod]
    congr 1
    refine setIntegral_congr_fun hS fun t _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    ring
  · refine hint_prod.integral_prod_right.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    dsimp [Function.uncurry]; ring

private lemma ghostEntire_eq_integral_right {s : ℂ} (hs : 0 < s.re) :
    ghostEntire s = ∫ t : ℝ, Complex.exp (-s * t) * ghostRightFn t := by
  let M : ℝ := max 1 (Real.pi / s.re + 1)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_re : Real.pi / (2 * M) < s.re / 2 := by
    have h1 : Real.pi / s.re < M := by
      have : Real.pi / s.re + 1 ≤ M := le_max_right _ _
      linarith
    have h2 : Real.pi < M * s.re := (div_lt_iff₀ hs).1 h1
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have hs_not : s ∉ closure (ghostRegion M) := by
    rw [closure_ghostRegion_eq hM]
    rintro ⟨h1, h2⟩
    have hre : Real.pi / (2 * s.im) ≤ Real.pi / (2 * M) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    linarith [le_abs_self s.re]
  rw [ghostEntire_eq_ghostCauchyCCW_of_notMem_closure hM hs_not, ghostCauchyCCW_def,
    ghostContourIntegralCCW_def, ghostRawContourCCW_def]
  have hα := integrableOn_exp_mul_Ioi (by linarith : -(s.re / 2) < 0) 0
  have hre_bd : ∀ ζ : ℂ, |ζ.re| ≤ Real.pi / (2 * M) → 0 < (s - ζ).re := fun ζ hζ ↦ by
    rw [Complex.sub_re]; linarith [(abs_le.1 hζ).2]
  have hre_t : ∀ ζ : ℂ, |ζ.re| ≤ Real.pi / (2 * M) → ∀ t ∈ Ioi (0 : ℝ),
      (-(s - ζ) * (t : ℂ)).re ≤ -(s.re / 2) * t := fun ζ hζ t (ht : 0 < t) ↦ by
    rw [complex_mul_ofReal_re, Complex.neg_re, Complex.sub_re]
    nlinarith [(abs_le.1 hζ).2]
  have ⟨hbot_swap, hint_bot⟩ := ghostBot_laplace_fubini hM measurableSet_Ioi 1 hα
    (fun σ hσ ↦ by
      rw [one_mul, neg_div] at *
      exact inv_eq_integral_cexp_Ioi (hre_bd _ (by rw [ghostBottomPoint_re]; exact abs_le.2 hσ)))
    (fun σ hσ t ht ↦ hre_t _ (by
      rw [neg_div] at hσ; rw [ghostBottomPoint_re]; exact abs_le.2 hσ) t ht)
  have ⟨hR_swap, hint_R⟩ := ghostBranch_laplace_fubini hM ghostRightCurve ghostRightDeriv
    (fun τ hτ ↦ (hasDerivAt_ghostRightCurve (hM.trans_le hτ).ne').continuousAt)
    (fun τ hτ ↦ continuousAt_ghostRightDeriv (hM.trans_le hτ).ne')
    (integrableOn_ghostRight_norm hM) measurableSet_Ioi 1 hα
    (fun τ hτ ↦ by
      rw [one_mul]
      exact inv_eq_integral_cexp_Ioi (hre_bd _ (ghostRightCurve_re_abs_le hM hτ.le)))
    (fun τ hτ ↦ hre_t _ (ghostRightCurve_re_abs_le hM hτ.le))
  have ⟨hL_swap, hint_L⟩ := ghostBranch_laplace_fubini hM ghostLeftCurve ghostLeftDeriv
    (fun τ hτ ↦ (hasDerivAt_ghostLeftCurve (hM.trans_le hτ).ne').continuousAt)
    (fun τ hτ ↦ continuousAt_ghostLeftDeriv (hM.trans_le hτ).ne')
    (integrableOn_ghostLeft_norm hM) measurableSet_Ioi 1 hα
    (fun τ hτ ↦ by
      rw [one_mul]
      exact inv_eq_integral_cexp_Ioi (hre_bd _ (ghostLeftCurve_re_abs_le hM hτ.le)))
    (fun τ hτ ↦ hre_t _ (ghostLeftCurve_re_abs_le hM hτ.le))
  have hsum12 := (integral_add hint_bot hint_R).symm
  have hsub123 := (integral_sub (hint_bot.add hint_R) hint_L).symm
  dsimp only [Pi.add_apply, Pi.sub_apply] at hsub123
  rw [hbot_swap, hR_swap, hL_swap, one_mul, one_mul, one_mul, hsum12, hsub123,
    ← integral_const_mul]
  have hIoi :
      (∫ t in Ioi (0 : ℝ), (2 * Real.pi * Complex.I)⁻¹ *
        ((Complex.exp (-s * t) * ∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
            ghostExp (ghostBottomPoint M σ) * Complex.exp (ghostBottomPoint M σ * t)) +
          (Complex.exp (-s * t) * ∫ τ in Ioi M,
            ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) *
              Complex.exp (ghostRightCurve τ * t))) -
          (Complex.exp (-s * t) * ∫ τ in Ioi M,
            ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) *
              Complex.exp (ghostLeftCurve τ * t))))) =
        ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * ghostRightFn t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [ghostRightFn_of_nonneg ht.le, ghostKernel_eq_ghostDiff hM, ghostDiff_apply,
      ghostContourIntegralCCW_def, ghostRawContourCCW_def]
    ring
  rw [hIoi]
  have hint_full := integrable_cexp_mul_ghostRightFn hs
  have hsplit : ∫ t : ℝ, Complex.exp (-s * t) * ghostRightFn t =
      (∫ t in Iic (0 : ℝ), Complex.exp (-s * t) * ghostRightFn t) +
        ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * ghostRightFn t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_full.integrableOn hint_full.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hzero_Iic : ∫ t in Iic (0 : ℝ), Complex.exp (-s * t) * ghostRightFn t = 0 := by
    rw [integral_Iic_eq_integral_Iio]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t < 0) ↦ ?_
    rw [ghostRightFn_of_neg ht, mul_zero]
  rw [hsplit, hzero_Iic, zero_add]

private lemma ghostEntire_eq_integral_left {s : ℂ} (hs : s.re < 0) :
    ghostEntire s = ∫ t : ℝ, Complex.exp (-s * t) * ghostLeftFn t := by
  let M : ℝ := max 1 (Real.pi / (-s.re) + 1)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_re : Real.pi / (2 * M) < (-s.re) / 2 := by
    have h1 : Real.pi / (-s.re) < M := by
      have : Real.pi / (-s.re) + 1 ≤ M := le_max_right _ _
      linarith
    have h2 : Real.pi < M * (-s.re) := (div_lt_iff₀ (neg_pos.2 hs)).1 h1
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have hs_not : s ∉ closure (ghostRegion M) := by
    rw [closure_ghostRegion_eq hM]
    rintro ⟨h1, h2⟩
    have hre : Real.pi / (2 * s.im) ≤ Real.pi / (2 * M) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    linarith [neg_le_abs s.re]
  rw [ghostEntire_eq_ghostCauchyCCW_of_notMem_closure hM hs_not, ghostCauchyCCW_def,
    ghostContourIntegralCCW_def, ghostRawContourCCW_def]
  have hα := integrableOn_exp_mul_Iic (by linarith : 0 < -s.re / 2) 0
  have hre_bd : ∀ ζ : ℂ, |ζ.re| ≤ Real.pi / (2 * M) → (s - ζ).re < 0 := fun ζ hζ ↦ by
    rw [Complex.sub_re]; linarith [(abs_le.1 hζ).1]
  have hre_t : ∀ ζ : ℂ, |ζ.re| ≤ Real.pi / (2 * M) → ∀ t ∈ Iic (0 : ℝ),
      (-(s - ζ) * (t : ℂ)).re ≤ (-s.re / 2) * t := fun ζ hζ t (ht : t ≤ 0) ↦ by
    rw [complex_mul_ofReal_re, Complex.neg_re, Complex.sub_re]
    nlinarith [(abs_le.1 hζ).1]
  have ⟨hbot_swap, hint_bot⟩ := ghostBot_laplace_fubini hM measurableSet_Iic (-1) hα
    (fun σ hσ ↦ by
      rw [neg_one_mul]; rw [neg_div] at hσ
      exact inv_eq_neg_integral_cexp_Iic
        (hre_bd _ (by rw [ghostBottomPoint_re]; exact abs_le.2 hσ)))
    (fun σ hσ t ht ↦ hre_t _ (by
      rw [neg_div] at hσ; rw [ghostBottomPoint_re]; exact abs_le.2 hσ) t ht)
  have ⟨hR_swap, hint_R⟩ := ghostBranch_laplace_fubini hM ghostRightCurve ghostRightDeriv
    (fun τ hτ ↦ (hasDerivAt_ghostRightCurve (hM.trans_le hτ).ne').continuousAt)
    (fun τ hτ ↦ continuousAt_ghostRightDeriv (hM.trans_le hτ).ne')
    (integrableOn_ghostRight_norm hM) measurableSet_Iic (-1) hα
    (fun τ hτ ↦ by
      rw [neg_one_mul]
      exact inv_eq_neg_integral_cexp_Iic (hre_bd _ (ghostRightCurve_re_abs_le hM hτ.le)))
    (fun τ hτ ↦ hre_t _ (ghostRightCurve_re_abs_le hM hτ.le))
  have ⟨hL_swap, hint_L⟩ := ghostBranch_laplace_fubini hM ghostLeftCurve ghostLeftDeriv
    (fun τ hτ ↦ (hasDerivAt_ghostLeftCurve (hM.trans_le hτ).ne').continuousAt)
    (fun τ hτ ↦ continuousAt_ghostLeftDeriv (hM.trans_le hτ).ne')
    (integrableOn_ghostLeft_norm hM) measurableSet_Iic (-1) hα
    (fun τ hτ ↦ by
      rw [neg_one_mul]
      exact inv_eq_neg_integral_cexp_Iic (hre_bd _ (ghostLeftCurve_re_abs_le hM hτ.le)))
    (fun τ hτ ↦ hre_t _ (ghostLeftCurve_re_abs_le hM hτ.le))
  have hsum12 := (integral_add hint_bot hint_R).symm
  have hsub123 := (integral_sub hint_L (hint_bot.add hint_R)).symm
  dsimp only [Pi.add_apply, Pi.sub_apply] at hsub123
  rw [hbot_swap, hR_swap, hL_swap, neg_one_mul, neg_one_mul, neg_one_mul, ← neg_add, hsum12,
    sub_neg_eq_add, add_comm (-_), ← sub_eq_add_neg, hsub123, ← integral_const_mul]
  have hIic :
      (∫ t in Iic (0 : ℝ), (2 * Real.pi * Complex.I)⁻¹ *
        ((Complex.exp (-s * t) * ∫ τ in Ioi M,
            ghostLeftDeriv τ * (ghostExp (ghostLeftCurve τ) *
              Complex.exp (ghostLeftCurve τ * t))) -
          ((Complex.exp (-s * t) * ∫ σ in (-Real.pi / (2 * M))..(Real.pi / (2 * M)),
              ghostExp (ghostBottomPoint M σ) * Complex.exp (ghostBottomPoint M σ * t)) +
            (Complex.exp (-s * t) * ∫ τ in Ioi M,
              ghostRightDeriv τ * (ghostExp (ghostRightCurve τ) *
                Complex.exp (ghostRightCurve τ * t)))))) =
        ∫ t in Iic (0 : ℝ), Complex.exp (-s * t) * ghostLeftFn t := by
    rw [integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio]
    refine setIntegral_congr_fun measurableSet_Iio fun t (ht : t < 0) ↦ ?_
    rw [ghostLeftFn_of_neg ht, ghostKernel_eq_ghostDiff hM, ghostDiff_apply,
      ghostContourIntegralCCW_def, ghostRawContourCCW_def]
    ring
  rw [hIic]
  have hint_full := integrable_cexp_mul_ghostLeftFn hs
  have hsplit : ∫ t : ℝ, Complex.exp (-s * t) * ghostLeftFn t =
      (∫ t in Iic (0 : ℝ), Complex.exp (-s * t) * ghostLeftFn t) +
        ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * ghostLeftFn t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint_full.integrableOn hint_full.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hzero_Ioi : ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * ghostLeftFn t = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 < t) ↦ ?_
    rw [ghostLeftFn_of_nonneg ht.le, mul_zero]
  rw [hsplit, hzero_Ioi, add_zero]

/-- On the right half-plane $\mathrm{Re}\,s > 0$, `ghostEntire s` is the bilateral Laplace
transform of `ghostRightFn` (`thm:ghost`, L1087). -/
theorem ghostEntire_hasBilateralLaplace_right {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Complex.exp (-s * t) * ghostRightFn t)
      (atBot ×ˢ atTop) (𝓝 (ghostEntire s)) := by
  rw [ghostEntire_eq_integral_right hs]
  exact (hasBilateralLaplace_absContPrimitive_iff locallyIntegrable_ghostRightFn _ _).1
    (hasBilateralLaplace_absContPrimitive_of_integrable locallyIntegrable_ghostRightFn
      (integrable_cexp_mul_ghostRightFn hs))

/-- On the left half-plane $\mathrm{Re}\,s < 0$, `ghostEntire s` is the bilateral Laplace
transform of `ghostLeftFn` (`thm:ghost`, L1091). -/
theorem ghostEntire_hasBilateralLaplace_left {s : ℂ} (hs : s.re < 0) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ t in p.1..p.2, Complex.exp (-s * t) * ghostLeftFn t)
      (atBot ×ˢ atTop) (𝓝 (ghostEntire s)) := by
  rw [ghostEntire_eq_integral_left hs]
  exact (hasBilateralLaplace_absContPrimitive_iff locallyIntegrable_ghostLeftFn _ _).1
    (hasBilateralLaplace_absContPrimitive_of_integrable locallyIntegrable_ghostLeftFn
      (integrable_cexp_mul_ghostLeftFn hs))

/-- `(ghostLeftFn, ghostRightFn)` is an absolutely continuous Laplace pair for `ghostEntire`
over $\mathbb{C}$ with separatrix $\mathrm{Re}\,s = 0$ (`thm:ghost`). -/
theorem isAbsContLaplacePair_ghostEntire :
    IsAbsContLaplacePair ghostEntire ghostLeftFn ghostRightFn ⊥ 0 ⊤ where
  hac := EReal.bot_lt_coe 0
  hcb := EReal.coe_lt_top 0
  meromorphicOn :=
    (differentiable_ghostEntire.differentiableOn.analyticOnNhd
      (isOpen_verticalStrip ⊥ ⊤)).meromorphicOn
  locInt_left := locallyIntegrable_ghostLeftFn
  locInt_right := locallyIntegrable_ghostRightFn
  rep_left _ hs :=
    ghostEntire_hasBilateralLaplace_left
      (EReal.coe_lt_coe_iff.1 ((mem_verticalStrip_iff _ _ _).1 hs).2)
  rep_right _ hs :=
    ghostEntire_hasBilateralLaplace_right
      (EReal.coe_lt_coe_iff.1 ((mem_verticalStrip_iff _ _ _).1 hs).1)

end Papers.arxiv_2604_04162
