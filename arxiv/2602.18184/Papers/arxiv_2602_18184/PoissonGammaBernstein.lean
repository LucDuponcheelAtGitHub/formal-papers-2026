module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristides V. Doumas, S. Spektor,
   "Kolmogorov-Type Maximal Inequalities for Independent and Dependent Negative Binomial Random
   Variables: Sharp Bounds, Sub-Exponential Refinements, and Applications to Overdispersed Count
   Data", arXiv:2602.18184 (v2), https://arxiv.org/abs/2602.18184. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2602_18184.Defs
public import Papers.arxiv_2602_18184.PoissonGammaMoments

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.SubGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Papers.arxiv_2602_18184.BernsteinErrata
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Sub-Exponential Bernstein Bound for Dependent Poisson-Gamma Mixtures

This module formalizes the sub-exponential mixing tail bounds and the unconditional
sub-exponential Bernstein-type maximal inequality for dependent negative-binomial partial sums
arising from a Poisson-Gamma mixture (`HasPoissonGammaLaw Λ X α β θ P`).

## Main declarations

* `gamma_right_tail_subexp_le`, `gamma_left_tail_subexp_le`: right- and left-tail sub-exponential
  bounds for a `Gamma(α, β)` mixing variable at deviation `lam / (2 * M)`, with right-tail rate
  `E2 = min (lam ^ 2 * β ^ 2 / (32 * M ^ 2 * α)) (lam * β / (4 * M))` and left-tail rate
  `4 * E2`.
* `pmix_gamma_tail_bound_tight`, `pmix_gamma_tail_bound`: two-sided Gamma mixing tail bounds
  under `HasPoissonGammaLaw`.
* `bernstein_poisson_gamma_dep_tight`, `bernstein_poisson_gamma_dep`: unconditional
  sub-exponential Bernstein-type maximal inequalities for the centered partial sums `S_k`,
  showing that the joint bound holds via an integrated Bennett-MGF tilt optimization even though
  the intermediate conditional Jensen step fails individually.

## Source correspondence

* `paper_corrected_final_version.tex` Section 4.2 (`L466–491`, `\label{thm:bernstein_dep}`,
  `\label{eq:bernstein_dep}`, `\label{eq:pmix}`).

## Formalization notes

* The overall inequality `\label{eq:bernstein_dep}` (`bernstein_poisson_gamma_dep`) holds
  unconditionally, even though the intermediate conditional inequality `\label{eq:pcond}` fails
  individually (see `BernsteinErrata.lean`, `not_eq_pcond_universal`) and the mixing tail
  derivation (`L513`) had a quadratic denominator constant of `2` instead of `8` (repaired in
  `pmix_gamma_tail_bound` with `32` instead of `8`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_18184

section MixingTailBounds

/-- Right-tail sub-exponential inequality for `Gamma(α, β)` at deviation `lam / (2 * M)`:
the quadratic variance constant reflects the sharp `subGammaRate` bound. -/
theorem gamma_right_tail_subexp_le {α β M lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hM : 0 < M) (hlam : 0 ≤ lam) :
    (gammaMeasure α β).real {x : ℝ | lam / (2 * M) ≤ x - α / β} ≤
      Real.exp (-min (lam ^ 2 * β ^ 2 / (32 * M ^ 2 * α)) (lam * β / (4 * M))) := by
  let a : ℝ≥0 := ⟨α, hα.le⟩
  let r : ℝ≥0 := ⟨β, hβ.le⟩
  have ha : 0 < a := hα
  have hr : 0 < r := hβ
  have ha_coe : (a : ℝ) = α := rfl
  have hr_coe : (r : ℝ) = β := rfl
  have _ : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hrate : min (lam ^ 2 * β ^ 2 / (32 * M ^ 2 * α)) (lam * β / (4 * M)) ≤
      ((a / r ^ 2 : ℝ≥0) : ℝ) / ((1 / r : ℝ≥0) : ℝ) ^ 2 *
        ProbabilityTheory.subGammaRate
          (((1 / r : ℝ≥0) : ℝ) * (lam / (2 * M)) / ((a / r ^ 2 : ℝ≥0) : ℝ)) := by
    simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_one, ha_coe, hr_coe]
    rw [show (α / β ^ 2) / (1 / β) ^ 2 = α by field_simp [hβ.ne'],
      show (1 / β) * (lam / (2 * M)) / (α / β ^ 2) = lam * β / (2 * M * α) by
        field_simp [hα.ne', hβ.ne', hM.ne']]
    have hsub := mul_le_mul_of_nonneg_left
      (subGammaRate_ge_min_quad_linear (by positivity : 0 ≤ lam * β / (2 * M * α))) hα.le
    have hmin_eq : α * min ((lam * β / (2 * M * α)) ^ 2 / 8) (lam * β / (2 * M * α) / 2) =
        min (lam ^ 2 * β ^ 2 / (32 * M ^ 2 * α)) (lam * β / (4 * M)) := by
      rw [mul_min_of_nonneg _ _ hα.le]
      congr 1 <;> field_simp [hα.ne', hM.ne'] <;> ring
    linarith [hmin_eq]
  exact (ProbabilityTheory.HasSubGammaMGF.measureReal_ge_le_exp_subGammaRate
    (ProbabilityTheory.hasSubGammaMGF_sub_gammaMeasure ha hr)
    (by positivity) (by positivity) (by positivity : 0 ≤ lam / (2 * M))).trans
      (Real.exp_le_exp.mpr (by linarith))

/-- Left-tail sub-Gaussian/sub-exponential inequality for `Gamma(α, β)` at deviation
`lam / (2 * M)` with sharpened exponent `4 * E2`. -/
theorem gamma_left_tail_subexp_le {α β M lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hM : 0 < M) (hlam : 0 ≤ lam) :
    (gammaMeasure α β).real {x : ℝ | lam / (2 * M) ≤ α / β - x} ≤
      Real.exp (-4 * min (lam ^ 2 * β ^ 2 / (32 * M ^ 2 * α)) (lam * β / (4 * M))) := by
  let a : ℝ≥0 := ⟨α, hα.le⟩
  let r : ℝ≥0 := ⟨β, hβ.le⟩
  have ha : 0 < a := hα
  have hr : 0 < r := hβ
  have ha_coe : (a : ℝ) = α := rfl
  have hr_coe : (r : ℝ) = β := rfl
  have _ : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  have hbound := ProbabilityTheory.HasSubGammaMGF.measureReal_ge_le
    (ProbabilityTheory.hasSubGammaMGF_const_sub_gammaMeasure ha hr)
    (t := lam / (2 * M)) (by positivity)
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  simp only [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_zero, ha_coe, hr_coe]
  rw [show -(lam / (2 * M)) ^ 2 / (2 * (α / β ^ 2 + 0 * (lam / (2 * M)))) =
      -(4 * (lam ^ 2 * β ^ 2 / (32 * M ^ 2 * α))) by
    field_simp [hα.ne', hβ.ne', hM.ne']; ring]
  have hmin : min (lam ^ 2 * β ^ 2 / (32 * M ^ 2 * α)) (lam * β / (4 * M)) ≤
      lam ^ 2 * β ^ 2 / (32 * M ^ 2 * α) := min_le_left _ _
  linarith

/-- Asymmetric two-sided sub-exponential tail bound for the Gamma mixing variable `Λ` in a
Poisson-Gamma mixture, combining the right-tail exponent `E2` and the sharpened left-tail
exponent `4 * E2`. -/
theorem pmix_gamma_tail_bound_tight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {Λ : Ω → ℝ} {X : Fin n → Ω → ℕ} {α β : ℝ} {θ : Fin n → ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P)
    {lam : ℝ} (hlam : 0 ≤ lam) (hM : 0 < maxPrefixWeightSum θ) :
    P.real {ω | lam / (2 * maxPrefixWeightSum θ) ≤ |Λ ω - α / β|} ≤
      Real.exp (-min (lam ^ 2 * β ^ 2 / (32 * maxPrefixWeightSum θ ^ 2 * α))
          (lam * β / (4 * maxPrefixWeightSum θ))) +
        Real.exp (-4 * min (lam ^ 2 * β ^ 2 / (32 * maxPrefixWeightSum θ ^ 2 * α))
          (lam * β / (4 * maxPrefixWeightSum θ))) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasPoissonGammaLaw hα hβ hLaw
  have _ : IsProbabilityMeasure (gammaMeasure α β) := isProbabilityMeasure_gammaMeasure hα hβ
  let M : ℝ := maxPrefixWeightSum θ
  have hlamLaw : HasLaw Λ (gammaMeasure α β) P := hasLaw_lam_of_hasPoissonGammaLaw hLaw
  have hR_meas : MeasurableSet {x : ℝ | lam / (2 * M) ≤ x - α / β} :=
    (measurable_id.sub measurable_const) measurableSet_Ici
  have hL_meas : MeasurableSet {x : ℝ | lam / (2 * M) ≤ α / β - x} :=
    (measurable_const.sub measurable_id) measurableSet_Ici
  have hR_eq : P.real {ω | lam / (2 * M) ≤ Λ ω - α / β} =
      (gammaMeasure α β).real {x : ℝ | lam / (2 * M) ≤ x - α / β} :=
    by simpa only [Set.ofPred_mem_eq] using
      hlamLaw.measureReal_eq (p := fun x : ℝ ↦ lam / (2 * M) ≤ x - α / β) hR_meas
  have hL_eq : P.real {ω | lam / (2 * M) ≤ α / β - Λ ω} =
      (gammaMeasure α β).real {x : ℝ | lam / (2 * M) ≤ α / β - x} :=
    by simpa only [Set.ofPred_mem_eq] using
      hlamLaw.measureReal_eq (p := fun x : ℝ ↦ lam / (2 * M) ≤ α / β - x) hL_meas
  have hR := hR_eq ▸ gamma_right_tail_subexp_le hα hβ hM hlam
  have hL := hL_eq ▸ gamma_left_tail_subexp_le hα hβ hM hlam
  have hsub : {ω | lam / (2 * M) ≤ |Λ ω - α / β|} ⊆
      {ω | lam / (2 * M) ≤ Λ ω - α / β} ∪ {ω | lam / (2 * M) ≤ α / β - Λ ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hR hL))

/-- Validated symmetric two-sided sub-exponential tail bound for the Gamma mixing variable `Λ` in
a Poisson-Gamma mixture. -/
theorem pmix_gamma_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {Λ : Ω → ℝ} {X : Fin n → Ω → ℕ} {α β : ℝ} {θ : Fin n → ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P)
    {lam : ℝ} (hlam : 0 ≤ lam) (hM : 0 < maxPrefixWeightSum θ) :
    P.real {ω | lam / (2 * maxPrefixWeightSum θ) ≤ |Λ ω - α / β|} ≤
      2 * Real.exp (-min (lam ^ 2 * β ^ 2 / (32 * maxPrefixWeightSum θ ^ 2 * α))
        (lam * β / (4 * maxPrefixWeightSum θ))) := by
  let M : ℝ := maxPrefixWeightSum θ
  let E2 : ℝ := min (lam ^ 2 * β ^ 2 / (32 * M ^ 2 * α)) (lam * β / (4 * M))
  have hE2_nonneg : 0 ≤ E2 := le_min (by positivity) (by positivity)
  have htight := pmix_gamma_tail_bound_tight hα hβ hLaw hlam hM
  have hexp_le : Real.exp (-4 * E2) ≤ Real.exp (-E2) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith [htight, hexp_le]

end MixingTailBounds

section AnalyticHelpers

private lemma neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu34 : u ≤ 3 / 4) :
    -Real.log (1 - u) ≤ 2 * u := by
  let g : ℝ → ℝ := fun x ↦ 2 * x + Real.log (1 - x)
  have hderiv : ∀ x : ℝ, x < 1 → HasDerivAt g (2 - (1 - x)⁻¹) x := fun x hx ↦ by
    have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((-1) / (1 - x)) x := hlin.log h1x
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    exact (h2.add hlog).congr_deriv (by ring)
  have hcont : ContinuousOn g (Icc 0 (3 / 4)) := by
    intro x hx
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    exact ((continuousAt_const.mul continuousAt_id).add
      ((continuousAt_const.sub continuousAt_id).log hx1)).continuousWithinAt
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_three_quarters : 0 ≤ g (3 / 4) := by
    have hexp_gt : (16 : ℝ) < Real.exp 3 := by
      have h27 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      calc (16 : ℝ) < (27 / 10 : ℝ) ^ 3 := by norm_num
        _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h27 (by norm_num) (by norm_num)
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp_sq : (4 : ℝ) < Real.exp (3 / 2) := by
      nlinarith [Real.exp_pos (3 / 2),
        show Real.exp (3 / 2) ^ 2 = Real.exp 3 by rw [← Real.exp_nat_mul]; norm_num]
    have hlog4 : Real.log 4 < 3 / 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_sq
    dsimp only [g]
    rw [show (1 - (3 / 4 : ℝ)) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv]
    linarith
  by_cases hu12 : u ≤ 1 / 2
  · have hmono : MonotoneOn g (Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (hcont.mono (Icc_subset_Icc_right (by norm_num)))
        (fun x hx ↦ (hderiv x (by linarith [(interior_subset hx).2])).differentiableAt
          |>.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hderiv x (by linarith [hx.2])).deriv]
      have hinv : (1 - x)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith [hx.2]) (by norm_num)]
        linarith [hx.2]
      linarith
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu12⟩ hu0
    rw [hg_zero] at hle
    dsimp only [g] at hle
    linarith
  · push Not at hu12
    have hanti : AntitoneOn g (Icc (1 / 2) (3 / 4)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) (3 / 4))
        (hcont.mono (Icc_subset_Icc_left (by norm_num)))
        (fun x hx ↦ (hderiv x (by linarith [(interior_subset hx).2])).differentiableAt
          |>.differentiableWithinAt)
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hderiv x (by linarith [hx.2])).deriv]
      have hinv : 2 ≤ (1 - x)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (by linarith [hx.2])]
        linarith [hx.1]
      linarith
    have hle := hanti ⟨hu12.le, hu34⟩ ⟨by norm_num, le_rfl⟩ hu34
    have h0le : 0 ≤ g u := hg_three_quarters.trans hle
    dsimp only [g] at h0le
    linarith

private lemma bernsteinMajorant_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb3 : b < 3) :
    a ^ 2 / (2 * (1 - a / 3)) ≤ b ^ 2 / (2 * (1 - b / 3)) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have ha3 : 0 < 1 - a / 3 := by linarith
  have hb3' : 0 < 1 - b / 3 := by linarith
  exact div_le_div₀ (sq_nonneg b) (pow_le_pow_left₀ ha hab 2) (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith) zero_le_two)

private lemma quad_concave_nonneg {A B C a b K : ℝ}
    (hA : A ≤ 0) (haK : a ≤ K) (hKb : K ≤ b)
    (hfa : 0 ≤ A * a ^ 2 + B * a + C) (hfb : 0 ≤ A * b ^ 2 + B * b + C) :
    0 ≤ A * K ^ 2 + B * K + C := by
  rcases haK.eq_or_lt with rfl | haK_lt
  · exact hfa
  rcases hKb.eq_or_lt with rfl | hKb_lt
  · exact hfb
  have hab : 0 < b - a := by linarith
  have hid : (b - a) * (A * K ^ 2 + B * K + C) =
      (b - K) * (A * a ^ 2 + B * a + C) + (K - a) * (A * b ^ 2 + B * b + C) +
        (-A) * (b - a) * (K - a) * (b - K) := by ring
  have h1 : 0 ≤ (b - K) * (A * a ^ 2 + B * a + C) := mul_nonneg (by linarith) hfa
  have h2 : 0 ≤ (K - a) * (A * b ^ 2 + B * b + C) := mul_nonneg (by linarith) hfb
  have h3 : 0 ≤ (-A) * (b - a) * (K - a) * (b - K) := by
    have hnegA : 0 ≤ -A := neg_nonneg.mpr hA
    positivity
  have hmul : 0 ≤ (b - a) * (A * K ^ 2 + B * K + C) := by linarith
  exact nonneg_of_mul_nonneg_right hmul hab

private lemma cond_exponent_case_s1 {α β Θn lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΘ : 0 < Θn) (hlam : 0 < lam) :
    let s1 : ℝ := (lam / 2) / (2 * α * Θn / β + lam / 6)
    let E1 : ℝ := (lam ^ 2 / 16) / (α * Θn / β + lam / 6)
    E1 ≤ s1 * (lam / 2) - (α * Θn / β) * s1 ^ 2 / (1 - s1 / 3) := by
  intro s1 E1
  have hV : 0 < α * Θn / β := by positivity
  have hden : 0 < 2 * α * Θn / β + lam / 6 := by positivity
  have h1s : 1 - s1 / 3 = (2 * α * Θn / β) / (2 * α * Θn / β + lam / 6) := by
    dsimp only [s1]
    field_simp [hden.ne']
    ring
  have hquad : (α * Θn / β) * s1 ^ 2 / (1 - s1 / 3) = s1 * (lam / 4) := by
    rw [h1s]
    dsimp only [s1]
    field_simp [hV.ne', hden.ne']
    ring
  have hdiff : s1 * (lam / 2) - s1 * (lam / 4) =
      (lam ^ 2 / 16) / (α * Θn / β + lam / 12) := by
    dsimp only [s1]
    field_simp [hden.ne']
    ring
  rw [hquad, hdiff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

private lemma cond_exponent_case_sc {α β Θn lam r s_c : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΘ : 0 < Θn) (hlam : 0 < lam)
    (hr_eq_def : r = β / Θn) (hsc0 : 0 < s_c) (hsc3 : s_c < 3)
    (hsc_eq : s_c ^ 2 / (2 * (1 - s_c / 3)) = (3 / 4) * r)
    (hsc_lt : s_c < (lam / 2) / (2 * α * Θn / β + lam / 6)) :
    let E1 : ℝ := (lam ^ 2 / 16) / (α * Θn / β + lam / 6)
    let E2 : ℝ := min (lam ^ 2 * β ^ 2 / (32 * Θn ^ 2 * α)) (lam * β / (4 * Θn))
    E1 ≤ s_c * lam / 2 - (3 / 2) * α ∨ 3 * E2 ≤ s_c * lam / 2 - (3 / 2) * α := by
  intro E1 E2
  have hr : 0 < r := hr_eq_def ▸ div_pos hβ hΘ
  have hr_eq : r = 2 * s_c ^ 2 / (3 - s_c) := by
    have h1s : 0 < 1 - s_c / 3 := by linarith
    have h3s : 0 < 3 - s_c := by linarith
    field_simp [h3s.ne', h1s.ne'] at hsc_eq ⊢
    linarith
  have hΘβ_eq : Θn / β = (3 - s_c) / (2 * s_c ^ 2) := by
    have hr_inv : Θn / β = r⁻¹ := by rw [hr_eq_def, inv_div]
    rw [hr_inv, hr_eq, inv_div]
  let s1 : ℝ := (lam / 2) / (2 * α * Θn / β + lam / 6)
  have hsc_lt_s1 : s_c < s1 := hsc_lt
  have hs1_lt3 : s1 < 3 := by
    have hden : 0 < 2 * α * Θn / β + lam / 6 := by positivity
    have hV : 0 < 2 * α * Θn / β := by positivity
    dsimp only [s1]
    rw [div_lt_iff₀ hden]
    linarith
  have hs_rat_lt : s_c / (1 - s_c / 3) < s1 / (1 - s1 / 3) :=
    div_lt_div₀ hsc_lt_s1 (by linarith) (by linarith) (by linarith)
  have hsc_rat : s_c / (1 - s_c / 3) = (3 / 2) * r / s_c := by
    have h1s : 0 < 1 - s_c / 3 := by linarith
    field_simp [h1s.ne', hsc0.ne'] at hsc_eq ⊢
    linarith
  have hs1_rat : s1 / (1 - s1 / 3) = r * lam / (4 * α) := by
    have hden : 0 < 2 * α * Θn / β + lam / 6 := by positivity
    have h1s : 1 - s1 / 3 = (2 * α * Θn / β) / (2 * α * Θn / β + lam / 6) := by
      dsimp only [s1]
      field_simp [hden.ne']
      ring
    rw [h1s]
    dsimp only [s1]
    rw [hr_eq_def]
    field_simp [hα.ne', hβ.ne', hΘ.ne', hden.ne']
    ring
  rw [hsc_rat, hs1_rat] at hs_rat_lt
  let K : ℝ := s_c * lam
  have h6α_lt_K : 6 * α < K := by
    have hmul := mul_lt_mul_of_pos_right hs_rat_lt (by positivity : 0 < 4 * α * s_c / r)
    have hleft : (3 / 2) * r / s_c * (4 * α * s_c / r) = 6 * α := by
      field_simp [hsc0.ne', hr.ne']; ring
    have hright : r * lam / (4 * α) * (4 * α * s_c / r) = K := by
      dsimp only [K]; field_simp [hα.ne', hr.ne']
    linarith
  have hK_pos : 0 < K := by linarith
  let val_rat : ℝ := K / 2 - (3 / 2) * α
  let Ppoly : ℝ := (4 * s_c - 3) * K ^ 2 + 12 * α * (3 - 2 * s_c) * K - 36 * α ^ 2 * (3 - s_c)
  have hval_sub_E1 : val_rat - E1 = Ppoly / (8 * (s_c * K + 3 * α * (3 - s_c))) := by
    have hden1 : 0 < α * Θn / β + lam / 6 := by positivity
    have hden2 : 0 < 8 * (s_c * K + 3 * α * (3 - s_c)) := by
      have : 0 < 3 - s_c := by linarith
      positivity
    have hV : α * Θn / β = α * (3 - s_c) / (2 * s_c ^ 2) := by
      rw [show α * Θn / β = α * (Θn / β) by ring, hΘβ_eq]; ring
    have hlam_eq : lam = K / s_c := by dsimp only [K]; field_simp [hsc0.ne']
    dsimp only [val_rat, E1, Ppoly]
    rw [hV, hlam_eq]
    field_simp [hden1.ne', hden2.ne', hsc0.ne']
    ring
  have hPpoly_imp : 0 ≤ Ppoly → E1 ≤ val_rat := fun hP ↦ by
    have hden : 0 < 8 * (s_c * K + 3 * α * (3 - s_c)) := by
      have : 0 < 3 - s_c := by linarith
      positivity
    have hnn : 0 ≤ val_rat - E1 := hval_sub_E1 ▸ div_nonneg hP hden.le
    linarith
  by_cases hsc34 : 3 / 4 ≤ s_c
  · left
    refine hPpoly_imp ?_
    let δ : ℝ := s_c - 3 / 4
    let d : ℝ := K - 6 * α
    have hδ : 0 ≤ δ := sub_nonneg.mpr hsc34
    have hd : 0 < d := sub_pos.mpr h6α_lt_K
    have hid : Ppoly = 36 * α ^ 2 * δ + 27 * α ^ 2 + 24 * α * d * δ +
        18 * α * d + 4 * d ^ 2 * δ := by
      dsimp only [Ppoly, δ, d]; ring
    rw [hid]
    positivity
  · push Not at hsc34
    by_cases hP_nn : 0 ≤ Ppoly
    · exact Or.inl (hPpoly_imp hP_nn)
    · push Not at hP_nn
      right
      have hlam_r_eq : lam * (β / Θn) = 2 * s_c * K / (3 - s_c) := by
        rw [← hr_eq_def, hr_eq, show lam = K / s_c by dsimp only [K]; field_simp [hsc0.ne']]
        field_simp [hsc0.ne', (show 3 - s_c ≠ 0 by linarith)]
      by_cases hregime : 4 * α * (3 - s_c) < s_c * K
      · have hE2_lin : 3 * E2 ≤ 3 * s_c * K / (2 * (3 - s_c)) := by
          have hle : E2 ≤ lam * β / (4 * Θn) := min_le_right _ _
          have heq : 3 * (lam * β / (4 * Θn)) = 3 * s_c * K / (2 * (3 - s_c)) := by
            rw [show lam * β / (4 * Θn) = (lam * (β / Θn)) / 4 by ring, hlam_r_eq]
            have h3s : 3 - s_c ≠ 0 := by linarith
            field_simp [h3s]; norm_num
          linarith
        refine hE2_lin.trans ?_
        have h12α : 12 * α < K := by
          have h1 : 12 * α * s_c < 4 * α * (3 - s_c) := by nlinarith
          nlinarith [hsc0]
        have hpos_mid : 0 < K * (9 - 7 * s_c) - 12 * α * (3 - s_c) := by
          have h97 : 3 - s_c < 9 - 7 * s_c := by linarith
          nlinarith
        have hid : K * ((3 - 4 * s_c) * K - 3 * α * (3 - s_c)) =
            -Ppoly + 3 * α * (K * (9 - 7 * s_c) - 12 * α * (3 - s_c)) := by
          dsimp only [Ppoly]; ring
        have hnum_pos : 0 < (3 - 4 * s_c) * K - 3 * α * (3 - s_c) := by
          have hterm : 0 < 3 * α * (K * (9 - 7 * s_c) - 12 * α * (3 - s_c)) :=
            mul_pos (by positivity) hpos_mid
          have hmul_pos : 0 < K * ((3 - 4 * s_c) * K - 3 * α * (3 - s_c)) := by linarith
          exact pos_of_mul_pos_right hmul_pos hK_pos.le
        have h3s : 0 < 3 - s_c := by linarith
        have hdiff : val_rat - 3 * s_c * K / (2 * (3 - s_c)) =
            ((3 - 4 * s_c) * K - 3 * α * (3 - s_c)) / (2 * (3 - s_c)) := by
          dsimp only [val_rat]
          field_simp [h3s.ne']
          ring
        have hdiff_pos : 0 < val_rat - 3 * s_c * K / (2 * (3 - s_c)) := by
          rw [hdiff]; positivity
        change 3 * s_c * K / (2 * (3 - s_c)) ≤ val_rat
        linarith
      · push Not at hregime
        have hb_ge : K ≤ 4 * α * (3 - s_c) / s_c := (le_div_iff₀ hsc0).mpr (by linarith)
        have hsc12 : s_c < 12 / 19 := by
          by_contra hge
          push Not at hge
          have h49 : 49 * s_c ^ 2 - 96 * s_c + 36 ≤ -(1836 / 361 : ℝ) := by
            have hdist : (48 / 49 - s_c) ^ 2 ≤ (48 / 49 - 12 / 19 : ℝ) ^ 2 :=
              sq_le_sq' (by linarith) (by linarith)
            nlinarith
          have hPb : 0 ≤ (4 * s_c - 3) * (4 * α * (3 - s_c) / s_c) ^ 2 +
              12 * α * (3 - 2 * s_c) * (4 * α * (3 - s_c) / s_c) - 36 * α ^ 2 * (3 - s_c) := by
            have hid : (4 * s_c - 3) * (4 * α * (3 - s_c) / s_c) ^ 2 +
                12 * α * (3 - 2 * s_c) * (4 * α * (3 - s_c) / s_c) - 36 * α ^ 2 * (3 - s_c) =
                4 * α ^ 2 * (3 - s_c) * (-(49 * s_c ^ 2 - 96 * s_c + 36)) / s_c ^ 2 := by
              field_simp [hsc0.ne']; ring
            rw [hid]
            have h3s : 0 < 3 - s_c := by linarith
            have hneg : 0 ≤ -(49 * s_c ^ 2 - 96 * s_c + 36) := by linarith
            positivity
          have hPa : 0 ≤ (4 * s_c - 3) * (6 * α) ^ 2 +
              12 * α * (3 - 2 * s_c) * (6 * α) - 36 * α ^ 2 * (3 - s_c) := by
            rw [show (4 * s_c - 3) * (6 * α) ^ 2 + 12 * α * (3 - 2 * s_c) * (6 * α) -
                36 * α ^ 2 * (3 - s_c) = 36 * α ^ 2 * s_c by ring]
            positivity
          have hP_nonneg := quad_concave_nonneg (A := 4 * s_c - 3)
            (B := 12 * α * (3 - 2 * s_c)) (C := -(36 * α ^ 2 * (3 - s_c)))
            (a := 6 * α) (b := 4 * α * (3 - s_c) / s_c) (K := K)
            (by linarith) h6α_lt_K.le hb_ge (by linarith) (by linarith)
          exact hP_nn.not_ge (by dsimp only [Ppoly]; linarith)
        have hE2_quad : 3 * E2 ≤ 3 * s_c ^ 2 * K ^ 2 / (8 * α * (3 - s_c) ^ 2) := by
          have hle : E2 ≤ lam ^ 2 * β ^ 2 / (32 * Θn ^ 2 * α) := min_le_left _ _
          have heq : 3 * (lam ^ 2 * β ^ 2 / (32 * Θn ^ 2 * α)) =
              3 * s_c ^ 2 * K ^ 2 / (8 * α * (3 - s_c) ^ 2) := by
            rw [show lam ^ 2 * β ^ 2 / (32 * Θn ^ 2 * α) =
                (lam * (β / Θn)) ^ 2 / (32 * α) by ring, hlam_r_eq]
            have h3s : 3 - s_c ≠ 0 := by linarith
            field_simp [hα.ne', h3s]; ring
          linarith
        refine hE2_quad.trans ?_
        let q_num : ℝ := -(3 * s_c ^ 2) * K ^ 2 + 4 * α * (3 - s_c) ^ 2 * K -
          12 * α ^ 2 * (3 - s_c) ^ 2
        have hqa : 0 ≤ -(3 * s_c ^ 2) * (6 * α) ^ 2 + 4 * α * (3 - s_c) ^ 2 * (6 * α) -
            12 * α ^ 2 * (3 - s_c) ^ 2 := by
          rw [show -(3 * s_c ^ 2) * (6 * α) ^ 2 + 4 * α * (3 - s_c) ^ 2 * (6 * α) -
              12 * α ^ 2 * (3 - s_c) ^ 2 = 12 * α ^ 2 * (2 * s_c + 3) * (3 - 4 * s_c) by ring]
          have h34 : 0 < 3 - 4 * s_c := by linarith
          positivity
        have hqb : 0 ≤ -(3 * s_c ^ 2) * (4 * α * (3 - s_c) / s_c) ^ 2 +
            4 * α * (3 - s_c) ^ 2 * (4 * α * (3 - s_c) / s_c) - 12 * α ^ 2 * (3 - s_c) ^ 2 := by
          rw [show -(3 * s_c ^ 2) * (4 * α * (3 - s_c) / s_c) ^ 2 +
              4 * α * (3 - s_c) ^ 2 * (4 * α * (3 - s_c) / s_c) - 12 * α ^ 2 * (3 - s_c) ^ 2 =
              4 * α ^ 2 * (3 - s_c) ^ 2 * (12 - 19 * s_c) / s_c by
            field_simp [hsc0.ne']; ring]
          have h1219 : 0 < 12 - 19 * s_c := by linarith
          positivity
        have hq_nn : 0 ≤ q_num := quad_concave_nonneg (A := -(3 * s_c ^ 2))
          (B := 4 * α * (3 - s_c) ^ 2) (C := -(12 * α ^ 2 * (3 - s_c) ^ 2))
          (a := 6 * α) (b := 4 * α * (3 - s_c) / s_c) (K := K)
          (neg_nonpos.mpr (by positivity)) h6α_lt_K.le hb_ge (by linarith) (by linarith)
        have h3s : 0 < 3 - s_c := by linarith
        have hdiff : val_rat - 3 * s_c ^ 2 * K ^ 2 / (8 * α * (3 - s_c) ^ 2) =
            q_num / (8 * α * (3 - s_c) ^ 2) := by
          dsimp only [val_rat, q_num]
          field_simp [hα.ne', h3s.ne']
          ring
        have hdiff_nn : 0 ≤ val_rat - 3 * s_c ^ 2 * K ^ 2 / (8 * α * (3 - s_c) ^ 2) := by
          rw [hdiff]; positivity
        change 3 * s_c ^ 2 * K ^ 2 / (8 * α * (3 - s_c) ^ 2) ≤ val_rat
        linarith

end AnalyticHelpers

section BernsteinTheorem

private lemma prob_maxAbsPartialSum_eq_zero_of_totalWeightSum_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} [NeZero n]
    {Λ : Ω → ℝ} {X : Fin n → Ω → ℕ} {α β : ℝ} {θ : Fin n → ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P)
    {lam : ℝ} (hlam : 0 < lam) (htot0 : totalWeightSum θ = 0) :
    P.real {ω | lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω} = 0 := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasPoissonGammaLaw hα hβ hLaw
  have hθ0 : ∀ i : Fin n, θ i = 0 := by
    have hsum0 : ∑ i : Fin n, (θ i : ℝ) = 0 := by rw [← totalWeightSum_def]; exact htot0
    have hcoe0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (θ i).coe_nonneg).mp hsum0
    intro i
    exact NNReal.coe_eq_zero.mp (hcoe0 i (Finset.mem_univ i))
  have hae_zero : ∀ᵐ ω ∂P, ∀ i : Fin n, X i ω = 0 := by
    rw [ae_all_iff]
    intro i
    have hXi := hasLaw_coord_of_hasPoissonGammaLaw hα hβ hLaw i
    rw [hθ0 i, NNReal.coe_zero, add_zero, div_self hβ.ne',
      TauCeti.Probability.negativeBinomialMeasure_eq_dirac_of_successProbability_eq_one hα.le]
      at hXi
    exact hXi.ae_eq_of_dirac
  have hae_out : ∀ᵐ ω ∂P,
      ¬ (lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω) := by
    filter_upwards [hae_zero] with ω hω
    have hmax0 : maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω = 0 := by
      rw [maxAbsPartialSum_apply]
      have hzero : (fun k : Fin n ↦
          |centeredPartialSum X (fun i ↦ α * (θ i : ℝ) / β) k ω|) = 0 := by
        ext k
        rw [Pi.zero_apply, centeredPartialSum_apply]
        simp [hω, hθ0]
      rw [hzero]
      simp
    rw [hmax0]
    exact not_le.mpr hlam
  have hnull : P {ω | lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω} = 0 := by
    simpa only [not_not] using ae_iff.mp hae_out
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- Sharpened unconditional sub-exponential Bernstein-type maximal inequality for dependent
negative-binomial partial sums under a Poisson-Gamma mixture, recording both the `1` cap and
the asymmetric left-tail `4 * E2` rate together with the conditional
`max (exp (-E1)) (exp (-3 * E2))` envelope. -/
theorem bernstein_poisson_gamma_dep_tight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {Λ : Ω → ℝ} {X : Fin n → Ω → ℕ} {α β : ℝ} {θ : Fin n → ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P)
    {lam : ℝ} (hlam : 0 < lam) :
    P.real {ω | lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω} ≤
      min 1 (2 * max (Real.exp (-((lam ^ 2 / 16) / (α * totalWeightSum θ / β + lam / 6))))
          (Real.exp (-3 * min (lam ^ 2 * β ^ 2 / (32 * maxPrefixWeightSum θ ^ 2 * α))
            (lam * β / (4 * maxPrefixWeightSum θ)))) +
        Real.exp (-min (lam ^ 2 * β ^ 2 / (32 * maxPrefixWeightSum θ ^ 2 * α))
          (lam * β / (4 * maxPrefixWeightSum θ))) +
        Real.exp (-4 * min (lam ^ 2 * β ^ 2 / (32 * maxPrefixWeightSum θ ^ 2 * α))
          (lam * β / (4 * maxPrefixWeightSum θ)))) := by
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasPoissonGammaLaw hα hβ hLaw
  refine le_min measureReal_le_one ?_
  set Θn : ℝ := totalWeightSum θ
  set M : ℝ := maxPrefixWeightSum θ
  have hM_eq : M = Θn := maxPrefixWeightSum_eq_totalWeightSum θ
  rcases (totalWeightSum_nonneg θ).eq_or_lt with hΘ0 | hΘ_pos
  · rw [prob_maxAbsPartialSum_eq_zero_of_totalWeightSum_eq_zero hα hβ hLaw hlam hΘ0.symm]
    positivity
  have hM_pos : 0 < M := hM_eq ▸ hΘ_pos
  let E1 : ℝ := (lam ^ 2 / 16) / (α * Θn / β + lam / 6)
  let E2 : ℝ := min (lam ^ 2 * β ^ 2 / (32 * M ^ 2 * α)) (lam * β / (4 * M))
  let A_cond : Set Ω := {ω | lam / 2 ≤ Finset.univ.sup' Finset.univ_nonempty fun k : Fin n ↦
    |∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - Λ ω * (θ i : ℝ))|}
  let B_right : Set Ω := {ω | lam / (2 * M) ≤ Λ ω - α / β}
  let B_left : Set Ω := {ω | lam / (2 * M) ≤ α / β - Λ ω}
  have hsub : {ω | lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω} ⊆
      A_cond ∪ (B_right ∪ B_left) := by
    intro ω hω
    obtain ⟨k, hk⟩ := (le_maxAbsPartialSum_iff X _ ω lam).mp hω
    rw [centeredPartialSum_poissonGamma_decomp Λ X α β θ k ω] at hk
    have htri := hk.trans (abs_add_le _ _)
    have hkM : |Λ ω - α / β| * ∑ i ∈ Finset.Iic k, (θ i : ℝ) ≤ |Λ ω - α / β| * M := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [show M = maxPrefixWeightSum θ from rfl, maxPrefixWeightSum_def, ← prefixWeightSum_apply]
      exact Finset.le_sup' (prefixWeightSum θ) (Finset.mem_univ k)
    rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ (θ i).coe_nonneg)] at htri
    by_cases hA : ω ∈ A_cond
    · exact Or.inl hA
    · right
      have hsup_lt : (Finset.univ.sup' Finset.univ_nonempty fun k' : Fin n ↦
          |∑ i ∈ Finset.Iic k', ((X i ω : ℝ) - Λ ω * (θ i : ℝ))|) < lam / 2 :=
        lt_of_not_ge hA
      have hk_lt : |∑ i ∈ Finset.Iic k, ((X i ω : ℝ) - Λ ω * (θ i : ℝ))| < lam / 2 :=
        (Finset.le_sup' (fun k' : Fin n ↦
          |∑ i ∈ Finset.Iic k', ((X i ω : ℝ) - Λ ω * (θ i : ℝ))|) (Finset.mem_univ k)).trans_lt
          hsup_lt
      have hM_lt : lam / (2 * M) < |Λ ω - α / β| :=
        (div_lt_iff₀ (mul_pos zero_lt_two hM_pos)).mpr (by linarith)
      rcases le_abs.mp hM_lt.le with hR | hL
      · exact Or.inl (by change lam / (2 * M) ≤ Λ ω - α / β; exact hR)
      · exact Or.inr (by change lam / (2 * M) ≤ α / β - Λ ω; linarith)
  have hlamLaw : HasLaw Λ (gammaMeasure α β) P := hasLaw_lam_of_hasPoissonGammaLaw hLaw
  have hB_right : P.real B_right ≤ Real.exp (-E2) := by
    have hR_meas : MeasurableSet {x : ℝ | lam / (2 * M) ≤ x - α / β} :=
      (measurable_id.sub measurable_const) measurableSet_Ici
    have hR_eq : P.real B_right = (gammaMeasure α β).real {x : ℝ | lam / (2 * M) ≤ x - α / β} :=
      by simpa only [Set.ofPred_mem_eq] using
        hlamLaw.measureReal_eq (p := fun x : ℝ ↦ lam / (2 * M) ≤ x - α / β) hR_meas
    exact hR_eq ▸ gamma_right_tail_subexp_le hα hβ hM_pos hlam.le
  have hB_left : P.real B_left ≤ Real.exp (-4 * E2) := by
    have hL_meas : MeasurableSet {x : ℝ | lam / (2 * M) ≤ α / β - x} :=
      (measurable_const.sub measurable_id) measurableSet_Ici
    have hL_eq : P.real B_left = (gammaMeasure α β).real {x : ℝ | lam / (2 * M) ≤ α / β - x} :=
      by simpa only [Set.ofPred_mem_eq] using
        hlamLaw.measureReal_eq (p := fun x : ℝ ↦ lam / (2 * M) ≤ α / β - x) hL_meas
    exact hL_eq ▸ gamma_left_tail_subexp_le hα hβ hM_pos hlam.le
  have hA_cond : P.real A_cond ≤ 2 * max (Real.exp (-E1)) (Real.exp (-3 * E2)) := by
    let r : ℝ := β / Θn
    let s1 : ℝ := (lam / 2) / (2 * α * Θn / β + lam / 6)
    let s_c : ℝ := (-r / 2 + Real.sqrt (r ^ 2 / 4 + 6 * r)) / 2
    let s : ℝ := min s1 s_c
    have hr : 0 < r := div_pos hβ hΘ_pos
    have hsqrt_gt : r / 2 < Real.sqrt (r ^ 2 / 4 + 6 * r) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ r / 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hsc_pos : 0 < s_c := by dsimp only [s_c]; linarith
    have hsc_lt3 : s_c < 3 := by
      dsimp only [s_c]
      have hlt : Real.sqrt (r ^ 2 / 4 + 6 * r) < 6 + r / 2 :=
        (Real.sqrt_lt' (by linarith)).mpr (by nlinarith)
      linarith
    have hsc_eq : s_c ^ 2 / (2 * (1 - s_c / 3)) = (3 / 4) * r := by
      have hsq : (2 * s_c + r / 2) ^ 2 = r ^ 2 / 4 + 6 * r := by
        have h1 : 2 * s_c + r / 2 = Real.sqrt (r ^ 2 / 4 + 6 * r) := by
          dsimp only [s_c]; ring
        rw [h1, Real.sq_sqrt (by positivity)]
      have h1s : 0 < 1 - s_c / 3 := by linarith
      field_simp [h1s.ne']
      linarith [hsq]
    have hs1_pos : 0 < s1 := by dsimp only [s1]; positivity
    have hs_pos : 0 < s := lt_min hs1_pos hsc_pos
    have hs_le_sc : s ≤ s_c := min_le_right s1 s_c
    have hs_lt3 : s < 3 := hs_le_sc.trans_lt hsc_lt3
    have hphi_le : ProbabilityTheory.bennettPhi s ≤ (3 / 4) * r :=
      (bennettPhi_le_bernstein hs_pos.le hs_lt3).trans
        ((bernsteinMajorant_mono hs_pos.le hs_le_sc hsc_lt3).trans_eq hsc_eq)
    have hu_le : (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β ≤ 3 / 4 := by
      rw [← totalWeightSum_def]
      change Θn * ProbabilityTheory.bennettPhi s / β ≤ 3 / 4
      rw [div_le_iff₀ hβ]
      have hmul : Θn * ProbabilityTheory.bennettPhi s ≤ Θn * ((3 / 4) * r) :=
        mul_le_mul_of_nonneg_left hphi_le (totalWeightSum_nonneg θ)
      have heq : Θn * ((3 / 4) * r) = (3 / 4) * β := by
        have hΘ_ne : Θn ≠ 0 := hΘ_pos.ne'
        dsimp only [r]; field_simp [hΘ_ne]
      linarith
    have hu0 : 0 ≤ (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β :=
      div_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ (θ i).coe_nonneg)
        (ProbabilityTheory.bennettPhi_nonneg s)) hβ.le
    have hsβ : (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s < β := by
      rw [← div_lt_one hβ]
      linarith
    have hmgf := pcond_mgf_repair (lam := lam) hα hβ hs_pos.le hsβ hLaw
    have h1u_pos : 0 < 1 - (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β :=
      by linarith
    have hrpow : (1 - (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β) ^ (-α) =
        Real.exp (-α * Real.log
          (1 - (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β)) := by
      rw [Real.rpow_def_of_pos h1u_pos]; ring_nf
    rw [hrpow, mul_assoc (2 : ℝ), ← Real.exp_add] at hmgf
    refine hmgf.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have hlog_le : -α * Real.log
          (1 - (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β) ≤
        2 * α * ((∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β) := by
      rw [show -α * Real.log
          (1 - (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β) =
          α * (-Real.log
            (1 - (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β)) by ring]
      exact (mul_le_mul_of_nonneg_left (neg_log_one_sub_le_two_mul hu0 hu_le) hα.le).trans_eq
        (by ring)
    by_cases hs1_le : s1 ≤ s_c
    · have hs_eq : s = s1 := min_eq_left hs1_le
      have hphi_s1 : ProbabilityTheory.bennettPhi s1 ≤ s1 ^ 2 / (2 * (1 - s1 / 3)) :=
        bennettPhi_le_bernstein hs1_pos.le (hs1_le.trans_lt hsc_lt3)
      have hlog_s1 : 2 * α * ((∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s1 / β) ≤
          (α * Θn / β) * s1 ^ 2 / (1 - s1 / 3) := by
        rw [← totalWeightSum_def]
        change 2 * α * (Θn * ProbabilityTheory.bennettPhi s1 / β) ≤ _
        have h1 : 2 * α * (Θn * ProbabilityTheory.bennettPhi s1 / β) ≤
            2 * α * (Θn * (s1 ^ 2 / (2 * (1 - s1 / 3))) / β) := by
          gcongr
        have h1s1 : 1 - s1 / 3 ≠ 0 := by linarith [hs1_le.trans_lt hsc_lt3]
        exact h1.trans_eq (by field_simp [h1s1])
      have hexp_s1 := cond_exponent_case_s1 hα hβ hΘ_pos hlam
      change E1 ≤ s1 * (lam / 2) - (α * Θn / β) * s1 ^ 2 / (1 - s1 / 3) at hexp_s1
      have hle_negE1 : -s * (lam / 2) + (-α * Real.log
          (1 - (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β)) ≤ -E1 := by
        rw [hs_eq] at hlog_le ⊢
        linarith
      exact (Real.exp_le_exp.mpr hle_negE1).trans (le_max_left _ _)
    · push Not at hs1_le
      have hs_eq : s = s_c := min_eq_right hs1_le.le
      have hlog_sc : -α * Real.log
          (1 - (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β) ≤ (3 / 2) * α :=
        hlog_le.trans ((mul_le_mul_of_nonneg_left hu_le (by positivity)).trans_eq (by ring))
      have hsc_cases := cond_exponent_case_sc hα hβ hΘ_pos hlam rfl hsc_pos hsc_lt3 hsc_eq hs1_le
      have hE2_eq : min (lam ^ 2 * β ^ 2 / (32 * Θn ^ 2 * α)) (lam * β / (4 * Θn)) = E2 := by
        dsimp only [E2]; rw [hM_eq]
      rw [hE2_eq] at hsc_cases
      rcases hsc_cases with hle_E1 | hle_E2
      · change E1 ≤ s_c * lam / 2 - (3 / 2) * α at hle_E1
        have hle_negE1 : -s * (lam / 2) + (-α * Real.log
            (1 - (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β)) ≤ -E1 := by
          rw [hs_eq] at hlog_sc ⊢
          linarith [show s_c * (lam / 2) = s_c * lam / 2 by ring]
        exact (Real.exp_le_exp.mpr hle_negE1).trans (le_max_left _ _)
      · have hle_negE2 : -s * (lam / 2) + (-α * Real.log
            (1 - (∑ i : Fin n, (θ i : ℝ)) * ProbabilityTheory.bennettPhi s / β)) ≤ -3 * E2 := by
          rw [hs_eq] at hlog_sc ⊢
          linarith [show s_c * (lam / 2) = s_c * lam / 2 by ring]
        exact (Real.exp_le_exp.mpr hle_negE2).trans (le_max_right _ _)
  calc P.real {ω | lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω}
      ≤ P.real (A_cond ∪ (B_right ∪ B_left)) := measureReal_mono hsub
    _ ≤ P.real A_cond + P.real (B_right ∪ B_left) := measureReal_union_le _ _
    _ ≤ P.real A_cond + (P.real B_right + P.real B_left) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ ≤ 2 * max (Real.exp (-E1)) (Real.exp (-3 * E2)) + (Real.exp (-E2) + Real.exp (-4 * E2)) :=
        add_le_add hA_cond (add_le_add hB_right hB_left)
    _ = 2 * max (Real.exp (-E1)) (Real.exp (-3 * E2)) + Real.exp (-E2) + Real.exp (-4 * E2) := by
        ring

/-- Unconditional sub-exponential Bernstein-type maximal inequality for dependent
negative-binomial partial sums under `HasPoissonGammaLaw`. The joint `E1 + E2` decomposition
holds unconditionally via `bernstein_poisson_gamma_dep_tight`, even though the standalone
conditional inequality at exponent `E1` fails individually. -/
theorem bernstein_poisson_gamma_dep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {Λ : Ω → ℝ} {X : Fin n → Ω → ℕ} {α β : ℝ} {θ : Fin n → ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hLaw : HasPoissonGammaLaw Λ X α β θ P)
    {lam : ℝ} (hlam : 0 < lam) :
    P.real {ω | lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω} ≤
      2 * Real.exp (-((lam ^ 2 / 16) / (α * totalWeightSum θ / β + lam / 6))) +
        2 * Real.exp (-min (lam ^ 2 * β ^ 2 / (32 * maxPrefixWeightSum θ ^ 2 * α))
          (lam * β / (4 * maxPrefixWeightSum θ))) := by
  let E1 : ℝ := (lam ^ 2 / 16) / (α * totalWeightSum θ / β + lam / 6)
  let E2 : ℝ := min (lam ^ 2 * β ^ 2 / (32 * maxPrefixWeightSum θ ^ 2 * α))
    (lam * β / (4 * maxPrefixWeightSum θ))
  have htight := bernstein_poisson_gamma_dep_tight hα hβ hLaw hlam
  change P.real {ω | lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω} ≤
    min 1 (2 * max (Real.exp (-E1)) (Real.exp (-3 * E2)) +
      Real.exp (-E2) + Real.exp (-4 * E2)) at htight
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos]
    norm_num
  by_cases hE1 : E1 ≤ Real.log 2
  · have hexp1 : 1 ≤ 2 * Real.exp (-E1) := by
      have h2 : (1 / 2 : ℝ) ≤ Real.exp (-E1) :=
        hhalf ▸ Real.exp_le_exp.mpr (neg_le_neg hE1)
      linarith
    have hnonneg : 0 ≤ 2 * Real.exp (-E2) := by positivity
    exact (htight.trans (min_le_left _ _)).trans (by linarith)
  · by_cases hE2 : E2 ≤ Real.log 2
    · have hexp2 : 1 ≤ 2 * Real.exp (-E2) := by
        have h2 : (1 / 2 : ℝ) ≤ Real.exp (-E2) :=
          hhalf ▸ Real.exp_le_exp.mpr (neg_le_neg hE2)
        linarith
      have hnonneg : 0 ≤ 2 * Real.exp (-E1) := by positivity
      exact (htight.trans (min_le_left _ _)).trans (by linarith)
    · push Not at hE1 hE2
      let z : ℝ := Real.exp (-E2)
      have hz0 : 0 ≤ z := (Real.exp_pos _).le
      have hz_lt : z < 1 / 2 :=
        hhalf ▸ Real.exp_lt_exp.mpr (neg_lt_neg hE2)
      have hz3 : Real.exp (-3 * E2) = z ^ 3 := by
        dsimp only [z]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hz4 : Real.exp (-4 * E2) = z ^ 4 := by
        dsimp only [z]; rw [← Real.exp_nat_mul]; congr 1; ring
      have hmax_le : 2 * max (Real.exp (-E1)) (Real.exp (-3 * E2)) ≤
          2 * Real.exp (-E1) + 2 * Real.exp (-3 * E2) := by
        have hpos1 : 0 ≤ Real.exp (-E1) := (Real.exp_pos _).le
        have hpos3 : 0 ≤ Real.exp (-3 * E2) := (Real.exp_pos _).le
        rcases max_cases (Real.exp (-E1)) (Real.exp (-3 * E2)) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      have hpoly : 2 * z ^ 3 + z ^ 4 ≤ z := by
        have h1 : 2 * z ^ 3 + z ^ 4 = z * (2 * z ^ 2 + z ^ 3) := by ring
        have h2 : 2 * z ^ 2 + z ^ 3 ≤ 5 / 8 := by nlinarith
        rw [h1]
        nlinarith
      have hcomb := (htight.trans (min_le_right _ _)).trans
        (add_le_add (add_le_add hmax_le le_rfl) le_rfl)
      rw [hz3, hz4] at hcomb
      change P.real {ω | lam ≤ maxAbsPartialSum X (fun i ↦ α * (θ i : ℝ) / β) ω} ≤
        2 * Real.exp (-E1) + 2 * z
      linarith

end BernsteinTheorem

end Papers.arxiv_2602_18184
