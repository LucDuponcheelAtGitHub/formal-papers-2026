module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonino Favano, Mohammadamin Baniasadi,
   Ian Zieder, Luca Barletta, Alex Dytso, "The Binomial Channel: On Capacity, Optimal Inputs,
   and Beta-Binomial Approximation", arXiv:2607.02683 (v2), https://arxiv.org/abs/2607.02683v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2607_02683.BetaBinomialMixtures
public import Papers.arxiv_2607_02683.CapacityBounds
public import Papers.arxiv_2607_02683.CrestFactor
public import Papers.arxiv_2607_02683.Defs
public import Papers.arxiv_2607_02683.OutputRatio
public import Papers.arxiv_2607_02683.Structure

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Reverse-Pinsker Output $\chi^2$ Bound and Support Cardinality Lower Bound

Sason–Verdú reverse-Pinsker auxiliary function $\zeta(t) = (t - 1)^2 / (t - 1 - \log t)$ and
its strict monotonicity on $(0, \infty)$, output $\chi^2$-divergence bound in terms of
$\mathrm{Gap}(n)$ (`\label{prop:chi2-output}`, Eqs. `\label{eq:upper_gap_implicit}` and
`\label{eq:upper_chi2}`), strict positivity of $\mathrm{Gap}(n)$ for $n \ge 1$, the main support
cardinality lower bound (`\label{thm:main-support}`, Eqs. `\label{eq:explicit-support}` and
`\label{eq:use_def_alphan}`), Corollary `\label{cor:expC_LB}`, and the asymptotic
$\Omega(\sqrt{n \log \log n})$ scaling bound for Favano, Baniasadi, Zieder, Barletta, and Dytso
(`arXiv:2607.02683v2`, Sections VI-H, VI-I, and Appendix I), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_02683

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Real Topology unitInterval

/-! ### 1. Sason–Verdú reverse-Pinsker function `sasonVerduZeta` -/

/-- Sason–Verdú auxiliary function $\zeta(t) = (t - 1)^2 / (t - 1 - \log t)$ (`\zeta(1) = 2` by
continuity). -/
noncomputable def sasonVerduZeta (t : ℝ) : ℝ :=
  if t = 1 then 2 else (t - 1) ^ 2 / (t - 1 - Real.log t)

theorem sasonVerduZeta_def (t : ℝ) :
    sasonVerduZeta t = if t = 1 then 2 else (t - 1) ^ 2 / (t - 1 - Real.log t) := by rfl

@[simp, grind =] theorem sasonVerduZeta_one : sasonVerduZeta 1 = 2 := by simp [sasonVerduZeta]

private lemma sub_one_sub_log_pos {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    0 < t - 1 - Real.log t := by
  have hlog_ne : Real.log t ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h | h | h
    · linarith
    · exact ht1 h
    · linarith
  have hlt := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log ht] at hlt
  linarith

private lemma hFn_sign {t : ℝ} (ht : 0 < t) :
    (t < 1 → t ^ 2 - 1 - 2 * t * Real.log t < 0) ∧
      (1 < t → 0 < t ^ 2 - 1 - 2 * t * Real.log t) := by
  let h : ℝ → ℝ := fun x ↦ x ^ 2 - 1 - 2 * x * Real.log x
  have hderiv {x : ℝ} (hx : 0 < x) : HasDerivAt h (2 * (x - 1 - Real.log x)) x := by
    have h1 := ((hasDerivAt_pow 2 x).sub (hasDerivAt_const x (1 : ℝ))).sub
      (((hasDerivAt_id' x).const_mul 2).mul (Real.hasDerivAt_log hx.ne'))
    refine h1.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, sub_zero]
    field_simp [hx.ne']
    ring
  have hcont : ContinuousOn h (Set.Ioi 0) :=
    ContinuousOn.sub (by fun_prop)
      (ContinuousOn.mul (by fun_prop) (continuousOn_id.log fun _ hx ↦ hx.ne'))
  have h1 : h 1 = 0 := by simp [h]
  refine ⟨fun ht1 ↦ ?_, fun ht1 ↦ ?_⟩
  · have hmono : StrictMonoOn h (Set.Ioc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
        (hcont.mono fun _ hx ↦ hx.1) fun x hx ↦ ?_
      rw [interior_Ioc] at hx
      rw [(hderiv hx.1).deriv]
      exact mul_pos two_pos (sub_one_sub_log_pos hx.1 hx.2.ne)
    have hlt := hmono ⟨ht, ht1.le⟩ ⟨zero_lt_one, le_rfl⟩ ht1
    dsimp [h] at hlt
    linarith [h1]
  · have hmono : StrictMonoOn h (Set.Ici 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 1)
        (hcont.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx) fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [(hderiv (zero_lt_one.trans hx)).deriv]
      exact mul_pos two_pos (sub_one_sub_log_pos (zero_lt_one.trans hx) hx.ne')
    have hlt := hmono le_rfl ht1.le ht1
    dsimp [h] at hlt
    linarith [h1]

private lemma kFn_sign {t : ℝ} (ht : 0 < t) :
    (t < 1 → (t - 1) ^ 2 < 2 * (t - 1 - Real.log t)) ∧
      (1 < t → 2 * (t - 1 - Real.log t) < (t - 1) ^ 2) := by
  let k : ℝ → ℝ := fun x ↦ 2 * (x - 1 - Real.log x) - (x - 1) ^ 2
  have hderiv {x : ℝ} (hx : 0 < x) : HasDerivAt k (-2 * (x - 1) ^ 2 / x) x := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 x := (hasDerivAt_id' x).sub_const (1 : ℝ)
    have hlog := hsub.sub (Real.hasDerivAt_log hx.ne')
    have hsq := hsub.pow 2
    refine ((hlog.const_mul 2).sub hsq).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    field_simp [hx.ne']
    ring
  have hcont : ContinuousOn k (Set.Ioi 0) :=
    ContinuousOn.sub
      (ContinuousOn.mul continuousOn_const
        (ContinuousOn.sub (by fun_prop) (continuousOn_id.log fun _ hx ↦ hx.ne')))
      (by fun_prop)
  have h1 : k 1 = 0 := by simp [k]
  refine ⟨fun ht1 ↦ ?_, fun ht1 ↦ ?_⟩
  · have hanti : StrictAntiOn k (Set.Ioc 0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
        (hcont.mono fun _ hx ↦ hx.1) fun x hx ↦ ?_
      rw [interior_Ioc] at hx
      rw [(hderiv hx.1).deriv]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne))) hx.1
    have hgt := hanti ⟨ht, ht1.le⟩ ⟨zero_lt_one, le_rfl⟩ ht1
    rw [h1] at hgt
    dsimp [k] at hgt
    linarith
  · have hanti : StrictAntiOn k (Set.Ici 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici 1)
        (hcont.mono fun _ hx ↦ lt_of_lt_of_le zero_lt_one hx) fun x hx ↦ ?_
      rw [interior_Ici] at hx
      rw [(hderiv (zero_lt_one.trans hx)).deriv]
      exact div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne')))
        (zero_lt_one.trans hx)
    have hlt := hanti le_rfl ht1.le ht1
    rw [h1] at hlt
    dsimp [k] at hlt
    linarith

private lemma sasonVerduZeta_lt_two {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    sasonVerduZeta t < 2 := by
  rw [sasonVerduZeta_def, ite_eq_right ht1.ne,
    div_lt_iff₀ (sub_one_sub_log_pos ht0 ht1.ne)]
  exact (kFn_sign ht0).1 ht1

private lemma two_lt_sasonVerduZeta {t : ℝ} (ht1 : 1 < t) : 2 < sasonVerduZeta t := by
  rw [sasonVerduZeta_def, ite_eq_right ht1.ne',
    lt_div_iff₀ (sub_one_sub_log_pos (zero_lt_one.trans ht1) ht1.ne')]
  exact (kFn_sign (zero_lt_one.trans ht1)).2 ht1

private lemma hasDerivAt_sasonVerduZeta {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt sasonVerduZeta
      ((x - 1) * (x ^ 2 - 1 - 2 * x * Real.log x) / (x * (x - 1 - Real.log x) ^ 2)) x := by
  let g : ℝ → ℝ := fun t ↦ (t - 1) ^ 2 / (t - 1 - Real.log t)
  have hev : sasonVerduZeta =ᶠ[𝓝 x] g := by
    filter_upwards [eventually_ne_nhds hx1] with t ht
    rw [sasonVerduZeta_def, ite_eq_right ht]
  have hden := sub_one_sub_log_pos hx0 hx1
  have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 x := (hasDerivAt_id' x).sub_const (1 : ℝ)
  have hnum : HasDerivAt (fun t ↦ (t - 1) ^ 2) (2 * (x - 1)) x := by
    refine (hsub.pow 2).congr_deriv ?_
    simp [Nat.cast_ofNat]
  have hd : HasDerivAt (fun t ↦ t - 1 - Real.log t) (1 - x⁻¹) x :=
    hsub.sub (Real.hasDerivAt_log hx0.ne')
  refine ((hnum.div hd hden.ne').congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hx0.ne', hden.ne']
  ring

/-- `sasonVerduZeta` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_sasonVerduZeta : StrictMonoOn sasonVerduZeta (Set.Ioi 0) := by
  have hL : StrictMonoOn sasonVerduZeta (Set.Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun x hx ↦ (hasDerivAt_sasonVerduZeta hx.1 hx.2.ne).continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioo] at hx
    rw [(hasDerivAt_sasonVerduZeta hx.1 hx.2.ne).deriv]
    exact div_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) ((hFn_sign hx.1).1 hx.2))
      (mul_pos hx.1 (sq_pos_of_pos (sub_one_sub_log_pos hx.1 hx.2.ne)))
  have hR : StrictMonoOn sasonVerduZeta (Set.Ioi 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
      (fun x hx ↦ (hasDerivAt_sasonVerduZeta (zero_lt_one.trans hx)
        hx.ne').continuousAt.continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_sasonVerduZeta (zero_lt_one.trans hx) hx.ne').deriv]
    exact div_pos
      (mul_pos (sub_pos.mpr hx) ((hFn_sign (zero_lt_one.trans hx)).2 hx))
      (mul_pos (zero_lt_one.trans hx)
        (sq_pos_of_pos (sub_one_sub_log_pos (zero_lt_one.trans hx) hx.ne')))
  intro a ha b hb hab
  rcases lt_trichotomy a 1 with ha1 | rfl | ha1
  · rcases lt_trichotomy b 1 with hb1 | rfl | hb1
    · exact hL ⟨ha, ha1⟩ ⟨hb, hb1⟩ hab
    · rw [sasonVerduZeta_one]; exact sasonVerduZeta_lt_two ha ha1
    · exact (sasonVerduZeta_lt_two ha ha1).trans (two_lt_sasonVerduZeta hb1)
  · rw [sasonVerduZeta_one]; exact two_lt_sasonVerduZeta hab
  · exact hR ha1 (ha1.trans hab) hab

theorem sasonVerduZeta_pos {t : ℝ} (ht : 0 < t) : 0 < sasonVerduZeta t := by
  by_cases ht1 : t = 1
  · subst ht1; simp
  · rw [sasonVerduZeta_def, ite_eq_right ht1]
    exact div_pos (pow_two_pos_of_ne_zero (sub_ne_zero.mpr ht1)) (sub_one_sub_log_pos ht ht1)

theorem two_le_sasonVerduZeta {t : ℝ} (ht : 1 ≤ t) : 2 ≤ sasonVerduZeta t := by
  simpa using strictMonoOn_sasonVerduZeta.monotoneOn zero_lt_one (zero_lt_one.trans_le ht) ht

/-- Pointwise quadratic-vs-KL inequality `(u - 1)^2 ≤ ζ(B) * (u - 1 - log u)` for
`0 < u ≤ B`. -/
private lemma sq_sub_one_le_sasonVerduZeta_mul {u B : ℝ} (hu : 0 < u) (huB : u ≤ B) :
    (u - 1) ^ 2 ≤ sasonVerduZeta B * (u - 1 - Real.log u) := by
  rcases eq_or_ne u 1 with rfl | hu1
  · simp
  · have hden := sub_one_sub_log_pos hu hu1
    have hzu : (u - 1) ^ 2 = sasonVerduZeta u * (u - 1 - Real.log u) := by
      rw [sasonVerduZeta_def, ite_eq_right hu1, div_mul_cancel₀ _ hden.ne']
    rw [hzu]
    exact mul_le_mul_of_nonneg_right
      (strictMonoOn_sasonVerduZeta.monotoneOn hu (hu.trans_le huB) huB) hden.le

/-- Numerical constant upper bound `4 * 17 * ζ(c⋆⁻¹) ≤ 3268` used in `thm:main-support`
(`main.tex:3312`). -/
theorem four_mul_seventeen_mul_sasonVerduZeta_cStar_inv_le :
    4 * 17 * sasonVerduZeta cStar⁻¹ ≤ 3268 := by
  have hcinv_pos : 0 < cStar⁻¹ := inv_pos.mpr cStar_pos
  have hzeta_le : sasonVerduZeta cStar⁻¹ ≤ sasonVerduZeta 44 :=
    strictMonoOn_sasonVerduZeta.monotoneOn hcinv_pos (by norm_num) cStar_inv_lt_44.le
  have hexp4 : (44 : ℝ) < Real.exp 4 := by
    have he := Real.exp_one_gt_d9
    have hp : (44 : ℝ) < (Real.exp 1) ^ 4 := by
      have h1 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      linarith [show (44 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
    simpa [← Real.exp_nat_mul] using hp
  have hlog44 : Real.log 44 < 4 := by
    have h := Real.log_lt_log (by norm_num) hexp4
    rwa [Real.log_exp] at h
  have hzeta44 : sasonVerduZeta 44 < 1849 / 39 := by
    rw [sasonVerduZeta_def, ite_eq_right (by norm_num)]
    have hden_gt : (39 : ℝ) < 44 - 1 - Real.log 44 := by linarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  nlinarith

/-! ### 2. Output $\chi^2$ bound and gap positivity -/

private lemma toReal_klDiv_eq_sum {n : ℕ} {ν₁ ν₂ : Measure ℕ} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (hν₁ : ∀ᵐ y ∂ν₁, y ≤ n) (hν₂ : ∀ y ≤ n, ν₂ {y} ≠ 0) :
    (klDiv ν₁ ν₂).toReal =
      ∑ y ∈ Finset.Iic n, ν₁.real {y} * Real.log (ν₁.real {y} / ν₂.real {y}) := by
  have hac : ν₁ ≪ ν₂ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    refine measure_mono_null (t := {y : ℕ | ¬ y ≤ n}) ?_ (ae_iff.mp hν₁)
    intro y hys hy
    exact hν₂ y hy (measure_mono_null (Set.singleton_subset_iff.mpr hys) hs)
  have hν₁_eq : ν₁ = ∑ y ∈ Finset.Iic n, ν₁ {y} • Measure.dirac y :=
    Measure.ae_mem_finset_iff.mp (hν₁.mono fun _ ↦ Finset.mem_Iic.mpr)
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  have hI : ∫ a, llr ν₁ ν₂ a ∂ν₁ =
      ∫ a, llr ν₁ ν₂ a ∂(∑ y ∈ Finset.Iic n, ν₁ {y} • Measure.dirac y) :=
    congrArg (fun m ↦ ∫ a, llr ν₁ ν₂ a ∂m) hν₁_eq
  rw [hI, integral_finsetSum_measure fun _ _ ↦
    (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    Measure.llr_eq_log_real_div_real_singleton ν₁ ν₂ y (hν₂ y (Finset.mem_Iic.mp hy))
      (measure_ne_top ν₂ _)]
  simp only [Measure.real_def]

/-- Finite-sum KL formula $D(P_{Y_r} \Vert P_{Y^\star})$. -/
theorem toReal_klDiv_refOutputMeasure_optimalOutput_eq_sum (n : ℕ) :
    (klDiv (refOutputMeasure n) (optimalOutput n)).toReal = ∑ y ∈ Finset.Iic n,
      (refOutputMeasure n).real {y} *
        Real.log ((refOutputMeasure n).real {y} / (optimalOutput n).real {y}) :=
  toReal_klDiv_eq_sum
    (refOutputMeasure_def n ▸ ae_le_betaBinomialMeasure n (1 / 2) (1 / 2))
    fun _ hy ↦ optimalOutput_singleton_ne_zero hy

/-- **Proposition (`\label{prop:chi2-output}`, Sason–Verdú inequality,
Eq. `\label{eq:from_chi2_to_kl}`)**: for `1 ≤ n`,
$\chi^2(P_{Y^\star} \Vert P_{Y_r}) \le \zeta(c_\star^{-1})\, D(P_{Y_r} \Vert P_{Y^\star})$. -/
theorem toReal_chiSqDiv_optimalOutput_refOutputMeasure_le_zeta_mul_kl {n : ℕ} (hn : 1 ≤ n) :
    (chiSqDiv (optimalOutput n) (refOutputMeasure n)).toReal ≤
      sasonVerduZeta cStar⁻¹ * (klDiv (refOutputMeasure n) (optimalOutput n)).toReal := by
  have hchi_eq : (chiSqDiv (optimalOutput n) (refOutputMeasure n)).toReal =
      ∑ y ∈ Finset.Iic n, (refOutputMeasure n).real {y} *
        ((optimalOutput n).real {y} / (refOutputMeasure n).real {y} - 1) ^ 2 := by
    rw [← binomialOutput_optimalInput]
    exact toReal_chiSqDiv_binomialOutput_refOutputMeasure_eq_sum n (optimalInput n)
  have hp_sum : ∑ y ∈ Finset.Iic n, (optimalOutput n).real {y} = 1 := by
    rw [← binomialOutput_optimalInput]
    exact sum_Iic_binomialOutput_real_singleton n (optimalInput n)
  have hq_sum : ∑ y ∈ Finset.Iic n, (refOutputMeasure n).real {y} = 1 := by
    rw [← binomialOutput_refInputMeasure]
    exact sum_Iic_binomialOutput_real_singleton n refInputMeasure
  have hkl_eq : (klDiv (refOutputMeasure n) (optimalOutput n)).toReal =
      ∑ y ∈ Finset.Iic n, (refOutputMeasure n).real {y} *
        ((optimalOutput n).real {y} / (refOutputMeasure n).real {y} - 1 -
          Real.log ((optimalOutput n).real {y} / (refOutputMeasure n).real {y})) := by
    rw [toReal_klDiv_refOutputMeasure_optimalOutput_eq_sum]
    have hdiff : ∑ y ∈ Finset.Iic n, (refOutputMeasure n).real {y} *
        ((optimalOutput n).real {y} / (refOutputMeasure n).real {y} - 1) = 0 := by
      have hterm : ∑ y ∈ Finset.Iic n, (refOutputMeasure n).real {y} *
          ((optimalOutput n).real {y} / (refOutputMeasure n).real {y} - 1) =
          ∑ y ∈ Finset.Iic n, ((optimalOutput n).real {y} - (refOutputMeasure n).real {y}) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hq_pos : 0 < (refOutputMeasure n).real {y} := ENNReal.toReal_pos
          ((refOutputMeasure_singleton_ne_zero_iff n y).mpr (Finset.mem_Iic.mp hy))
          (measure_ne_top _ _)
        field_simp [hq_pos.ne']
      rw [hterm, Finset.sum_sub_distrib, hp_sum, hq_sum, sub_self]
    have hsplit : ∑ y ∈ Finset.Iic n, (refOutputMeasure n).real {y} *
        ((optimalOutput n).real {y} / (refOutputMeasure n).real {y} - 1 -
          Real.log ((optimalOutput n).real {y} / (refOutputMeasure n).real {y})) =
        (∑ y ∈ Finset.Iic n, (refOutputMeasure n).real {y} *
          ((optimalOutput n).real {y} / (refOutputMeasure n).real {y} - 1)) +
        ∑ y ∈ Finset.Iic n, (refOutputMeasure n).real {y} *
          Real.log ((refOutputMeasure n).real {y} / (optimalOutput n).real {y}) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hp_pos := optimalOutput_real_singleton_pos (Finset.mem_Iic.mp hy)
      have hq_pos : 0 < (refOutputMeasure n).real {y} := ENNReal.toReal_pos
        ((refOutputMeasure_singleton_ne_zero_iff n y).mpr (Finset.mem_Iic.mp hy))
        (measure_ne_top _ _)
      rw [show (optimalOutput n).real {y} / (refOutputMeasure n).real {y} =
          ((refOutputMeasure n).real {y} / (optimalOutput n).real {y})⁻¹ by
          field_simp [hp_pos.ne', hq_pos.ne'],
        Real.log_inv]
      ring
    rw [hsplit, hdiff, zero_add]
  rw [hchi_eq, hkl_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy ↦ ?_
  have hyn := Finset.mem_Iic.mp hy
  have hp_pos := optimalOutput_real_singleton_pos hyn
  have hq_pos : 0 < (refOutputMeasure n).real {y} := ENNReal.toReal_pos
    ((refOutputMeasure_singleton_ne_zero_iff n y).mpr hyn) (measure_ne_top _ _)
  have hu_pos : 0 < (optimalOutput n).real {y} / (refOutputMeasure n).real {y} :=
    div_pos hp_pos hq_pos
  have hu_le : (optimalOutput n).real {y} / (refOutputMeasure n).real {y} ≤ cStar⁻¹ :=
    (div_le_iff₀ hq_pos).mpr (optimalOutput_real_singleton_le_cStar_inv_mul_refOutputMeasure hn hyn)
  have hpt := mul_le_mul_of_nonneg_left
    (sq_sub_one_le_sasonVerduZeta_mul hu_pos hu_le) hq_pos.le
  nlinarith

/-- **Proposition (`\label{prop:chi2-output}`, Eq. `\label{eq:upper_gap_implicit}`)**: for
`1 ≤ n`, $\chi^2(P_{Y^\star} \Vert P_{Y_r}) \le \zeta(c_\star^{-1}) \, \mathrm{Gap}(n)$. -/
theorem toReal_chiSqDiv_optimalOutput_refOutputMeasure_le_gap {n : ℕ} (hn : 1 ≤ n) :
    (chiSqDiv (optimalOutput n) (refOutputMeasure n)).toReal ≤
      sasonVerduZeta cStar⁻¹ * capacityGap n :=
  (toReal_chiSqDiv_optimalOutput_refOutputMeasure_le_zeta_mul_kl hn).trans
    (mul_le_mul_of_nonneg_left (toReal_klDiv_refOutputMeasure_optimalOutput_le n)
      (sasonVerduZeta_pos (inv_pos.mpr cStar_pos)).le)

/-- **Proposition (`\label{prop:chi2-output}`, Eq. `\label{eq:upper_chi2}`)**: for `444 ≤ n`,
$\chi^2(P_{Y^\star} \Vert P_{Y_r}) \le \zeta(c_\star^{-1}) \cdot 17 / \log(n\pi / (2e))$. -/
theorem toReal_chiSqDiv_optimalOutput_refOutputMeasure_le_seventeen {n : ℕ} (hn : 444 ≤ n) :
    (chiSqDiv (optimalOutput n) (refOutputMeasure n)).toReal ≤
      sasonVerduZeta cStar⁻¹ * (17 / Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1))) :=
  (toReal_chiSqDiv_optimalOutput_refOutputMeasure_le_gap (by omega)).trans
    (mul_le_mul_of_nonneg_left (capacityGap_le_seventeen_div_log hn)
      (sasonVerduZeta_pos (inv_pos.mpr cStar_pos)).le)

/-- Every singleton has `refInputMeasure` mass zero because `arcsineMeasure` has no atoms. -/
theorem refInputMeasure_singleton_zero (x : unitInterval) : refInputMeasure {x} = 0 := by
  have hpre : (Subtype.val : unitInterval → ℝ) ⁻¹' {(x : ℝ)} = {x} := by
    ext y; simp [Subtype.ext_iff]
  have hmap := congrArg (fun m : Measure ℝ ↦ m {(x : ℝ)}) map_subtype_val_refInputMeasure
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton (x : ℝ)), hpre] at hmap
  exact hmap.trans (measure_singleton (x : ℝ))

/-- `refInputMeasure` cannot have finite support. -/
theorem not_finite_support_refInputMeasure : ¬ refInputMeasure.support.Finite := by
  intro hfin
  have hzero : refInputMeasure = 0 := by
    rw [eq_sum_dirac_of_finite_support hfin]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [refInputMeasure_singleton_zero x, zero_smul]
  have huniv := measure_univ (μ := refInputMeasure)
  rw [hzero] at huniv
  simp at huniv

/-- `refInputMeasure` is never a CAID for `1 ≤ n`. -/
theorem not_isCAID_refInputMeasure {n : ℕ} (hn : 1 ≤ n) : ¬ IsCAID n refInputMeasure :=
  fun h ↦ not_finite_support_refInputMeasure (h.finite_support hn)

/-- Strict positivity $\mathrm{Gap}(n) > 0$ for every `n ≥ 1`. -/
theorem capacityGap_pos {n : ℕ} (hn : 1 ≤ n) : 0 < capacityGap n :=
  lt_of_le_of_ne (capacityGap_nonneg n) fun h0 ↦
    not_isCAID_refInputMeasure hn ((isCAID_def n refInputMeasure).mpr
      ⟨instIsProbabilityMeasureRefInputMeasure, by rw [capacityGap_def] at h0; linarith⟩)

/-! ### 3. Main support lower bound -/

/-- Support lower bound $B(n) = \frac{1}{8} \min\left\{\sqrt{n \log^+\frac{1}{4 \zeta(c_\star^{-1})
\mathrm{Gap}(n)}}, n\right\}$ in Theorem `\label{thm:main-support}`. -/
noncomputable def supportLowerBoundBn (n : ℕ) : ℝ :=
  (1 / 8 : ℝ) * min
    √((n : ℝ) * max 0 (Real.log (1 / (4 * sasonVerduZeta cStar⁻¹ * capacityGap n)))) (n : ℝ)

theorem supportLowerBoundBn_def (n : ℕ) :
    supportLowerBoundBn n = (1 / 8 : ℝ) * min
      √((n : ℝ) * max 0 (Real.log (1 / (4 * sasonVerduZeta cStar⁻¹ * capacityGap n))))
      (n : ℝ) := by rfl

theorem supportLowerBoundBn_nonneg (n : ℕ) : 0 ≤ supportLowerBoundBn n := by
  rw [supportLowerBoundBn_def]
  exact mul_nonneg (by norm_num) (le_min (Real.sqrt_nonneg _) (Nat.cast_nonneg n))

/-- The $B(n)$ branch of Theorem `\label{thm:main-support}`: for `1 ≤ n`,
$B(n) \le |\mathrm{supp}(P_{X^\star})|$. -/
theorem supportLowerBoundBn_le_support_ncard {n : ℕ} (hn : 1 ≤ n) :
    supportLowerBoundBn n ≤ ((optimalInput n).support.ncard : ℝ) := by
  let δ : ℝ := sasonVerduZeta cStar⁻¹ * capacityGap n
  have hzeta_pos : 0 < sasonVerduZeta cStar⁻¹ := sasonVerduZeta_pos (inv_pos.mpr cStar_pos)
  have hgap_pos : 0 < capacityGap n := capacityGap_pos hn
  have hδ_pos : 0 < δ := mul_pos hzeta_pos hgap_pos
  rcases lt_or_ge δ (1 / 4) with hδ | hδ
  · have harg_gt : 1 < 1 / (4 * δ) := by
      rw [one_lt_div (mul_pos (by norm_num) hδ_pos)]; linarith
    have hlog_pos : 0 < Real.log (1 / (4 * δ)) := Real.log_pos harg_gt
    have hchi : (chiSqDiv (binomialOutput n (optimalInput n)) (refOutputMeasure n)).toReal ≤ δ := by
      rw [binomialOutput_optimalInput]
      exact toReal_chiSqDiv_optimalOutput_refOutputMeasure_le_gap hn
    have hsup := support_ncard_ge_of_chiSqDiv_le (finite_support_optimalInput hn) ⟨hδ_pos, hδ⟩ hchi
    rw [supportLowerBoundBn_def,
      show 4 * sasonVerduZeta cStar⁻¹ * capacityGap n = 4 * δ by dsimp [δ]; ring,
      max_eq_right hlog_pos.le]
    exact hsup
  · have harg_le : 1 / (4 * δ) ≤ 1 := by
      rw [div_le_one (mul_pos (by norm_num) hδ_pos)]; linarith
    have hlog_np : Real.log (1 / (4 * δ)) ≤ 0 :=
      Real.log_nonpos (div_nonneg zero_le_one (mul_pos (by norm_num) hδ_pos).le) harg_le
    have hbn0 : supportLowerBoundBn n = 0 := by
      rw [supportLowerBoundBn_def,
        show 4 * sasonVerduZeta cStar⁻¹ * capacityGap n = 4 * δ by dsimp [δ]; ring,
        max_eq_left hlog_np, mul_zero, Real.sqrt_zero, min_eq_left (Nat.cast_nonneg n), mul_zero]
    rw [hbn0]
    exact Nat.cast_nonneg _

/-- **Theorem (`\label{thm:main-support}`, Eq. `\label{eq:explicit-support}`)**: for every `1 ≤ n`,
$|\mathrm{supp}(P_{X^\star})| \ge \max\{2, \exp(C(n)), B(n)\}$. -/
theorem support_ncard_optimalInput_ge {n : ℕ} (hn : 1 ≤ n) :
    max (2 : ℝ) (max (Real.exp (binomialCapacity n)) (supportLowerBoundBn n)) ≤
      ((optimalInput n).support.ncard : ℝ) := by
  have h2 : (2 : ℝ) ≤ ((optimalInput n).support.ncard : ℝ) := by
    have h01 : (0 : I) ≠ 1 := fun h ↦ zero_ne_one (congrArg Subtype.val h)
    have hsub := Set.ncard_le_ncard
      ((isCAID_optimalInput n).pair_zero_one_subset_support hn) (finite_support_optimalInput hn)
    rw [Set.ncard_pair h01] at hsub
    exact_mod_cast hsub
  exact max_le h2 (max_le (exp_binomialCapacity_le_support_ncard hn)
    (supportLowerBoundBn_le_support_ncard hn))

/-- Explicit `n ≥ 444` lower bound on $B(n)$ (`\label{thm:main-support}`, second display). -/
theorem supportLowerBoundBn_ge_of_444_le {n : ℕ} (hn : 444 ≤ n) :
    (1 / 8 : ℝ) * min √((n : ℝ) * max 0
        (Real.log (Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268))) (n : ℝ) ≤
      supportLowerBoundBn n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn444 : (444 : ℝ) ≤ n := mod_cast hn
  have hpi := Real.pi_gt_d4
  have he := Real.exp_one_lt_d9
  have hK : (1 : ℝ) < (n : ℝ) * Real.pi / (2 * Real.exp 1) := by
    rw [one_lt_div (by positivity)]; nlinarith
  have hlogK : 0 < Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) := Real.log_pos hK
  have hzeta := sasonVerduZeta_pos (inv_pos.mpr cStar_pos)
  have hgap := capacityGap_pos (by omega : 1 ≤ n)
  have hden_pos : 0 < 4 * sasonVerduZeta cStar⁻¹ * capacityGap n := by positivity
  have hden_le : 4 * sasonVerduZeta cStar⁻¹ * capacityGap n ≤
      3268 / Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) := by
    have h1 : 4 * sasonVerduZeta cStar⁻¹ * capacityGap n ≤
        (4 * 17 * sasonVerduZeta cStar⁻¹) / Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) := by
      have hg := mul_le_mul_of_nonneg_left (capacityGap_le_seventeen_div_log hn)
        (by positivity : 0 ≤ 4 * sasonVerduZeta cStar⁻¹)
      simpa only [mul_div_assoc', show 4 * sasonVerduZeta cStar⁻¹ * 17 =
        4 * 17 * sasonVerduZeta cStar⁻¹ by ring] using hg
    exact h1.trans (div_le_div_of_nonneg_right
      four_mul_seventeen_mul_sasonVerduZeta_cStar_inv_le hlogK.le)
  have hinv_le : Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268 ≤
      1 / (4 * sasonVerduZeta cStar⁻¹ * capacityGap n) := by
    have h := one_div_le_one_div_of_le hden_pos hden_le
    simpa only [one_div_div] using h
  have hlog_le : Real.log (Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268) ≤
      Real.log (1 / (4 * sasonVerduZeta cStar⁻¹ * capacityGap n)) :=
    Real.log_le_log (div_pos hlogK (by norm_num)) hinv_le
  rw [supportLowerBoundBn_def]
  exact mul_le_mul_of_nonneg_left (min_le_min_right (n : ℝ)
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (max_le_max_left 0 hlog_le) hn_pos.le)))
    (by norm_num)

/-- Combined `444 ≤ n` explicit support lower bound from Theorem `\label{thm:main-support}`. -/
theorem support_ncard_optimalInput_ge_444 {n : ℕ} (hn : 444 ≤ n) :
    (1 / 8 : ℝ) * min √((n : ℝ) * max 0
        (Real.log (Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268))) (n : ℝ) ≤
      ((optimalInput n).support.ncard : ℝ) :=
  (supportLowerBoundBn_ge_of_444_le hn).trans (supportLowerBoundBn_le_support_ncard (by omega))

/-- **Corollary (`\label{cor:expC_LB}`, Eq. `\label{eq:expC_LB}`)**: for every `1 ≤ n`,
$|\mathrm{supp}(P_{X^\star})| \ge \exp(\underline{C}(n))$. -/
theorem exp_capacityAsympLB_le_support_ncard {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (capacityAsympLB n) ≤ ((optimalInput n).support.ncard : ℝ) :=
  (Real.exp_le_exp.mpr (capacityAsympLB_le_binomialCapacity hn)).trans
    (exp_binomialCapacity_le_support_ncard hn)

private lemma eventually_mul_sqrt_mul_log_log_le_supportLowerBoundBn :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * √((n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ supportLowerBoundBn n := by
  refine ⟨1 / 16, by norm_num, ?_⟩
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2_atTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hev_n : ∀ᶠ n : ℕ in atTop, 444 ≤ n := eventually_ge_atTop 444
  have hev_lb1 : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) * Real.pi / (2 * Real.exp 1) := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn4 : (4 : ℝ) ≤ n := mod_cast hn
    have hpi := Real.pi_gt_d4
    have he := Real.exp_one_lt_d9
    have hsq : √(n : ℝ) ≤ (n : ℝ) * Real.pi / (2 * Real.exp 1) := by
      have h2 : (2 : ℝ) ≤ √(n : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [Real.mul_self_sqrt hn_pos.le]
    rwa [← Real.sqrt_eq_rpow]
  have hev_log_big : ∀ᶠ n : ℕ in atTop,
      (1 : ℝ) + Real.log (2 * 3268) ≤ (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) := by
    filter_upwards [hlog2_atTop.eventually_ge_atTop (2 * ((1 : ℝ) + Real.log (2 * 3268)))] with
      n hn
    calc (1 : ℝ) + Real.log (2 * 3268)
        = (1 / 2 : ℝ) * (2 * ((1 : ℝ) + Real.log (2 * 3268))) := by ring
      _ ≤ (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hn (by norm_num)
  filter_upwards [hev_n, hev_lb1, hev_log_big, eventually_ge_atTop 3] with
    n hn444 hsq_lb hlog_big hn3
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_ge : (1 : ℝ) < Real.log (n : ℝ) := by
    have hn3r : (3 : ℝ) ≤ n := mod_cast hn3
    have h3 : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) h3
  have hpi_lt : Real.pi < 2 * Real.exp 1 := by linarith [Real.pi_lt_d4, Real.exp_one_gt_d9]
  have hK_lt : (n : ℝ) * Real.pi / (2 * Real.exp 1) < (n : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; nlinarith
  have hK_pos : 0 < (n : ℝ) * Real.pi / (2 * Real.exp 1) := by positivity
  have hlogK_half : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤
      Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) hsq_lb
    rwa [Real.log_rpow hn_pos] at h
  have hlogK_pos : 0 < Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) := by
    linarith [hlogn_ge, hlogK_half]
  have hlog_step : (1 / 2 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
      Real.log (Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268) := by
    have h1 : (Real.log (n : ℝ)) / (2 * 3268) ≤
        Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268 := by linarith
    have h2 := Real.log_le_log (div_pos (zero_lt_one.trans hlogn_ge) (by norm_num)) h1
    rw [Real.log_div (zero_lt_one.trans hlogn_ge).ne' (by norm_num)] at h2
    linarith
  have hlog_ub : Real.log (Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268) ≤ (n : ℝ) := by
    have h1 : Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268 ≤ Real.log (n : ℝ) := by
      have hk := Real.log_lt_log hK_pos hK_lt
      have hpos_div := div_le_self hlogK_pos.le (by norm_num : (1 : ℝ) ≤ 3268)
      linarith
    have h2 := Real.log_le_log (div_pos hlogK_pos (by norm_num)) h1
    have h3 := Real.log_le_sub_one_of_pos (zero_lt_one.trans hlogn_ge)
    have h4 := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hmin_lb : (1 / 2 : ℝ) * √((n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
      min √((n : ℝ) * max 0
        (Real.log (Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268))) (n : ℝ) := by
    have hsqrt_le_n : √((n : ℝ) * max 0
        (Real.log (Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268))) ≤ (n : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨hn_pos.le, ?_⟩
      have hmax_le : max 0 (Real.log (Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268)) ≤
          (n : ℝ) := max_le hn_pos.le hlog_ub
      nlinarith
    rw [min_eq_left hsqrt_le_n]
    have hle1 : (1 / 4 : ℝ) * ((n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
        (n : ℝ) * max 0 (Real.log (Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268)) := by
      have h14 : (1 / 4 : ℝ) * Real.log (Real.log (n : ℝ)) ≤
          max 0 (Real.log (Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268)) :=
        (mul_le_mul_of_nonneg_right (by norm_num) (Real.log_pos hlogn_ge).le).trans
          (hlog_step.trans (le_max_right 0 _))
      nlinarith
    have hsq := Real.sqrt_le_sqrt hle1
    rw [Real.sqrt_mul (by norm_num), show √(1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hsq
    exact hsq
  have h16 : (1 / 16 : ℝ) * √((n : ℝ) * Real.log (Real.log (n : ℝ))) ≤
      (1 / 8 : ℝ) * min √((n : ℝ) * max 0
        (Real.log (Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) / 3268))) (n : ℝ) := by
    linarith
  exact h16.trans (supportLowerBoundBn_ge_of_444_le hn444)

/-- Asymptotic growth bound (Section `\label{sec:lower_bound_support}` remark): eventually
`c * √(n * log (log n)) ≤ |(optimalInput n).support|` for a positive constant `c`. -/
theorem eventually_mul_sqrt_mul_log_log_le_support_ncard :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * √((n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ ((optimalInput n).support.ncard : ℝ) := by
  obtain ⟨c, hc, hev⟩ := eventually_mul_sqrt_mul_log_log_le_supportLowerBoundBn
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn h1
  exact hn.trans (supportLowerBoundBn_le_support_ncard h1)

/-- Asymptotic `=O[atTop]` formulation of $|\mathrm{supp}(P_{X^\star})| \ge \Omega(\sqrt{n \log \log
n})$. -/
theorem sqrt_mul_log_log_isBigO_support_ncard :
    (fun n : ℕ ↦ √((n : ℝ) * Real.log (Real.log (n : ℝ)))) =O[atTop]
      (fun n : ℕ ↦ ((optimalInput n).support.ncard : ℝ)) := by
  obtain ⟨c, hc, hev⟩ := eventually_mul_sqrt_mul_log_log_le_support_ncard
  refine IsBigO.of_bound c⁻¹ ?_
  filter_upwards [hev] with n hn
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (le_inv_mul_iff₀ hc).mpr hn

/-- Joint intended-domain non-vacuity for Proposition `\label{prop:chi2-output}` and Theorem
`\label{thm:main-support}`: at `n = 2`, `capacityGap 2 > 0`, `χ²(P_{Y⋆} ‖ P_{Y_r}) > 0`, and
all support/output bounds hold jointly; moreover for large `n ≥ 444`, `supportLowerBoundBn n`
strictly dominates `exp (binomialCapacity n)`. -/
theorem support_lower_bound_nonvacuous :
    (0 < capacityGap 2 ∧ 0 < (chiSqDiv (optimalOutput 2) (refOutputMeasure 2)).toReal ∧
      (chiSqDiv (optimalOutput 2) (refOutputMeasure 2)).toReal ≤
        sasonVerduZeta cStar⁻¹ * capacityGap 2 ∧
      max (2 : ℝ) (max (Real.exp (binomialCapacity 2)) (supportLowerBoundBn 2)) ≤
        ((optimalInput 2).support.ncard : ℝ)) ∧
    ∃ n : ℕ, 444 ≤ n ∧ Real.exp (binomialCapacity n) < supportLowerBoundBn n ∧
      supportLowerBoundBn n ≤ ((optimalInput n).support.ncard : ℝ) := by
  have hchi2_pos : 0 < (chiSqDiv (optimalOutput 2) (refOutputMeasure 2)).toReal := by
    have hopt2 : (optimalOutput 2).real {0} = 8 / 17 := optimalOutput_two_real.1
    have href2 : (refOutputMeasure 2).real {0} = 3 / 8 := by
      rw [refOutputMeasure_real_singleton (by decide : 0 ≤ 2)]
      simp only [Nat.cast_zero, zero_add, tsub_zero, Nat.cast_ofNat]
      rw [show (2 : ℝ) + 1 / 2 = (1 / 2 + 1) + 1 by ring,
        Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq, Real.Gamma_one,
        show (2 : ℝ) + 1 = 2 + 1 by rfl, Real.Gamma_add_one (by norm_num), Real.Gamma_two]
      have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      field_simp [Real.pi_ne_zero]
      nlinarith
    have hne : optimalOutput 2 ≠ refOutputMeasure 2 := fun h ↦ by
      have := congrArg (fun m : Measure ℕ ↦ m.real {0}) h
      linarith
    have hchi_ne0 : chiSqDiv (optimalOutput 2) (refOutputMeasure 2) ≠ 0 := by
      rwa [ne_eq, chiSqDiv_eq_zero_iff]
    rw [← binomialOutput_optimalInput] at hchi_ne0 ⊢
    exact ENNReal.toReal_pos hchi_ne0 (chiSqDiv_binomialOutput_refOutputMeasure_ne_top 2 _)
  have hlarge : ∃ n : ℕ, 444 ≤ n ∧ Real.exp (binomialCapacity n) < supportLowerBoundBn n ∧
      supportLowerBoundBn n ≤ ((optimalInput n).support.ncard : ℝ) := by
    let M : ℝ := 2 * √(Real.pi / (2 * Real.exp 1))
    have hev_exp : ∀ᶠ n : ℕ in atTop, Real.exp (binomialCapacity n) ≤ M * √(n : ℝ) := by
      have hsub := (isLittleO_one_iff ℝ).mp isLittleO_binomialCapacity_sub_log
      filter_upwards [(tendsto_order.mp hsub).2 (Real.log 2) (Real.log_pos one_lt_two),
        eventually_ge_atTop 1] with n hn_lt hn1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hM_eq : Real.log (M * √(n : ℝ)) =
          Real.log 2 + (1 / 2 : ℝ) * Real.log ((n : ℝ) * Real.pi / (2 * Real.exp 1)) := by
        have hp : 0 < √(Real.pi / (2 * Real.exp 1)) := Real.sqrt_pos.mpr (by positivity)
        have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
        dsimp [M]
        rw [mul_assoc, Real.log_mul two_pos.ne' (mul_pos hp hsn).ne',
          ← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / (2 * Real.exp 1)),
          Real.log_sqrt (by positivity), div_mul_eq_mul_div, mul_comm Real.pi (n : ℝ)]
        ring
      have hcap_le : binomialCapacity n ≤ Real.log (M * √(n : ℝ)) := by
        rw [hM_eq]; linarith [hn_lt]
      exact (Real.exp_le_exp.mpr hcap_le).trans_eq (Real.exp_log (by positivity))
    obtain ⟨c, hc, hev_bn⟩ := eventually_mul_sqrt_mul_log_log_le_supportLowerBoundBn
    have hlog2_atTop : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hev_big := hlog2_atTop.eventually_gt_atTop ((M / c) ^ 2)
    obtain ⟨n, hn444, hn_exp, hn_bn, hn_log⟩ :=
      ((eventually_ge_atTop 444).and (hev_exp.and (hev_bn.and hev_big))).exists
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hM_lt : M < c * √(Real.log (Real.log (n : ℝ))) := by
      have hsq : M / c < √(Real.log (Real.log (n : ℝ))) :=
        Real.lt_sqrt_of_sq_lt hn_log
      exact ((div_lt_iff₀ hc).mp hsq).trans_eq (mul_comm _ _)
    have hlt_bn : Real.exp (binomialCapacity n) < supportLowerBoundBn n := by
      have h1 : M * √(n : ℝ) < c * √((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
        calc M * √(n : ℝ)
            < (c * √(Real.log (Real.log (n : ℝ)))) * √(n : ℝ) :=
              mul_lt_mul_of_pos_right hM_lt (Real.sqrt_pos.mpr hn_pos)
          _ = c * √((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
              rw [Real.sqrt_mul hn_pos.le]; ring
      exact (hn_exp.trans_lt h1).trans_le hn_bn
    exact ⟨n, hn444, hlt_bn, supportLowerBoundBn_le_support_ncard (by omega)⟩
  refine ⟨⟨capacityGap_pos (by decide), hchi2_pos,
    toReal_chiSqDiv_optimalOutput_refOutputMeasure_le_gap (by decide),
    support_ncard_optimalInput_ge (by decide)⟩, hlarge⟩

end Papers.arxiv_2607_02683
