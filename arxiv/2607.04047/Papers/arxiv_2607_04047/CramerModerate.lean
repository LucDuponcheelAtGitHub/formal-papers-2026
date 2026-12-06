module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Han Huang, Boris Hanin, "Top Singular
   Value in Sum-Products of Random Matrices", arXiv:2607.04047,
   https://arxiv.org/abs/2607.04047. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.KmtCramerTilt
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_04047.StdNormalTails

import PaperLib.Probability.Concentration.KmtQuantileCoupling
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Uniform Cramér-Type Moderate Deviation Theorem

This module establishes the uniform Cramér-type moderate deviation theorem for standardized
independent and identically distributed sums under a uniform exponential-moment bound
$\mathbb{E}[e^{t_0 |V_1|}] \le c$, using the standard normal tail API from
`Papers.arxiv_2607_04047.StdNormalTails`, verified under standard Lean axioms.

## Main declarations

* **Uniform cumulant tilting parameters**: `integrable_exp_abs_of_pos_neg`,
  `exists_uniform_kmtTiltParams`.
* **Cramér-type moderate deviation theorems**: `cramer_moderate_deviation_pos`,
  `cramer_moderate_deviation_neg`, `cramer_moderate_deviation`,
  `cramer_moderate_deviation_iid_pos`, `cramer_moderate_deviation_iid_neg`,
  `exists_cramer_moderate_deviation_witness`.

## Source correspondence

* Exponential moment condition and Cramér-type moderate deviation theorem (upper and lower tails):
  `51_REM_CLT_proof.tex` (`\label{eq:cramer:condition}`, lines 4–60) and `5_REM_moderate_proof.tex`
  (lines 12–13).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators NNReal ENNReal Topology

namespace Papers.arxiv_2607_04047

/-! ### 1. Uniform `KmtTiltParams` from Exponential Moment Bound $\mathbb{E}[e^{t_0 |V|}] \le c$ -/

section UniformKmtTiltParams

/-- Two-sided Laplace-transform bound: if $e^{t_0 X}$ and $e^{-t_0 X}$ are integrable with
expectations bounded by $c_+$ and $c_-$, then $e^{t_0 |X|}$ is integrable with expectation bounded
by $c_+ + c_-$. -/
theorem integrable_exp_abs_of_pos_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {t₀ c₁ c₂ : ℝ} (hX : AEMeasurable X P)
    (hpos : Integrable (fun ω ↦ Real.exp (t₀ * X ω)) P)
    (hneg : Integrable (fun ω ↦ Real.exp (-t₀ * X ω)) P)
    (hb₁ : ∫ ω, Real.exp (t₀ * X ω) ∂P ≤ c₁)
    (hb₂ : ∫ ω, Real.exp (-t₀ * X ω) ∂P ≤ c₂) :
    Integrable (fun ω ↦ Real.exp (t₀ * |X ω|)) P ∧
      ∫ ω, Real.exp (t₀ * |X ω|) ∂P ≤ c₁ + c₂ := by
  have hpt : ∀ ω : Ω, Real.exp (t₀ * |X ω|) ≤
      Real.exp (t₀ * X ω) + Real.exp (-t₀ * X ω) := fun ω ↦ by
    rcases le_total 0 (X ω) with h0 | h0
    · rw [abs_of_nonneg h0]
      linarith [Real.exp_pos (-t₀ * X ω)]
    · rw [abs_of_nonpos h0, mul_neg, ← neg_mul]
      linarith [Real.exp_pos (t₀ * X ω)]
  have hint : Integrable (fun ω ↦ Real.exp (t₀ * |X ω|)) P :=
    (hpos.add hneg).mono'
      (Real.continuous_exp.measurable.comp_aemeasurable
        ((continuous_abs.measurable.comp_aemeasurable hX).const_mul t₀)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hpt ω)
  refine ⟨hint, ?_⟩
  calc ∫ ω, Real.exp (t₀ * |X ω|) ∂P
      ≤ ∫ ω, (Real.exp (t₀ * X ω) + Real.exp (-t₀ * X ω)) ∂P :=
        integral_mono hint (hpos.add hneg) hpt
    _ = (∫ ω, Real.exp (t₀ * X ω) ∂P) + ∫ ω, Real.exp (-t₀ * X ω) ∂P := integral_add hpos hneg
    _ ≤ c₁ + c₂ := add_le_add hb₁ hb₂

private lemma nonneg_pow_bound_of_deriv_le {g : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (hg0 : g 0 = 0)
    (hgdiff : ∀ x ∈ Icc 0 t, DifferentiableAt ℝ g x)
    (hgderiv : ∀ x ∈ Icc 0 t, deriv g x ≤ C * x ^ k) :
    g t ≤ C / ((k + 1 : ℕ) : ℝ) * t ^ (k + 1) := by
  let φ (x : ℝ) : ℝ := g x - C / ((k + 1 : ℕ) : ℝ) * x ^ (k + 1)
  have hφ_mono : AntitoneOn φ (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun x hx ↦ ((hgdiff x hx).sub (by fun_prop)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ((hgdiff x (interior_subset hx)).sub (by fun_prop)).differentiableWithinAt)
      (fun x hx ↦ ?_)
    have hx' : x ∈ Icc 0 t := interior_subset hx
    have hd : HasDerivAt φ (deriv g x - C * x ^ k) x := by
      have h1' := (hgdiff x hx').hasDerivAt
      have h2' : HasDerivAt (fun y : ℝ ↦ C / ((k + 1 : ℕ) : ℝ) * y ^ (k + 1)) (C * x ^ k) x := by
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hpow := (hasDerivAt_pow (k + 1) x).const_mul (C / ((k + 1 : ℕ) : ℝ))
        convert hpow using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hkpos]
      exact h1'.sub h2'
    rw [hd.deriv]; linarith [hgderiv x hx']
  have hle := hφ_mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  dsimp only [φ] at hle
  rw [hg0, zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero] at hle
  linarith

private lemma abs_le_pow_of_abs_deriv_le {f : ℝ → ℝ} {a C : ℝ} (ha : 0 < a) (k : ℕ)
    (hf0 : f 0 = 0)
    (hdiff : ∀ x ∈ Icc (-a) a, DifferentiableAt ℝ f x)
    (hderiv : ∀ x ∈ Icc (-a) a, |deriv f x| ≤ C * |x| ^ k) {h : ℝ} (hh : |h| ≤ a) :
    |f h| ≤ C / ((k + 1 : ℕ) : ℝ) * |h| ^ (k + 1) := by
  have hderiv_neg (x : ℝ) (hx : x ∈ Icc (-a) a) :
      deriv (fun y ↦ -f y) x = -deriv f x :=
    ((hdiff x hx).hasDerivAt.neg).deriv
  have hderiv_comp_neg (x : ℝ) (hx : -x ∈ Icc (-a) a) :
      deriv (fun y ↦ f (-y)) x = -deriv f (-x) := by
    have hd : HasDerivAt (fun y ↦ f (-y)) (deriv f (-x) * (-1)) x :=
      HasDerivAt.comp x (hdiff (-x) hx).hasDerivAt (hasDerivAt_neg x)
    simpa only [mul_neg_one] using hd.deriv
  have hderiv_neg_comp_neg (x : ℝ) (hx : -x ∈ Icc (-a) a) :
      deriv (fun y ↦ -f (-y)) x = deriv f (-x) := by
    have hd : HasDerivAt (fun y ↦ -f (-y)) (-(deriv f (-x) * (-1))) x :=
      (HasDerivAt.comp x (hdiff (-x) hx).hasDerivAt (hasDerivAt_neg x)).neg
    simpa only [mul_neg_one, neg_neg] using hd.deriv
  rcases le_total 0 h with h0 | h0
  · have hha : h ≤ a := (abs_le.mp hh).2
    rw [abs_of_nonneg h0]
    have hup : f h ≤ C / ((k + 1 : ℕ) : ℝ) * h ^ (k + 1) :=
      nonneg_pow_bound_of_deriv_le h0 k hf0
        (fun x hx ↦ hdiff x ⟨by linarith [hx.1], hx.2.trans hha⟩)
        (fun x hx ↦ (le_abs_self _).trans <|
          (hderiv x ⟨by linarith [hx.1], hx.2.trans hha⟩).trans_eq (by rw [abs_of_nonneg hx.1]))
    have hlo : -f h ≤ C / ((k + 1 : ℕ) : ℝ) * h ^ (k + 1) :=
      nonneg_pow_bound_of_deriv_le (g := fun y ↦ -f y) h0 k (by simp [hf0])
        (fun x hx ↦ (hdiff x ⟨by linarith [hx.1], hx.2.trans hha⟩).neg)
        (fun x hx ↦ by
          rw [hderiv_neg x ⟨by linarith [hx.1], hx.2.trans hha⟩]
          exact (neg_le_abs _).trans <|
            (hderiv x ⟨by linarith [hx.1], hx.2.trans hha⟩).trans_eq (by rw [abs_of_nonneg hx.1]))
    exact abs_le.mpr ⟨by linarith, hup⟩
  · have hnh0 : 0 ≤ -h := neg_nonneg.mpr h0
    have hnha : -h ≤ a := by linarith [(abs_le.mp hh).1]
    rw [abs_of_nonpos h0]
    have hup : f h ≤ C / ((k + 1 : ℕ) : ℝ) * (-h) ^ (k + 1) := by
      have := nonneg_pow_bound_of_deriv_le hnh0 k (g := fun y ↦ f (-y)) (by simp [hf0])
        (fun x hx ↦ (hdiff (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x (by fun_prop))
        (fun x hx ↦ by
          rw [hderiv_comp_neg x ⟨by linarith [hx.2], by linarith [hx.1]⟩]
          calc -deriv f (-x) ≤ |deriv f (-x)| := neg_le_abs _
            _ ≤ C * |-x| ^ k := hderiv (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
            _ = C * x ^ k := by rw [abs_neg, abs_of_nonneg hx.1])
      simpa only [neg_neg] using this
    have hlo : -f h ≤ C / ((k + 1 : ℕ) : ℝ) * (-h) ^ (k + 1) := by
      have := nonneg_pow_bound_of_deriv_le hnh0 k (g := fun y ↦ -f (-y)) (by simp [hf0])
        (fun x hx ↦ ((hdiff (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x
          (by fun_prop)).neg)
        (fun x hx ↦ by
          rw [hderiv_neg_comp_neg x ⟨by linarith [hx.2], by linarith [hx.1]⟩]
          calc deriv f (-x) ≤ |deriv f (-x)| := le_abs_self _
            _ ≤ C * |-x| ^ k := hderiv (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
            _ = C * x ^ k := by rw [abs_neg, abs_of_nonneg hx.1])
      simpa only [neg_neg] using this
    exact abs_le.mpr ⟨by linarith, hup⟩

private lemma iteratedDeriv_three_cgf_id_eq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {v : ℝ} (hv : v ∈ interior (integrableExpSet id ν)) :
    iteratedDeriv 3 (cgf id ν) v =
      (∫ x, x ^ 3 * Real.exp (v * x) ∂ν) / mgf id ν v -
        3 * ((∫ x, x * Real.exp (v * x) ∂ν) / mgf id ν v) *
          ((∫ x, x ^ 2 * Real.exp (v * x) ∂ν) / mgf id ν v) +
        2 * ((∫ x, x * Real.exp (v * x) ∂ν) / mgf id ν v) ^ 3 := by
  have hint_v : Integrable (fun x : ℝ ↦ Real.exp (v * x)) ν := interior_subset hv
  have hg₀_pos : 0 < mgf id ν v := mgf_pos' (IsProbabilityMeasure.ne_zero ν) hint_v
  have hmem : ∀ᶠ u in 𝓝 v, u ∈ interior (integrableExpSet id ν) :=
    isOpen_interior.eventually_mem hv
  have heq2 : iteratedDeriv 2 (cgf id ν) =ᶠ[𝓝 v]
      fun u ↦ iteratedDeriv 2 (mgf id ν) u / mgf id ν u - deriv (cgf id ν) u ^ 2 := by
    filter_upwards [hmem] with u hu
    rw [iteratedDeriv_two_cgf hu, iteratedDeriv_mgf hu 2]
  have hd_mgf : HasDerivAt (mgf id ν) (∫ x, x * Real.exp (v * x) ∂ν) v := hasDerivAt_mgf hv
  have hd_m2 : HasDerivAt (iteratedDeriv 2 (mgf id ν)) (∫ x, x ^ 3 * Real.exp (v * x) ∂ν) v :=
    hasDerivAt_iteratedDeriv_mgf hv 2
  have hd_c1 : HasDerivAt (deriv (cgf id ν)) (iteratedDeriv 2 (cgf id ν) v) v := by
    have hda : DifferentiableAt ℝ (deriv (cgf id ν)) v :=
      (analyticAt_cgf hv).deriv.differentiableAt
    have h2 : deriv (deriv (cgf id ν)) v = iteratedDeriv 2 (cgf id ν) v := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← h2]; exact hda.hasDerivAt
  have hd_quot := hd_m2.div hd_mgf hg₀_pos.ne'
  have hd_sq : HasDerivAt (fun u ↦ deriv (cgf id ν) u ^ 2)
      (2 * deriv (cgf id ν) v * iteratedDeriv 2 (cgf id ν) v) v :=
    (hd_c1.pow 2).congr_deriv (by simp [pow_one])
  have hd_rhs : HasDerivAt
      (fun u ↦ iteratedDeriv 2 (mgf id ν) u / mgf id ν u - deriv (cgf id ν) u ^ 2)
      (((∫ x, x ^ 3 * Real.exp (v * x) ∂ν) * mgf id ν v -
          iteratedDeriv 2 (mgf id ν) v * ∫ x, x * Real.exp (v * x) ∂ν) /
          mgf id ν v ^ 2 -
        2 * deriv (cgf id ν) v * iteratedDeriv 2 (cgf id ν) v) v :=
    hd_quot.sub hd_sq
  rw [iteratedDeriv_succ, heq2.deriv_eq, hd_rhs.deriv, iteratedDeriv_mgf hv 2,
    iteratedDeriv_two_cgf hv, deriv_cgf hv]
  simp only [id_eq]
  set g₀ := mgf id ν v
  set I₁ := ∫ x, x * Real.exp (v * x) ∂ν
  set I₂ := ∫ x, x ^ 2 * Real.exp (v * x) ∂ν
  set I₃ := ∫ x, x ^ 3 * Real.exp (v * x) ∂ν
  have hg₀_ne : g₀ ≠ 0 := hg₀_pos.ne'
  field_simp [hg₀_ne]
  ring

private lemma abs_integral_pow_mul_exp_le {ν : Measure ℝ} {t₀ h : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) (hh : |h| ≤ t₀ / 2) (k : ℕ) :
    |∫ x, x ^ k * Real.exp (h * x) ∂ν| ≤
      ((Nat.factorial k : ℝ) / (t₀ / 2) ^ k) * ∫ x, Real.exp (t₀ * |x|) ∂ν := by
  have hint := integral_abs_pow_mul_exp_le ht₀ hexp hh k
  have hnorm : ‖∫ x, x ^ k * Real.exp (h * x) ∂ν‖ ≤ ∫ x, ‖x ^ k * Real.exp (h * x)‖ ∂ν :=
    norm_integral_le_integral_norm _
  have heq : (fun x : ℝ ↦ ‖x ^ k * Real.exp (h * x)‖) =
      fun x ↦ |x| ^ k * Real.exp (h * x) := by
    ext x
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  rw [Real.norm_eq_abs, heq] at hnorm
  exact hnorm.trans hint.2

private lemma integral_abs_sub_cube_le_of_isProb {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {μh B M : ℝ} (hB : 0 ≤ B) (hμh : |μh| ≤ B)
    (hmem3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (hx3 : ∫ x, |x| ^ 3 ∂μ ≤ M) :
    ∫ x, |x - μh| ^ 3 ∂μ ≤ 4 * M + 4 * B ^ 3 + 1 := by
  have hpt3 : ∀ x : ℝ, |x - μh| ^ 3 ≤ 4 * |x| ^ 3 + 4 * B ^ 3 := fun x ↦ by
    have htri : |x - μh| ≤ |x| + B := (abs_sub _ _).trans (by linarith only [hμh])
    have h1 : |x - μh| ^ 3 ≤ (|x| + B) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) htri 3
    have hid : 4 * |x| ^ 3 + 4 * B ^ 3 - (|x| + B) ^ 3 =
        3 * (|x| - B) ^ 2 * (|x| + B) := by ring
    have hnn : 0 ≤ 3 * (|x| - B) ^ 2 * (|x| + B) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [abs_nonneg x, hB])
    linarith only [h1, hid, hnn]
  have hmem_c3 : Integrable (fun x : ℝ ↦ |x - μh| ^ 3) μ :=
    ((hmem3.const_mul 4).add (integrable_const (4 * B ^ 3))).mono'
      ((continuous_id.sub continuous_const).abs.pow 3).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact hpt3 x)
  calc ∫ x, |x - μh| ^ 3 ∂μ
      ≤ ∫ x, (4 * |x| ^ 3 + 4 * B ^ 3) ∂μ :=
        integral_mono hmem_c3 ((hmem3.const_mul 4).add (integrable_const _)) hpt3
    _ = 4 * (∫ x, |x| ^ 3 ∂μ) + 4 * B ^ 3 := by
        rw [integral_add (hmem3.const_mul 4) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 4 * M + 4 * B ^ 3 + 1 := by linarith only [hx3]

private lemma tilted_third_central_moment_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) {t₀ c h₁ C₃ h : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν)
    (hbound : ∫ x, Real.exp (t₀ * |x|) ∂ν ≤ c)
    (hh₁_a : h₁ ≤ t₀ / 2) (hh₁_C : h₁ ≤ 1 / (2 * C₃)) (hC₃_pos : 0 < C₃)
    (hmean_sub : |deriv (cgf id ν) h - h| ≤ (C₃ / 2) * h ^ 2) (hh : |h| ≤ h₁) :
    ∫ x, |x - deriv (cgf id ν) h| ^ 3 ∂(ν.tilted (h * ·)) ≤
      4 * (((Nat.factorial 3 : ℝ) / (t₀ / 2) ^ 3) * c) + 4 * (2 * h₁) ^ 3 + 1 := by
  set μh := deriv (cgf id ν) h
  have hha : |h| ≤ t₀ / 2 := hh.trans hh₁_a
  have hht₀ : |h| ≤ t₀ := hha.trans (by linarith only [ht₀])
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (h * x)) ν :=
    kmt_integrable_exp_mul_of_abs_le hexp hht₀
  have hmgf_ge : 1 ≤ mgf id ν h := one_le_mgf_id_of_mean_zero hmean ht₀ hexp hht₀
  have hint3 := integral_abs_pow_mul_exp_le ht₀ hexp hha 3
  have hmem3 : Integrable (fun x : ℝ ↦ |x| ^ 3) (ν.tilted (h * ·)) := by
    rw [integrable_tilted_iff hint_exp]
    have heq : (fun x : ℝ ↦ Real.exp (h * x) • |x| ^ 3) =
        fun x ↦ |x| ^ 3 * Real.exp (h * x) := by ext x; simp [smul_eq_mul, mul_comm]
    rw [heq]; exact hint3.1
  have hx3_le : ∫ x, |x| ^ 3 ∂(ν.tilted (h * ·)) ≤
      ((Nat.factorial 3 : ℝ) / (t₀ / 2) ^ 3) * c := by
    rw [integral_tilted]
    have hZeq : (∫ y, Real.exp (h * y) ∂ν) = mgf id ν h := by simp [mgf]
    have heq : (fun x : ℝ ↦ (Real.exp (h * x) / ∫ y, Real.exp (h * y) ∂ν) • |x| ^ 3) =
        fun x ↦ (mgf id ν h)⁻¹ * (|x| ^ 3 * Real.exp (h * x)) := by
      ext x; rw [hZeq, smul_eq_mul]; ring
    rw [heq, integral_const_mul]
    have hcoef_nn : 0 ≤ (Nat.factorial 3 : ℝ) / (t₀ / 2) ^ 3 :=
      div_nonneg (Nat.cast_nonneg _) (pow_nonneg (half_pos ht₀).le 3)
    calc (mgf id ν h)⁻¹ * ∫ x, |x| ^ 3 * Real.exp (h * x) ∂ν
        ≤ 1 * ∫ x, |x| ^ 3 * Real.exp (h * x) ∂ν :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hmgf_ge)
            (integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (abs_nonneg x) 3) (Real.exp_pos _).le)
      _ ≤ ((Nat.factorial 3 : ℝ) / (t₀ / 2) ^ 3) * ∫ x, Real.exp (t₀ * |x|) ∂ν := by
          rw [one_mul]; exact hint3.2
      _ ≤ ((Nat.factorial 3 : ℝ) / (t₀ / 2) ^ 3) * c :=
          mul_le_mul_of_nonneg_left hbound hcoef_nn
  have hB_nn : 0 ≤ 2 * h₁ := by linarith only [abs_nonneg h, hh]
  have hmu_le : |μh| ≤ 2 * h₁ := by
    have hCh : C₃ * |h| ≤ 1 / 2 := by
      calc C₃ * |h| ≤ C₃ * (1 / (2 * C₃)) :=
            mul_le_mul_of_nonneg_left (hh.trans hh₁_C) hC₃_pos.le
        _ = 1 / 2 := by field_simp [hC₃_pos.ne']
    have h2 : (C₃ / 2) * h ^ 2 ≤ |h| := by
      have hsq : (C₃ / 2) * h ^ 2 = (C₃ * |h|) * |h| / 2 := by rw [← sq_abs, sq]; ring
      rw [hsq]
      linarith only [mul_le_mul_of_nonneg_right hCh (abs_nonneg h), abs_nonneg h]
    have htri : |μh| ≤ |μh - h| + |h| := by
      simpa only [sub_add_cancel] using abs_add_le (μh - h) h
    linarith only [htri, hmean_sub, h2, hh]
  exact @integral_abs_sub_cube_le_of_isProb (ν.tilted (h * ·))
    (isProbabilityMeasure_tilted hint_exp) μh (2 * h₁) _ hB_nn hmu_le hmem3 hx3_le

/-- **Uniform cumulant tilting parameters**: for any $t_0 > 0$ and $c > 0$, there exist constants
$h_1 > 0$, $C_3 \ge 1$, and $\rho_3 > 0$ depending **only** on $(t_0, c)$ such that every Borel
probability measure $\nu$ on $\mathbb{R}$ with zero mean, unit second moment, and
$\int e^{t_0 |x|}\,d\nu \le c$ admits a `ProbabilityTheory.KmtTiltParams ν` structure with
parameters $(h_1, C_3, \rho_3)$. -/
theorem exists_uniform_kmtTiltParams {t₀ c : ℝ} (ht₀ : 0 < t₀) (hc : 0 < c) :
    ∃ h₁ C₃ ρ₃ : ℝ, 0 < h₁ ∧ 1 ≤ C₃ ∧ 0 < ρ₃ ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
        ∫ x, x ∂ν = 0 →
        ∫ x, x ^ 2 ∂ν = 1 →
        Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν →
        ∫ x, Real.exp (t₀ * |x|) ∂ν ≤ c →
        ∃ p : ProbabilityTheory.KmtTiltParams ν, p.h₁ = h₁ ∧ p.C₃ = C₃ ∧ p.ρ₃ = ρ₃ := by
  let a : ℝ := t₀ / 2
  have ha : 0 < a := half_pos ht₀
  let M : ℕ → ℝ := fun k ↦ ((Nat.factorial k : ℝ) / a ^ k) * c
  have hM_pos (k : ℕ) : 0 < M k := by
    have hfac : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
    dsimp only [M]; positivity
  let C₃ : ℝ := max 1 (M 3 + 3 * M 1 * M 2 + 2 * (M 1) ^ 3)
  have hC₃_ge : 1 ≤ C₃ := le_max_left _ _
  have hC₃_pos : 0 < C₃ := zero_lt_one.trans_le hC₃_ge
  let h₁ : ℝ := min a (1 / (2 * C₃))
  have hh₁_pos : 0 < h₁ := lt_min ha (by positivity)
  have hh₁_le_a : h₁ ≤ a := min_le_left _ _
  have hh₁_le_C : h₁ ≤ 1 / (2 * C₃) := min_le_right _ _
  let ρ₃ : ℝ := 4 * M 3 + 4 * (2 * h₁) ^ 3 + 1
  have hρ₃_pos : 0 < ρ₃ := by
    have := hM_pos 3; dsimp only [ρ₃]; positivity
  refine ⟨h₁, C₃, ρ₃, hh₁_pos, hC₃_ge, hρ₃_pos, fun ν _ hmean hvar hexp hbound ↦ ?_⟩
  have hsub : Icc (-a) a ⊆ interior (integrableExpSet id ν) := fun h hh ↦
    Ioo_subset_interior_integrableExpSet_id hexp
      ⟨by dsimp only [a] at hh; linarith [hh.1], by dsimp only [a] at hh; linarith [hh.2]⟩
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id ν) := hsub ⟨by linarith, ha.le⟩
  have hmem_h₁ : ∀ h : ℝ, |h| ≤ h₁ → h ∈ interior (integrableExpSet id ν) := fun h hh ↦
    hsub (abs_le.mp (hh.trans hh₁_le_a))
  have h3_le : ∀ v ∈ Icc (-a) a, |iteratedDeriv 3 (cgf id ν) v| ≤ C₃ := fun v hv ↦ by
    have hv_abs : |v| ≤ a := abs_le.mpr hv
    have hg₀ : 1 ≤ mgf id ν v :=
      one_le_mgf_id_of_mean_zero hmean ht₀ hexp (hv_abs.trans (by dsimp only [a]; linarith))
    have hg₀_pos : 0 < mgf id ν v := zero_lt_one.trans_le hg₀
    have hquot_le (k : ℕ) :
        |(∫ x, x ^ k * Real.exp (v * x) ∂ν) / mgf id ν v| ≤ M k := by
      rw [abs_div, abs_of_pos hg₀_pos]
      calc |∫ x, x ^ k * Real.exp (v * x) ∂ν| / mgf id ν v
          ≤ |∫ x, x ^ k * Real.exp (v * x) ∂ν| / 1 :=
            div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hg₀
        _ = |∫ x, x ^ k * Real.exp (v * x) ∂ν| := div_one _
        _ ≤ ((Nat.factorial k : ℝ) / a ^ k) * ∫ x, Real.exp (t₀ * |x|) ∂ν :=
            abs_integral_pow_mul_exp_le ht₀ hexp hv_abs k
        _ ≤ M k := mul_le_mul_of_nonneg_left hbound (by positivity)
    have hq1 := by simpa only [pow_one] using hquot_le 1
    have hq2 := hquot_le 2
    have hq3 := hquot_le 3
    rw [iteratedDeriv_three_cgf_id_eq (hsub hv)]
    set r₁ := (∫ x, x * Real.exp (v * x) ∂ν) / mgf id ν v
    set r₂ := (∫ x, x ^ 2 * Real.exp (v * x) ∂ν) / mgf id ν v
    set r₃ := (∫ x, x ^ 3 * Real.exp (v * x) ∂ν) / mgf id ν v
    have htri1 : |r₃ - 3 * r₁ * r₂ + 2 * r₁ ^ 3| ≤ |r₃| + |3 * r₁ * r₂| + |2 * r₁ ^ 3| := by
      calc |r₃ - 3 * r₁ * r₂ + 2 * r₁ ^ 3|
          ≤ |r₃ - 3 * r₁ * r₂| + |2 * r₁ ^ 3| := abs_add_le _ _
        _ ≤ |r₃| + |3 * r₁ * r₂| + |2 * r₁ ^ 3| := add_le_add (abs_sub _ _) le_rfl
    have ht2 : |3 * r₁ * r₂| ≤ 3 * M 1 * M 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hq1 hq2 (abs_nonneg _) (hM_pos 1).le) (by norm_num)
    have ht3 : |2 * r₁ ^ 3| ≤ 2 * (M 1) ^ 3 := by
      rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hq1 3) (by norm_num)
    exact (htri1.trans (by linarith)).trans (le_max_right _ _)
  have hcgf0 : cgf id ν 0 = 0 := cgf_zero
  have hd1_0 : deriv (cgf id ν) 0 = 0 := by
    rw [deriv_cgf_zero h0_mem]; simp [hmean]
  have hd2_0 : iteratedDeriv 2 (cgf id ν) 0 = 1 := by
    rw [iteratedDeriv_two_cgf h0_mem, hd1_0, mgf_zero]
    simp [hvar]
  have hd2_diff : ∀ x ∈ Icc (-a) a, DifferentiableAt ℝ (iteratedDeriv 2 (cgf id ν)) x := by
    intro x hx
    rw [iteratedDeriv_eq_iterate]
    exact ((analyticOnNhd_cgf (X := id) (μ := ν)).iterated_deriv 2 x (hsub hx)).differentiableAt
  have hd1_diff : ∀ x ∈ Icc (-a) a, DifferentiableAt ℝ (deriv (cgf id ν)) x := fun x hx ↦
    (analyticAt_cgf (hsub hx)).deriv.differentiableAt
  have hcgf_diff : ∀ x ∈ Icc (-a) a, DifferentiableAt ℝ (cgf id ν) x := fun x hx ↦
    (analyticAt_cgf (hsub hx)).differentiableAt
  have hvar_sub : ∀ h : ℝ, |h| ≤ a → |iteratedDeriv 2 (cgf id ν) h - 1| ≤ C₃ * |h| :=
    fun h hh ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := iteratedDeriv 2 (cgf id ν)) (s := Icc (-a) a) (C := C₃)
        hd2_diff
        (fun x hx ↦ by
          rw [Real.norm_eq_abs, ← iteratedDeriv_succ]
          exact h3_le x hx)
        (convex_Icc (-a) a) ⟨by linarith, ha.le⟩ (abs_le.mp hh)
      simpa only [Real.norm_eq_abs, hd2_0, sub_zero] using hmvt
  have hmean_sub : ∀ h : ℝ, |h| ≤ a → |deriv (cgf id ν) h - h| ≤ (C₃ / 2) * h ^ 2 :=
    fun h hh ↦ by
      have hbd := abs_le_pow_of_abs_deriv_le (f := fun y ↦ deriv (cgf id ν) y - y) ha 1
        (by simp [hd1_0])
        (fun x hx ↦ (hd1_diff x hx).sub differentiableAt_id)
        (fun x hx ↦ by
          have hd : HasDerivAt (fun y ↦ deriv (cgf id ν) y - y)
              (iteratedDeriv 2 (cgf id ν) x - 1) x := by
            have h1' := (hd1_diff x hx).hasDerivAt
            have h2' : deriv (deriv (cgf id ν)) x = iteratedDeriv 2 (cgf id ν) x := by
              rw [iteratedDeriv_succ, iteratedDeriv_one]
            rw [h2'] at h1'
            exact h1'.sub (hasDerivAt_id x)
          rw [hd.deriv, pow_one]
          exact hvar_sub x (abs_le.mpr hx))
        hh
      simpa only [Nat.cast_one, one_add_one_eq_two, Nat.cast_ofNat, sq_abs] using hbd
  have hcgf_sub : ∀ h : ℝ, |h| ≤ a → |cgf id ν h - h ^ 2 / 2| ≤ (C₃ / 6) * |h| ^ 3 :=
    fun h hh ↦ by
      have hbd := abs_le_pow_of_abs_deriv_le (f := fun y ↦ cgf id ν y - y ^ 2 / 2) (C := C₃ / 2)
        ha 2 (by simp [hcgf0])
        (fun x hx ↦ (hcgf_diff x hx).sub (by fun_prop))
        (fun x hx ↦ by
          have hd : HasDerivAt (fun y ↦ cgf id ν y - y ^ 2 / 2) (deriv (cgf id ν) x - x) x := by
            have h1' := (hcgf_diff x hx).hasDerivAt
            have h2' : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x :=
              ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
            exact h1'.sub h2'
          rw [hd.deriv, sq_abs]
          exact hmean_sub x (abs_le.mpr hx))
        hh
      refine hbd.trans_eq ?_
      push_cast; ring
  refine ⟨⟨h₁, C₃, ρ₃, hh₁_pos, hC₃_ge, hρ₃_pos, hmem_h₁,
    fun h hh ↦ hvar_sub h (hh.trans hh₁_le_a),
    fun h hh ↦ ?_, fun h hh ↦ ?_,
    fun h hh ↦ hmean_sub h (hh.trans hh₁_le_a),
    fun h hh ↦ hcgf_sub h (hh.trans hh₁_le_a),
    fun h hh ↦ tilted_third_central_moment_le hmean ht₀ hexp hbound hh₁_le_a hh₁_le_C hC₃_pos
      (hmean_sub h (hh.trans hh₁_le_a)) hh⟩, rfl, rfl, rfl⟩
  · have hCh : C₃ * |h| ≤ 1 / 2 := by
      calc C₃ * |h| ≤ C₃ * (1 / (2 * C₃)) :=
            mul_le_mul_of_nonneg_left (hh.trans hh₁_le_C) hC₃_pos.le
        _ = 1 / 2 := by field_simp [hC₃_pos.ne']
    linarith [(abs_le.mp (hvar_sub h (hh.trans hh₁_le_a))).1]
  · have hCh : C₃ * |h| ≤ 1 / 2 := by
      calc C₃ * |h| ≤ C₃ * (1 / (2 * C₃)) :=
            mul_le_mul_of_nonneg_left (hh.trans hh₁_le_C) hC₃_pos.le
        _ = 1 / 2 := by field_simp [hC₃_pos.ne']
    linarith [(abs_le.mp (hvar_sub h (hh.trans hh₁_le_a))).2]

end UniformKmtTiltParams

/-! ### 2. Cramér-Type Moderate Deviation Theorem -/

section CramerModerateDeviation

private lemma hasLaw_sum_kmtSumLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {ν : Measure ℝ} {V : Fin N → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun V P)
    (hV : ∀ i : Fin N, ProbabilityTheory.HasLaw (V i) ν P) :
    ProbabilityTheory.HasLaw (fun ω ↦ ∑ i : Fin N, V i ω) (kmtSumLaw ν N) P := by
  have hpi : ProbabilityTheory.HasLaw (fun ω (i : Fin N) ↦ V i ω)
      (Measure.pi fun _ : Fin N ↦ ν) P := hind.hasLaw_pi hV
  have hsum_meas : Measurable (fun x : Fin N → ℝ ↦ ∑ i : Fin N, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  rw [kmtSumLaw_def]
  exact (ProbabilityTheory.hasLaw_map hsum_meas.aemeasurable).comp hpi

private lemma measureReal_scaled_sum_gt_eq_kmtSumLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} (hN : 1 ≤ N) {ν : Measure ℝ} {V : Fin N → Ω → ℝ}
    (hind : ProbabilityTheory.iIndepFun V P)
    (hV : ∀ i : Fin N, ProbabilityTheory.HasLaw (V i) ν P) (x : ℝ) :
    P.real {ω | (1 / Real.sqrt (N : ℝ)) * (∑ i : Fin N, V i ω) > x} =
      (kmtSumLaw ν N).real (Set.Ioi (x * Real.sqrt (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hset : {ω | (1 / Real.sqrt (N : ℝ)) * (∑ i : Fin N, V i ω) > x} =
      {ω | x * Real.sqrt (N : ℝ) < ∑ i : Fin N, V i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, gt_iff_lt, one_div, inv_mul_eq_div, lt_div_iff₀ hsN_pos]
  rw [hset]
  exact (hasLaw_sum_kmtSumLaw hind hV).measureReal_eq measurableSet_Ioi

private lemma cramer_main_ratio_eq (m : ℕ) (hm : (0 : ℝ) < (m : ℝ))
    (κ h μh u v : ℝ) (hv_eq : v = Real.sqrt (m : ℝ) * μh) :
    Real.exp ((m : ℝ) * (κ - h * μh)) * (Real.exp (u ^ 2 / 2) * gaussianQ u) =
      Real.exp ((m : ℝ) * (κ - h * μh + μh ^ 2 / 2) +
        (Real.log (millsRatio u) - Real.log (millsRatio v))) * gaussianQ v := by
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hRv : millsRatio v ≠ 0 := millsRatio_ne_zero v
  have hmv : -(v ^ 2 / 2) = -((m : ℝ) * (μh ^ 2 / 2)) := by
    rw [hv_eq, mul_pow, Real.sq_sqrt hm.le]; ring
  have hQv : gaussianQ v = Real.exp (-(v ^ 2 / 2)) * (millsRatio v / Real.sqrt (2 * Real.pi)) := by
    have h1 := exp_mul_gaussianQ_eq_millsRatio_div v
    have h2 : Real.exp (-(v ^ 2 / 2)) * (Real.exp (v ^ 2 / 2) * gaussianQ v) = gaussianQ v := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [← h1, h2]
  rw [exp_mul_gaussianQ_eq_millsRatio_div u, hQv, hmv, Real.exp_add, Real.exp_sub,
    Real.exp_log (millsRatio_pos u), Real.exp_log (millsRatio_pos v)]
  have hcancel : Real.exp ((m : ℝ) * (κ - h * μh + μh ^ 2 / 2)) *
      Real.exp (-((m : ℝ) * (μh ^ 2 / 2))) = Real.exp ((m : ℝ) * (κ - h * μh)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp ((m : ℝ) * (κ - h * μh)) * (millsRatio u / Real.sqrt (2 * Real.pi))
      = (Real.exp ((m : ℝ) * (κ - h * μh + μh ^ 2 / 2)) *
          Real.exp (-((m : ℝ) * (μh ^ 2 / 2)))) *
          ((millsRatio u / millsRatio v) * (millsRatio v / Real.sqrt (2 * Real.pi))) := by
            rw [hcancel]; field_simp [hRv, hpi_ne]
    _ = Real.exp ((m : ℝ) * (κ - h * μh + μh ^ 2 / 2)) * (millsRatio u / millsRatio v) *
          (Real.exp (-((m : ℝ) * (μh ^ 2 / 2))) * (millsRatio v / Real.sqrt (2 * Real.pi))) := by
            ring

private lemma cramer_rel_eps_le {B m_r σ h : ℝ}
    (hB : 0 < B) (hm : 0 < m_r) (hh : 0 < h) (hσ_pos : 0 < σ)
    (hσ_le : σ ≤ 2 * Real.sqrt m_r) :
    let u := h * σ
    let M₀ := Real.exp (u ^ 2 / 2) * gaussianQ u
    (2 * B / Real.sqrt m_r) / M₀ ≤ 6 * B * (1 / Real.sqrt m_r + 2 * h) := by
  intro u M₀
  have hsm_pos : 0 < Real.sqrt m_r := Real.sqrt_pos.mpr hm
  have hu_pos : 0 < u := mul_pos hh hσ_pos
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpi_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hM₀_eq : M₀ = millsRatio u / Real.sqrt (2 * Real.pi) :=
    exp_mul_gaussianQ_eq_millsRatio_div u
  have hR_ge : 1 / (u + 1) ≤ millsRatio u := inv_add_one_le_millsRatio hu_pos.le
  have hM₀_ge : 1 / (3 * (u + 1)) ≤ M₀ := by
    rw [hM₀_eq]
    have h1 : 1 / (3 * (u + 1)) = (1 / (u + 1)) / 3 := by
      field_simp [show u + 1 ≠ 0 by linarith]
    rw [h1]
    exact (div_le_div_of_nonneg_right hR_ge (by norm_num)).trans
      (div_le_div_of_nonneg_left (millsRatio_nonneg u) hpi_pos hpi_le)
  have hu_div : u / Real.sqrt m_r ≤ 2 * h := by
    rw [div_le_iff₀ hsm_pos]
    calc u = h * σ := rfl
      _ ≤ h * (2 * Real.sqrt m_r) := mul_le_mul_of_nonneg_left hσ_le hh.le
      _ = 2 * h * Real.sqrt m_r := by ring
  have hdiv_eq : (2 * B / Real.sqrt m_r) / (1 / (3 * (u + 1))) =
      6 * B * (u / Real.sqrt m_r + 1 / Real.sqrt m_r) := by
    field_simp [hsm_pos.ne']; ring
  calc (2 * B / Real.sqrt m_r) / M₀
      ≤ (2 * B / Real.sqrt m_r) / (1 / (3 * (u + 1))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hM₀_ge
    _ = 6 * B * (u / Real.sqrt m_r + 1 / Real.sqrt m_r) := hdiv_eq
    _ ≤ 6 * B * (2 * h + 1 / Real.sqrt m_r) := by nlinarith
    _ = 6 * B * (1 / Real.sqrt m_r + 2 * h) := by ring

private lemma uniform_cramer_rel_tail_bounds {h₁ C₃ ρ₃ : ℝ}
    (hh₁ : 0 < h₁) (hC₃ : 1 ≤ C₃) (hρ₃ : 0 < ρ₃) :
    ∃ (c₂ C₆ : ℝ) (m₀ : ℕ), 0 < c₂ ∧ 0 < C₆ ∧ 1 ≤ m₀ ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ∫ x, x ∂ν = 0 →
        ∀ (p : ProbabilityTheory.KmtTiltParams ν),
        p.h₁ = h₁ → p.C₃ = C₃ → p.ρ₃ = ρ₃ →
        ∀ {m : ℕ}, m₀ ≤ m → ∀ {z : ℝ}, 0 < z → z ≤ c₂ * (m : ℝ) →
          Real.exp (-C₆ * (1 / Real.sqrt (m : ℝ) + z / (m : ℝ) + z ^ 3 / (m : ℝ) ^ 2)) *
              stdNormalTail (z / Real.sqrt (m : ℝ)) ≤
            (kmtSumLaw ν m).real (Set.Ioi z) ∧
          (kmtSumLaw ν m).real (Set.Ioi z) ≤
            Real.exp (C₆ * (1 / Real.sqrt (m : ℝ) + z / (m : ℝ) + z ^ 3 / (m : ℝ) ^ 2)) *
              stdNormalTail (z / Real.sqrt (m : ℝ)) := by
  let B : ℝ := 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * ρ₃
  have hB_pos : 0 < B := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    dsimp only [B]; positivity
  let h₂ : ℝ := min h₁ (1 / (48 * B))
  have hh₂_pos : 0 < h₂ := lt_min hh₁ (by positivity)
  let c₂ : ℝ := h₂ / 2
  have hc₂_pos : 0 < c₂ := half_pos hh₂_pos
  let m₀ : ℕ := max 1 (Nat.ceil ((24 * B) ^ (2 : ℕ)))
  have hm₀_ge1 : 1 ≤ m₀ := le_max_left _ _
  have hm₀_B : 24 * B ≤ Real.sqrt (m₀ : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : (Nat.ceil ((24 * B) ^ (2 : ℕ)) : ℝ) ≤ (m₀ : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 (Nat.ceil ((24 * B) ^ (2 : ℕ))))
    exact (Nat.le_ceil ((24 * B) ^ (2 : ℕ))).trans h1
  let C_exp : ℝ := C₃ / 6 + C₃ ^ 2 * h₁ / 8
  have hCexp_pos : 0 < C_exp := by
    have : 0 < C₃ := zero_lt_one.trans_le hC₃
    dsimp only [C_exp]; positivity
  let C₆ : ℝ := max (12 * B) (max (12 * C₃ + 48 * B) (8 * C_exp))
  have hC₆_pos : 0 < C₆ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨c₂, C₆, m₀, hc₂_pos, hC₆_pos, hm₀_ge1,
    fun ν _ hmean p hp_h₁ hp_C₃ hp_ρ₃ {m} hm {z} hz0 hz1 ↦ ?_⟩
  rw [stdNormalTail_def]
  have hm1 : 1 ≤ m := hm₀_ge1.trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hzm_pos : 0 < z / (m : ℝ) := div_pos hz0 hm_pos
  have hzm_le_h₂ : z / (m : ℝ) ≤ h₂ / 2 := (div_le_iff₀ hm_pos).mpr hz1
  have hzm_le_h₁ : z / (m : ℝ) ≤ p.h₁ / 2 := by
    rw [hp_h₁]; exact hzm_le_h₂.trans (by linarith [min_le_left h₁ (1 / (48 * B))])
  obtain ⟨h, _, hh_le_h₁, hμh_eq, hh_ge_u, hh_le_u⟩ :=
    cramer_invert_mean hmean p hzm_pos.le hzm_le_h₁
  have hh0 : 0 < h := by linarith
  have hh_le_h₂ : h ≤ h₂ := by linarith
  set μh := deriv (cgf id ν) h
  set vh := iteratedDeriv 2 (cgf id ν) h
  set σ := Real.sqrt ((m : ℝ) * vh)
  set u := h * σ
  set v := z / Real.sqrt (m : ℝ)
  have hz_eq : (m : ℝ) * μh = z := by
    rw [hμh_eq]; field_simp [hm_pos.ne']
  have hv_eq : v = Real.sqrt (m : ℝ) * μh := by
    dsimp only [v]
    rw [hμh_eq]
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    field_simp [hm_pos.ne', hsm_pos.ne']
    linarith [hsq]
  have habs_h : |h| ≤ p.h₁ := by rwa [abs_of_pos hh0]
  have hvh_pos : 0 < vh := lt_of_lt_of_le (by norm_num) (p.var_ge_half h habs_h)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hm_pos hvh_pos)
  have hσ_le : σ ≤ 2 * Real.sqrt (m : ℝ) := by
    dsimp only [σ]
    rw [Real.sqrt_mul hm_pos.le]
    have hvh_le : vh ≤ 2 := p.var_le_two h habs_h
    have : Real.sqrt vh ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    nlinarith [hsm_pos]
  have happrox := cramer_tail_approx_le p hm1 hh0 hh_le_h₁
  dsimp only at happrox
  rw [hz_eq, hp_ρ₃] at happrox
  set E₀ : ℝ := Real.exp ((m : ℝ) * (cgf id ν h - h * μh))
  set M₀ : ℝ := Real.exp (u ^ 2 / 2) * gaussianQ u
  have hE₀_pos : 0 < E₀ := Real.exp_pos _
  have hM₀_pos : 0 < M₀ := mul_pos (Real.exp_pos _) (gaussianQ_pos u)
  set ε : ℝ := (2 * B / Real.sqrt (m : ℝ)) / M₀
  have hε_nn : 0 ≤ ε := by positivity
  have hε_le : ε ≤ 6 * B * (1 / Real.sqrt (m : ℝ) + 2 * h) :=
    cramer_rel_eps_le hB_pos hm_pos hh0 hσ_pos hσ_le
  have hε_half : ε ≤ 1 / 2 := by
    have hsm_ge : 24 * B ≤ Real.sqrt (m : ℝ) :=
      hm₀_B.trans (Real.sqrt_le_sqrt (by exact_mod_cast hm))
    have h1 : 1 / Real.sqrt (m : ℝ) ≤ 1 / (24 * B) :=
      one_div_le_one_div_of_le (by positivity) hsm_ge
    have h2 : 2 * h ≤ 1 / (24 * B) := by
      have hhB : h ≤ 1 / (48 * B) := hh_le_h₂.trans (min_le_right _ _)
      have hmul : 2 * (1 / (48 * B)) = 1 / (24 * B) := by field_simp [hB_pos.ne']; ring
      linarith
    have h3 : 6 * B * (1 / Real.sqrt (m : ℝ) + 2 * h) ≤
        6 * B * (1 / (24 * B) + 1 / (24 * B)) :=
      mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    have h4 : 6 * B * (1 / (24 * B) + 1 / (24 * B)) = 1 / 2 := by
      field_simp [hB_pos.ne']; ring
    exact hε_le.trans (h3.trans_eq h4)
  have hratio : E₀ * M₀ =
      Real.exp ((m : ℝ) * (cgf id ν h - h * μh + μh ^ 2 / 2) +
        (Real.log (millsRatio u) - Real.log (millsRatio v))) * gaussianQ v :=
    cramer_main_ratio_eq m hm_pos (cgf id ν h) h μh u v hv_eq
  set Δ₁ : ℝ := (m : ℝ) * (cgf id ν h - h * μh + μh ^ 2 / 2)
  set Δ₂ : ℝ := Real.log (millsRatio u) - Real.log (millsRatio v)
  have hΔ₁ : |Δ₁| ≤ (8 * C_exp) * (z ^ 3 / (m : ℝ) ^ 2) := by
    have hce := cramer_exponent_error_le p hh0.le hh_le_h₁
    dsimp only at hce
    rw [hp_C₃, hp_h₁] at hce
    have hh3_le : (m : ℝ) * h ^ 3 ≤ 8 * (z ^ 3 / (m : ℝ) ^ 2) := by
      have h1 : h ^ 3 ≤ (2 * (z / (m : ℝ))) ^ 3 := pow_le_pow_left₀ hh0.le hh_le_u 3
      calc (m : ℝ) * h ^ 3 ≤ (m : ℝ) * (2 * (z / (m : ℝ))) ^ 3 :=
            mul_le_mul_of_nonneg_left h1 hm_pos.le
        _ = 8 * (z ^ 3 / (m : ℝ) ^ 2) := by field_simp [hm_pos.ne']; ring
    calc |Δ₁| = (m : ℝ) * |cgf id ν h - h * μh + μh ^ 2 / 2| := by
          dsimp only [Δ₁]; rw [abs_mul, abs_of_pos hm_pos]
      _ ≤ (m : ℝ) * (C_exp * h ^ 3) := mul_le_mul_of_nonneg_left hce hm_pos.le
      _ = C_exp * ((m : ℝ) * h ^ 3) := by ring
      _ ≤ C_exp * (8 * (z ^ 3 / (m : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hh3_le hCexp_pos.le
      _ = (8 * C_exp) * (z ^ 3 / (m : ℝ) ^ 2) := by ring
  have hΔ₂ : |Δ₂| ≤ 6 * C₃ * h := by
    have hlog := cramer_log_millsRatio_error_le hmean p hm1 hh0 hh_le_h₁
    dsimp only at hlog
    rw [hp_C₃] at hlog
    simpa only [Δ₂, u, σ, v, hv_eq, μh, vh] using hlog
  set Err : ℝ := C₆ * (1 / Real.sqrt (m : ℝ) + z / (m : ℝ) + z ^ 3 / (m : ℝ) ^ 2)
  have htot : |Δ₁| + |Δ₂| + 2 * ε ≤ Err := by
    have hC₆_1 : 12 * B ≤ C₆ := le_max_left _ _
    have hC₆_2 : 12 * C₃ + 48 * B ≤ C₆ := (le_max_left _ _).trans (le_max_right _ _)
    have hC₆_3 : 8 * C_exp ≤ C₆ := (le_max_right _ _).trans (le_max_right _ _)
    have h1 : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
    have h2 : 0 ≤ z / (m : ℝ) := by positivity
    have h3 : 0 ≤ z ^ 3 / (m : ℝ) ^ 2 := by positivity
    have hterm2 : |Δ₂| + 2 * ε ≤
        (12 * B) * (1 / Real.sqrt (m : ℝ)) + (12 * C₃ + 48 * B) * (z / (m : ℝ)) := by
      have h2ε : 2 * ε ≤ 12 * B * (1 / Real.sqrt (m : ℝ)) + 24 * B * h := by
        calc 2 * ε ≤ 2 * (6 * B * (1 / Real.sqrt (m : ℝ) + 2 * h)) :=
              mul_le_mul_of_nonneg_left hε_le (by norm_num)
          _ = 12 * B * (1 / Real.sqrt (m : ℝ)) + 24 * B * h := by ring
      have hcoef : (6 * C₃ + 24 * B) * h ≤ (12 * C₃ + 48 * B) * (z / (m : ℝ)) := by
        have hC3pos : 0 ≤ 6 * C₃ + 24 * B := by linarith [zero_lt_one.trans_le hC₃, hB_pos]
        calc (6 * C₃ + 24 * B) * h
            ≤ (6 * C₃ + 24 * B) * (2 * (z / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left hh_le_u hC3pos
          _ = (12 * C₃ + 48 * B) * (z / (m : ℝ)) := by ring
      linarith
    have ha : (12 * B) * (1 / Real.sqrt (m : ℝ)) ≤ C₆ * (1 / Real.sqrt (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hC₆_1 h1
    have hb : (12 * C₃ + 48 * B) * (z / (m : ℝ)) ≤ C₆ * (z / (m : ℝ)) :=
      mul_le_mul_of_nonneg_right hC₆_2 h2
    have hc : (8 * C_exp) * (z ^ 3 / (m : ℝ) ^ 2) ≤ C₆ * (z ^ 3 / (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hC₆_3 h3
    have hErr_eq : Err = C₆ * (1 / Real.sqrt (m : ℝ)) + C₆ * (z / (m : ℝ)) +
        C₆ * (z ^ 3 / (m : ℝ) ^ 2) := by dsimp only [Err]; ring
    linarith
  have hε_eq : ε * (E₀ * M₀) = E₀ * (2 * B / Real.sqrt (m : ℝ)) := by
    dsimp only [ε]; field_simp [hM₀_pos.ne']
  have hmul_lo : (1 - ε) * (E₀ * M₀) ≤ (kmtSumLaw ν m).real (Set.Ioi z) := by
    have hsub := (abs_le.mp happrox).1
    have : E₀ * M₀ - ε * (E₀ * M₀) ≤ (kmtSumLaw ν m).real (Set.Ioi z) := by
      dsimp only [B] at hε_eq; linarith
    linarith
  have hmul_hi : (kmtSumLaw ν m).real (Set.Ioi z) ≤ (1 + ε) * (E₀ * M₀) := by
    have hsub := (abs_le.mp happrox).2
    have : (kmtSumLaw ν m).real (Set.Ioi z) ≤ E₀ * M₀ + ε * (E₀ * M₀) := by
      dsimp only [B] at hε_eq; linarith
    linarith
  have hQ_pos : 0 < gaussianQ v := gaussianQ_pos v
  constructor
  · have hneg : -C₆ * (1 / Real.sqrt (m : ℝ) + z / (m : ℝ) + z ^ 3 / (m : ℝ) ^ 2) = -Err := by
      dsimp only [Err]; ring
    rw [hneg]
    have h1 : Real.exp (-2 * ε) ≤ 1 - ε := exp_neg_two_mul_le_one_sub hε_nn hε_half
    have h2 : Real.exp (-Err) ≤ Real.exp (-2 * ε + (Δ₁ + Δ₂)) :=
      Real.exp_le_exp.mpr (by linarith [neg_abs_le Δ₁, neg_abs_le Δ₂])
    calc Real.exp (-Err) * gaussianQ v
        ≤ Real.exp (-2 * ε + (Δ₁ + Δ₂)) * gaussianQ v :=
          mul_le_mul_of_nonneg_right h2 hQ_pos.le
      _ = Real.exp (-2 * ε) * (E₀ * M₀) := by rw [hratio, Real.exp_add, mul_assoc]
      _ ≤ (1 - ε) * (E₀ * M₀) :=
          mul_le_mul_of_nonneg_right h1 (mul_pos hE₀_pos hM₀_pos).le
      _ ≤ (kmtSumLaw ν m).real (Set.Ioi z) := hmul_lo
  · have h1 : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
    have h2 : Real.exp (ε + (Δ₁ + Δ₂)) ≤ Real.exp Err :=
      Real.exp_le_exp.mpr (by linarith [le_abs_self Δ₁, le_abs_self Δ₂])
    calc (kmtSumLaw ν m).real (Set.Ioi z)
        ≤ (1 + ε) * (E₀ * M₀) := hmul_hi
      _ ≤ Real.exp ε * (E₀ * M₀) :=
          mul_le_mul_of_nonneg_right h1 (mul_pos hE₀_pos hM₀_pos).le
      _ = Real.exp (ε + (Δ₁ + Δ₂)) * gaussianQ v := by rw [hratio, ← mul_assoc, ← Real.exp_add]
      _ ≤ Real.exp Err * gaussianQ v := mul_le_mul_of_nonneg_right h2 hQ_pos.le

private lemma abs_kmtSumLaw_Ioi_sub_stdNormalTail_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    (p : ProbabilityTheory.KmtTiltParams ν) {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    |(kmtSumLaw ν N).real (Set.Ioi (x * Real.sqrt (N : ℝ))) - stdNormalTail x| ≤
      27 * (2 : ℝ) ^ (3 / 2 : ℝ) * p.ρ₃ / Real.sqrt (N : ℝ) := by
  have h0_mem : (0 : ℝ) ∈ interior (integrableExpSet id ν) :=
    p.mem_interior 0 (by simp [p.h₁_pos.le])
  have hd1_0 : deriv (cgf id ν) 0 = 0 := by
    rw [deriv_cgf_zero h0_mem]; simp [hmean]
  have hd2_0 : iteratedDeriv 2 (cgf id ν) 0 = 1 := by
    rw [iteratedDeriv_two_cgf h0_mem, hd1_0, mgf_zero]
    simp [hvar]
  have hbe := tilted_berry_esseen_le p hN (h := 0) (by simp [p.h₁_pos.le]) x
  dsimp only at hbe
  have htz : ν.tilted ((0 : ℝ) * ·) = ν := by simp
  rw [htz, hd1_0, hd2_0, mul_one] at hbe
  have hsum_meas : Measurable (fun z : Fin N → ℝ ↦ ∑ i : Fin N, z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hic : (kmtSumLaw ν N).real (Set.Iic (x * Real.sqrt (N : ℝ))) =
      (Measure.pi fun _ : Fin N ↦ ν).real
        {z : Fin N → ℝ | ∑ i : Fin N, (z i - 0) ≤ x * Real.sqrt (N : ℝ)} := by
    rw [kmtSumLaw_def, map_measureReal_apply hsum_meas measurableSet_Iic]
    congr 1; ext z; simp
  have hcompl : (kmtSumLaw ν N).real (Set.Ioi (x * Real.sqrt (N : ℝ))) =
      1 - (kmtSumLaw ν N).real (Set.Iic (x * Real.sqrt (N : ℝ))) := by
    have hc : (Set.Iic (x * Real.sqrt (N : ℝ)))ᶜ = Set.Ioi (x * Real.sqrt (N : ℝ)) :=
      compl_Iic
    rw [← hc, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [hcompl, stdNormalTail_eq_one_sub_stdNormalCdf, stdNormalCdf_def]
  rw [show (1 - (kmtSumLaw ν N).real (Set.Iic (x * Real.sqrt (N : ℝ)))) -
      (1 - cdf (gaussianReal 0 1) x) =
      -((kmtSumLaw ν N).real (Set.Iic (x * Real.sqrt (N : ℝ))) - cdf (gaussianReal 0 1) x) by ring,
    abs_neg, hic]
  exact hbe

/-- **Cramér-type moderate deviation theorem (upper tail)**: given $t_0 > 0$ and $c > 0$, there
exist constants $A > 0$ and $a > 0$ depending **only** on $(t_0, c)$ such that for every $N \ge 1$,
every probability space $(\Omega, P)$, every Borel law $\nu$ on $\mathbb{R}$ with zero mean, unit
second moment, and $\int e^{t_0 |v|}\,d\nu \le c$, every mutually independent family
$V : \mathrm{Fin}\,N \to \Omega \to \mathbb{R}$ with common marginal law $\nu$, and every
$0 \le x \le a N^{1/6}$,
$\left|\frac{\mathbb{P}(N^{-1/2} \sum_{i=1}^N V_i > x)}{\Phi^c(x)} - 1\right|
  \le \frac{A (1 + x^3)}{\sqrt{N}}$. -/
theorem cramer_moderate_deviation_pos {t₀ c : ℝ} (ht₀ : 0 < t₀) (hc : 0 < c) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {ν : Measure ℝ} {V : Fin N → Ω → ℝ},
        ProbabilityTheory.iIndepFun V P →
        (∀ i : Fin N, ProbabilityTheory.HasLaw (V i) ν P) →
        ∫ v, v ∂ν = 0 →
        ∫ v, v ^ 2 ∂ν = 1 →
        Integrable (fun v : ℝ ↦ Real.exp (t₀ * |v|)) ν →
        ∫ v, Real.exp (t₀ * |v|) ∂ν ≤ c →
        ∀ {x : ℝ}, 0 ≤ x → x ≤ a * (N : ℝ) ^ ((1 : ℝ) / 6) →
          |P.real {ω | (1 / Real.sqrt (N : ℝ)) * (∑ i : Fin N, V i ω) > x} /
              stdNormalTail x - 1| ≤
            A * (1 + x ^ 3) / Real.sqrt (N : ℝ) := by
  obtain ⟨h₁, C₃, ρ₃, hh₁, hC₃, hρ₃, hunif_p⟩ := exists_uniform_kmtTiltParams ht₀ hc
  obtain ⟨c₂, C₆, m₀, hc₂, hC₆, hm₀, hrel⟩ := uniform_cramer_rel_tail_bounds hh₁ hC₃ hρ₃
  let B : ℝ := 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * ρ₃
  have hB_pos : 0 < B := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    dsimp only [B]; positivity
  have hm₀_pos : (0 : ℝ) < m₀ := Nat.cast_pos.mpr hm₀
  let a : ℝ := min 1 (min c₂ (min (1 / (m₀ : ℝ)) (1 / (6 * C₆))))
  have ha_pos : 0 < a := lt_min zero_lt_one (lt_min hc₂ (lt_min (by positivity) (by positivity)))
  have ha_le_one : a ≤ 1 := min_le_left _ _
  have ha_le_c₂ : a ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have ha_le_m₀ : a ≤ 1 / (m₀ : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha_le_C₆ : a ≤ 1 / (6 * C₆) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let A : ℝ := max (B / stdNormalTail 1) (6 * C₆)
  have hA_pos : 0 < A :=
    lt_of_lt_of_le (div_pos hB_pos (stdNormalTail_pos 1)) (le_max_left _ _)
  refine ⟨A, a, hA_pos, ha_pos,
    fun {N} hN {Ω} _ {P} _ {ν} {V} hind hV hmean hvar hexp hbound {x} hx0 hxa ↦ ?_⟩
  have : IsProbabilityMeasure ν := ((hV ⟨0, hN⟩).isProbabilityMeasure_iff).mp inferInstance
  obtain ⟨p, hp_h₁, hp_C₃, hp_ρ₃⟩ := hunif_p ν hmean hvar hexp hbound
  rw [measureReal_scaled_sum_gt_eq_kmtSumLaw hN hind hV x]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hQ_pos : 0 < stdNormalTail x := stdNormalTail_pos x
  rcases le_or_gt x 1 with hx1 | hx1
  · -- Case A: `0 ≤ x ≤ 1`, via ordinary Berry–Esseen (`h = 0` in `tilted_berry_esseen_le`)
    have hbe := abs_kmtSumLaw_Ioi_sub_stdNormalTail_le hmean hvar p hN x
    rw [hp_ρ₃] at hbe
    have hQ_ge : stdNormalTail 1 ≤ stdNormalTail x := antitone_stdNormalTail hx1
    have hdiv_eq : (kmtSumLaw ν N).real (Set.Ioi (x * Real.sqrt (N : ℝ))) / stdNormalTail x - 1 =
        ((kmtSumLaw ν N).real (Set.Ioi (x * Real.sqrt (N : ℝ))) - stdNormalTail x) /
          stdNormalTail x := by
      field_simp [hQ_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hQ_pos]
    have hA1 : B / stdNormalTail 1 ≤ A := le_max_left _ _
    have hx3_ge : 1 ≤ 1 + x ^ 3 := by linarith [pow_nonneg hx0 3]
    calc |(kmtSumLaw ν N).real (Set.Ioi (x * Real.sqrt (N : ℝ))) - stdNormalTail x| /
            stdNormalTail x
        ≤ (B / Real.sqrt (N : ℝ)) / stdNormalTail 1 :=
          div_le_div₀ (by positivity) hbe (stdNormalTail_pos 1) hQ_ge
      _ = (B / stdNormalTail 1) * 1 / Real.sqrt (N : ℝ) := by ring
      _ ≤ A * (1 + x ^ 3) / Real.sqrt (N : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hsN_pos.le
          exact mul_le_mul hA1 hx3_ge zero_le_one hA_pos.le
  · -- Case B: `1 < x ≤ a * N ^ (1 / 6)`, via uniform Cramér relative tail bounds
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hm₀N : m₀ ≤ N := by
      have hrpow_le : (N : ℝ) ^ ((1 : ℝ) / 6) ≤ (N : ℝ) := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 : ℝ) / 6 ≤ 1)
      have hlt : 1 < (1 / (m₀ : ℝ)) * (N : ℝ) := by
        calc (1 : ℝ) < x := hx1
          _ ≤ a * (N : ℝ) ^ ((1 : ℝ) / 6) := hxa
          _ ≤ (1 / (m₀ : ℝ)) * (N : ℝ) :=
            mul_le_mul ha_le_m₀ hrpow_le (Real.rpow_nonneg hN_pos.le _) (by positivity)
      have hm₀_lt : (m₀ : ℝ) < (N : ℝ) := by
        rw [one_div, inv_mul_eq_div, one_lt_div hm₀_pos] at hlt
        exact hlt
      exact (Nat.cast_lt.mp hm₀_lt).le
    set z : ℝ := x * Real.sqrt (N : ℝ)
    have hz_pos : 0 < z := mul_pos (zero_lt_one.trans hx1) hsN_pos
    have hz_le : z ≤ c₂ * (N : ℝ) := by
      have hrpow_sqrt : (N : ℝ) ^ ((1 : ℝ) / 6) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have hxc₂ : x ≤ c₂ * Real.sqrt (N : ℝ) := by
        calc x ≤ a * (N : ℝ) ^ ((1 : ℝ) / 6) := hxa
          _ ≤ c₂ * Real.sqrt (N : ℝ) :=
            mul_le_mul ha_le_c₂ hrpow_sqrt (Real.rpow_nonneg hN_pos.le _) hc₂.le
      calc z = x * Real.sqrt (N : ℝ) := rfl
        _ ≤ (c₂ * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_right hxc₂ hsN_pos.le
        _ = c₂ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = c₂ * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
    have hbounds := hrel ν hmean p hp_h₁ hp_C₃ hp_ρ₃ hm₀N hz_pos hz_le
    have hzv : z / Real.sqrt (N : ℝ) = x := mul_div_cancel_right₀ x hsN_pos.ne'
    rw [hzv] at hbounds
    set Err : ℝ := C₆ * (1 / Real.sqrt (N : ℝ) + z / (N : ℝ) + z ^ 3 / (N : ℝ) ^ 2)
    have hErr_simp : Err = C₆ * ((1 + x + x ^ 3) / Real.sqrt (N : ℝ)) := by
      dsimp only [Err, z]
      have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
      have h1 : x * Real.sqrt (N : ℝ) / (N : ℝ) = x / Real.sqrt (N : ℝ) := by
        rw [div_eq_div_iff hN_pos.ne' hsN_pos.ne']
        calc x * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)
            = x * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
          _ = x * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
      have h2 : (x * Real.sqrt (N : ℝ)) ^ 3 / (N : ℝ) ^ 2 = x ^ 3 / Real.sqrt (N : ℝ) := by
        rw [div_eq_div_iff (pow_ne_zero 2 hN_pos.ne') hsN_pos.ne', mul_pow]
        calc x ^ 3 * Real.sqrt (N : ℝ) ^ 3 * Real.sqrt (N : ℝ)
            = x ^ 3 * (Real.sqrt (N : ℝ) ^ 2) ^ 2 := by ring
          _ = x ^ 3 * (N : ℝ) ^ 2 := by rw [hsq]
      rw [h1, h2]
      ring
    have hErr_nn : 0 ≤ Err := by
      rw [hErr_simp]; positivity
    have hErr_le_cube : Err ≤ 3 * C₆ * (x ^ 3 / Real.sqrt (N : ℝ)) := by
      rw [hErr_simp]
      have hx_cube1 : 1 ≤ x ^ 3 := one_le_pow₀ hx1.le
      have hx_cube2 : x ≤ x ^ 3 := by
        calc x = x * 1 := (mul_one x).symm
          _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hx0
          _ = x ^ 3 := by ring
      have hsum_le : (1 + x + x ^ 3) / Real.sqrt (N : ℝ) ≤ 3 * (x ^ 3 / Real.sqrt (N : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) hsN_pos.le
      calc C₆ * ((1 + x + x ^ 3) / Real.sqrt (N : ℝ))
          ≤ C₆ * (3 * (x ^ 3 / Real.sqrt (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le hC₆.le
        _ = 3 * C₆ * (x ^ 3 / Real.sqrt (N : ℝ)) := by ring
    have hErr_half : Err ≤ 1 / 2 := by
      have ha3_le : a ^ 3 ≤ 1 / (6 * C₆) := by
        have ha3_a : a ^ 3 ≤ a := by
          calc a ^ 3 = a * a ^ 2 := by ring
            _ ≤ a * 1 := mul_le_mul_of_nonneg_left (by nlinarith [ha_pos, ha_le_one]) ha_pos.le
            _ = a := mul_one a
        exact ha3_a.trans ha_le_C₆
      have hrpow_cube : ((N : ℝ) ^ ((1 : ℝ) / 6)) ^ (3 : ℕ) = Real.sqrt (N : ℝ) := by
        rw [← Real.rpow_mul_natCast hN_pos.le, Real.sqrt_eq_rpow]
        norm_num
      have hx3_div : x ^ 3 / Real.sqrt (N : ℝ) ≤ 1 / (6 * C₆) := by
        have hx3 : x ^ 3 ≤ a ^ 3 * Real.sqrt (N : ℝ) := by
          calc x ^ 3 ≤ (a * (N : ℝ) ^ ((1 : ℝ) / 6)) ^ 3 := pow_le_pow_left₀ hx0 hxa 3
            _ = a ^ 3 * ((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 3 := mul_pow _ _ 3
            _ = a ^ 3 * Real.sqrt (N : ℝ) := by rw [hrpow_cube]
        rw [div_le_iff₀ hsN_pos]
        exact hx3.trans (mul_le_mul_of_nonneg_right ha3_le hsN_pos.le)
      calc Err ≤ 3 * C₆ * (x ^ 3 / Real.sqrt (N : ℝ)) := hErr_le_cube
        _ ≤ 3 * C₆ * (1 / (6 * C₆)) := mul_le_mul_of_nonneg_left hx3_div (by positivity)
        _ = 1 / 2 := by field_simp [hC₆.ne']; ring
    set R : ℝ := (kmtSumLaw ν N).real (Set.Ioi z) / stdNormalTail x
    have hR_lo : Real.exp (-Err) ≤ R := by
      rw [le_div_iff₀ hQ_pos]
      have hneg : -Err = -C₆ * (1 / Real.sqrt (N : ℝ) + z / (N : ℝ) + z ^ 3 / (N : ℝ) ^ 2) := by
        dsimp only [Err]; ring
      rw [hneg]
      exact hbounds.1
    have hR_hi : R ≤ Real.exp Err := (div_le_iff₀ hQ_pos).mpr hbounds.2
    have hlo_sub : -(2 * Err) ≤ R - 1 := by
      have h1 : 1 - Err ≤ Real.exp (-Err) := by linarith [Real.add_one_le_exp (-Err)]
      linarith
    have hhi_sub : R - 1 ≤ 2 * Err := by
      have h1 : |Real.exp Err - 1| ≤ 2 * |Err| :=
        abs_exp_sub_one_le_two_mul_abs (by rwa [abs_of_nonneg hErr_nn])
      rw [abs_of_nonneg hErr_nn] at h1
      linarith [(abs_le.mp h1).2]
    have habs_R : |R - 1| ≤ 2 * Err := abs_le.mpr ⟨hlo_sub, hhi_sub⟩
    have hA2 : 6 * C₆ ≤ A := le_max_right _ _
    calc |R - 1| ≤ 2 * Err := habs_R
      _ ≤ 2 * (3 * C₆ * (x ^ 3 / Real.sqrt (N : ℝ))) := by linarith
      _ = (6 * C₆) * x ^ 3 / Real.sqrt (N : ℝ) := by ring
      _ ≤ A * (1 + x ^ 3) / Real.sqrt (N : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hsN_pos.le
          exact mul_le_mul hA2 (by linarith) (by positivity) hA_pos.le

/-- **Cramér-type moderate deviation theorem (lower tail)**: given $t_0 > 0$ and $c > 0$, there
exist constants $A > 0$ and $a > 0$ depending **only** on $(t_0, c)$ such that for every $N \ge 1$,
every probability space $(\Omega, P)$, every Borel law $\nu$ on $\mathbb{R}$ with zero mean, unit
second moment, and $\int e^{t_0 |v|}\,d\nu \le c$, every mutually independent family
$V : \mathrm{Fin}\,N \to \Omega \to \mathbb{R}$ with common marginal law $\nu$, and every
$-a N^{1/6} \le x \le 0$,
$\left|\frac{\mathbb{P}(N^{-1/2} \sum_{i=1}^N V_i < x)}{\Phi(x)} - 1\right|
  \le \frac{A (1 + |x|^3)}{\sqrt{N}}$. -/
theorem cramer_moderate_deviation_neg {t₀ c : ℝ} (ht₀ : 0 < t₀) (hc : 0 < c) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {ν : Measure ℝ} {V : Fin N → Ω → ℝ},
        ProbabilityTheory.iIndepFun V P →
        (∀ i : Fin N, ProbabilityTheory.HasLaw (V i) ν P) →
        ∫ v, v ∂ν = 0 →
        ∫ v, v ^ 2 ∂ν = 1 →
        Integrable (fun v : ℝ ↦ Real.exp (t₀ * |v|)) ν →
        ∫ v, Real.exp (t₀ * |v|) ∂ν ≤ c →
        ∀ {x : ℝ}, -a * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ x → x ≤ 0 →
          |P.real {ω | (1 / Real.sqrt (N : ℝ)) * (∑ i : Fin N, V i ω) < x} /
              stdNormalCdf x - 1| ≤
            A * (1 + |x| ^ 3) / Real.sqrt (N : ℝ) := by
  obtain ⟨A, a, hA, ha, hpos⟩ := cramer_moderate_deviation_pos ht₀ hc
  refine ⟨A, a, hA, ha,
    fun {N} hN {Ω} _ {P} _ {ν} {V} hind hV hmean hvar hexp hbound {x} hxlo hx0 ↦ ?_⟩
  let V' : Fin N → Ω → ℝ := fun i ω ↦ -V i ω
  let ν' : Measure ℝ := ν.map Neg.neg
  have hind' : ProbabilityTheory.iIndepFun V' P :=
    hind.comp (fun _ u ↦ -u) (fun _ ↦ measurable_neg)
  have hV' : ∀ i : Fin N, ProbabilityTheory.HasLaw (V' i) ν' P := fun i ↦
    (ProbabilityTheory.hasLaw_map measurable_neg.aemeasurable).comp (hV i)
  have hmean' : ∫ v, v ∂ν' = 0 := by
    rw [integral_map measurable_neg.aemeasurable (by fun_prop),
      integral_neg, hmean, neg_zero]
  have hvar' : ∫ v, v ^ 2 ∂ν' = 1 := by
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    simpa only [neg_sq] using hvar
  have hexp' : Integrable (fun v : ℝ ↦ Real.exp (t₀ * |v|)) ν' := by
    rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
    simpa only [Function.comp_def, abs_neg] using hexp
  have hbound' : ∫ v, Real.exp (t₀ * |v|) ∂ν' ≤ c := by
    rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    simpa only [abs_neg] using hbound
  have hnx0 : 0 ≤ -x := neg_nonneg.mpr hx0
  have hnxa : -x ≤ a * (N : ℝ) ^ ((1 : ℝ) / 6) := by linarith
  have hmain := hpos hN hind' hV' hmean' hvar' hexp' hbound' hnx0 hnxa
  have hset : {ω | (1 / Real.sqrt (N : ℝ)) * (∑ i : Fin N, V' i ω) > -x} =
      {ω | (1 / Real.sqrt (N : ℝ)) * (∑ i : Fin N, V i ω) < x} := by
    ext ω
    simp only [Set.mem_ofPred_eq, V', Finset.sum_neg_distrib, mul_neg, gt_iff_lt, neg_lt_neg_iff]
  have habs_x : (-x) ^ 3 = |x| ^ 3 := by rw [abs_of_nonpos hx0]
  rwa [hset, stdNormalTail_neg, habs_x] at hmain

/-- **Joint Cramér-type moderate deviation theorem**: yields a single pair of constants
$(A, a)$ depending **only** on $(t_0, c)$ governing both the upper tail on $[0, a N^{1/6}]$ and
the lower tail on $[-a N^{1/6}, 0]$. -/
theorem cramer_moderate_deviation {t₀ c : ℝ} (ht₀ : 0 < t₀) (hc : 0 < c) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {ν : Measure ℝ} {V : Fin N → Ω → ℝ},
        ProbabilityTheory.iIndepFun V P →
        (∀ i : Fin N, ProbabilityTheory.HasLaw (V i) ν P) →
        ∫ v, v ∂ν = 0 →
        ∫ v, v ^ 2 ∂ν = 1 →
        Integrable (fun v : ℝ ↦ Real.exp (t₀ * |v|)) ν →
        ∫ v, Real.exp (t₀ * |v|) ∂ν ≤ c →
        (∀ {x : ℝ}, 0 ≤ x → x ≤ a * (N : ℝ) ^ ((1 : ℝ) / 6) →
          |P.real {ω | (1 / Real.sqrt (N : ℝ)) * (∑ i : Fin N, V i ω) > x} /
              stdNormalTail x - 1| ≤
            A * (1 + x ^ 3) / Real.sqrt (N : ℝ)) ∧
        (∀ {x : ℝ}, -a * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ x → x ≤ 0 →
          |P.real {ω | (1 / Real.sqrt (N : ℝ)) * (∑ i : Fin N, V i ω) < x} /
              stdNormalCdf x - 1| ≤
            A * (1 + |x| ^ 3) / Real.sqrt (N : ℝ)) := by
  obtain ⟨A₁, a₁, hA₁, ha₁, hpos⟩ := cramer_moderate_deviation_pos ht₀ hc
  obtain ⟨A₂, a₂, hA₂, ha₂, hneg⟩ := cramer_moderate_deviation_neg ht₀ hc
  refine ⟨max A₁ A₂, min a₁ a₂, lt_of_lt_of_le hA₁ (le_max_left _ _), lt_min ha₁ ha₂,
    fun {N} hN {Ω} _ {P} _ {ν} {V} hind hV hmean hvar hexp hbound ↦ ⟨?_, ?_⟩⟩
  · intro x hx0 hxa
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hxa₁ : x ≤ a₁ * (N : ℝ) ^ ((1 : ℝ) / 6) :=
      hxa.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hN_nn)
    exact (hpos hN hind hV hmean hvar hexp hbound hx0 hxa₁).trans <|
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith [pow_nonneg hx0 3]))
        (Real.sqrt_nonneg _)
  · intro x hxlo hx0
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hxlo₂ : -a₂ * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ x := by
      have hle : min a₁ a₂ * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ a₂ * (N : ℝ) ^ ((1 : ℝ) / 6) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hN_nn
      linarith
    exact (hneg hN hind hV hmean hvar hexp hbound hxlo₂ hx0).trans <|
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (Real.sqrt_nonneg _)

/-- Random-variable (`IdentDistrib`) formulation of the upper-tail Cramér moderate deviation
theorem, phrased directly in terms of expectations under $P$. -/
theorem cramer_moderate_deviation_iid_pos {t₀ c : ℝ} (ht₀ : 0 < t₀) (hc : 0 < c) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {V : Fin N → Ω → ℝ},
        ProbabilityTheory.iIndepFun V P →
        (∀ i : Fin N, ProbabilityTheory.IdentDistrib (V i) (V ⟨0, hN⟩) P P) →
        ∫ ω, V ⟨0, hN⟩ ω ∂P = 0 →
        ∫ ω, (V ⟨0, hN⟩ ω) ^ 2 ∂P = 1 →
        Integrable (fun ω ↦ Real.exp (t₀ * |V ⟨0, hN⟩ ω|)) P →
        ∫ ω, Real.exp (t₀ * |V ⟨0, hN⟩ ω|) ∂P ≤ c →
        ∀ {x : ℝ}, 0 ≤ x → x ≤ a * (N : ℝ) ^ ((1 : ℝ) / 6) →
          |P.real {ω | (1 / Real.sqrt (N : ℝ)) * (∑ i : Fin N, V i ω) > x} /
              stdNormalTail x - 1| ≤
            A * (1 + x ^ 3) / Real.sqrt (N : ℝ) := by
  obtain ⟨A, a, hA, ha, hpos⟩ := cramer_moderate_deviation_pos ht₀ hc
  refine ⟨A, a, hA, ha,
    fun {N} hN {Ω} _ {P} _ {V} hind hident hmean hvar hexp hbound {x} hx0 hxa ↦ ?_⟩
  let i₀ : Fin N := ⟨0, hN⟩
  have haem₀ : AEMeasurable (V i₀) P := (hident i₀).aemeasurable_fst
  let ν : Measure ℝ := P.map (V i₀)
  have hV : ∀ i : Fin N, ProbabilityTheory.HasLaw (V i) ν P := fun i ↦
    ⟨(hident i).aemeasurable_fst, (hident i).map_eq⟩
  have hmean_ν : ∫ v, v ∂ν = 0 := by
    rw [integral_map haem₀ (by fun_prop)]; exact hmean
  have hvar_ν : ∫ v, v ^ 2 ∂ν = 1 := by
    rw [integral_map haem₀ (by fun_prop)]; exact hvar
  have hexp_ν : Integrable (fun v : ℝ ↦ Real.exp (t₀ * |v|)) ν :=
    (integrable_map_measure (by fun_prop) haem₀).mpr hexp
  have hbound_ν : ∫ v, Real.exp (t₀ * |v|) ∂ν ≤ c := by
    rw [integral_map haem₀ (by fun_prop)]; exact hbound
  exact hpos hN hind hV hmean_ν hvar_ν hexp_ν hbound_ν hx0 hxa

/-- Random-variable (`IdentDistrib`) formulation of the lower-tail Cramér moderate deviation
theorem, phrased directly in terms of expectations under $P$. -/
theorem cramer_moderate_deviation_iid_neg {t₀ c : ℝ} (ht₀ : 0 < t₀) (hc : 0 < c) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        [IsProbabilityMeasure P] {V : Fin N → Ω → ℝ},
        ProbabilityTheory.iIndepFun V P →
        (∀ i : Fin N, ProbabilityTheory.IdentDistrib (V i) (V ⟨0, hN⟩) P P) →
        ∫ ω, V ⟨0, hN⟩ ω ∂P = 0 →
        ∫ ω, (V ⟨0, hN⟩ ω) ^ 2 ∂P = 1 →
        Integrable (fun ω ↦ Real.exp (t₀ * |V ⟨0, hN⟩ ω|)) P →
        ∫ ω, Real.exp (t₀ * |V ⟨0, hN⟩ ω|) ∂P ≤ c →
        ∀ {x : ℝ}, -a * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ x → x ≤ 0 →
          |P.real {ω | (1 / Real.sqrt (N : ℝ)) * (∑ i : Fin N, V i ω) < x} /
              stdNormalCdf x - 1| ≤
            A * (1 + |x| ^ 3) / Real.sqrt (N : ℝ) := by
  obtain ⟨A, a, hA, ha, hneg⟩ := cramer_moderate_deviation_neg ht₀ hc
  refine ⟨A, a, hA, ha,
    fun {N} hN {Ω} _ {P} _ {V} hind hident hmean hvar hexp hbound {x} hxlo hx0 ↦ ?_⟩
  let i₀ : Fin N := ⟨0, hN⟩
  have haem₀ : AEMeasurable (V i₀) P := (hident i₀).aemeasurable_fst
  let ν : Measure ℝ := P.map (V i₀)
  have hV : ∀ i : Fin N, ProbabilityTheory.HasLaw (V i) ν P := fun i ↦
    ⟨(hident i).aemeasurable_fst, (hident i).map_eq⟩
  have hmean_ν : ∫ v, v ∂ν = 0 := by
    rw [integral_map haem₀ (by fun_prop)]; exact hmean
  have hvar_ν : ∫ v, v ^ 2 ∂ν = 1 := by
    rw [integral_map haem₀ (by fun_prop)]; exact hvar
  have hexp_ν : Integrable (fun v : ℝ ↦ Real.exp (t₀ * |v|)) ν :=
    (integrable_map_measure (by fun_prop) haem₀).mpr hexp
  have hbound_ν : ∫ v, Real.exp (t₀ * |v|) ∂ν ≤ c := by
    rw [integral_map haem₀ (by fun_prop)]; exact hbound
  exact hneg hN hind hV hmean_ν hvar_ν hexp_ν hbound_ν hxlo hx0

/-- Active non-vacuity witness for `cramer_moderate_deviation`: coordinate projections on the
$N$-fold Rademacher product space satisfy all centered, unit-variance, and exponential-moment
hypotheses with $t_0 = 1$ and $c = e$, yielding uniform upper- and lower-tail moderate-deviation
bounds across all $N \ge 1$. -/
theorem exists_cramer_moderate_deviation_witness :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        ∫ v, v ∂ν = 0 ∧ ∫ v, v ^ 2 ∂ν = 1 ∧
        Integrable (fun v : ℝ ↦ Real.exp (1 * |v|)) ν ∧
        ∫ v, Real.exp (1 * |v|) ∂ν ≤ Real.exp 1 ∧
        ∀ N : ℕ, 1 ≤ N →
          (∀ x : ℝ, 0 ≤ x → x ≤ a * (N : ℝ) ^ ((1 : ℝ) / 6) →
            |(Measure.pi fun _ : Fin N ↦ ν).real
                {ω | (1 / Real.sqrt (N : ℝ)) * (∑ i : Fin N, ω i) > x} /
                stdNormalTail x - 1| ≤
              A * (1 + x ^ 3) / Real.sqrt (N : ℝ)) ∧
          (∀ x : ℝ, -a * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ x → x ≤ 0 →
            |(Measure.pi fun _ : Fin N ↦ ν).real
                {ω | (1 / Real.sqrt (N : ℝ)) * (∑ i : Fin N, ω i) < x} /
                stdNormalCdf x - 1| ≤
              A * (1 + |x| ^ 3) / Real.sqrt (N : ℝ)) := by
  obtain ⟨A, a, hA, ha, hcmd⟩ := cramer_moderate_deviation zero_lt_one (Real.exp_pos 1)
  let ν : Measure ℝ := TauCeti.Probability.rademacherMeasure
  have hmean : ∫ v, v ∂ν = 0 := TauCeti.Probability.integral_id_rademacherMeasure
  have hvar : ∫ v, v ^ 2 ∂ν = 1 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]; simp [smul_eq_mul]; norm_num
  have hexp : Integrable (fun v : ℝ ↦ Real.exp (1 * |v|)) ν :=
    TauCeti.Probability.integrable_rademacherMeasure _
  have hbound : ∫ v, Real.exp (1 * |v|) ∂ν ≤ Real.exp 1 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    simp only [smul_eq_mul, abs_one, abs_neg, mul_one]
    linarith
  refine ⟨A, a, hA, ha, ν, inferInstance, hmean, hvar, hexp, hbound, fun N hN ↦ ?_⟩
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ν
  let V : Fin N → (Fin N → ℝ) → ℝ := fun i ω ↦ ω i
  have hind : ProbabilityTheory.iIndepFun V P :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin N ↦ ν) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)
  have hV : ∀ i : Fin N, ProbabilityTheory.HasLaw (V i) ν P := fun i ↦
    (measurePreserving_eval (fun _ : Fin N ↦ ν) i).hasLaw
  obtain ⟨hpos, hneg⟩ := hcmd hN hind hV hmean hvar hexp hbound
  exact ⟨fun x hx0 hxa ↦ hpos hx0 hxa, fun x hxlo hx0 ↦ hneg hxlo hx0⟩

end CramerModerateDeviation

end Papers.arxiv_2607_04047

end
