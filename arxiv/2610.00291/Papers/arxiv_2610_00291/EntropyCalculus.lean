module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xuening Wu, "When Information Is Not Enough: Accuracy-Constrained Thermodynamic Costs of Binary
Classification", arXiv:2610.00291 (v1), https://arxiv.org/abs/2610.00291v1. Original paper copyright
(c) 2026 Xuening Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Real-Analytic Binary Entropy and Rate-Distortion Calculus

Pure real-analytic infrastructure for binary rate-distortion thresholds, symmetric
mutual-information curves, strict Fano inequalities, the direct-observation information boundary
$\phi$, its inverse root $q_\epsilon$, and the binary symmetric channel frontier $\Psi_\nu$.

## Main declarations

* `rateDistortion`, `rateDistortion_def`, `rateDistortion_zero`, `rateDistortion_one`,
  `rateDistortion_two_inv`, `rateDistortion_half`, `rateDistortion_one_sub`,
  `continuous_rateDistortion`, `rateDistortion_nonneg_of_mem_Icc`, `rateDistortion_pos`,
  `rateDistortion_le_log_two`, `rateDistortion_strictAntiOn`, `rateDistortion_strictMonoOn`,
  `hasDerivAt_rateDistortion`.
* `miCurve`, `miCurve_def`, `miCurve_zero_right`, `miCurve_neg_right`, `miCurve_abs_right`,
  `miCurve_one_sub_left`, `miCurve_half_left`, `continuous_miCurve`, `miCurve_nonneg`,
  `miCurve_pos_of_ne_zero`, `hasDerivAt_miCurve_right`, `miCurve_strictMonoOn_right`,
  `miCurve_le_of_abs_le`, `miCurve_lt_of_abs_lt`, `hasDerivAt_miCurve_left`,
  `miCurve_strictAntiOn_left`.
* `rateDistortion_le_miCurve`, `rateDistortion_lt_miCurve`,
  `rateDistortion_lt_miCurve_of_half_lt`, `rateDistortion_lt_miCurve_of_ne_half`.
* `directInfoBoundary`, `directInfoBoundary_def`, `directInfoBoundary_eq_miCurve`,
  `directInfoBoundary_zero`, `directInfoBoundary_two_inv`, `directInfoBoundary_half`,
  `continuous_directInfoBoundary`, `hasDerivAt_directInfoBoundary`,
  `deriv_directInfoBoundary_pos`, `directInfoBoundary_strictMonoOn`,
  `miCurve_le_directInfoBoundary`, `miCurve_eq_directInfoBoundary_iff`,
  `existsUnique_directInfoBoundary_eq_rateDistortion`.
* `directInfoOptCost`, `directInfoOptCost_def`, `directInfoOptCost_mem_Icc`,
  `directInfoOptCost_mem_Ioo`, `directInfoBoundary_directInfoOptCost`,
  `directInfoOptCost_eq_of_eq`, `directInfoOptCost_le_of_rateDistortion_le`,
  `directInfoBoundary_lt_rateDistortion_of_lt`,
  `hasDerivAt_directInfoBoundary_half_sub_rateDistortion`,
  `rateDistortion_lt_directInfoBoundary_half_sub`, `directInfoOptCost_lt_half_sub`,
  `directInfoOptCost_strictAntiOn`, `directInfoOptCost_zero`, `directInfoOptCost_two_inv`,
  `directInfoOptCost_half`.
* `bscFrontier`, `bscFrontier_def`, `bscFrontier_eq_miCurve`, `continuous_bscFrontier`,
  `continuous_bscFrontier_left`, `continuous_bscFrontier_uncurry`, `bscFrontier_zero`,
  `bscFrontier_two_inv`, `bscFrontier_half`, `bscFrontier_zero_left`,
  `bscFrontier_one_sub_left`, `bscFrontier_nonneg`, `bscFrontier_le_directInfoBoundary`,
  `hasDerivAt_bscFrontier`, `bscFrontier_strictMonoOn`.

## Source correspondence

In `main.tex` (`arXiv:2610.00291v1`):

* Section 4: Eq. (10), Eq. (18) (`miCurve` and derivative),
  Eq. (16) (`rateDistortion`), Theorem 3 (`rateDistortion_lt_miCurve`),
  and Eq. (21) (`bscFrontier`, `bscFrontier_strictMonoOn`).
* Section 5 and Appendix A:
  Eqs. (26), (29), (30), (32), (75), and Step 4 derivative
  (`directInfoBoundary`, `directInfoOptCost`, `directInfoOptCost_lt_half_sub`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2610_00291

/-! ### Binary rate-distortion function -/

section RateDistortion

/-- Binary rate-distortion function $R(\epsilon) = \ln 2 - h_2(\epsilon)$. -/
def rateDistortion (ε : ℝ) : ℝ := Real.log 2 - Real.binEntropy ε

/-- Definitional expansion of `rateDistortion`. -/
theorem rateDistortion_def (ε : ℝ) :
    rateDistortion ε = Real.log 2 - Real.binEntropy ε := by rfl

@[simp, grind =]
theorem rateDistortion_zero : rateDistortion 0 = Real.log 2 := by
  simp [rateDistortion_def]

@[simp, grind =]
theorem rateDistortion_one : rateDistortion 1 = Real.log 2 := by
  simp [rateDistortion_def]

@[simp, grind =]
theorem rateDistortion_two_inv : rateDistortion 2⁻¹ = 0 := by
  simp [rateDistortion_def]

@[grind =]
theorem rateDistortion_half : rateDistortion (1 / 2) = 0 := by
  rw [one_div, rateDistortion_two_inv]

@[simp, grind =]
theorem rateDistortion_one_sub (ε : ℝ) : rateDistortion (1 - ε) = rateDistortion ε := by
  simp [rateDistortion_def]

/-- `rateDistortion` is continuous everywhere. -/
@[fun_prop]
theorem continuous_rateDistortion : Continuous rateDistortion := by
  rw [funext rateDistortion_def]
  exact continuous_const.sub Real.binEntropy_continuous

/-- `rateDistortion` is strictly decreasing on `[0, 1 / 2]`. -/
theorem rateDistortion_strictAntiOn : StrictAntiOn rateDistortion (Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  rw [rateDistortion_def, rateDistortion_def]
  have hx' : x ∈ Icc (0 : ℝ) 2⁻¹ := ⟨hx.1, by linarith [hx.2]⟩
  have hy' : y ∈ Icc (0 : ℝ) 2⁻¹ := ⟨hy.1, by linarith [hy.2]⟩
  exact sub_lt_sub_left (Real.binEntropy_strictMonoOn hx' hy' hxy) (Real.log 2)

/-- `rateDistortion` is strictly increasing on `[1 / 2, 1]`. -/
theorem rateDistortion_strictMonoOn : StrictMonoOn rateDistortion (Icc (1 / 2 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [rateDistortion_def, rateDistortion_def]
  have hx' : x ∈ Icc (2⁻¹ : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ Icc (2⁻¹ : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
  exact sub_lt_sub_left (Real.binEntropy_strictAntiOn hx' hy' hxy) (Real.log 2)

/-- `rateDistortion ε` is nonnegative on `[0, 1]`. -/
theorem rateDistortion_nonneg_of_mem_Icc {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    0 ≤ rateDistortion ε := by
  rcases le_total ε (1 / 2) with h | h
  · rw [← rateDistortion_half]
    exact rateDistortion_strictAntiOn.antitoneOn ⟨hε.1, h⟩ ⟨by norm_num, le_rfl⟩ h
  · rw [← rateDistortion_half]
    exact rateDistortion_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨h, hε.2⟩ h

/-- `rateDistortion ε` is strictly positive on `[0, 1 / 2)`. -/
theorem rateDistortion_pos {ε : ℝ} (hε : ε ∈ Ico (0 : ℝ) (1 / 2)) :
    0 < rateDistortion ε := by
  rw [← rateDistortion_half]
  exact rateDistortion_strictAntiOn ⟨hε.1, hε.2.le⟩ ⟨by norm_num, le_rfl⟩ hε.2

/-- `rateDistortion ε` is at most `Real.log 2` on `[0, 1]`. -/
theorem rateDistortion_le_log_two {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    rateDistortion ε ≤ Real.log 2 := by
  rw [rateDistortion_def]
  linarith [Real.binEntropy_nonneg hε.1 hε.2]

/-- Derivative of `rateDistortion` away from `0` and `1`. -/
theorem hasDerivAt_rateDistortion {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : ε ≠ 1) :
    HasDerivAt rateDistortion (Real.log ε - Real.log (1 - ε)) ε := by
  rw [funext rateDistortion_def]
  have h := (hasDerivAt_const ε (Real.log 2)).sub (Real.hasDerivAt_binEntropy hε0 hε1)
  refine h.congr_deriv ?_
  ring

end RateDistortion

/-! ### Symmetric mutual-information curve -/

section MICurve

/-- Symmetric mutual-information curve
$\mathcal{I}(q, A) = h_2(q) - \frac{1}{2}(h_2(q - A) + h_2(q + A))$. -/
def miCurve (q A : ℝ) : ℝ :=
  Real.binEntropy q - (Real.binEntropy (q - A) + Real.binEntropy (q + A)) / 2

/-- Definitional expansion of `miCurve`. -/
theorem miCurve_def (q A : ℝ) :
    miCurve q A =
      Real.binEntropy q - (Real.binEntropy (q - A) + Real.binEntropy (q + A)) / 2 := by rfl

@[simp, grind =]
theorem miCurve_zero_right (q : ℝ) : miCurve q 0 = 0 := by
  simp [miCurve_def]

@[simp, grind =]
theorem miCurve_neg_right (q A : ℝ) : miCurve q (-A) = miCurve q A := by
  simp [miCurve_def, sub_eq_add_neg, add_comm]

@[simp, grind =]
theorem miCurve_abs_right (q A : ℝ) : miCurve q |A| = miCurve q A := by
  rcases abs_choice A with h | h <;> simp [h]

@[simp, grind =]
theorem miCurve_one_sub_left (q A : ℝ) : miCurve (1 - q) A = miCurve q A := by
  rw [miCurve_def, miCurve_def, Real.binEntropy_one_sub]
  have h1 : 1 - q - A = 1 - (q + A) := by ring
  have h2 : 1 - q + A = 1 - (q - A) := by ring
  rw [h1, h2, Real.binEntropy_one_sub, Real.binEntropy_one_sub, add_comm]

/-- At `q = 1 / 2`, `miCurve` reduces to `rateDistortion (1 / 2 - A)`. -/
theorem miCurve_half_left (A : ℝ) :
    miCurve (1 / 2) A = rateDistortion (1 / 2 - A) := by
  rw [miCurve_def, rateDistortion_def, one_div, Real.binEntropy_two_inv,
    show 2⁻¹ + A = 1 - (2⁻¹ - A) by ring, Real.binEntropy_one_sub]
  ring

/-- `miCurve` is jointly continuous in `(q, A)`. -/
@[fun_prop]
theorem continuous_miCurve : Continuous (fun p : ℝ × ℝ ↦ miCurve p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ miCurve p.1 p.2) = fun p : ℝ × ℝ ↦
      Real.binEntropy p.1 - (Real.binEntropy (p.1 - p.2) + Real.binEntropy (p.1 + p.2)) / 2 :=
    funext fun p ↦ miCurve_def p.1 p.2
  rw [hfun]
  fun_prop

/-- Nonnegativity of `miCurve q A` when `q - A, q + A ∈ [0, 1]`. -/
theorem miCurve_nonneg {q A : ℝ}
    (hqa0 : 0 ≤ q - A) (hqa1 : q - A ≤ 1) (hqb0 : 0 ≤ q + A) (hqb1 : q + A ≤ 1) :
    0 ≤ miCurve q A := by
  rw [miCurve_def]
  have hconc := Real.strictConcave_binEntropy.concaveOn.2
    ⟨hqa0, hqa1⟩ ⟨hqb0, hqb1⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • (q - A) + (1 / 2 : ℝ) • (q + A) = q := by
    simp only [smul_eq_mul]; ring
  rw [hcomb] at hconc
  simp only [smul_eq_mul] at hconc
  linarith

/-- Strict positivity of `miCurve q A` when `A ≠ 0` and `[q - |A|, q + |A|] ⊆ [0, 1]`. -/
theorem miCurve_pos_of_ne_zero {q A : ℝ}
    (hA : A ≠ 0) (hq1 : 0 ≤ q - |A|) (hq2 : q + |A| ≤ 1) :
    0 < miCurve q A := by
  rw [← miCurve_abs_right, miCurve_def]
  have hApos : 0 < |A| := abs_pos.mpr hA
  have hne : q - |A| ≠ q + |A| := by linarith
  have hmem1 : q - |A| ∈ Icc (0 : ℝ) 1 := ⟨hq1, by linarith⟩
  have hmem2 : q + |A| ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hq2⟩
  have hconc := Real.strictConcave_binEntropy.2 hmem1 hmem2 hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • (q - |A|) + (1 / 2 : ℝ) • (q + |A|) = q := by
    simp only [smul_eq_mul]; ring
  rw [hcomb] at hconc
  simp only [smul_eq_mul] at hconc
  linarith

/-- Partial derivative of `miCurve q A` with respect to `A` away from the channel boundary. -/
theorem hasDerivAt_miCurve_right (q : ℝ) {A : ℝ}
    (hqa0 : q - A ≠ 0) (hqa1 : q - A ≠ 1) (hqb0 : q + A ≠ 0) (hqb1 : q + A ≠ 1) :
    HasDerivAt (fun x ↦ miCurve q x)
      (Real.log (((q + A) * (1 - q + A)) / ((q - A) * (1 - q - A))) / 2) A := by
  have hfun : (fun x ↦ miCurve q x) = fun x ↦
      Real.binEntropy q - (Real.binEntropy (q - x) + Real.binEntropy (q + x)) / 2 :=
    funext (miCurve_def q)
  rw [hfun]
  have ha : HasDerivAt (fun x ↦ q - x) (-1) A := (hasDerivAt_id A).const_sub q
  have hb : HasDerivAt (fun x ↦ q + x) 1 A := (hasDerivAt_id A).const_add q
  have hba : HasDerivAt (fun x ↦ Real.binEntropy (q - x))
      ((Real.log (1 - (q - A)) - Real.log (q - A)) * (-1)) A :=
    (Real.hasDerivAt_binEntropy hqa0 hqa1).comp A ha
  have hbb : HasDerivAt (fun x ↦ Real.binEntropy (q + x))
      ((Real.log (1 - (q + A)) - Real.log (q + A)) * 1) A :=
    (Real.hasDerivAt_binEntropy hqb0 hqb1).comp A hb
  have htot := (hasDerivAt_const A (Real.binEntropy q)).sub ((hba.add hbb).div_const 2)
  refine htot.congr_deriv ?_
  have h1qa : 1 - q + A ≠ 0 := by
    intro h; apply hqa1; linarith
  have h1qb : 1 - q - A ≠ 0 := by
    intro h; apply hqb1; linarith
  have hnum : (q + A) * (1 - q + A) ≠ 0 := mul_ne_zero hqb0 h1qa
  have hden : (q - A) * (1 - q - A) ≠ 0 := mul_ne_zero hqa0 h1qb
  rw [Real.log_div hnum hden, Real.log_mul hqb0 h1qa, Real.log_mul hqa0 h1qb]
  have heq1 : 1 - (q - A) = 1 - q + A := by ring
  have heq2 : 1 - (q + A) = 1 - q - A := by ring
  rw [heq1, heq2]
  ring

/-- For fixed `q`, `A ↦ miCurve q A` is strictly increasing on `[0, min q (1 - q)]`. -/
theorem miCurve_strictMonoOn_right (q : ℝ) :
    StrictMonoOn (miCurve q) (Icc 0 (min q (1 - q))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (min q (1 - q))) ?_ ?_
  · exact (continuous_miCurve.comp (continuous_const.prodMk continuous_id)).continuousOn
  · intro x hx
    rw [interior_Icc, mem_Ioo] at hx
    have hx0 : 0 < x := hx.1
    have hxq : x < q := lt_of_lt_of_le hx.2 (min_le_left _ _)
    have hx1q : x < 1 - q := lt_of_lt_of_le hx.2 (min_le_right _ _)
    have hqa0 : 0 < q - x := sub_pos.mpr hxq
    have h1qa : 0 < 1 - q + x := by linarith
    have hqb0 : 0 < q + x := by linarith
    have h1qb : 0 < 1 - q - x := by linarith
    have hqa1 : q - x ≠ 1 := by linarith
    have hqb1 : q + x ≠ 1 := by linarith
    rw [(hasDerivAt_miCurve_right q hqa0.ne' hqa1 hqb0.ne' hqb1).deriv]
    refine div_pos (Real.log_pos ?_) (by norm_num)
    have hden_pos : 0 < (q - x) * (1 - q - x) := mul_pos hqa0 h1qb
    rw [one_lt_div hden_pos]
    nlinarith

/-- Monotonicity of `miCurve q` in `|A|` on `|A| ≤ min q (1 - q)`. -/
theorem miCurve_le_of_abs_le {q A₁ A₂ : ℝ}
    (h12 : |A₁| ≤ |A₂|) (h2 : |A₂| ≤ min q (1 - q)) :
    miCurve q A₁ ≤ miCurve q A₂ := by
  rw [← miCurve_abs_right q A₁, ← miCurve_abs_right q A₂]
  exact (miCurve_strictMonoOn_right q).monotoneOn
    ⟨abs_nonneg A₁, h12.trans h2⟩ ⟨abs_nonneg A₂, h2⟩ h12

/-- Strict monotonicity of `miCurve q` in `|A|` on `|A| ≤ min q (1 - q)`. -/
theorem miCurve_lt_of_abs_lt {q A₁ A₂ : ℝ}
    (h12 : |A₁| < |A₂|) (h2 : |A₂| ≤ min q (1 - q)) :
    miCurve q A₁ < miCurve q A₂ := by
  rw [← miCurve_abs_right q A₁, ← miCurve_abs_right q A₂]
  exact miCurve_strictMonoOn_right q ⟨abs_nonneg A₁, h12.le.trans h2⟩ ⟨abs_nonneg A₂, h2⟩ h12

end MICurve

/-! ### Analytic Fano and Strict Fano inequalities -/

section StrictFano

/-- Derivative of `q ↦ miCurve q δ` on `(δ, 1 - δ)` for `0 < δ`. -/
theorem hasDerivAt_miCurve_left {δ x : ℝ}
    (hδ : 0 < δ) (hdx : δ < x) (hxδ : x < 1 - δ) :
    HasDerivAt (fun q ↦ miCurve q δ)
      (Real.log (((1 - x) ^ 2 * (x ^ 2 - δ ^ 2)) / (x ^ 2 * ((1 - x) ^ 2 - δ ^ 2))) / 2) x := by
  have hfun : (fun q ↦ miCurve q δ) = fun q ↦
      Real.binEntropy q - (Real.binEntropy (q - δ) + Real.binEntropy (q + δ)) / 2 :=
    funext (fun q ↦ miCurve_def q δ)
  rw [hfun]
  have hx0 : 0 < x := hδ.trans hdx
  have hx1 : x < 1 := by linarith
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hxm0 : 0 < x - δ := sub_pos.mpr hdx
  have hxm1 : x - δ < 1 := by linarith
  have hxp0 : 0 < x + δ := by linarith
  have hxp1 : x + δ < 1 := by linarith
  have h1xm : 0 < 1 - x + δ := by linarith
  have h1xp : 0 < 1 - x - δ := by linarith
  have ha : HasDerivAt (fun q ↦ Real.binEntropy (q - δ))
      ((Real.log (1 - (x - δ)) - Real.log (x - δ)) * 1) x :=
    (Real.hasDerivAt_binEntropy hxm0.ne' hxm1.ne).comp x ((hasDerivAt_id x).sub_const δ)
  have hb : HasDerivAt (fun q ↦ Real.binEntropy (q + δ))
      ((Real.log (1 - (x + δ)) - Real.log (x + δ)) * 1) x :=
    (Real.hasDerivAt_binEntropy hxp0.ne' hxp1.ne).comp x ((hasDerivAt_id x).add_const δ)
  have htot := (Real.hasDerivAt_binEntropy hx0.ne' hx1.ne).sub ((ha.add hb).div_const 2)
  refine htot.congr_deriv ?_
  have hxd_pos : 0 < x ^ 2 - δ ^ 2 := by
    nlinarith [show x ^ 2 - δ ^ 2 = (x - δ) * (x + δ) by ring]
  have h1xd_pos : 0 < (1 - x) ^ 2 - δ ^ 2 := by
    nlinarith [show (1 - x) ^ 2 - δ ^ 2 = (1 - x - δ) * (1 - x + δ) by ring]
  have hnum : (1 - x) ^ 2 * (x ^ 2 - δ ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 h1x.ne') hxd_pos.ne'
  have hden : x ^ 2 * ((1 - x) ^ 2 - δ ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hx0.ne') h1xd_pos.ne'
  rw [Real.log_div hnum hden, Real.log_mul (pow_ne_zero 2 h1x.ne') hxd_pos.ne',
    Real.log_mul (pow_ne_zero 2 hx0.ne') h1xd_pos.ne',
    Real.log_pow, Real.log_pow,
    show x ^ 2 - δ ^ 2 = (x - δ) * (x + δ) by ring,
    show (1 - x) ^ 2 - δ ^ 2 = (1 - x - δ) * (1 - x + δ) by ring,
    Real.log_mul hxm0.ne' hxp0.ne', Real.log_mul h1xp.ne' h1xm.ne']
  have heq1 : 1 - (x - δ) = 1 - x + δ := by ring
  have heq2 : 1 - (x + δ) = 1 - x - δ := by ring
  rw [heq1, heq2]
  push_cast
  ring

/-- For `0 < δ`, `q ↦ miCurve q δ` is strictly decreasing on `[δ, 1 / 2]`. -/
theorem miCurve_strictAntiOn_left {δ : ℝ} (hδ : 0 < δ) :
    StrictAntiOn (fun q ↦ miCurve q δ) (Icc δ (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc δ (1 / 2)) ?_ ?_
  · exact (continuous_miCurve.comp (continuous_id.prodMk continuous_const)).continuousOn
  · intro x hx
    rw [interior_Icc, mem_Ioo] at hx
    have hdx : δ < x := hx.1
    have hx2 : x < 1 / 2 := hx.2
    have hxδ : x < 1 - δ := by linarith
    have hx0 : 0 < x := hδ.trans hdx
    have h1x : 0 < 1 - x := by linarith
    have hxm0 : 0 < x - δ := sub_pos.mpr hdx
    have hxp0 : 0 < x + δ := by linarith
    have h1xp : 0 < 1 - x - δ := by linarith
    have h1xm : 0 < 1 - x + δ := by linarith
    have hxd_pos : 0 < x ^ 2 - δ ^ 2 := by
      nlinarith [show x ^ 2 - δ ^ 2 = (x - δ) * (x + δ) by ring]
    have h1xd_pos : 0 < (1 - x) ^ 2 - δ ^ 2 := by
      nlinarith [show (1 - x) ^ 2 - δ ^ 2 = (1 - x - δ) * (1 - x + δ) by ring]
    have hnum_pos : 0 < (1 - x) ^ 2 * (x ^ 2 - δ ^ 2) := mul_pos (sq_pos_of_pos h1x) hxd_pos
    have hden_pos : 0 < x ^ 2 * ((1 - x) ^ 2 - δ ^ 2) := mul_pos (sq_pos_of_pos hx0) h1xd_pos
    rw [(hasDerivAt_miCurve_left hδ hdx hxδ).deriv]
    refine div_neg_of_neg_of_pos (Real.log_neg (div_pos hnum_pos hden_pos) ?_) (by norm_num)
    rw [div_lt_one hden_pos]
    have h1m2x : 0 < 1 - 2 * x := by linarith
    have hdiff : x ^ 2 * ((1 - x) ^ 2 - δ ^ 2) - (1 - x) ^ 2 * (x ^ 2 - δ ^ 2) =
        (1 - 2 * x) * δ ^ 2 := by ring
    have hpos_diff : 0 < (1 - 2 * x) * δ ^ 2 := mul_pos h1m2x (sq_pos_of_pos hδ)
    linarith

/-- Analytic binary Fano inequality: $R(1 / 2 - |A|) \le \mathcal{I}(q, A)$ whenever
$|A| \le q \le 1 - |A|$. -/
theorem rateDistortion_le_miCurve {q A : ℝ} (hq1 : |A| ≤ q) (hq2 : q ≤ 1 - |A|) :
    rateDistortion (1 / 2 - |A|) ≤ miCurve q A := by
  by_cases hA : A = 0
  · subst hA; simp
  · have hApos : 0 < |A| := abs_pos.mpr hA
    have hA_le_half : |A| ≤ 1 / 2 := by linarith
    rw [← miCurve_abs_right, ← miCurve_half_left |A|]
    rcases le_total q (1 / 2) with hq | hq
    · exact (miCurve_strictAntiOn_left hApos).antitoneOn
        ⟨hq1, hq⟩ ⟨hA_le_half, le_rfl⟩ hq
    · nth_rw 2 [← miCurve_one_sub_left]
      exact (miCurve_strictAntiOn_left hApos).antitoneOn
        ⟨by linarith, by linarith⟩ ⟨hA_le_half, le_rfl⟩ (by linarith)

/-- Strict analytic binary Fano inequality for $q < 1 / 2$: if $A \ne 0$ and $|A| \le q < 1 / 2$,
then $R(1 / 2 - |A|) < \mathcal{I}(q, A)$. -/
theorem rateDistortion_lt_miCurve {q A : ℝ} (hA : A ≠ 0) (hq1 : |A| ≤ q) (hq2 : q < 1 / 2) :
    rateDistortion (1 / 2 - |A|) < miCurve q A := by
  have hApos : 0 < |A| := abs_pos.mpr hA
  have hA_le_half : |A| ≤ 1 / 2 := hq1.trans hq2.le
  rw [← miCurve_abs_right, ← miCurve_half_left |A|]
  exact miCurve_strictAntiOn_left hApos ⟨hq1, hq2.le⟩ ⟨hA_le_half, le_rfl⟩ hq2

/-- Strict analytic binary Fano inequality for $1 / 2 < q$: if $A \ne 0$ and
$1 / 2 < q \le 1 - |A|$, then $R(1 / 2 - |A|) < \mathcal{I}(q, A)$. -/
theorem rateDistortion_lt_miCurve_of_half_lt {q A : ℝ}
    (hA : A ≠ 0) (hq1 : 1 / 2 < q) (hq2 : q ≤ 1 - |A|) :
    rateDistortion (1 / 2 - |A|) < miCurve q A := by
  rw [← miCurve_one_sub_left]
  exact rateDistortion_lt_miCurve hA (by linarith) (by linarith)

/-- Strict analytic binary Fano inequality away from $q = 1 / 2$: if $A \ne 0$,
$|A| \le q \le 1 - |A|$, and $q \ne 1 / 2$, then $R(1 / 2 - |A|) < \mathcal{I}(q, A)$. -/
theorem rateDistortion_lt_miCurve_of_ne_half {q A : ℝ}
    (hA : A ≠ 0) (hq1 : |A| ≤ q) (hq2 : q ≤ 1 - |A|) (hq_ne : q ≠ 1 / 2) :
    rateDistortion (1 / 2 - |A|) < miCurve q A := by
  rcases lt_or_gt_of_ne hq_ne with h | h
  · exact rateDistortion_lt_miCurve hA hq1 h
  · exact rateDistortion_lt_miCurve_of_half_lt hA h hq2

end StrictFano

/-! ### Direct-observation boundary and optimal root -/

section DirectObservation

/-- Direct-observation mutual-information boundary $\phi(q) = h_2(q) - \frac{1}{2} h_2(2 q)$. -/
def directInfoBoundary (q : ℝ) : ℝ := Real.binEntropy q - (1 / 2) * Real.binEntropy (2 * q)

/-- Definitional expansion of `directInfoBoundary`. -/
theorem directInfoBoundary_def (q : ℝ) :
    directInfoBoundary q = Real.binEntropy q - (1 / 2) * Real.binEntropy (2 * q) := by rfl

/-- `directInfoBoundary q` equals `miCurve q q`. -/
theorem directInfoBoundary_eq_miCurve (q : ℝ) : directInfoBoundary q = miCurve q q := by
  rw [directInfoBoundary_def, miCurve_def, sub_self, Real.binEntropy_zero, zero_add, two_mul]
  ring

@[simp, grind =]
theorem directInfoBoundary_zero : directInfoBoundary 0 = 0 := by
  simp [directInfoBoundary_def]

@[simp, grind =]
theorem directInfoBoundary_two_inv : directInfoBoundary 2⁻¹ = Real.log 2 := by
  simp [directInfoBoundary_def]

@[grind =]
theorem directInfoBoundary_half : directInfoBoundary (1 / 2) = Real.log 2 := by
  rw [one_div, directInfoBoundary_two_inv]

/-- `directInfoBoundary` is continuous everywhere. -/
@[fun_prop]
theorem continuous_directInfoBoundary : Continuous directInfoBoundary := by
  rw [funext directInfoBoundary_def]
  fun_prop

/-- Derivative of `directInfoBoundary` on `(0, 1 / 2)`. -/
theorem hasDerivAt_directInfoBoundary {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    HasDerivAt directInfoBoundary (Real.log (2 * (1 - q) / (1 - 2 * q))) q := by
  rw [funext directInfoBoundary_def]
  have hq_ne1 : q ≠ 1 := by linarith
  have h2q0 : 2 * q ≠ 0 := by linarith
  have h2q1 : 2 * q ≠ 1 := by linarith
  have h1 : HasDerivAt (fun x ↦ Real.binEntropy (2 * x))
      ((Real.log (1 - 2 * q) - Real.log (2 * q)) * 2) q :=
    (Real.hasDerivAt_binEntropy h2q0 h2q1).comp q
      (by simpa using (hasDerivAt_id q).const_mul 2)
  have htot := (Real.hasDerivAt_binEntropy hq0.ne' hq_ne1).sub (h1.const_mul (1 / 2))
  refine htot.congr_deriv ?_
  have h1q : 0 < 1 - q := by linarith
  have h12q : 0 < 1 - 2 * q := by linarith
  rw [Real.log_div (mul_pos (by norm_num) h1q).ne' h12q.ne',
    Real.log_mul (by norm_num) h1q.ne',
    Real.log_mul (by norm_num) hq0.ne']
  ring

/-- The derivative of `directInfoBoundary` is strictly positive on `(0, 1 / 2)`. -/
theorem deriv_directInfoBoundary_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    0 < deriv directInfoBoundary q := by
  rw [(hasDerivAt_directInfoBoundary hq0 hq1).deriv]
  refine Real.log_pos ?_
  have h12q : 0 < 1 - 2 * q := by linarith
  rw [one_lt_div h12q]
  linarith

/-- `directInfoBoundary` is strictly increasing on `[0, 1 / 2]`. -/
theorem directInfoBoundary_strictMonoOn :
    StrictMonoOn directInfoBoundary (Icc (0 : ℝ) (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    continuous_directInfoBoundary.continuousOn fun x hx ↦ ?_
  rw [interior_Icc, mem_Ioo] at hx
  exact deriv_directInfoBoundary_pos hx.1 hx.2

/-- For `q ≤ 1 / 2` and `|A| ≤ q`, `miCurve q A ≤ directInfoBoundary q`. -/
theorem miCurve_le_directInfoBoundary {q A : ℝ} (hq : q ≤ 1 / 2) (hA : |A| ≤ q) :
    miCurve q A ≤ directInfoBoundary q := by
  have hq0 : 0 ≤ q := (abs_nonneg A).trans hA
  have hmin : min q (1 - q) = q := min_eq_left (by linarith)
  rw [directInfoBoundary_eq_miCurve]
  exact miCurve_le_of_abs_le (by simpa [abs_of_nonneg hq0] using hA)
    (by simp [hmin, abs_of_nonneg hq0])

/-- For `q ≤ 1 / 2` and `|A| ≤ q`, `miCurve q A = directInfoBoundary q` iff `|A| = q`. -/
theorem miCurve_eq_directInfoBoundary_iff {q A : ℝ} (hq : q ≤ 1 / 2) (hA : |A| ≤ q) :
    miCurve q A = directInfoBoundary q ↔ |A| = q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    have hlt : |A| < q := lt_of_le_of_ne hA hne
    have hq0 : 0 ≤ q := (abs_nonneg A).trans hA
    have hmin : min q (1 - q) = q := min_eq_left (by linarith)
    have hstrict : miCurve q A < directInfoBoundary q := by
      rw [directInfoBoundary_eq_miCurve]
      exact miCurve_lt_of_abs_lt (by simpa [abs_of_nonneg hq0] using hlt)
        (by simp [hmin, abs_of_nonneg hq0])
    exact hstrict.ne heq
  · rw [← miCurve_abs_right, h, directInfoBoundary_eq_miCurve]

/-- Existence and uniqueness of $q_\epsilon \in [0, 1 / 2]$ solving
$\phi(q) = R(\epsilon)$ for $\epsilon \in [0, 1 / 2]$. -/
theorem existsUnique_directInfoBoundary_eq_rateDistortion {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    ∃! q ∈ Icc (0 : ℝ) (1 / 2), directInfoBoundary q = rateDistortion ε := by
  have hε01 : ε ∈ Icc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (by norm_num)⟩
  have hlo : directInfoBoundary 0 ≤ rateDistortion ε := by
    rw [directInfoBoundary_zero]
    exact rateDistortion_nonneg_of_mem_Icc hε01
  have hhi : rateDistortion ε ≤ directInfoBoundary (1 / 2) := by
    rw [directInfoBoundary_half]
    exact rateDistortion_le_log_two hε01
  obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    continuous_directInfoBoundary.continuousOn ⟨hlo, hhi⟩
  refine ⟨q, ⟨hq_mem, hq_eq⟩, fun q' ⟨hq'_mem, hq'_eq⟩ ↦ ?_⟩
  exact directInfoBoundary_strictMonoOn.injOn hq'_mem hq_mem (hq'_eq.trans hq_eq.symm)

/-- Optimal direct-observation information-constrained transport cost
$q_\epsilon = \inf \{q \in [0, 1 / 2] \mid \phi(q) \ge R(\epsilon)\}$. -/
def directInfoOptCost (ε : ℝ) : ℝ :=
  sInf {q ∈ Icc (0 : ℝ) (1 / 2) | rateDistortion ε ≤ directInfoBoundary q}

/-- Definitional expansion of `directInfoOptCost`. -/
theorem directInfoOptCost_def (ε : ℝ) :
    directInfoOptCost ε =
      sInf {q ∈ Icc (0 : ℝ) (1 / 2) | rateDistortion ε ≤ directInfoBoundary q} := by rfl

private lemma directInfoOptCost_set_eq_Icc {ε q₀ : ℝ}
    (hq₀_mem : q₀ ∈ Icc (0 : ℝ) (1 / 2)) (hq₀_eq : directInfoBoundary q₀ = rateDistortion ε) :
    {q ∈ Icc (0 : ℝ) (1 / 2) | rateDistortion ε ≤ directInfoBoundary q} = Icc q₀ (1 / 2) := by
  ext q
  simp only [mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨hq_mem, hle⟩
    refine ⟨?_, hq_mem.2⟩
    by_contra hlt
    push Not at hlt
    have hstrict := directInfoBoundary_strictMonoOn hq_mem hq₀_mem hlt
    linarith
  · rintro ⟨hq₀q, hq2⟩
    have hq_mem : q ∈ Icc (0 : ℝ) (1 / 2) := ⟨hq₀_mem.1.trans hq₀q, hq2⟩
    refine ⟨hq_mem, ?_⟩
    rw [← hq₀_eq]
    exact directInfoBoundary_strictMonoOn.monotoneOn hq₀_mem hq_mem hq₀q

/-- Uniqueness characterization of `directInfoOptCost`: any `q ∈ [0, 1 / 2]` solving
`directInfoBoundary q = rateDistortion ε` equals `directInfoOptCost ε`. -/
theorem directInfoOptCost_eq_of_eq {ε q : ℝ} (hq_mem : q ∈ Icc (0 : ℝ) (1 / 2))
    (hq_eq : directInfoBoundary q = rateDistortion ε) :
    directInfoOptCost ε = q := by
  rw [directInfoOptCost_def, directInfoOptCost_set_eq_Icc hq_mem hq_eq, csInf_Icc hq_mem.2]

/-- For `ε ∈ [0, 1 / 2]`, `directInfoOptCost ε ∈ [0, 1 / 2]`. -/
theorem directInfoOptCost_mem_Icc {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    directInfoOptCost ε ∈ Icc (0 : ℝ) (1 / 2) := by
  obtain ⟨q, ⟨hq_mem, hq_eq⟩, _⟩ := existsUnique_directInfoBoundary_eq_rateDistortion hε
  rwa [directInfoOptCost_eq_of_eq hq_mem hq_eq]

/-- For `ε ∈ [0, 1 / 2]`, `directInfoBoundary (directInfoOptCost ε) = rateDistortion ε`. -/
theorem directInfoBoundary_directInfoOptCost {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) :
    directInfoBoundary (directInfoOptCost ε) = rateDistortion ε := by
  obtain ⟨q, ⟨hq_mem, hq_eq⟩, _⟩ := existsUnique_directInfoBoundary_eq_rateDistortion hε
  rwa [directInfoOptCost_eq_of_eq hq_mem hq_eq]

/-- For `0 < ε < 1 / 2`, `directInfoOptCost ε ∈ (0, 1 / 2)`. -/
theorem directInfoOptCost_mem_Ioo {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    directInfoOptCost ε ∈ Ioo (0 : ℝ) (1 / 2) := by
  have hε_mem : ε ∈ Icc (0 : ℝ) (1 / 2) := ⟨hε0.le, hε1.le⟩
  have hmem := directInfoOptCost_mem_Icc hε_mem
  have heq := directInfoBoundary_directInfoOptCost hε_mem
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro h0
    rw [← h0, directInfoBoundary_zero, ← rateDistortion_half] at heq
    exact (rateDistortion_strictAntiOn hε_mem ⟨by norm_num, le_rfl⟩ hε1).ne heq
  · intro hhalf
    rw [hhalf, directInfoBoundary_half, ← rateDistortion_zero] at heq
    exact (rateDistortion_strictAntiOn ⟨le_rfl, by norm_num⟩ hε_mem hε0).ne heq.symm

@[simp, grind =]
theorem directInfoOptCost_zero : directInfoOptCost 0 = 1 / 2 :=
  directInfoOptCost_eq_of_eq ⟨by norm_num, le_rfl⟩ (by simp)

@[simp, grind =]
theorem directInfoOptCost_two_inv : directInfoOptCost 2⁻¹ = 0 :=
  directInfoOptCost_eq_of_eq ⟨le_rfl, by norm_num⟩ (by simp)

@[grind =]
theorem directInfoOptCost_half : directInfoOptCost (1 / 2) = 0 := by
  rw [one_div, directInfoOptCost_two_inv]

/-- Lower bound characterization of `directInfoOptCost`: if `ε, q ∈ [0, 1 / 2]` and
`rateDistortion ε ≤ directInfoBoundary q`, then `directInfoOptCost ε ≤ q`. -/
theorem directInfoOptCost_le_of_rateDistortion_le {ε q : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) (hq : q ∈ Icc (0 : ℝ) (1 / 2))
    (hle : rateDistortion ε ≤ directInfoBoundary q) :
    directInfoOptCost ε ≤ q := by
  have hmem := directInfoOptCost_mem_Icc hε
  rw [← directInfoBoundary_directInfoOptCost hε] at hle
  by_contra hlt
  push Not at hlt
  exact absurd (directInfoBoundary_strictMonoOn hq hmem hlt) hle.not_gt

/-- Any `q ∈ [0, directInfoOptCost ε)` fails the information threshold `rateDistortion ε`. -/
theorem directInfoBoundary_lt_rateDistortion_of_lt {ε q : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) (hq0 : 0 ≤ q) (hq : q < directInfoOptCost ε) :
    directInfoBoundary q < rateDistortion ε := by
  have hmem := directInfoOptCost_mem_Icc hε
  have hq_mem : q ∈ Icc (0 : ℝ) (1 / 2) := ⟨hq0, hq.le.trans hmem.2⟩
  rw [← directInfoBoundary_directInfoOptCost hε]
  exact directInfoBoundary_strictMonoOn hq_mem hmem hq

/-- `directInfoOptCost` is strictly decreasing on `[0, 1 / 2]`. -/
theorem directInfoOptCost_strictAntiOn :
    StrictAntiOn directInfoOptCost (Icc (0 : ℝ) (1 / 2)) := by
  intro ε₁ hε₁ ε₂ hε₂ hlt
  have h1 : directInfoOptCost ε₁ ∈ Icc (0 : ℝ) (1 / 2) := directInfoOptCost_mem_Icc hε₁
  have h2 : directInfoOptCost ε₂ ∈ Icc (0 : ℝ) (1 / 2) := directInfoOptCost_mem_Icc hε₂
  have hφ : directInfoBoundary (directInfoOptCost ε₂) <
      directInfoBoundary (directInfoOptCost ε₁) := by
    rw [directInfoBoundary_directInfoOptCost hε₁, directInfoBoundary_directInfoOptCost hε₂]
    exact rateDistortion_strictAntiOn hε₁ hε₂ hlt
  by_contra hle
  push Not at hle
  exact absurd (directInfoBoundary_strictMonoOn.monotoneOn h1 h2 hle) hφ.not_ge

/-- Derivative of the boundary gap $G(\epsilon) = \phi(1 / 2 - \epsilon) - R(\epsilon)$
on $(0, 1 / 2)$. -/
theorem hasDerivAt_directInfoBoundary_half_sub_rateDistortion {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    HasDerivAt (fun x ↦ directInfoBoundary (1 / 2 - x) - rateDistortion x)
      (Real.log (2 * (1 - ε) / (1 + 2 * ε))) ε := by
  have hcomp : HasDerivAt (fun x ↦ directInfoBoundary (1 / 2 - x))
      (Real.log (2 * (1 - (1 / 2 - ε)) / (1 - 2 * (1 / 2 - ε))) * (-1)) ε :=
    (hasDerivAt_directInfoBoundary (by linarith) (by linarith)).comp ε
      ((hasDerivAt_id ε).const_sub (1 / 2 : ℝ))
  have hrd := hasDerivAt_rateDistortion hε0.ne' (by linarith)
  refine (hcomp.sub hrd).congr_deriv ?_
  have h1e : 0 < 1 - ε := by linarith
  have h12e : 0 < 1 + 2 * ε := by linarith
  have hnum1 : 2 * (1 - (1 / 2 - ε)) = 1 + 2 * ε := by ring
  have hden1 : 1 - 2 * (1 / 2 - ε) = 2 * ε := by ring
  rw [hnum1, hden1, Real.log_div h12e.ne' (by linarith),
    Real.log_div (mul_pos (by norm_num) h1e).ne' h12e.ne',
    Real.log_mul (by norm_num) h1e.ne',
    Real.log_mul (by norm_num) hε0.ne']
  ring

/-- For `0 < ε < 1 / 2`, `rateDistortion ε < directInfoBoundary (1 / 2 - ε)`. -/
theorem rateDistortion_lt_directInfoBoundary_half_sub {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    rateDistortion ε < directInfoBoundary (1 / 2 - ε) := by
  let G : ℝ → ℝ := fun x ↦ directInfoBoundary (1 / 2 - x) - rateDistortion x
  have hG_cont : Continuous G :=
    (continuous_directInfoBoundary.comp (continuous_const.sub continuous_id)).sub
      continuous_rateDistortion
  have hG_zero : G 0 = 0 := by simp [G]
  have hG_half : G (1 / 2) = 0 := by simp [G]
  have hG_mono : StrictMonoOn G (Icc (0 : ℝ) (1 / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 4)) hG_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc, mem_Ioo] at hx
    rw [(hasDerivAt_directInfoBoundary_half_sub_rateDistortion hx.1 (by linarith)).deriv]
    refine Real.log_pos ?_
    rw [one_lt_div (by linarith)]
    linarith [hx.2]
  have hG_anti : StrictAntiOn G (Icc (1 / 4 : ℝ) (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 4) (1 / 2)) hG_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Icc, mem_Ioo] at hx
    rw [(hasDerivAt_directInfoBoundary_half_sub_rateDistortion (by linarith) hx.2).deriv]
    refine Real.log_neg (div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) ?_
    rw [div_lt_one (by linarith)]
    linarith [hx.1]
  have hG_pos : 0 < G ε := by
    rcases le_total ε (1 / 4) with h | h
    · rw [← hG_zero]
      exact hG_mono ⟨le_rfl, by norm_num⟩ ⟨hε0.le, h⟩ hε0
    · rw [← hG_half]
      exact hG_anti ⟨h, hε1.le⟩ ⟨by norm_num, le_rfl⟩ hε1
  exact sub_pos.mp hG_pos

/-- Strict direct-observation gap: for `0 < ε < 1 / 2`,
`directInfoOptCost ε < 1 / 2 - ε`. -/
theorem directInfoOptCost_lt_half_sub {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    directInfoOptCost ε < 1 / 2 - ε := by
  have hε_mem : ε ∈ Icc (0 : ℝ) (1 / 2) := ⟨hε0.le, hε1.le⟩
  have hq_mem := directInfoOptCost_mem_Icc hε_mem
  have hsub_mem : 1 / 2 - ε ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have hlt : directInfoBoundary (directInfoOptCost ε) < directInfoBoundary (1 / 2 - ε) := by
    rw [directInfoBoundary_directInfoOptCost hε_mem]
    exact rateDistortion_lt_directInfoBoundary_half_sub hε0 hε1
  by_contra hle
  push Not at hle
  exact absurd (directInfoBoundary_strictMonoOn.monotoneOn hsub_mem hq_mem hle) hlt.not_ge

end DirectObservation

/-! ### Single-BSC mutual-information frontier -/

section BSCFrontier

/-- Single-BSC mutual-information frontier
$\Psi_\nu(q) = h_2(q) - \frac{1}{2}(h_2(2 \nu q) + h_2(2 (1 - \nu) q))$. -/
def bscFrontier (ν q : ℝ) : ℝ :=
  Real.binEntropy q - (Real.binEntropy (2 * ν * q) + Real.binEntropy (2 * (1 - ν) * q)) / 2

/-- Definitional expansion of `bscFrontier`. -/
theorem bscFrontier_def (ν q : ℝ) :
    bscFrontier ν q =
      Real.binEntropy q -
        (Real.binEntropy (2 * ν * q) + Real.binEntropy (2 * (1 - ν) * q)) / 2 := by
  rfl

/-- `bscFrontier ν q` equals `miCurve q ((1 - 2 * ν) * q)`. -/
theorem bscFrontier_eq_miCurve (ν q : ℝ) :
    bscFrontier ν q = miCurve q ((1 - 2 * ν) * q) := by
  rw [bscFrontier_def, miCurve_def]
  have h1 : q - (1 - 2 * ν) * q = 2 * ν * q := by ring
  have h2 : q + (1 - 2 * ν) * q = 2 * (1 - ν) * q := by ring
  rw [h1, h2]

/-- `bscFrontier` is jointly continuous in `(ν, q)`. -/
@[fun_prop]
theorem continuous_bscFrontier_uncurry : Continuous (fun p : ℝ × ℝ ↦ bscFrontier p.1 p.2) := by
  have hfun : (fun p : ℝ × ℝ ↦ bscFrontier p.1 p.2) =
      fun p : ℝ × ℝ ↦ miCurve p.2 ((1 - 2 * p.1) * p.2) :=
    funext fun p ↦ bscFrontier_eq_miCurve p.1 p.2
  rw [hfun]
  exact continuous_miCurve.comp (continuous_snd.prodMk
    (((continuous_const.sub (continuous_const.mul continuous_fst))).mul continuous_snd))

/-- `bscFrontier ν` is continuous everywhere. -/
@[fun_prop]
theorem continuous_bscFrontier (ν : ℝ) : Continuous (bscFrontier ν) :=
  continuous_bscFrontier_uncurry.comp (continuous_const.prodMk continuous_id)

/-- `ν ↦ bscFrontier ν q` is continuous everywhere. -/
@[fun_prop]
theorem continuous_bscFrontier_left (q : ℝ) : Continuous (fun ν ↦ bscFrontier ν q) :=
  continuous_bscFrontier_uncurry.comp (continuous_id.prodMk continuous_const)

@[simp, grind =]
theorem bscFrontier_zero (ν : ℝ) : bscFrontier ν 0 = 0 := by
  simp [bscFrontier_def]

@[simp, grind =]
theorem bscFrontier_two_inv (ν : ℝ) : bscFrontier ν 2⁻¹ = rateDistortion ν := by
  rw [bscFrontier_def, rateDistortion_def, Real.binEntropy_two_inv,
    show 2 * ν * 2⁻¹ = ν by ring, show 2 * (1 - ν) * 2⁻¹ = 1 - ν by ring,
    Real.binEntropy_one_sub]
  ring

@[grind =]
theorem bscFrontier_half (ν : ℝ) : bscFrontier ν (1 / 2) = rateDistortion ν := by
  rw [one_div, bscFrontier_two_inv]

@[simp, grind =]
theorem bscFrontier_zero_left (q : ℝ) : bscFrontier 0 q = directInfoBoundary q := by
  simp [bscFrontier_def, directInfoBoundary_def]
  ring

@[simp, grind =]
theorem bscFrontier_one_sub_left (ν q : ℝ) : bscFrontier (1 - ν) q = bscFrontier ν q := by
  simp [bscFrontier_def, add_comm]

/-- For `0 ≤ ν ≤ 1` and `0 ≤ q ≤ 1 / 2`, `0 ≤ bscFrontier ν q`. -/
theorem bscFrontier_nonneg {ν q : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    0 ≤ bscFrontier ν q := by
  rw [bscFrontier_def]
  have h := miCurve_nonneg (q := q) (A := (1 - 2 * ν) * q)
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  rw [miCurve_def] at h
  have h1 : q - (1 - 2 * ν) * q = 2 * ν * q := by ring
  have h2 : q + (1 - 2 * ν) * q = 2 * (1 - ν) * q := by ring
  rwa [h1, h2] at h

/-- For `0 ≤ ν ≤ 1` and `0 ≤ q ≤ 1 / 2`, `bscFrontier ν q ≤ directInfoBoundary q`. -/
theorem bscFrontier_le_directInfoBoundary {ν q : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    bscFrontier ν q ≤ directInfoBoundary q := by
  rw [bscFrontier_eq_miCurve]
  refine miCurve_le_directInfoBoundary hq1 ?_
  rw [abs_mul, abs_of_nonneg hq0]
  have habs : |1 - 2 * ν| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith

/-- Derivative of `bscFrontier ν` on `(0, 1 / 2)` for `0 < ν < 1`. -/
theorem hasDerivAt_bscFrontier {ν q : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    HasDerivAt (bscFrontier ν)
      (Real.log (1 - q) - ν * Real.log (1 - 2 * ν * q) -
        (1 - ν) * Real.log (1 - 2 * (1 - ν) * q) + Real.log 2 - Real.binEntropy ν) q := by
  rw [funext (bscFrontier_def ν)]
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν1
  have hp1_pos : 0 < 2 * ν * q := by positivity
  have hp1_lt1 : 2 * ν * q < 1 := by nlinarith
  have hp2_pos : 0 < 2 * (1 - ν) * q := by positivity
  have hp2_lt1 : 2 * (1 - ν) * q < 1 := by nlinarith
  have h1 : HasDerivAt (fun x ↦ Real.binEntropy (2 * ν * x))
      ((Real.log (1 - 2 * ν * q) - Real.log (2 * ν * q)) * (2 * ν)) q :=
    (Real.hasDerivAt_binEntropy hp1_pos.ne' hp1_lt1.ne).comp q (hasDerivAt_const_mul (2 * ν))
  have h2 : HasDerivAt (fun x ↦ Real.binEntropy (2 * (1 - ν) * x))
      ((Real.log (1 - 2 * (1 - ν) * q) - Real.log (2 * (1 - ν) * q)) * (2 * (1 - ν))) q :=
    (Real.hasDerivAt_binEntropy hp2_pos.ne' hp2_lt1.ne).comp q
      (hasDerivAt_const_mul (2 * (1 - ν)))
  have htot := (Real.hasDerivAt_binEntropy hq0.ne' (by linarith)).sub ((h1.add h2).div_const 2)
  refine htot.congr_deriv ?_
  have h2ν_pos : 0 < 2 * ν := by positivity
  have h21ν_pos : 0 < 2 * (1 - ν) := by positivity
  rw [Real.log_mul h2ν_pos.ne' hq0.ne', Real.log_mul (by norm_num) hν0.ne',
    Real.log_mul h21ν_pos.ne' hq0.ne', Real.log_mul (by norm_num) h1ν.ne',
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  ring

/-- For `0 < ν < 1 / 2`, `bscFrontier ν` is strictly increasing on `[0, 1 / 2]`. -/
theorem bscFrontier_strictMonoOn {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1 / 2) :
    StrictMonoOn (bscFrontier ν) (Icc (0 : ℝ) (1 / 2)) := by
  have hν_lt1 : ν < 1 := hν1.trans (by norm_num)
  have h1ν : 0 < 1 - ν := sub_pos.mpr hν_lt1
  let g : ℝ → ℝ := fun x ↦
    Real.log (1 - x) - ν * Real.log (1 - 2 * ν * x) -
      (1 - ν) * Real.log (1 - 2 * (1 - ν) * x) + Real.log 2 - Real.binEntropy ν
  have hg_cont : ContinuousOn g (Icc 0 (1 / 2)) := by
    have hf1 : ContinuousOn (fun x : ℝ ↦ Real.log (1 - x)) (Icc 0 (1 / 2)) :=
      (by fun_prop : Continuous fun x : ℝ ↦ 1 - x).continuousOn.log
        fun x hx ↦ by linarith [hx.2]
    have hf2 : ContinuousOn (fun x : ℝ ↦ ν * Real.log (1 - 2 * ν * x)) (Icc 0 (1 / 2)) :=
      continuousOn_const.mul
        ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * ν * x).continuousOn.log
          fun x hx ↦ by nlinarith [hx.1, hx.2])
    have hf3 : ContinuousOn (fun x : ℝ ↦ (1 - ν) * Real.log (1 - 2 * (1 - ν) * x))
        (Icc 0 (1 / 2)) :=
      continuousOn_const.mul
        ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * (1 - ν) * x).continuousOn.log
          fun x hx ↦ by nlinarith [hx.1, hx.2])
    exact (((hf1.sub hf2).sub hf3).add continuousOn_const).sub continuousOn_const
  have hg_mono : StrictMonoOn g (Icc 0 (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) hg_cont fun x hx ↦ ?_
    rw [interior_Icc, mem_Ioo] at hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have hc : 0 < 1 - 2 * ν * x := by nlinarith [hx.1, hx.2]
    have hd : 0 < 1 - 2 * (1 - ν) * x := by nlinarith [hx.1, hx.2]
    have hda : HasDerivAt (fun y ↦ Real.log (1 - y)) ((-1) / (1 - x)) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).log h1x.ne'
    have hdb : HasDerivAt (fun y ↦ ν * Real.log (1 - 2 * ν * y))
        (ν * ((-2 * ν) / (1 - 2 * ν * x))) x := by
      have hl : HasDerivAt (fun y ↦ Real.log (1 - 2 * ν * y))
          ((-2 * ν) / (1 - 2 * ν * x)) x :=
        (((hasDerivAt_const_mul (2 * ν)).const_sub 1).congr_deriv (by ring)).log hc.ne'
      exact hl.const_mul ν
    have hdc : HasDerivAt (fun y ↦ (1 - ν) * Real.log (1 - 2 * (1 - ν) * y))
        ((1 - ν) * ((-2 * (1 - ν)) / (1 - 2 * (1 - ν) * x))) x := by
      have hl : HasDerivAt (fun y ↦ Real.log (1 - 2 * (1 - ν) * y))
          ((-2 * (1 - ν)) / (1 - 2 * (1 - ν) * x)) x :=
        (((hasDerivAt_const_mul (2 * (1 - ν))).const_sub 1).congr_deriv (by ring)).log hd.ne'
      exact hl.const_mul (1 - ν)
    have hdg : HasDerivAt g
        ((-1) / (1 - x) - ν * ((-2 * ν) / (1 - 2 * ν * x)) -
          (1 - ν) * ((-2 * (1 - ν)) / (1 - 2 * (1 - ν) * x))) x := by
      simpa [g] using (((hda.sub hdb).sub hdc).add_const (Real.log 2)).sub_const
        (Real.binEntropy ν)
    rw [hdg.deriv]
    have hid : (-1) / (1 - x) - ν * ((-2 * ν) / (1 - 2 * ν * x)) -
        (1 - ν) * ((-2 * (1 - ν)) / (1 - 2 * (1 - ν) * x)) =
        (1 - 2 * ν) ^ 2 / ((1 - 2 * ν * x) * (1 - 2 * (1 - ν) * x) * (1 - x)) := by
      set c := 1 - 2 * ν * x
      set d := 1 - 2 * (1 - ν) * x
      set e := 1 - x
      have he0 : e ≠ 0 := h1x.ne'
      have hc0 : c ≠ 0 := hc.ne'
      have hd0 : d ≠ 0 := hd.ne'
      field_simp
      dsimp only [c, d, e]
      ring
    rw [hid]
    exact div_pos (sq_pos_of_pos (by linarith)) (mul_pos (mul_pos hc hd) h1x)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (continuous_bscFrontier ν).continuousOn fun x hx ↦ ?_
  rw [interior_Icc, mem_Ioo] at hx
  rw [(hasDerivAt_bscFrontier hν0 hν_lt1 hx.1 hx.2).deriv]
  have hg0 : g 0 = rateDistortion ν := by
    simp [g, rateDistortion_def]
  have hrd : 0 < rateDistortion ν := rateDistortion_pos ⟨hν0.le, hν1⟩
  have hgx : g 0 < g x := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2.le⟩ hx.1
  change 0 < g x
  linarith

end BSCFrontier

end Papers.arxiv_2610_00291
