module

/- Source paper attribution (adapted work):
   Adapted from: Yihan Zhang, "Sharp One-Dimensional Sub-Gaussian Comparison in Convex Order",
   arXiv:2604.26819 (v2), https://arxiv.org/abs/2604.26819. Copyright (c) 2026 Yihan Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# The Gaussian Isoperimetric Function and Its Sharp Elementary Lower Bound

This module formalizes the Gaussian isoperimetric preliminaries, the sharp elementary lower bound
on the standard Gaussian isoperimetric profile, and the complete hyperbolic-error-function
calculus of Appendix A from Yihan Zhang, *Sharp One-Dimensional Sub-Gaussian Comparison in Convex
Order* (`arXiv:2604.26819v2`).

For $p \in (0, 1)$, let $I(p) = \varphi(\Phi^{-1}(p))$ be the Gaussian isoperimetric function
extended by $0$ at the boundary points $0$ and $1$, and let
$$K(p) = \frac{\log((1 - p) / p)}{1 - 2p}$$
with its continuous value $2$ at the removable singularity $p = 1 / 2$. We prove the global
inequality
$$\frac{2}{\sqrt{\pi}} \, p(1 - p) \sqrt{K(p)} \le I(p) \qquad (p \in [0, 1])$$
by reducing $(0, 1 / 2)$ via $u = 1 - 2p = \tanh t$ ($t > 0$) to nonnegativity of
$H(t) = \mathrm{erf}(\sqrt{R(t) / 2}) - \tanh t$, where
$R(t) = 4 \log(\cosh t) - \log(t / \tanh t)$, and establishing strict decrease of the auxiliary
function $M(t) = R'(t) \sqrt{t / (\tanh t \cdot R(t))}$ on $(0, \infty)$. Taking $p \to 1 / 2$
proves that the constant $2 / \sqrt{\pi}$ is optimal.

## Main declarations

- `Papers.arxiv_2604_26819.erfc_eq_two_mul_one_sub_cdf_gaussianReal`: identity
  `erfc x = 2 * (1 - Φ (√2 * x))`.
- `Papers.arxiv_2604_26819.gaussianIsoperimetric`: the standard Gaussian isoperimetric function
  `I(p) = φ(Φ⁻¹(p))` on `(0, 1)`, vanishing outside `(0, 1)`, together with reflection symmetry,
  median value `1 / √(2π)`, nonnegativity, and continuity on `[0, 1]`.
- `Papers.arxiv_2604_26819.kearnsSaulRatio`, `Papers.arxiv_2604_26819.isoperimetricElemBound`:
  the removable-singularity log-odds ratio `K(p)` and the elementary profile
  `(2 / √π) * (p * (1 - p)) * √(K(p))`, together with `2 ≤ K(p)` on `(0, 1)` and continuity.
- `Papers.arxiv_2604_26819.isoperimetricAuxR`, `Papers.arxiv_2604_26819.isoperimetricAuxM`,
  `Papers.arxiv_2604_26819.isoperimetricAuxH`: the auxiliary functions `R`, `M`, and `H` on
  `(0, ∞)`, positivity of `R'` and `R`, strict decrease
  `Papers.arxiv_2604_26819.strictAntiOn_isoperimetricAuxM`, and nonnegativity
  `Papers.arxiv_2604_26819.isoperimetricAuxH_nonneg`.
- `Papers.arxiv_2604_26819.isoperimetricElemBound_le_gaussianIsoperimetric`,
  `Papers.arxiv_2604_26819.mul_sqrt_log_div_le_gaussianIsoperimetric`,
  `Papers.arxiv_2604_26819.sqrt_two_mul_isoperimetric_bound`: forms of the Gaussian isoperimetric
  lower bound on `[0, 1]`.
- `Papers.arxiv_2604_26819.le_two_div_sqrt_pi_of_forall_le_gaussianIsoperimetric`: sharpness of
  the constant `2 / √π`.

## Source correspondence

- `cx_mgf.tex` (`arXiv:2604.26819v2`):
  - Section 2 Preliminaries (lines 222–241):
    `Papers.arxiv_2604_26819.erfc_eq_two_mul_one_sub_cdf_gaussianReal`,
    `Papers.arxiv_2604_26819.gaussianIsoperimetric`,
    `Papers.arxiv_2604_26819.gaussianIsoperimetric_one_sub`,
    `Papers.arxiv_2604_26819.continuousOn_gaussianIsoperimetric`.
  - `\label{lem:I}` and `\label{eqn:I}` (lines 244–250, 417, 426–428):
    `Papers.arxiv_2604_26819.kearnsSaulRatio`, `Papers.arxiv_2604_26819.isoperimetricElemBound`,
    `Papers.arxiv_2604_26819.isoperimetricElemBound_le_gaussianIsoperimetric`,
    `Papers.arxiv_2604_26819.mul_sqrt_log_div_le_gaussianIsoperimetric`,
    `Papers.arxiv_2604_26819.sqrt_two_mul_isoperimetric_bound`.
  - `\label{rk:I}` (lines 254–258):
    `Papers.arxiv_2604_26819.le_two_div_sqrt_pi_of_forall_le_gaussianIsoperimetric`.
  - Appendix A `\label{app:ineq}` (lines 549–1066):
    - `\label{eqn:R}`, `\label{eqn:expR}`, `\label{lem:R}`:
      `Papers.arxiv_2604_26819.isoperimetricAuxR`,
      `Papers.arxiv_2604_26819.hasDerivAt_isoperimetricAuxR`,
      `Papers.arxiv_2604_26819.deriv_isoperimetricAuxR`,
      `Papers.arxiv_2604_26819.deriv_isoperimetricAuxR_pos`,
      `Papers.arxiv_2604_26819.tendsto_isoperimetricAuxR_nhdsGT_zero`,
      `Papers.arxiv_2604_26819.isoperimetricAuxR_pos`,
      `Papers.arxiv_2604_26819.exp_neg_isoperimetricAuxR_div_two`.
    - `\label{eqn:M}`, `\label{lem:M}`:
      `Papers.arxiv_2604_26819.isoperimetricAuxM`, `Papers.arxiv_2604_26819.isoperimetricAuxM_eq`,
      `Papers.arxiv_2604_26819.strictAntiOn_isoperimetricAuxM`.
    - `\label{eqn:H}`, `\label{lem:H}`:
      `Papers.arxiv_2604_26819.isoperimetricAuxH`,
      `Papers.arxiv_2604_26819.hasDerivAt_isoperimetricAuxH`,
      `Papers.arxiv_2604_26819.isoperimetricAuxH_nonneg`.
-/

public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped NNReal Topology

namespace Papers.arxiv_2604_26819

/-! ### Standard Gaussian preliminaries and the isoperimetric function -/

section Preliminaries

/-- Complementary error function in terms of the standard Gaussian cumulative distribution
function: `erfc x = 2 * (1 - Φ (√2 * x))`. -/
theorem erfc_eq_two_mul_one_sub_cdf_gaussianReal (x : ℝ) :
    TauCeti.Real.erfc x = 2 * (1 - cdf (gaussianReal 0 1) (√2 * x)) := by
  have hsqrt : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one, mul_div_cancel_left₀ x hsqrt,
    TauCeti.Real.erfc_def]
  ring

/-- The standard Gaussian isoperimetric function `I(p) = φ(Φ⁻¹(p))` for `p ∈ (0, 1)`, extended by
`0` outside `(0, 1)`. -/
noncomputable def gaussianIsoperimetric (p : ℝ) : ℝ :=
  if p ∈ Set.Ioo (0 : ℝ) 1 then gaussianPDFReal 0 1 (stdNormalQuantile p) else 0

/-- Defining piecewise formula for `Papers.arxiv_2604_26819.gaussianIsoperimetric`. -/
theorem gaussianIsoperimetric_def (p : ℝ) :
    gaussianIsoperimetric p =
      if p ∈ Set.Ioo (0 : ℝ) 1 then gaussianPDFReal 0 1 (stdNormalQuantile p) else 0 := by
  rfl

/-- On `(0, 1)`, `gaussianIsoperimetric p` evaluates to `gaussianPDFReal 0 1 (stdNormalQuantile p)`.
-/
theorem gaussianIsoperimetric_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    gaussianIsoperimetric p = gaussianPDFReal 0 1 (stdNormalQuantile p) := by
  rw [gaussianIsoperimetric_def, ite_eq_left hp]

private lemma gaussianIsoperimetric_of_notMem_Ioo {p : ℝ} (hp : p ∉ Set.Ioo 0 1) :
    gaussianIsoperimetric p = 0 := by
  rw [gaussianIsoperimetric_def, ite_eq_right hp]

/-- For `p ≤ 0`, `gaussianIsoperimetric p` vanishes. -/
theorem gaussianIsoperimetric_of_le_zero {p : ℝ} (hp : p ≤ 0) :
    gaussianIsoperimetric p = 0 :=
  gaussianIsoperimetric_of_notMem_Ioo fun h ↦ hp.not_gt h.1

/-- For `1 ≤ p`, `gaussianIsoperimetric p` vanishes. -/
theorem gaussianIsoperimetric_of_one_le {p : ℝ} (hp : 1 ≤ p) :
    gaussianIsoperimetric p = 0 :=
  gaussianIsoperimetric_of_notMem_Ioo fun h ↦ hp.not_gt h.2

/-- The Gaussian isoperimetric function vanishes at `0`. -/
@[simp, grind =]
theorem gaussianIsoperimetric_zero : gaussianIsoperimetric 0 = 0 :=
  gaussianIsoperimetric_of_le_zero le_rfl

/-- The Gaussian isoperimetric function vanishes at `1`. -/
@[simp, grind =]
theorem gaussianIsoperimetric_one : gaussianIsoperimetric 1 = 0 :=
  gaussianIsoperimetric_of_one_le le_rfl

private lemma gaussianPDFReal_zero_one_neg (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  simp [gaussianPDFReal_def]

/-- Reflection symmetry `I(1 - p) = I(p)` of the Gaussian isoperimetric function around `1 / 2`. -/
theorem gaussianIsoperimetric_one_sub (p : ℝ) :
    gaussianIsoperimetric (1 - p) = gaussianIsoperimetric p := by
  by_cases hp : p ∈ Set.Ioo (0 : ℝ) 1
  · have hp' : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.2 hp.2, sub_lt_self 1 hp.1⟩
    rw [gaussianIsoperimetric_of_mem_Ioo hp', gaussianIsoperimetric_of_mem_Ioo hp,
      stdNormalQuantile_one_sub hp.1 hp.2, gaussianPDFReal_zero_one_neg]
  · have hp' : 1 - p ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hp ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [gaussianIsoperimetric_of_notMem_Ioo hp', gaussianIsoperimetric_of_notMem_Ioo hp]

/-- At the median `p = 1 / 2`, the Gaussian isoperimetric function equals `1 / √(2π)`. -/
theorem gaussianIsoperimetric_one_half :
    gaussianIsoperimetric (1 / 2) = 1 / √(2 * Real.pi) := by
  rw [gaussianIsoperimetric_of_mem_Ioo ⟨by norm_num, by norm_num⟩, stdNormalQuantile_one_half]
  simp [one_div]

/-- The Gaussian isoperimetric function is nonnegative everywhere on `ℝ`. -/
theorem gaussianIsoperimetric_nonneg (p : ℝ) : 0 ≤ gaussianIsoperimetric p := by
  rw [gaussianIsoperimetric_def]
  split_ifs
  · exact gaussianPDFReal_nonneg 0 1 _
  · exact le_rfl

private lemma gaussianIsoperimetric_eq_exp_erfInv {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    gaussianIsoperimetric p = (√(2 * Real.pi))⁻¹ * Real.exp (-Real.erfInv (2 * p - 1) ^ 2) := by
  rw [gaussianIsoperimetric_of_mem_Ioo hp, stdNormalQuantile_eq_erfInv hp, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, mul_pow, Real.sq_sqrt zero_le_two]
  congr 2
  ring

private lemma tendsto_gaussianIsoperimetric_nhdsGT_zero :
    Tendsto gaussianIsoperimetric (𝓝[>] 0) (𝓝 0) := by
  have hlin : Tendsto (fun p : ℝ ↦ 2 * p - 1) (𝓝[>] 0) (𝓝[>] (-1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun p : ℝ ↦ 2 * p - 1 := by fun_prop
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
      exact Set.mem_Ioi.2 (by linarith)
  have herf : Tendsto (fun p : ℝ ↦ -Real.erfInv (2 * p - 1)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_erfInv_nhdsGT_neg_one.comp hlin)
  have hsq : Tendsto (fun p : ℝ ↦ Real.erfInv (2 * p - 1) ^ 2) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp herf).congr fun p ↦ by
      simp [Function.comp_apply]
  have hexp : Tendsto (fun p : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-Real.erfInv (2 * p - 1) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).const_mul (√(2 * Real.pi))⁻¹
  refine hexp.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
  exact (gaussianIsoperimetric_eq_exp_erfInv hp).symm

private lemma continuousWithinAt_one_of_one_sub {f : ℝ → ℝ} (hsym : ∀ q, f (1 - q) = f q)
    (h0 : ContinuousWithinAt f (Set.Icc 0 1) 0) :
    ContinuousWithinAt f (Set.Icc 0 1) 1 := by
  have h0' : ContinuousWithinAt f (Set.Icc 0 1) (1 - 1) := by rwa [sub_self]
  have hc : ContinuousWithinAt (fun q : ℝ ↦ 1 - q) (Set.Icc 0 1) 1 :=
    (by fun_prop : Continuous fun q : ℝ ↦ 1 - q).continuousWithinAt
  have hsub : MapsTo (fun q : ℝ ↦ 1 - q) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun q hq ↦ ⟨sub_nonneg.2 hq.2, sub_le_self 1 hq.1⟩
  exact (h0'.comp hc hsub).congr (fun q _ ↦ (hsym q).symm) (hsym 1).symm

/-- The Gaussian isoperimetric function is continuous on the closed unit interval `[0, 1]`. -/
theorem continuousOn_gaussianIsoperimetric :
    ContinuousOn gaussianIsoperimetric (Set.Icc 0 1) := by
  have h0 : ContinuousWithinAt gaussianIsoperimetric (Set.Icc 0 1) 0 := by
    have hIoi : ContinuousWithinAt gaussianIsoperimetric (Set.Ioi 0) 0 := by
      simpa [ContinuousWithinAt, gaussianIsoperimetric_zero] using
        tendsto_gaussianIsoperimetric_nhdsGT_zero
    exact (continuousWithinAt_Ioi_iff_Ici.mp hIoi).mono Icc_subset_Ici_self
  intro p hp
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · exact h0
  rcases eq_or_lt_of_le hp.2 with rfl | hp1
  · exact continuousWithinAt_one_of_one_sub gaussianIsoperimetric_one_sub h0
  · have hlin_mem : 2 * p - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hlin_c : ContinuousAt (fun q : ℝ ↦ 2 * q - 1) p :=
      (by fun_prop : Continuous fun q : ℝ ↦ 2 * q - 1).continuousAt
    have herf : ContinuousAt (fun q : ℝ ↦ Real.erfInv (2 * q - 1)) p :=
      ((Real.continuousAt_erfInv hlin_mem).comp (x := p) hlin_c).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hpow : ContinuousAt (fun q : ℝ ↦ -Real.erfInv (2 * q - 1) ^ 2) p :=
      (herf.pow 2).neg.congr (Eventually.of_forall fun _ ↦ rfl)
    have hexp : ContinuousAt (fun q : ℝ ↦ Real.exp (-Real.erfInv (2 * q - 1) ^ 2)) p :=
      (Real.continuous_exp.continuousAt.comp (x := p) hpow).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hcont_at : ContinuousAt
        (fun q : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-Real.erfInv (2 * q - 1) ^ 2)) p :=
      (continuousAt_const.mul hexp).congr (Eventually.of_forall fun _ ↦ rfl)
    have heq : gaussianIsoperimetric =ᶠ[𝓝 p]
        fun q : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-Real.erfInv (2 * q - 1) ^ 2) := by
      filter_upwards [Ioo_mem_nhds hp0 hp1] with q hq using gaussianIsoperimetric_eq_exp_erfInv hq
    exact (hcont_at.congr heq.symm).continuousWithinAt

end Preliminaries

/-! ### Removable-singularity log-odds ratio and elementary lower bound -/

section KearnsSaulAndElemBound

/-- The Kearns–Saul log-odds ratio `log ((1 - p) / p) / (1 - 2 * p)` extended by its removable
limit `2` at `p = 1 / 2`. -/
noncomputable def kearnsSaulRatio (p : ℝ) : ℝ :=
  if p = 1 / 2 then 2 else Real.log ((1 - p) / p) / (1 - 2 * p)

/-- Unfolding identity for `Papers.arxiv_2604_26819.kearnsSaulRatio`. -/
theorem kearnsSaulRatio_def (p : ℝ) :
    kearnsSaulRatio p = if p = 1 / 2 then 2 else Real.log ((1 - p) / p) / (1 - 2 * p) := by
  rfl

/-- At `p = 2⁻¹`, `kearnsSaulRatio` evaluates to `2`. -/
@[simp, grind =]
theorem kearnsSaulRatio_inv_two : kearnsSaulRatio 2⁻¹ = 2 := by
  rw [kearnsSaulRatio_def, ite_eq_left (by norm_num)]

/-- At `p = 1 / 2`, `kearnsSaulRatio` evaluates to `2`. -/
@[grind =]
theorem kearnsSaulRatio_one_half : kearnsSaulRatio (1 / 2) = 2 := by
  rw [one_div, kearnsSaulRatio_inv_two]

/-- Away from `p = 1 / 2`, `kearnsSaulRatio p` equals `Real.log ((1 - p) / p) / (1 - 2 * p)`. -/
theorem kearnsSaulRatio_of_ne_one_half {p : ℝ} (hp : p ≠ 1 / 2) :
    kearnsSaulRatio p = Real.log ((1 - p) / p) / (1 - 2 * p) := by
  rw [kearnsSaulRatio_def, ite_eq_right hp]

/-- Reflection symmetry `kearnsSaulRatio (1 - p) = kearnsSaulRatio p` around `1 / 2`. -/
theorem kearnsSaulRatio_one_sub (p : ℝ) :
    kearnsSaulRatio (1 - p) = kearnsSaulRatio p := by
  by_cases hp : p = 1 / 2
  · subst hp
    norm_num [kearnsSaulRatio_one_half]
  · have hp' : 1 - p ≠ 1 / 2 := fun h ↦ hp (by linarith)
    rw [kearnsSaulRatio_of_ne_one_half hp', kearnsSaulRatio_of_ne_one_half hp]
    have hlog : Real.log ((1 - (1 - p)) / (1 - p)) = -Real.log ((1 - p) / p) := by
      rw [sub_sub_cancel, ← inv_div, Real.log_inv]
    have hden : 1 - 2 * (1 - p) = -(1 - 2 * p) := by ring
    rw [hlog, hden, neg_div_neg_eq]

private lemma log_one_sub_div_eq_two_mul_artanh {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Real.log ((1 - p) / p) = 2 * Real.artanh (1 - 2 * p) := by
  have hu : 1 - 2 * p ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hfrac : (1 + (1 - 2 * p)) / (1 - (1 - 2 * p)) = (1 - p) / p := by
    have hp0 : p ≠ 0 := hp.1.ne'
    field_simp
    ring
  rw [Real.artanh_eq_half_log hu, hfrac]
  ring

private lemma kearnsSaulRatio_eq_two_mul_artanh_div {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hne : p ≠ 1 / 2) :
    kearnsSaulRatio p = 2 * (Real.artanh (1 - 2 * p) / (1 - 2 * p)) := by
  rw [kearnsSaulRatio_of_ne_one_half hne, log_one_sub_div_eq_two_mul_artanh hp, mul_div_assoc]

/-- On `(0, 1)`, the Kearns–Saul ratio is bounded below by `2`. -/
theorem two_le_kearnsSaulRatio {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    2 ≤ kearnsSaulRatio p := by
  by_cases hne : p = 1 / 2
  · rw [hne, kearnsSaulRatio_one_half]
  · rw [kearnsSaulRatio_eq_two_mul_artanh_div hp hne]
    set u : ℝ := 1 - 2 * p
    have hu0 : u ≠ 0 := fun h ↦ hne (by linarith)
    have hu_abs : |u| < 1 := abs_lt.2 ⟨by linarith [hp.2], by linarith [hp.1]⟩
    have hu_pos : 0 < |u| := abs_pos.2 hu0
    have hodd : Real.artanh u / u = Real.artanh |u| / |u| := by
      rcases lt_or_gt_of_ne hu0 with hneg | hpos
      · rw [abs_of_neg hneg, Real.artanh_neg_eq_neg_artanh, neg_div_neg_eq]
      · rw [abs_of_pos hpos]
    have hle : 1 ≤ Real.artanh |u| / |u| :=
      (one_le_div hu_pos).2 (Real.self_le_artanh (abs_nonneg u) hu_abs)
    linarith [hodd ▸ hle]

/-- On `(0, 1)`, the Kearns–Saul ratio is strictly positive. -/
theorem kearnsSaulRatio_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < kearnsSaulRatio p :=
  lt_of_lt_of_le two_pos (two_le_kearnsSaulRatio hp)

private lemma tendsto_log_div_nhdsNE_one_half :
    Tendsto (fun p : ℝ ↦ Real.log ((1 - p) / p) / (1 - 2 * p)) (𝓝[≠] (1 / 2)) (𝓝 2) := by
  have hlin : Tendsto (fun p : ℝ ↦ 1 - 2 * p) (𝓝[≠] (1 / 2)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun p : ℝ ↦ 1 - 2 * p := by fun_prop
      simpa using hc.tendsto (1 / 2) |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with p (hp : p ≠ 1 / 2) h0
      rw [Set.mem_singleton_iff] at h0
      exact hp (by linarith)
  have hart : Tendsto (fun p : ℝ ↦ 2 * (Real.artanh (1 - 2 * p) / (1 - 2 * p)))
      (𝓝[≠] (1 / 2)) (𝓝 2) := by
    simpa [Function.comp_def] using (Real.tendsto_artanh_div_nhdsNE_zero.comp hlin).const_mul 2
  refine hart.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1))] with p hp
  rw [log_one_sub_div_eq_two_mul_artanh hp, mul_div_assoc]

/-- The Kearns–Saul ratio is continuous on `(0, 1)`, across its removable singularity at `1 / 2`.
-/
theorem continuousOn_kearnsSaulRatio : ContinuousOn kearnsSaulRatio (Set.Ioo 0 1) := by
  intro p hp
  by_cases hne : p = 1 / 2
  · subst hne
    refine ContinuousAt.continuousWithinAt ?_
    rw [continuousAt_iff_punctured_nhds, kearnsSaulRatio_one_half]
    refine tendsto_log_div_nhdsNE_one_half.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (kearnsSaulRatio_of_ne_one_half hq).symm
  · refine ContinuousAt.continuousWithinAt ?_
    have hpos : (1 - p) / p ≠ 0 := div_ne_zero (sub_pos.2 hp.2).ne' hp.1.ne'
    have hden : 1 - 2 * p ≠ 0 := fun h0 ↦ hne (by linarith)
    have hdiv : ContinuousAt (fun q : ℝ ↦ (1 - q) / q) p :=
      ((continuousAt_const.sub continuousAt_id).div continuousAt_id hp.1.ne').congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hlog : ContinuousAt (fun q : ℝ ↦ Real.log ((1 - q) / q)) p :=
      (ContinuousAt.comp (g := Real.log) (f := fun q : ℝ ↦ (1 - q) / q) (x := p)
        (Real.continuousAt_log hpos) hdiv).congr (Eventually.of_forall fun _ ↦ rfl)
    have hden_c : ContinuousAt (fun q : ℝ ↦ 1 - 2 * q) p :=
      (by fun_prop : Continuous fun q : ℝ ↦ 1 - 2 * q).continuousAt
    have hq_cont : ContinuousAt (fun q : ℝ ↦ Real.log ((1 - q) / q) / (1 - 2 * q)) p :=
      (hlog.div hden_c hden).congr (Eventually.of_forall fun _ ↦ rfl)
    refine hq_cont.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hne] with q hq
    exact (kearnsSaulRatio_of_ne_one_half hq).symm

/-- The elementary lower bound `(2 / √π) * (p * (1 - p)) * √(kearnsSaulRatio p)` for the Gaussian
isoperimetric function. -/
noncomputable def isoperimetricElemBound (p : ℝ) : ℝ :=
  2 / √Real.pi * (p * (1 - p)) * √(kearnsSaulRatio p)

/-- Unfolding identity for `Papers.arxiv_2604_26819.isoperimetricElemBound`. -/
theorem isoperimetricElemBound_def (p : ℝ) :
    isoperimetricElemBound p = 2 / √Real.pi * (p * (1 - p)) * √(kearnsSaulRatio p) := by
  rfl

/-- At `p = 0`, `isoperimetricElemBound` vanishes. -/
@[simp, grind =]
theorem isoperimetricElemBound_zero : isoperimetricElemBound 0 = 0 := by
  simp [isoperimetricElemBound_def]

/-- At `p = 1`, `isoperimetricElemBound` vanishes. -/
@[simp, grind =]
theorem isoperimetricElemBound_one : isoperimetricElemBound 1 = 0 := by
  simp [isoperimetricElemBound_def]

/-- At `p = 1 / 2`, `isoperimetricElemBound` equals `1 / √(2π)`, matching `gaussianIsoperimetric`.
-/
theorem isoperimetricElemBound_one_half :
    isoperimetricElemBound (1 / 2) = 1 / √(2 * Real.pi) := by
  have hpi : (√Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  rw [isoperimetricElemBound_def, kearnsSaulRatio_one_half, Real.sqrt_mul zero_le_two]
  field_simp
  rw [sq, Real.mul_self_sqrt zero_le_two]
  ring

/-- Reflection symmetry `isoperimetricElemBound (1 - p) = isoperimetricElemBound p` around `1 / 2`.
-/
theorem isoperimetricElemBound_one_sub (p : ℝ) :
    isoperimetricElemBound (1 - p) = isoperimetricElemBound p := by
  rw [isoperimetricElemBound_def, isoperimetricElemBound_def, kearnsSaulRatio_one_sub]
  ring

private lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun p : ℝ ↦ p * Real.log p) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_inv_nhdsGT_zero).neg
  simp only [neg_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  simp only [Function.comp_apply, pow_one, one_mul, add_zero, Real.log_inv]
  field_simp [hp.ne']

private lemma tendsto_isoperimetricElemBound_nhdsGT_zero :
    Tendsto isoperimetricElemBound (𝓝[>] 0) (𝓝 0) := by
  have hrad : Tendsto
      (fun p : ℝ ↦ (p ^ 2 * Real.log (1 - p) - p * (p * Real.log p)) / (1 - 2 * p))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ ↦ p ^ 2 * Real.log (1 - p)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun p : ℝ ↦ p ^ 2 * Real.log (1 - p)) 0 := by
        have hsub : ContinuousAt (fun p : ℝ ↦ 1 - p) 0 := by fun_prop
        have hlog : ContinuousAt (fun p : ℝ ↦ Real.log (1 - p)) 0 :=
          ((Real.continuousAt_log (by norm_num)).comp (x := 0) hsub).congr
            (Eventually.of_forall fun _ ↦ rfl)
        exact ((continuousAt_id.pow 2).mul hlog).congr (Eventually.of_forall fun _ ↦ rfl)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun p : ℝ ↦ p * (p * Real.log p)) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_mul_log_nhdsGT_zero
      rw [zero_mul] at h
      exact h.congr fun _ ↦ rfl
    have h3 : Tendsto (fun p : ℝ ↦ 1 - 2 * p) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun p : ℝ ↦ 1 - 2 * p := by fun_prop
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hdiv := (h1.sub h2).div h3 one_ne_zero
    norm_num at hdiv
    exact hdiv.congr fun _ ↦ rfl
  have hfull : Tendsto (fun p : ℝ ↦ 2 / √Real.pi * (1 - p) *
      √((p ^ 2 * Real.log (1 - p) - p * (p * Real.log p)) / (1 - 2 * p))) (𝓝[>] 0) (𝓝 0) := by
    have hfac : Tendsto (fun p : ℝ ↦ 2 / √Real.pi * (1 - p)) (𝓝[>] 0) (𝓝 (2 / √Real.pi)) := by
      have hc : Continuous fun p : ℝ ↦ 2 / √Real.pi * (1 - p) := by fun_prop
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hsq : Tendsto (fun p : ℝ ↦
        √((p ^ 2 * Real.log (1 - p) - p * (p * Real.log p)) / (1 - 2 * p))) (𝓝[>] 0) (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hrad
      rw [Real.sqrt_zero] at h
      exact h.congr fun _ ↦ rfl
    simpa using hfac.mul hsq
  refine hfull.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with p hp
  have hp_ne : p ≠ 1 / 2 := by linarith [hp.2]
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  rw [isoperimetricElemBound_def, kearnsSaulRatio_of_ne_one_half hp_ne]
  have hmul : 2 / √Real.pi * (p * (1 - p)) * √(Real.log ((1 - p) / p) / (1 - 2 * p)) =
      2 / √Real.pi * (1 - p) * (√(p ^ 2) * √(Real.log ((1 - p) / p) / (1 - 2 * p))) := by
    rw [Real.sqrt_sq hp.1.le]
    ring
  rw [hmul, ← Real.sqrt_mul (sq_nonneg p), Real.log_div hp1.ne' hp.1.ne']
  congr 2
  ring

/-- The elementary isoperimetric bound is continuous on `[0, 1]`. -/
theorem continuousOn_isoperimetricElemBound :
    ContinuousOn isoperimetricElemBound (Set.Icc 0 1) := by
  have h0 : ContinuousWithinAt isoperimetricElemBound (Set.Icc 0 1) 0 := by
    have hIoi : ContinuousWithinAt isoperimetricElemBound (Set.Ioi 0) 0 := by
      simpa [ContinuousWithinAt, isoperimetricElemBound_zero] using
        tendsto_isoperimetricElemBound_nhdsGT_zero
    exact (continuousWithinAt_Ioi_iff_Ici.mp hIoi).mono Icc_subset_Ici_self
  intro p hp
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · exact h0
  rcases eq_or_lt_of_le hp.2 with rfl | hp1
  · exact continuousWithinAt_one_of_one_sub isoperimetricElemBound_one_sub h0
  · have hcont_ks : ContinuousAt kearnsSaulRatio p :=
      continuousOn_kearnsSaulRatio.continuousAt (Ioo_mem_nhds hp0 hp1)
    have hsqrt_ks : ContinuousAt (fun q : ℝ ↦ √(kearnsSaulRatio q)) p :=
      (Real.continuous_sqrt.continuousAt.comp (x := p) hcont_ks).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hpoly : ContinuousAt (fun q : ℝ ↦ 2 / √Real.pi * (q * (1 - q))) p :=
      (by fun_prop : Continuous fun q : ℝ ↦ 2 / √Real.pi * (q * (1 - q))).continuousAt
    have hcont : ContinuousAt isoperimetricElemBound p :=
      (hpoly.mul hsqrt_ks).congr (Eventually.of_forall fun q ↦ (isoperimetricElemBound_def q).symm)
    exact hcont.continuousWithinAt

end KearnsSaulAndElemBound

/-! ### Appendix A: Hyperbolic-error-function auxiliary calculus -/

section AppendixA

private lemma hasDerivAt_tanh_sub_sq (t : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  rw [Real.one_sub_tanh_sq]
  exact Real.hasDerivAt_tanh t

private lemma pos_of_zero_of_hasDerivAt_pos (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x > 0, 0 < f' x) {t : ℝ} (ht : 0 < t) :
    0 < f t := by
  have hmono : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        exact hpos x hx
  simpa [hf0] using hmono (Set.mem_Ici.2 le_rfl) (le_of_lt ht) ht

private lemma pos_of_tendsto_nhdsGT_zero_of_hasDerivAt_pos (f f' : ℝ → ℝ)
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 0)) (hd : ∀ x > 0, HasDerivAt f (f' x) x)
    (hpos : ∀ x > 0, 0 < f' x) {t : ℝ} (ht : 0 < t) :
    0 < f t := by
  have hmono : StrictMonoOn f (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ioi] at hx
        rw [(hd x hx).deriv]
        exact hpos x hx
  have hhalf : 0 < t / 2 := half_pos ht
  have hle : 0 ≤ f (t / 2) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hhalf] with s hs
    exact (hmono hs.1 hhalf hs.2).le
  exact lt_of_le_of_lt hle (hmono hhalf ht (half_lt_self ht))

private lemma tanh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  simpa using Real.tanh_strictMono ht

private lemma tanh_lt_self_of_pos {t : ℝ} (ht : 0 < t) : Real.tanh t < t := by
  suffices 0 < t - Real.tanh t by linarith
  refine pos_of_zero_of_hasDerivAt_pos (fun x ↦ x - Real.tanh x) (fun x ↦ Real.tanh x ^ 2)
    (by simp)
    (fun x ↦ ((hasDerivAt_id' x).fun_sub (hasDerivAt_tanh_sub_sq x)).congr_deriv (by ring))
    (fun x hx ↦ sq_pos_of_pos (tanh_pos_of_pos hx)) ht

private lemma sub_cube_div_three_lt_tanh {t : ℝ} (ht : 0 < t) :
    t - t ^ 3 / 3 < Real.tanh t := by
  suffices 0 < Real.tanh t - (t - t ^ 3 / 3) by linarith
  refine pos_of_zero_of_hasDerivAt_pos (fun x ↦ Real.tanh x - (x - x ^ 3 / 3))
    (fun x ↦ x ^ 2 - Real.tanh x ^ 2) (by simp) (fun x ↦ ?_) (fun x hx ↦ ?_) ht
  · have hp : HasDerivAt (fun y : ℝ ↦ y - y ^ 3 / 3) (1 - x ^ 2) x :=
      ((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by ring)
    exact ((hasDerivAt_tanh_sub_sq x).fun_sub hp).congr_deriv (by ring)
  · nlinarith [tanh_lt_self_of_pos hx, tanh_pos_of_pos hx]

private lemma tanh_lt_sub_cube_add_fifth {t : ℝ} (ht : 0 < t) :
    Real.tanh t < t - t ^ 3 / 3 + 2 * t ^ 5 / 15 := by
  suffices 0 < (t - t ^ 3 / 3 + 2 * t ^ 5 / 15) - Real.tanh t by linarith
  refine pos_of_zero_of_hasDerivAt_pos (fun x ↦ (x - x ^ 3 / 3 + 2 * x ^ 5 / 15) - Real.tanh x)
    (fun x ↦ Real.tanh x ^ 2 - x ^ 2 + 2 * x ^ 4 / 3) (by simp) (fun x ↦ ?_) (fun x hx ↦ ?_) ht
  · have hp1 : HasDerivAt (fun y : ℝ ↦ y - y ^ 3 / 3) (1 - x ^ 2) x :=
      ((hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 5 / 15) (2 * x ^ 4 / 3) x :=
      (((hasDerivAt_pow 5 x).const_mul 2).div_const 15).congr_deriv (by ring)
    exact ((hp1.fun_add hp2).fun_sub (hasDerivAt_tanh_sub_sq x)).congr_deriv (by ring)
  · rcases le_or_gt x (3 / 2) with hle | hgt
    · have hlow := sub_cube_div_three_lt_tanh hx
      have hx2 : x ^ 2 ≤ 9 / 4 := by nlinarith
      have hnonneg : 0 ≤ x - x ^ 3 / 3 := by
        nlinarith [mul_le_mul_of_nonneg_left hx2 hx.le]
      have hsq : (x - x ^ 3 / 3) ^ 2 < Real.tanh x ^ 2 :=
        pow_lt_pow_left₀ hlow hnonneg (by norm_num)
      have hx6 : 0 < x ^ 6 := by positivity
      nlinarith
    · nlinarith [sq_pos_of_pos (tanh_pos_of_pos hx), sq_nonneg (x ^ 2 - 9 / 4)]

private lemma tendsto_tanh_div_self_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ Real.tanh t / t) (𝓝[>] 0) (𝓝 1) := by
  have hd : Tendsto (slope Real.tanh 0) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (hasDerivAt_tanh_sub_sq 0).tendsto_slope
  have hsub : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ :=
    fun x (hx : 0 < x) ↦ Set.mem_compl_singleton_iff.2 hx.ne'
  refine (hd.mono_left (nhdsWithin_mono 0 hsub)).congr fun t ↦ ?_
  rw [slope_def_field, Real.tanh_zero, sub_zero, sub_zero]

private lemma tendsto_self_div_tanh_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ t / Real.tanh t) (𝓝[>] 0) (𝓝 1) := by
  simpa [inv_div] using tendsto_tanh_div_self_nhdsGT_zero.inv₀ one_ne_zero

private lemma tendsto_sub_tanh_div_cube_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ (t - Real.tanh t) / t ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun t : ℝ ↦ 1 / 3 - 2 * t ^ 2 / 15) (h := fun _ : ℝ ↦ 1 / 3) ?_ tendsto_const_nhds ?_ ?_
  · have hc : Continuous fun t : ℝ ↦ 1 / 3 - 2 * t ^ 2 / 15 := by fun_prop
    simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [le_div_iff₀ (pow_pos ht 3)]
    linarith [tanh_lt_sub_cube_add_fifth ht]
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [div_le_iff₀ (pow_pos ht 3)]
    linarith [sub_cube_div_three_lt_tanh ht]

/-- Auxiliary function `R(t) = 4 log (cosh t) - log (t / tanh t)` from Appendix A. -/
noncomputable def isoperimetricAuxR (t : ℝ) : ℝ :=
  4 * Real.log (Real.cosh t) - Real.log (t / Real.tanh t)

/-- Unfolding identity for `Papers.arxiv_2604_26819.isoperimetricAuxR`. -/
theorem isoperimetricAuxR_def (t : ℝ) :
    isoperimetricAuxR t = 4 * Real.log (Real.cosh t) - Real.log (t / Real.tanh t) := by
  rfl

/-- Derivative of `isoperimetricAuxR` on `(0, ∞)`:
`R'(t) = 3 * tanh t + 1 / tanh t - 1 / t`. -/
theorem hasDerivAt_isoperimetricAuxR {t : ℝ} (ht : 0 < t) :
    HasDerivAt isoperimetricAuxR (3 * Real.tanh t + 1 / Real.tanh t - 1 / t) t := by
  have hu0 : Real.tanh t ≠ 0 := (tanh_pos_of_pos ht).ne'
  have ht0 : t ≠ 0 := ht.ne'
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / Real.tanh s)
      ((1 * Real.tanh t - t * (1 - Real.tanh t ^ 2)) / Real.tanh t ^ 2) t :=
    (hasDerivAt_id' t).fun_div (hasDerivAt_tanh_sub_sq t) hu0
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / Real.tanh s))
      (((1 * Real.tanh t - t * (1 - Real.tanh t ^ 2)) / Real.tanh t ^ 2) / (t / Real.tanh t)) t :=
    hdiv.log (div_pos ht (tanh_pos_of_pos ht)).ne'
  have hcosh : HasDerivAt (fun s : ℝ ↦ 4 * Real.log (Real.cosh s)) (4 * Real.tanh t) t :=
    (Real.hasDerivAt_log_cosh t).const_mul 4
  rw [funext isoperimetricAuxR_def]
  refine (hcosh.fun_sub hlog).congr_deriv ?_
  field_simp
  ring

/-- `deriv` evaluation for `isoperimetricAuxR` on `(0, ∞)`. -/
theorem deriv_isoperimetricAuxR {t : ℝ} (ht : 0 < t) :
    deriv isoperimetricAuxR t = 3 * Real.tanh t + 1 / Real.tanh t - 1 / t :=
  (hasDerivAt_isoperimetricAuxR ht).deriv

/-- For `t > 0`, `deriv isoperimetricAuxR t` is strictly positive. -/
theorem deriv_isoperimetricAuxR_pos {t : ℝ} (ht : 0 < t) :
    0 < deriv isoperimetricAuxR t := by
  rw [deriv_isoperimetricAuxR ht]
  have hlt : 1 / t < 1 / Real.tanh t :=
    one_div_lt_one_div_of_lt (tanh_pos_of_pos ht) (tanh_lt_self_of_pos ht)
  linarith [tanh_pos_of_pos ht]

/-- As `t ↓ 0`, `isoperimetricAuxR t` tends to `0`. -/
theorem tendsto_isoperimetricAuxR_nhdsGT_zero :
    Filter.Tendsto isoperimetricAuxR (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ 4 * Real.log (Real.cosh t)) (𝓝[>] 0) (𝓝 0) := by
    have hlogc : ContinuousAt (fun t : ℝ ↦ Real.log (Real.cosh t)) 0 :=
      ((Real.continuousAt_log (Real.cosh_pos 0).ne').comp (x := 0)
        Real.continuous_cosh.continuousAt).congr (Eventually.of_forall fun _ ↦ rfl)
    have hc : ContinuousAt (fun t : ℝ ↦ 4 * Real.log (Real.cosh t)) 0 :=
      (continuousAt_const.mul hlogc).congr (Eventually.of_forall fun _ ↦ rfl)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ Real.log (t / Real.tanh t)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_self_div_tanh_nhdsGT_zero
    rw [Real.log_one] at h
    exact h.congr fun _ ↦ rfl
  rw [funext isoperimetricAuxR_def]
  simpa using h1.sub h2

/-- For `t > 0`, `isoperimetricAuxR t` is strictly positive. -/
theorem isoperimetricAuxR_pos {t : ℝ} (ht : 0 < t) :
    0 < isoperimetricAuxR t :=
  pos_of_tendsto_nhdsGT_zero_of_hasDerivAt_pos isoperimetricAuxR
    (fun s ↦ 3 * Real.tanh s + 1 / Real.tanh s - 1 / s)
    tendsto_isoperimetricAuxR_nhdsGT_zero
    (fun _ hs ↦ hasDerivAt_isoperimetricAuxR hs)
    (fun _ hs ↦ by
      rw [← deriv_isoperimetricAuxR hs]
      exact deriv_isoperimetricAuxR_pos hs) ht

/-- Exponential identity `exp (-R(t) / 2) = (1 - tanh t ^ 2) * √(t / tanh t)` for `t > 0`. -/
theorem exp_neg_isoperimetricAuxR_div_two {t : ℝ} (ht : 0 < t) :
    Real.exp (-isoperimetricAuxR t / 2) = (1 - Real.tanh t ^ 2) * √(t / Real.tanh t) := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hdiv : 0 < t / Real.tanh t := div_pos ht (tanh_pos_of_pos ht)
  have hsqrt : 0 < √(t / Real.tanh t) := Real.sqrt_pos.2 hdiv
  have hsec : 0 < (Real.cosh t ^ 2)⁻¹ := inv_pos.2 (sq_pos_of_pos hc)
  have hlog : -isoperimetricAuxR t / 2 =
      Real.log ((Real.cosh t ^ 2)⁻¹ * √(t / Real.tanh t)) := by
    rw [Real.log_mul hsec.ne' hsqrt.ne', Real.log_inv, Real.log_pow, Real.log_sqrt hdiv.le,
      isoperimetricAuxR_def]
    ring
  rw [hlog, Real.exp_log (mul_pos hsec hsqrt), Real.one_sub_tanh_sq, one_div]

/-- Auxiliary function `M(t) = R'(t) * √(t / (tanh t * R(t)))` from Appendix A. -/
noncomputable def isoperimetricAuxM (t : ℝ) : ℝ :=
  deriv isoperimetricAuxR t * √(t / (Real.tanh t * isoperimetricAuxR t))

/-- Unfolding identity for `Papers.arxiv_2604_26819.isoperimetricAuxM`. -/
theorem isoperimetricAuxM_def (t : ℝ) :
    isoperimetricAuxM t =
      deriv isoperimetricAuxR t * √(t / (Real.tanh t * isoperimetricAuxR t)) := by
  rfl

/-- Explicit formula for `isoperimetricAuxM t` on `(0, ∞)` expanding `deriv isoperimetricAuxR t`.
-/
theorem isoperimetricAuxM_eq {t : ℝ} (ht : 0 < t) :
    isoperimetricAuxM t =
      (3 * Real.tanh t + 1 / Real.tanh t - 1 / t) *
        √(t / (Real.tanh t * isoperimetricAuxR t)) := by
  rw [isoperimetricAuxM_def, deriv_isoperimetricAuxR ht]

private noncomputable def auxR1 (t : ℝ) : ℝ :=
  3 * Real.tanh t + 1 / Real.tanh t - 1 / t

private noncomputable def auxR2 (t : ℝ) : ℝ :=
  4 - 3 * Real.tanh t ^ 2 - 1 / Real.tanh t ^ 2 + 1 / t ^ 2

private noncomputable def auxB (t : ℝ) : ℝ :=
  6 - 3 * Real.tanh t ^ 2 - 3 / Real.tanh t ^ 2 + 2 * Real.tanh t / t +
    2 / (t * Real.tanh t) + 1 / t ^ 2

private noncomputable def auxB1 (t : ℝ) : ℝ :=
  -6 * Real.tanh t * (1 - Real.tanh t ^ 2) + 6 * (1 - Real.tanh t ^ 2) / Real.tanh t ^ 3 +
    2 * (1 - Real.tanh t ^ 2) / t - 2 * Real.tanh t / t ^ 2 -
    2 * (1 - Real.tanh t ^ 2) / (t * Real.tanh t ^ 2) -
    2 / (t ^ 2 * Real.tanh t) - 2 / t ^ 3

private noncomputable def auxD (t : ℝ) : ℝ :=
  auxR1 t ^ 2 / auxB t - isoperimetricAuxR t

private noncomputable def auxV (t : ℝ) : ℝ :=
  t * auxR1 t ^ 2 / (Real.tanh t * isoperimetricAuxR t)

private noncomputable def auxP (t u : ℝ) : ℝ :=
  3 * t ^ 3 * u ^ 6 + 3 * t ^ 3 * u ^ 4 - 15 * t ^ 3 * u ^ 2 + 9 * t ^ 3 -
    3 * t ^ 2 * u ^ 5 + 10 * t ^ 2 * u ^ 3 - 7 * t ^ 2 * u + t * u ^ 4 - t * u ^ 2 - u ^ 3

private lemma hasDerivAt_auxR1 {t : ℝ} (ht : 0 < t) :
    HasDerivAt auxR1 (auxR2 t) t := by
  have hu0 : Real.tanh t ≠ 0 := (tanh_pos_of_pos ht).ne'
  have ht0 : t ≠ 0 := ht.ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ 3 * Real.tanh s) (3 * (1 - Real.tanh t ^ 2)) t :=
    (hasDerivAt_tanh_sub_sq t).const_mul 3
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 / Real.tanh s)
      (-(1 - Real.tanh t ^ 2) / Real.tanh t ^ 2) t := by
    simpa only [one_div] using (hasDerivAt_tanh_sub_sq t).fun_inv hu0
  have h3 : HasDerivAt (fun s : ℝ ↦ 1 / s) (-1 / t ^ 2) t := by
    simpa only [one_div] using (hasDerivAt_id' t).fun_inv ht0
  rw [show auxR1 = fun s ↦ 3 * Real.tanh s + 1 / Real.tanh s - 1 / s from rfl]
  refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
  dsimp [auxR2]
  field_simp
  ring

private lemma hasDerivAt_auxB {t : ℝ} (ht : 0 < t) :
    HasDerivAt auxB (auxB1 t) t := by
  have hu0 : Real.tanh t ≠ 0 := (tanh_pos_of_pos ht).ne'
  have ht0 : t ≠ 0 := ht.ne'
  have htu0 : t * Real.tanh t ≠ 0 := mul_ne_zero ht0 hu0
  have hd_u2 : HasDerivAt (fun s : ℝ ↦ 3 * Real.tanh s ^ 2)
      (6 * Real.tanh t * (1 - Real.tanh t ^ 2)) t :=
    (((hasDerivAt_tanh_sub_sq t).fun_pow 2).const_mul 3).congr_deriv (by ring)
  have hd_in2 : HasDerivAt (fun s : ℝ ↦ 3 / Real.tanh s ^ 2)
      (-6 * (1 - Real.tanh t ^ 2) / Real.tanh t ^ 3) t := by
    have hinv := ((hasDerivAt_tanh_sub_sq t).fun_pow 2).fun_inv (pow_ne_zero 2 hu0)
    simpa only [div_eq_mul_inv, mul_comm (3 : ℝ)] using
      (hinv.const_mul 3).congr_deriv (by field_simp; ring)
  have hd_ut : HasDerivAt (fun s : ℝ ↦ 2 * Real.tanh s / s)
      (2 * (1 - Real.tanh t ^ 2) / t - 2 * Real.tanh t / t ^ 2) t :=
    (((hasDerivAt_tanh_sub_sq t).const_mul 2).fun_div (hasDerivAt_id' t) ht0).congr_deriv
      (by field_simp)
  have hd_tu : HasDerivAt (fun s : ℝ ↦ 2 / (s * Real.tanh s))
      (-2 * (1 - Real.tanh t ^ 2) / (t * Real.tanh t ^ 2) - 2 / (t ^ 2 * Real.tanh t)) t := by
    have hinv := ((hasDerivAt_id' t).fun_mul (hasDerivAt_tanh_sub_sq t)).fun_inv htu0
    simpa only [div_eq_mul_inv, mul_comm (2 : ℝ)] using
      (hinv.const_mul 2).congr_deriv (by field_simp; ring)
  have hd_t2 : HasDerivAt (fun s : ℝ ↦ 1 / s ^ 2) (-2 / t ^ 3) t := by
    simpa only [one_div] using
      ((hasDerivAt_pow 2 t).fun_inv (pow_ne_zero 2 ht0)).congr_deriv (by field_simp; ring)
  have h6 : HasDerivAt (fun _ : ℝ ↦ (6 : ℝ)) 0 t := hasDerivAt_const t 6
  unfold auxB
  refine (((((h6.fun_sub hd_u2).fun_sub hd_in2).fun_add hd_ut).fun_add hd_tu).fun_add
    hd_t2).congr_deriv ?_
  dsimp [auxB1]
  ring

private lemma sq_mul_auxB_eq {t : ℝ} (ht : 0 < t) :
    let r := t / Real.tanh t
    let z := r * (1 - Real.tanh t ^ 2)
    t ^ 2 * auxB t = 1 + 4 * r - 2 * z - 3 * z ^ 2 := by
  have hu0 : Real.tanh t ≠ 0 := (tanh_pos_of_pos ht).ne'
  have ht0 : t ≠ 0 := ht.ne'
  dsimp [auxB]
  field_simp
  ring

private lemma aux_z_eq_two_mul_div_sinh {t : ℝ} :
    t / Real.tanh t * (1 - Real.tanh t ^ 2) = 2 * t / Real.sinh (2 * t) := by
  by_cases ht : t = 0
  · subst ht
    simp
  · have hc0 : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
    have hs0 : Real.sinh t ≠ 0 := Real.sinh_eq_zero.not.mpr ht
    have h2 : 2 * t = t + t := by ring
    rw [Real.one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh, h2, Real.sinh_add]
    field_simp

private lemma auxB_pos {t : ℝ} (ht : 0 < t) : 0 < auxB t := by
  set r : ℝ := t / Real.tanh t
  set z : ℝ := r * (1 - Real.tanh t ^ 2)
  have hr : 1 < r := (one_lt_div (tanh_pos_of_pos ht)).2 (tanh_lt_self_of_pos ht)
  have hz_eq : z = 2 * t / Real.sinh (2 * t) := aux_z_eq_two_mul_div_sinh
  have h2t : 0 < 2 * t := by positivity
  have hsinh_gt : 2 * t < Real.sinh (2 * t) := Real.self_lt_sinh_iff.2 h2t
  have hz0 : 0 < z := by rw [hz_eq]; exact div_pos h2t (lt_trans h2t hsinh_gt)
  have hz1 : z < 1 := by rw [hz_eq]; exact (div_lt_one (lt_trans h2t hsinh_gt)).2 hsinh_gt
  have hsq : 0 < t ^ 2 * auxB t := by rw [sq_mul_auxB_eq ht]; nlinarith
  exact pos_of_mul_pos_right hsq (sq_nonneg t)

private lemma tendsto_auxR1_div_self_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ auxR1 t / t) (𝓝[>] 0) (𝓝 (10 / 3)) := by
  have hlim : Tendsto
      (fun t : ℝ ↦ 3 * (Real.tanh t / t) + (t - Real.tanh t) / t ^ 3 * (t / Real.tanh t))
      (𝓝[>] 0) (𝓝 (3 * 1 + 1 / 3 * 1)) :=
    (tendsto_tanh_div_self_nhdsGT_zero.const_mul 3).add
      (tendsto_sub_tanh_div_cube_nhdsGT_zero.mul tendsto_self_div_tanh_nhdsGT_zero)
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hu0 : Real.tanh t ≠ 0 := (tanh_pos_of_pos ht).ne'
  have ht0 : t ≠ 0 := ht.ne'
  dsimp [auxR1]
  field_simp
  ring

private lemma tendsto_auxB_nhdsGT_zero :
    Tendsto auxB (𝓝[>] 0) (𝓝 (20 / 3)) := by
  set r : ℝ → ℝ := fun t ↦ t / Real.tanh t
  set z : ℝ → ℝ := fun t ↦ r t * (1 - Real.tanh t ^ 2)
  have hr1 : Tendsto (fun t : ℝ ↦ (r t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h := tendsto_sub_tanh_div_cube_nhdsGT_zero.mul tendsto_self_div_tanh_nhdsGT_zero
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hu0 : Real.tanh t ≠ 0 := (tanh_pos_of_pos ht).ne'
    have ht0 : t ≠ 0 := ht.ne'
    dsimp [r]
    field_simp
  have hz1 : Tendsto (fun t : ℝ ↦ (1 - z t) / t ^ 2) (𝓝[>] 0) (𝓝 (2 / 3)) := by
    have h := hr1.neg.add (tendsto_self_div_tanh_nhdsGT_zero.mul
      (tendsto_tanh_div_self_nhdsGT_zero.pow 2))
    norm_num at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hu0 : Real.tanh t ≠ 0 := (tanh_pos_of_pos ht).ne'
    have ht0 : t ≠ 0 := ht.ne'
    dsimp [z, r]
    field_simp
    ring
  have hz_zero : Tendsto (fun t : ℝ ↦ 1 - z t) (𝓝[>] 0) (𝓝 0) := by
    have htanh0 : Tendsto Real.tanh (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuous_tanh.tendsto 0).mono_left nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_self_div_tanh_nhdsGT_zero.mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub (htanh0.pow 2)))
    norm_num at h
    exact h.congr fun _ ↦ rfl
  have hcomb : Tendsto
      (fun t : ℝ ↦ 4 * ((r t - 1) / t ^ 2) + 8 * ((1 - z t) / t ^ 2) -
        3 * (1 - z t) * ((1 - z t) / t ^ 2))
      (𝓝[>] 0) (𝓝 (20 / 3)) := by
    have h := ((hr1.const_mul 4).add (hz1.const_mul 8)).sub ((hz_zero.const_mul 3).mul hz1)
    norm_num at h
    exact h
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hu0 : Real.tanh t ≠ 0 := (tanh_pos_of_pos ht).ne'
  have ht0 : t ≠ 0 := ht.ne'
  dsimp [z, r, auxB]
  field_simp
  ring

private lemma tendsto_auxD_nhdsGT_zero :
    Tendsto auxD (𝓝[>] 0) (𝓝 0) := by
  have hR1 : Tendsto auxR1 (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_auxR1_div_self_nhdsGT_zero
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    change t * (auxR1 t / t) = auxR1 t
    exact mul_div_cancel₀ _ ht.ne'
  have hquot : Tendsto (fun t : ℝ ↦ auxR1 t ^ 2 / auxB t) (𝓝[>] 0) (𝓝 0) := by
    have h := (hR1.pow 2).div tendsto_auxB_nhdsGT_zero (by norm_num)
    norm_num at h
    exact h.congr fun _ ↦ rfl
  have hsub := hquot.sub tendsto_isoperimetricAuxR_nhdsGT_zero
  rw [sub_zero] at hsub
  exact hsub.congr fun _ ↦ rfl

private lemma cosh_three_mul (t : ℝ) :
    Real.cosh (3 * t) = 4 * Real.cosh t ^ 3 - 3 * Real.cosh t := by
  have h3 : 3 * t = t + t + t := by ring
  rw [h3, Real.cosh_add, Real.cosh_add, Real.sinh_add]
  linear_combination -3 * Real.cosh t * Real.cosh_sq_sub_sinh_sq t

private noncomputable def auxEvenH (a b c d x : ℝ) : ℝ :=
  a * Real.cosh (3 * x) + b * Real.cosh x + c * x * Real.sinh x + d * x ^ 2 * Real.cosh x

private noncomputable def auxOddH (a b c d x : ℝ) : ℝ :=
  a * Real.sinh (3 * x) + b * Real.sinh x + c * x * Real.cosh x + d * x ^ 2 * Real.sinh x

private lemma hasDerivAt_auxEvenH (a b c d x : ℝ) :
    HasDerivAt (auxEvenH a b c d) (auxOddH (3 * a) (b + c) (c + 2 * d) d x) x := by
  have hc3 : HasDerivAt (fun y ↦ Real.cosh (3 * y)) (Real.sinh (3 * x) * (3 * 1)) x :=
    (Real.hasDerivAt_cosh (3 * x)).comp x ((hasDerivAt_id' x).const_mul 3)
  have h1 : HasDerivAt (fun y ↦ a * Real.cosh (3 * y)) (a * (Real.sinh (3 * x) * (3 * 1))) x :=
    hc3.const_mul a
  have h2 : HasDerivAt (fun y ↦ b * Real.cosh y) (b * Real.sinh x) x :=
    (Real.hasDerivAt_cosh x).const_mul b
  have h3 : HasDerivAt (fun y ↦ c * y * Real.sinh y)
      ((c * 1) * Real.sinh x + (c * x) * Real.cosh x) x :=
    ((hasDerivAt_id' x).const_mul c).fun_mul (Real.hasDerivAt_sinh x)
  have h4 : HasDerivAt (fun y ↦ d * y ^ 2 * Real.cosh y)
      ((d * (2 * x ^ (2 - 1))) * Real.cosh x + (d * x ^ 2) * Real.sinh x) x :=
    ((hasDerivAt_pow 2 x).const_mul d).fun_mul (Real.hasDerivAt_cosh x)
  unfold auxEvenH
  exact (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv (by dsimp [auxOddH]; ring)

private lemma hasDerivAt_auxOddH (a b c d x : ℝ) :
    HasDerivAt (auxOddH a b c d) (auxEvenH (3 * a) (b + c) (c + 2 * d) d x) x := by
  have hs3 : HasDerivAt (fun y ↦ Real.sinh (3 * y)) (Real.cosh (3 * x) * (3 * 1)) x :=
    (Real.hasDerivAt_sinh (3 * x)).comp x ((hasDerivAt_id' x).const_mul 3)
  have h1 : HasDerivAt (fun y ↦ a * Real.sinh (3 * y)) (a * (Real.cosh (3 * x) * (3 * 1))) x :=
    hs3.const_mul a
  have h2 : HasDerivAt (fun y ↦ b * Real.sinh y) (b * Real.cosh x) x :=
    (Real.hasDerivAt_sinh x).const_mul b
  have h3 : HasDerivAt (fun y ↦ c * y * Real.cosh y)
      ((c * 1) * Real.cosh x + (c * x) * Real.sinh x) x :=
    ((hasDerivAt_id' x).const_mul c).fun_mul (Real.hasDerivAt_cosh x)
  have h4 : HasDerivAt (fun y ↦ d * y ^ 2 * Real.sinh y)
      ((d * (2 * x ^ (2 - 1))) * Real.sinh x + (d * x ^ 2) * Real.cosh x) x :=
    ((hasDerivAt_pow 2 x).const_mul d).fun_mul (Real.hasDerivAt_sinh x)
  unfold auxOddH
  exact (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv (by dsimp [auxEvenH]; ring)

private lemma auxE_pos {t : ℝ} (ht : 0 < t) :
    0 < Real.sinh t ^ 2 * Real.cosh t + t * Real.sinh t - 2 * t ^ 2 * Real.cosh t := by
  have h6 : ∀ x > 0, 0 < auxEvenH 729 (-217) (-92) (-8) x := fun x hx ↦ by
    have hle_s : x ≤ Real.sinh x := Real.self_le_sinh_iff.2 hx.le
    have hc1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
    have hcs : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    have hxs : x * Real.sinh x ≤ (Real.cosh x ^ 2 - 1) * Real.cosh x := by
      calc x * Real.sinh x
          ≤ Real.sinh x ^ 2 := by nlinarith [le_trans hx.le hle_s]
        _ ≤ Real.sinh x ^ 2 * Real.cosh x := le_mul_of_one_le_right (sq_nonneg _) hc1
        _ = (Real.cosh x ^ 2 - 1) * Real.cosh x := by linear_combination -Real.cosh x * hcs
    have hx2c : x ^ 2 * Real.cosh x ≤ (Real.cosh x ^ 2 - 1) * Real.cosh x := by
      have hx2 : x ^ 2 ≤ Real.sinh x ^ 2 := pow_le_pow_left₀ hx.le hle_s 2
      nlinarith
    dsimp [auxEvenH]
    rw [cosh_three_mul]
    nlinarith [sq_nonneg (Real.cosh x - 1)]
  have h5 : ∀ x > 0, 0 < auxOddH 243 (-141) (-76) (-8) x := fun x hx ↦
    pos_of_zero_of_hasDerivAt_pos _ _ (by simp [auxOddH])
      (fun y ↦ (hasDerivAt_auxOddH 243 (-141) (-76) (-8) y).congr_deriv
        (by dsimp [auxEvenH]; ring)) h6 hx
  have h4 : ∀ x > 0, 0 < auxEvenH 81 (-81) (-60) (-8) x := fun x hx ↦
    pos_of_zero_of_hasDerivAt_pos _ _ (by simp [auxEvenH])
      (fun y ↦ (hasDerivAt_auxEvenH 81 (-81) (-60) (-8) y).congr_deriv
        (by dsimp [auxOddH]; ring)) h5 hx
  have h3 : ∀ x > 0, 0 < auxOddH 27 (-37) (-44) (-8) x := fun x hx ↦
    pos_of_zero_of_hasDerivAt_pos _ _ (by simp [auxOddH])
      (fun y ↦ (hasDerivAt_auxOddH 27 (-37) (-44) (-8) y).congr_deriv
        (by dsimp [auxEvenH]; ring)) h4 hx
  have h2 : ∀ x > 0, 0 < auxEvenH 9 (-9) (-28) (-8) x := fun x hx ↦
    pos_of_zero_of_hasDerivAt_pos _ _ (by simp [auxEvenH])
      (fun y ↦ (hasDerivAt_auxEvenH 9 (-9) (-28) (-8) y).congr_deriv
        (by dsimp [auxOddH]; ring)) h3 hx
  have h1 : ∀ x > 0, 0 < auxOddH 3 3 (-12) (-8) x := fun x hx ↦
    pos_of_zero_of_hasDerivAt_pos _ _ (by simp [auxOddH])
      (fun y ↦ (hasDerivAt_auxOddH 3 3 (-12) (-8) y).congr_deriv
        (by dsimp [auxEvenH]; ring)) h2 hx
  have h0 : 0 < auxEvenH 1 (-1) 4 (-8) t :=
    pos_of_zero_of_hasDerivAt_pos _ _ (by simp [auxEvenH])
      (fun y ↦ (hasDerivAt_auxEvenH 1 (-1) 4 (-8) y).congr_deriv
        (by dsimp [auxOddH]; ring)) h1 ht
  have heq : auxEvenH 1 (-1) 4 (-8) t =
      4 * (Real.sinh t ^ 2 * Real.cosh t + t * Real.sinh t - 2 * t ^ 2 * Real.cosh t) := by
    dsimp [auxEvenH]
    rw [cosh_three_mul]
    linear_combination 4 * Real.cosh t * Real.cosh_sq_sub_sinh_sq t
  linarith

private lemma two_mul_aux_r_mul_z_lt_one_add_z {t : ℝ} (ht : 0 < t) :
    let r := t / Real.tanh t
    let z := r * (1 - Real.tanh t ^ 2)
    2 * r * z < 1 + z := by
  dsimp only
  have hc0 : 0 < Real.cosh t := Real.cosh_pos t
  have hs0 : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
  have hrz : t / Real.tanh t * (t / Real.tanh t * (1 - Real.tanh t ^ 2)) =
      t ^ 2 / Real.sinh t ^ 2 := by
    rw [Real.one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh]
    field_simp [hc0.ne', hs0.ne']
  have hz : t / Real.tanh t * (1 - Real.tanh t ^ 2) = t / (Real.sinh t * Real.cosh t) := by
    rw [Real.one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh]
    field_simp [hc0.ne', hs0.ne']
  rw [mul_assoc, hrz, hz, ← sub_pos]
  have hdiff : 1 + t / (Real.sinh t * Real.cosh t) - 2 * (t ^ 2 / Real.sinh t ^ 2) =
      (Real.sinh t ^ 2 * Real.cosh t + t * Real.sinh t - 2 * t ^ 2 * Real.cosh t) /
        (Real.sinh t ^ 2 * Real.cosh t) := by
    field_simp [hc0.ne', hs0.ne']
  rw [hdiff]
  exact div_pos (auxE_pos ht) (by positivity)

private lemma auxP_neg {t : ℝ} (ht : 0 < t) :
    auxP t (Real.tanh t) < 0 := by
  set u : ℝ := Real.tanh t
  set r : ℝ := t / u
  set z : ℝ := r * (1 - u ^ 2)
  have hu : 0 < u := tanh_pos_of_pos ht
  have hr : 1 < r := (one_lt_div hu).2 (tanh_lt_self_of_pos ht)
  have hz_eq : z = 2 * t / Real.sinh (2 * t) := aux_z_eq_two_mul_div_sinh
  have h2t : 0 < 2 * t := by positivity
  have hsinh_gt : 2 * t < Real.sinh (2 * t) := Real.self_lt_sinh_iff.2 h2t
  have hz0 : 0 < z := by rw [hz_eq]; exact div_pos h2t (lt_trans h2t hsinh_gt)
  have hz1 : z < 1 := by rw [hz_eq]; exact (div_lt_one (lt_trans h2t hsinh_gt)).2 hsinh_gt
  have hP_div : auxP t u / u ^ 3 = r * z * (12 * z - 4) - 3 * z ^ 3 - 3 * z ^ 2 - z - 1 := by
    dsimp [auxP, z, r]
    field_simp [hu.ne']
    ring
  suffices auxP t u / u ^ 3 < 0 by
    exact ((div_neg_iff.mp this).resolve_left
      fun h ↦ absurd h.2 (not_lt_of_ge (pow_pos hu 3).le)).1
  rw [hP_div]
  rcases le_or_gt z (1 / 3) with hz_le | hz_gt
  · have hrz_pos : 0 < r * z := by positivity
    have hterm : r * z * (12 * z - 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hrz_pos.le (by linarith)
    nlinarith [pow_pos hz0 3, sq_nonneg z]
  · have hrz_lt : 2 * r * z < 1 + z := two_mul_aux_r_mul_z_lt_one_add_z ht
    have hpos_fac : 0 < 12 * z - 4 := by linarith
    have hbound : r * z * (12 * z - 4) < (1 + z) / 2 * (12 * z - 4) := by nlinarith
    have hpoly : (1 + z) / 2 * (12 * z - 4) - 3 * z ^ 3 - 3 * z ^ 2 - z - 1 =
        -3 * (1 - z) ^ 2 * (1 + z) := by ring
    have hneg_rhs : -3 * (1 - z) ^ 2 * (1 + z) < 0 := by
      have h1z : 0 < (1 - z) ^ 2 := sq_pos_of_pos (sub_pos.2 hz1)
      nlinarith
    linarith

private lemma auxD_pos {t : ℝ} (ht : 0 < t) : 0 < auxD t := by
  refine pos_of_tendsto_nhdsGT_zero_of_hasDerivAt_pos auxD
    (fun s ↦ auxR1 s * (2 * auxR2 s * auxB s - auxR1 s * auxB1 s - auxB s ^ 2) / auxB s ^ 2)
    tendsto_auxD_nhdsGT_zero (fun s hs ↦ ?_) (fun s hs ↦ ?_) ht
  · have hB0 : auxB s ≠ 0 := (auxB_pos hs).ne'
    have hd_num : HasDerivAt (fun x : ℝ ↦ auxR1 x ^ 2) (2 * auxR1 s * auxR2 s) s :=
      ((hasDerivAt_auxR1 hs).fun_pow 2).congr_deriv (by ring)
    unfold auxD
    refine ((hd_num.fun_div (hasDerivAt_auxB hs) hB0).fun_sub
      (hasDerivAt_isoperimetricAuxR hs)).congr_deriv ?_
    dsimp [auxR1]
    field_simp [hB0]
  · have hu : 0 < Real.tanh s := tanh_pos_of_pos hs
    have hR1 : 0 < auxR1 s := by
      simpa [auxR1, deriv_isoperimetricAuxR hs] using deriv_isoperimetricAuxR_pos hs
    have hB : 0 < auxB s := auxB_pos hs
    have hfac : 2 * auxR2 s * auxB s - auxR1 s * auxB1 s - auxB s ^ 2 =
        -(s * (3 * Real.tanh s ^ 2 + 1) - Real.tanh s) / (s ^ 4 * Real.tanh s ^ 4) *
          auxP s (Real.tanh s) := by
      dsimp [auxR1, auxR2, auxB, auxB1, auxP]
      field_simp [hs.ne', hu.ne']
      ring
    have hlin_pos : 0 < s * (3 * Real.tanh s ^ 2 + 1) - Real.tanh s := by
      nlinarith [tanh_lt_self_of_pos hs, sq_nonneg (Real.tanh s)]
    have hnum_pos : 0 < 2 * auxR2 s * auxB s - auxR1 s * auxB1 s - auxB s ^ 2 := by
      rw [hfac, neg_div, neg_mul_comm]
      have hq : 0 < (s * (3 * Real.tanh s ^ 2 + 1) - Real.tanh s) / (s ^ 4 * Real.tanh s ^ 4) :=
        div_pos hlin_pos (by positivity)
      exact mul_pos hq (neg_pos.2 (auxP_neg hs))
    exact div_pos (mul_pos hR1 hnum_pos) (sq_pos_of_pos hB)

/-- The auxiliary function `isoperimetricAuxM` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_isoperimetricAuxM : StrictAntiOn isoperimetricAuxM (Set.Ioi 0) := by
  have hanti_V : StrictAntiOn auxV (Set.Ioi 0) := by
    have hdV : ∀ s > 0, HasDerivAt auxV
        (s * auxR1 s / (Real.tanh s * isoperimetricAuxR s ^ 2) *
          (auxB s * isoperimetricAuxR s - auxR1 s ^ 2)) s := fun s hs ↦ by
      have hu : Real.tanh s ≠ 0 := (tanh_pos_of_pos hs).ne'
      have hR : isoperimetricAuxR s ≠ 0 := (isoperimetricAuxR_pos hs).ne'
      have hs0 : s ≠ 0 := hs.ne'
      have hd_num : HasDerivAt (fun x : ℝ ↦ x * auxR1 x ^ 2)
          (auxR1 s ^ 2 + s * (2 * auxR1 s * auxR2 s)) s :=
        ((hasDerivAt_id' s).fun_mul ((hasDerivAt_auxR1 hs).fun_pow 2)).congr_deriv (by ring)
      have hd_den : HasDerivAt (fun x : ℝ ↦ Real.tanh x * isoperimetricAuxR x)
          ((1 - Real.tanh s ^ 2) * isoperimetricAuxR s + Real.tanh s * auxR1 s) s :=
        (hasDerivAt_tanh_sub_sq s).fun_mul (hasDerivAt_isoperimetricAuxR hs)
      unfold auxV
      refine (hd_num.fun_div hd_den (mul_ne_zero hu hR)).congr_deriv ?_
      dsimp [auxR1, auxR2, auxB]
      field_simp [hu, hR, hs0]
      ring
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun s hs ↦ (hdV s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Ioi] at hs
    rw [(hdV s hs).deriv]
    have hD : 0 < auxD s := auxD_pos hs
    have hB : 0 < auxB s := auxB_pos hs
    have hneg : auxB s * isoperimetricAuxR s - auxR1 s ^ 2 < 0 := by
      have hEq : auxB s * isoperimetricAuxR s - auxR1 s ^ 2 = -(auxB s * auxD s) := by
        dsimp [auxD]
        field_simp [hB.ne']
        ring
      rw [hEq]
      linarith [mul_pos hB hD]
    have hR1 : 0 < auxR1 s := by
      simpa [auxR1, deriv_isoperimetricAuxR hs] using deriv_isoperimetricAuxR_pos hs
    have hpref : 0 < s * auxR1 s / (Real.tanh s * isoperimetricAuxR s ^ 2) :=
      div_pos (mul_pos hs hR1)
        (mul_pos (tanh_pos_of_pos hs) (sq_pos_of_pos (isoperimetricAuxR_pos hs)))
    exact mul_neg_of_pos_of_neg hpref hneg
  intro a ha b hb hab
  have hV_lt : auxV b < auxV a := hanti_V ha hb hab
  have hM_nonneg : ∀ s > 0, 0 ≤ isoperimetricAuxM s := fun s hs ↦
    mul_nonneg (deriv_isoperimetricAuxR_pos hs).le (Real.sqrt_nonneg _)
  have hM_sq : ∀ s > 0, isoperimetricAuxM s ^ 2 = auxV s := fun s hs ↦ by
    have hpos : 0 ≤ s / (Real.tanh s * isoperimetricAuxR s) :=
      div_nonneg hs.le (mul_nonneg (tanh_pos_of_pos hs).le (isoperimetricAuxR_pos hs).le)
    rw [isoperimetricAuxM_eq hs, mul_pow, Real.sq_sqrt hpos]
    dsimp [auxV, auxR1]
    ring
  rw [← hM_sq b hb, ← hM_sq a ha] at hV_lt
  exact (sq_lt_sq₀ (hM_nonneg b hb) (hM_nonneg a ha)).mp hV_lt

/-- Auxiliary function `H(t) = erf √(R(t) / 2) - tanh t` from Appendix A. -/
noncomputable def isoperimetricAuxH (t : ℝ) : ℝ :=
  TauCeti.Real.erf √(isoperimetricAuxR t / 2) - Real.tanh t

/-- Unfolding identity for `Papers.arxiv_2604_26819.isoperimetricAuxH`. -/
theorem isoperimetricAuxH_def (t : ℝ) :
    isoperimetricAuxH t = TauCeti.Real.erf √(isoperimetricAuxR t / 2) - Real.tanh t := by
  rfl

/-- Derivative identity `H'(t) = (1 - tanh t ^ 2) * (M(t) / √(2π) - 1)` on `(0, ∞)`. -/
theorem hasDerivAt_isoperimetricAuxH {t : ℝ} (ht : 0 < t) :
    HasDerivAt isoperimetricAuxH
      ((1 - Real.tanh t ^ 2) * (isoperimetricAuxM t / √(2 * Real.pi) - 1)) t := by
  have hR : 0 < isoperimetricAuxR t := isoperimetricAuxR_pos ht
  have hu : 0 < Real.tanh t := tanh_pos_of_pos ht
  have hd_R2 : HasDerivAt (fun s : ℝ ↦ isoperimetricAuxR s / 2)
      (deriv isoperimetricAuxR t / 2) t := by
    rw [deriv_isoperimetricAuxR ht]
    exact (hasDerivAt_isoperimetricAuxR ht).div_const 2
  have hd_sqrt : HasDerivAt (fun s : ℝ ↦ √(isoperimetricAuxR s / 2))
      ((deriv isoperimetricAuxR t / 2) / (2 * √(isoperimetricAuxR t / 2))) t :=
    hd_R2.sqrt (half_pos hR).ne'
  have hd_erf : HasDerivAt (fun s : ℝ ↦ TauCeti.Real.erf √(isoperimetricAuxR s / 2))
      (2 / √Real.pi * Real.exp (-√(isoperimetricAuxR t / 2) ^ 2) *
        ((deriv isoperimetricAuxR t / 2) / (2 * √(isoperimetricAuxR t / 2)))) t :=
    (TauCeti.Real.hasDerivAt_erf √(isoperimetricAuxR t / 2)).comp t hd_sqrt
  rw [funext isoperimetricAuxH_def]
  refine (hd_erf.fun_sub (hasDerivAt_tanh_sub_sq t)).congr_deriv ?_
  have hsq : -√(isoperimetricAuxR t / 2) ^ 2 = -isoperimetricAuxR t / 2 := by
    rw [Real.sq_sqrt (half_pos hR).le, neg_div]
  rw [hsq, exp_neg_isoperimetricAuxR_div_two ht, isoperimetricAuxM_def,
    Real.sqrt_div hR.le 2, Real.sqrt_div ht.le, Real.sqrt_div ht.le,
    Real.sqrt_mul hu.le, Real.sqrt_mul zero_le_two]
  have hpi0 : (√Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h20 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hu0 : (√(Real.tanh t) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  have hR0 : (√(isoperimetricAuxR t) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hR).ne'
  have h2sq : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp
  linear_combination (1 - Real.tanh t ^ 2) * √t * deriv isoperimetricAuxR t * h2sq

private lemma tendsto_isoperimetricAuxR_div_self_atTop :
    Tendsto (fun t : ℝ ↦ isoperimetricAuxR t / t) atTop (𝓝 4) := by
  have hcosh : Tendsto (fun t : ℝ ↦ Real.log (Real.cosh t) / t) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun t : ℝ ↦ 1 - Real.log 2 / t) (h := fun _ : ℝ ↦ 1) ?_ tendsto_const_nhds ?_ ?_
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hlow := Real.abs_sub_log_two_le_log_cosh t
      rw [abs_of_pos ht] at hlow
      rw [sub_div' ht.ne', one_mul]
      exact div_le_div_of_nonneg_right hlow ht.le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hcosh_le : Real.cosh t ≤ Real.exp t := by
        rw [Real.cosh_eq]
        linarith [Real.exp_le_exp.2 (by linarith : -t ≤ t)]
      have hlog_le : Real.log (Real.cosh t) ≤ t := by
        simpa using Real.log_le_log (Real.cosh_pos t) hcosh_le
      exact (div_le_one ht).2 hlog_le
  have hlogt : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlogu : Tendsto (fun t : ℝ ↦ Real.log (Real.tanh t) / t) atTop (𝓝 0) := by
    have hnum : Tendsto (fun t : ℝ ↦ Real.log (Real.tanh t)) atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp Real.tendsto_tanh_atTop
      rw [Real.log_one] at h
      exact h.congr fun _ ↦ rfl
    exact hnum.div_atTop tendsto_id
  have hcomb : Tendsto
      (fun t : ℝ ↦ 4 * (Real.log (Real.cosh t) / t) -
        (Real.log t / t - Real.log (Real.tanh t) / t))
      atTop (𝓝 4) := by
    simpa using (hcosh.const_mul 4).sub (hlogt.sub hlogu)
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hu : 0 < Real.tanh t := tanh_pos_of_pos ht
  rw [isoperimetricAuxR_def, Real.log_div ht.ne' hu.ne']
  ring

private lemma tendsto_isoperimetricAuxR_atTop :
    Tendsto isoperimetricAuxR atTop atTop := by
  have h := Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 4)
    tendsto_isoperimetricAuxR_div_self_atTop tendsto_id
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact div_mul_cancel₀ _ ht.ne'

private lemma tendsto_isoperimetricAuxH_nhdsGT_zero :
    Tendsto isoperimetricAuxH (𝓝[>] 0) (𝓝 0) := by
  have hR2 : Tendsto (fun t : ℝ ↦ isoperimetricAuxR t / 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_isoperimetricAuxR_nhdsGT_zero.div_const 2
  have hsqrt : Tendsto (fun t : ℝ ↦ √(isoperimetricAuxR t / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hR2
    rw [Real.sqrt_zero] at h
    exact h.congr fun _ ↦ rfl
  have herf : Tendsto (fun t : ℝ ↦ TauCeti.Real.erf √(isoperimetricAuxR t / 2))
      (𝓝[>] 0) (𝓝 0) := by
    have h := (TauCeti.Real.continuous_erf.tendsto 0).comp hsqrt
    rw [TauCeti.Real.erf_zero] at h
    exact h.congr fun _ ↦ rfl
  have htanh : Tendsto Real.tanh (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.continuous_tanh.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [funext isoperimetricAuxH_def]
  simpa using herf.sub htanh

private lemma tendsto_isoperimetricAuxH_atTop :
    Tendsto isoperimetricAuxH atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun t : ℝ ↦ √(isoperimetricAuxR t / 2)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_isoperimetricAuxR_atTop.atTop_div_const two_pos)).congr fun _ ↦ rfl
  have herf : Tendsto (fun t : ℝ ↦ TauCeti.Real.erf √(isoperimetricAuxR t / 2))
      atTop (𝓝 1) :=
    (TauCeti.Real.tendsto_erf_atTop.comp hsqrt).congr fun _ ↦ rfl
  rw [funext isoperimetricAuxH_def]
  simpa using herf.sub Real.tendsto_tanh_atTop

/-- Nonnegativity `0 ≤ H(t)` on `(0, ∞)`. -/
theorem isoperimetricAuxH_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ isoperimetricAuxH t := by
  have hsqrt2pi : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hcont_pos : ∀ {u : ℝ}, 0 < u → ContinuousAt isoperimetricAuxH u :=
    fun hu ↦ (hasDerivAt_isoperimetricAuxH hu).continuousAt
  have hdiff_pos : ∀ {u : ℝ}, 0 < u → DifferentiableAt ℝ isoperimetricAuxH u :=
    fun hu ↦ (hasDerivAt_isoperimetricAuxH hu).differentiableAt
  rcases le_or_gt (√(2 * Real.pi)) (isoperimetricAuxM t) with hge | hlt
  · have hmono_seg : ∀ s ∈ Set.Ioo 0 t, isoperimetricAuxH s ≤ isoperimetricAuxH t := by
      intro s hs
      have hmono : MonotoneOn isoperimetricAuxH (Set.Icc s t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s t)
          (fun u hu ↦ (hcont_pos (lt_of_lt_of_le hs.1 hu.1)).continuousWithinAt)
          (fun u hu ↦
            (hdiff_pos (lt_of_lt_of_le hs.1 (interior_subset hu).1)).differentiableWithinAt)
          fun u hu ↦ ?_
        have hu_mem : u ∈ Set.Ioo s t := by rwa [interior_Icc] at hu
        have hu_pos : 0 < u := lt_trans hs.1 hu_mem.1
        rw [(hasDerivAt_isoperimetricAuxH hu_pos).deriv]
        have hM_ge : √(2 * Real.pi) ≤ isoperimetricAuxM u :=
          le_trans hge (strictAntiOn_isoperimetricAuxM.antitoneOn hu_pos ht hu_mem.2.le)
        have h1u : 0 ≤ 1 - Real.tanh u ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
        have hfac : 0 ≤ isoperimetricAuxM u / √(2 * Real.pi) - 1 := by
          rwa [sub_nonneg, one_le_div hsqrt2pi]
        exact mul_nonneg h1u hfac
      exact hmono (left_mem_Icc.2 hs.2.le) (right_mem_Icc.2 hs.2.le) hs.2.le
    refine le_of_tendsto tendsto_isoperimetricAuxH_nhdsGT_zero ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact hmono_seg s hs
  · have hanti : AntitoneOn isoperimetricAuxH (Set.Ici t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici t)
        (fun u (hu : t ≤ u) ↦ (hcont_pos (lt_of_lt_of_le ht hu)).continuousWithinAt)
        (fun u hu ↦ (hdiff_pos (lt_of_lt_of_le ht (interior_subset hu))).differentiableWithinAt)
        fun u hu ↦ ?_
      rw [interior_Ici] at hu
      have hu_pos : 0 < u := lt_trans ht hu
      rw [(hasDerivAt_isoperimetricAuxH hu_pos).deriv]
      have hM_lt : isoperimetricAuxM u < √(2 * Real.pi) :=
        lt_trans (strictAntiOn_isoperimetricAuxM ht hu_pos hu) hlt
      have h1u : 0 ≤ 1 - Real.tanh u ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
      have hfac : isoperimetricAuxM u / √(2 * Real.pi) - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hsqrt2pi]
        exact hM_lt.le
      exact mul_nonpos_of_nonneg_of_nonpos h1u hfac
    refine le_of_tendsto tendsto_isoperimetricAuxH_atTop ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hanti (Set.mem_Ici.2 le_rfl) hs hs

end AppendixA

/-! ### Main Gaussian isoperimetric lower bound and sharpness -/

section IsoperimetricBound

private lemma isoperimetricElemBound_le_of_mem_Ioo_half {p : ℝ}
    (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    isoperimetricElemBound p ≤ gaussianIsoperimetric p := by
  have hp1 : p < 1 := by linarith
  have hp_mem : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, hp1⟩
  have h1p_mem : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set x : ℝ := stdNormalQuantile (1 - p)
  set u : ℝ := 1 - 2 * p
  have hx_pos : 0 < x := by
    rw [← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ h1p_mem (by linarith)
  have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_Ioo : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu_mem.1], hu_mem.2⟩
  have herf_x : TauCeti.Real.erf (x / √2) = u := by
    have hcdf := cdf_gaussianReal_stdNormalQuantile h1p_mem.1 h1p_mem.2
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one] at hcdf
    dsimp [x, u] at hcdf ⊢
    linarith
  set t : ℝ := Real.artanh u
  have ht_pos : 0 < t := Real.artanh_pos hu_mem
  have htanh_t : Real.tanh t = u := Real.tanh_artanh hu_Ioo
  have hH := isoperimetricAuxH_nonneg ht_pos
  rw [isoperimetricAuxH_def, htanh_t, ← herf_x, sub_nonneg] at hH
  have hx_le : x / √2 ≤ √(isoperimetricAuxR t / 2) :=
    TauCeti.Real.strictMono_erf.le_iff_le.mp hH
  have hsq_le : x ^ 2 / 2 ≤ isoperimetricAuxR t / 2 := by
    have h := pow_le_pow_left₀ (div_nonneg hx_pos.le (Real.sqrt_nonneg 2)) hx_le 2
    rwa [div_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (half_pos (isoperimetricAuxR_pos ht_pos)).le] at h
  have hexp_le : Real.exp (-isoperimetricAuxR t / 2) ≤ Real.exp (-x ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [exp_neg_isoperimetricAuxR_div_two ht_pos, htanh_t] at hexp_le
  have hp_ne : p ≠ 1 / 2 := hp_half.ne
  have hks : t / u = kearnsSaulRatio p / 2 := by
    rw [kearnsSaulRatio_eq_two_mul_artanh_div hp_mem hp_ne]
    dsimp [t, u]
    ring
  have h1u2 : 1 - u ^ 2 = 4 * (p * (1 - p)) := by dsimp [u]; ring
  have hlhs_eq : (√(2 * Real.pi))⁻¹ * ((1 - u ^ 2) * √(t / u)) = isoperimetricElemBound p := by
    rw [h1u2, hks, Real.sqrt_div (kearnsSaulRatio_pos hp_mem).le 2,
      Real.sqrt_mul zero_le_two, isoperimetricElemBound_def]
    have hpi0 : (√Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have h20 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    field_simp
    rw [sq (√2), Real.mul_self_sqrt zero_le_two]
    ring
  have hrhs_eq : (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) = gaussianIsoperimetric p := by
    rw [← gaussianIsoperimetric_one_sub p, gaussianIsoperimetric_of_mem_Ioo h1p_mem,
      gaussianPDFReal_def]
    simp [x]
  rw [← hlhs_eq, ← hrhs_eq]
  exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- For every `p ∈ [0, 1]`, the Gaussian isoperimetric function is bounded below by
`isoperimetricElemBound p = (2 / √π) * (p * (1 - p)) * √(kearnsSaulRatio p)`. -/
theorem isoperimetricElemBound_le_gaussianIsoperimetric {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    isoperimetricElemBound p ≤ gaussianIsoperimetric p := by
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · simp
  rcases eq_or_lt_of_le hp.2 with rfl | hp1
  · simp
  rcases lt_trichotomy p (1 / 2) with hlt | rfl | hgt
  · exact isoperimetricElemBound_le_of_mem_Ioo_half hp0 hlt
  · rw [isoperimetricElemBound_one_half, gaussianIsoperimetric_one_half]
  · rw [← isoperimetricElemBound_one_sub p, ← gaussianIsoperimetric_one_sub p]
    exact isoperimetricElemBound_le_of_mem_Ioo_half (by linarith) (by linarith)

/-- Direct literal form of the Gaussian isoperimetric lower bound on `[0, 1]`:
`2 / √π * (p * (1 - p)) * √(log ((1 - p) / p) / (1 - 2 * p)) ≤ gaussianIsoperimetric p`. -/
theorem mul_sqrt_log_div_le_gaussianIsoperimetric {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    2 / √Real.pi * (p * (1 - p)) * √(Real.log ((1 - p) / p) / (1 - 2 * p)) ≤
      gaussianIsoperimetric p := by
  by_cases hne : p = 1 / 2
  · subst hne
    have h0 : (1 : ℝ) - 2 * (1 / 2) = 0 := by ring
    rw [h0, div_zero, Real.sqrt_zero, mul_zero]
    exact gaussianIsoperimetric_nonneg _
  · rw [← kearnsSaulRatio_of_ne_one_half hne, ← isoperimetricElemBound_def]
    exact isoperimetricElemBound_le_gaussianIsoperimetric hp

/-- Rearranged Gaussian isoperimetric lower bound on `[0, 1]`:
`p * (1 - p) * √(2 * kearnsSaulRatio p) ≤ √(π / 2) * gaussianIsoperimetric p`. -/
theorem sqrt_two_mul_isoperimetric_bound {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    p * (1 - p) * √(2 * kearnsSaulRatio p) ≤ √(Real.pi / 2) * gaussianIsoperimetric p := by
  have h := mul_le_mul_of_nonneg_left (isoperimetricElemBound_le_gaussianIsoperimetric hp)
    (Real.sqrt_nonneg (Real.pi / 2))
  refine le_trans (le_of_eq ?_) h
  rw [isoperimetricElemBound_def, Real.sqrt_mul zero_le_two, Real.sqrt_div Real.pi_pos.le 2]
  have hpi0 : (√Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h20 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  field_simp
  rw [sq (√2), Real.mul_self_sqrt zero_le_two]
  ring

/-- Sharpness of the leading constant `2 / √π` in the elementary Gaussian isoperimetric lower
bound: any constant `C` valid for all `p ∈ [0, 1] \ {1 / 2}` satisfies `C ≤ 2 / √π`. -/
theorem le_two_div_sqrt_pi_of_forall_le_gaussianIsoperimetric {C : ℝ}
    (h : ∀ p ∈ Set.Icc (0 : ℝ) 1, p ≠ 1 / 2 →
      C * (p * (1 - p)) * √(Real.log ((1 - p) / p) / (1 - 2 * p)) ≤
        gaussianIsoperimetric p) :
    C ≤ 2 / √Real.pi := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hev : ∀ᶠ p in 𝓝[≠] (1 / 2 : ℝ),
      C * (p * (1 - p)) * √(kearnsSaulRatio p) ≤ gaussianIsoperimetric p := by
    filter_upwards [nhdsWithin_le_nhds hIoo, self_mem_nhdsWithin] with p hp hne
    rw [kearnsSaulRatio_of_ne_one_half hne]
    exact h p (Ioo_subset_Icc_self hp) hne
  have hlhs : Tendsto (fun p : ℝ ↦ C * (p * (1 - p)) * √(kearnsSaulRatio p))
      (𝓝[≠] (1 / 2)) (𝓝 (C * ((1 / 2) * (1 - 1 / 2)) * √2)) := by
    have hks : ContinuousAt kearnsSaulRatio (1 / 2) :=
      continuousOn_kearnsSaulRatio.continuousAt hIoo
    have hsqrt_ks : ContinuousAt (fun p : ℝ ↦ √(kearnsSaulRatio p)) (1 / 2) :=
      (Real.continuous_sqrt.continuousAt.comp (x := 1 / 2) hks).congr
        (Eventually.of_forall fun _ ↦ rfl)
    have hpoly : ContinuousAt (fun p : ℝ ↦ C * (p * (1 - p))) (1 / 2) :=
      (by fun_prop : Continuous fun p : ℝ ↦ C * (p * (1 - p))).continuousAt
    have hc : ContinuousAt (fun p : ℝ ↦ C * (p * (1 - p)) * √(kearnsSaulRatio p)) (1 / 2) :=
      (hpoly.mul hsqrt_ks).congr (Eventually.of_forall fun _ ↦ rfl)
    have ht : Tendsto (fun p : ℝ ↦ C * (p * (1 - p)) * √(kearnsSaulRatio p))
        (𝓝[≠] (1 / 2)) (𝓝 (C * ((1 / 2) * (1 - 1 / 2)) * √(kearnsSaulRatio (1 / 2)))) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [kearnsSaulRatio_one_half] at ht
  have hrhs : Tendsto gaussianIsoperimetric (𝓝[≠] (1 / 2)) (𝓝 (1 / √(2 * Real.pi))) := by
    have hgi : ContinuousAt gaussianIsoperimetric (1 / 2) :=
      (continuousOn_gaussianIsoperimetric.mono Ioo_subset_Icc_self).continuousAt hIoo
    rw [← gaussianIsoperimetric_one_half]
    exact hgi.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : C * ((1 / 2) * (1 - 1 / 2)) * √2 ≤ 1 / √(2 * Real.pi) :=
    le_of_tendsto_of_tendsto hlhs hrhs hev
  have hpos : 0 < (4 : ℝ) / √2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlim hpos.le
  have hl : 4 / √2 * (C * (1 / 2 * (1 - 1 / 2)) * √2) = C := by
    have h20 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    field_simp
    ring
  have hr : 4 / √2 * (1 / √(2 * Real.pi)) = 2 / √Real.pi := by
    rw [Real.sqrt_mul zero_le_two]
    have hpi0 : (√Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have h20 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    field_simp
    rw [sq (√2), Real.mul_self_sqrt zero_le_two]
    ring
  linarith

end IsoperimetricBound

end Papers.arxiv_2604_26819
