module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiji Xiao, Yufeng Zhang, Chubo Liu, Yan
   Ding, Keqin Li, Kenli Li, "Relaxed Triangle Inequality for Kullback-Leibler Divergence
   Between Multivariate Gaussian Distributions", arXiv:2602.02577 (v2),
   https://arxiv.org/abs/2602.02577v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Papers.arxiv_2602_02577.GeneralSupremum

import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Small-Divergence Asymptotics, Literature Comparison, Applications, and Examples

This module formalizes Theorem IV.4 (`\label{theorem_KLUpperBoundForEpsilon}`,
`sections/method.tex:212-226`) and Appendix F (`appendix/KLSupremumForEpsilon.tex:1-25`),
together with the comparison, application, and concrete 1D/2D specialization results in
Section I, Section IV.C (`sections/experiment.tex:45-155`), and
Section V (`sections/discusion_and_applications.tex:3-52`) of `arXiv:2602.02577v2`:

1. **Small-divergence asymptotic expansion (Theorem IV.4 & Appendix F)**:
   bivariate `=o[𝓝[>] 0 ×ˢ 𝓝[>] 0]` expansions of $F(\varepsilon_1, \varepsilon_2)$ and
   $H^*(\varepsilon_1, \varepsilon_2)$ around $(0^+, 0^+)$, global non-asymptotic remainder
   enclosure
   $$\varepsilon_1 + \varepsilon_2 + 2\sqrt{\varepsilon_1\varepsilon_2}
     < H^*(\varepsilon_1, \varepsilon_2)
     < \varepsilon_1 + \varepsilon_2 + 2\sqrt{\varepsilon_1\varepsilon_2}
       + r(\varepsilon_1) + r(\varepsilon_2)$$
   with $r(\varepsilon) = 2\varepsilon\sqrt{\varepsilon} + \varepsilon^2 = o(\varepsilon)$,
   and the uniform dimension-free univariate `o(ε₁) + o(ε₂)` upper bound on
   $\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3)$ across all dimensions and Gaussian triples.
2. **Comparison with Zhang et al.\ (2023) and Section V applications**:
   strict improvement of $H^*(\varepsilon_1, \varepsilon_2)$ over the relaxed bound of Equation (2)
   (`sections/intro.tex:24-28`, `sections/discusion_and_applications.tex:4-8`), contrapositive
   latent-prior KL lower bound for flow-based out-of-distribution detection (Section V.B.1), and
   the equal-budget $4\varepsilon + o(\varepsilon)$ bound for safe reinforcement learning
   (Section V.B.2).
3. **One-dimensional parametric curves and two-dimensional intended-domain witnesses**
   (Section IV.C.2, `sections/experiment.tex:46-145`):
   complete root classification for $k x - \log x = 1 + t$ under $\log k \le t$ (plus a compiling
   counterexample when $\log k > t$), verification of the 1D constrained Gaussian curve
   Equation (4) on `ProbabilityTheory.gaussianReal` with unique
   maximizer at $(\mu_1, \mu_2) = (0, 0)$, the 2D benchmark pair at $\Delta_1 = \Delta_2 = 1/10$,
   and a full non-isotropic 2D witness with nonzero mean, off-diagonal covariance $\Sigma_2$, and
   nontrivial orthogonal rotation $Q \in O(2)$ jointly inhabiting Theorem IV.2.

## Main declarations

* `Papers.arxiv_2602_02577.isLittleO_auxF_sub_quad`,
  `Papers.arxiv_2602_02577.exists_isLittleO_auxF_decomp`,
  `Papers.arxiv_2602_02577.klAsymptoticRemainder`,
  `Papers.arxiv_2602_02577.isLittleO_klAsymptoticRemainder`,
  `Papers.arxiv_2602_02577.klSupremumBound_lt_add_klAsymptoticRemainder`,
  `Papers.arxiv_2602_02577.exists_isLittleO_klSupremumBound_decomp`,
  `Papers.arxiv_2602_02577.isLittleO_klSupremumBound_sub`,
  `Papers.arxiv_2602_02577.toReal_klDiv_le_add_klAsymptoticRemainder`,
  `Papers.arxiv_2602_02577.exists_isLittleO_klDiv_upper_bound`.
* `Papers.arxiv_2602_02577.zhang2023RelaxedBound`,
  `Papers.arxiv_2602_02577.klSupremumBound_lt_zhang2023RelaxedBound`,
  `Papers.arxiv_2602_02577.ood_flow_klDiv_lower_bound`,
  `Papers.arxiv_2602_02577.isLittleO_klSupremumBound_diag`.
* `Papers.arxiv_2602_02577.mul_sub_log_eq_one_add_iff`,
  `Papers.arxiv_2602_02577.counterexample_parametric_eq_log_gt`,
  `Papers.arxiv_2602_02577.oneDim_constrained_klDiv_gaussianReal`,
  `Papers.arxiv_2602_02577.twoDim_stdGaussian_benchmark`,
  `Papers.arxiv_2602_02577.intended_domain_nonvacuity_general_fin2`.

## Source correspondence

* `sections/method.tex` & `appendix/KLSupremumForEpsilon.tex`:
  - Theorem IV.4 (`\label{theorem_KLUpperBoundForEpsilon}`, `sections/method.tex:212-226`,
    `appendix/KLSupremumForEpsilon.tex:3-25`):
    `isLittleO_auxF_sub_quad`, `exists_isLittleO_auxF_decomp`, `klAsymptoticRemainder`,
    `isLittleO_klAsymptoticRemainder`, `klSupremumBound_lt_add_klAsymptoticRemainder`,
    `exists_isLittleO_klSupremumBound_decomp`, `isLittleO_klSupremumBound_sub`,
    `toReal_klDiv_le_add_klAsymptoticRemainder`, `exists_isLittleO_klDiv_upper_bound`.
* `sections/intro.tex` & `sections/discusion_and_applications.tex`:
  - Equation (2) (`\label{eq:2023relaxed}`, `sections/intro.tex:24-28`,
    `sections/discusion_and_applications.tex:4-8`):
    `zhang2023RelaxedBound`, `klSupremumBound_lt_zhang2023RelaxedBound`.
  - Section V.B.1 OOD detection with flow models (lines 21–45):
    `ood_flow_klDiv_lower_bound`.
  - Section V.B.2 safe reinforcement learning equal-budget bound (lines 47–52):
    `isLittleO_klSupremumBound_diag`.
* `sections/experiment.tex`:
  - One-dimensional parametric analysis (`\label{eq_sigmaSolution}`, lines 46–101):
    `mul_sub_log_eq_one_add_iff`, `counterexample_parametric_eq_log_gt`,
    `oneDim_constrained_klDiv_gaussianReal`.
  - Two-dimensional benchmark and general non-vacuity (lines 112–145):
    `twoDim_stdGaussian_benchmark`, `intended_domain_nonvacuity_general_fin2`.

## Formalization Notes

* In `sections/experiment.tex:66`, the prose states that $k x - \log x = 1 + t$ admits positive
  solutions $x = w_1(t - \log k) / k$ or $x = w_2(t - \log k) / k$ for parameters $k > 0$ and
  $t \ge 0$; real roots exist if and only if $\log k \le t$ (the exact condition
  $\mu_2 \in [-\sqrt{e^{2\Delta_2} - 1}, \sqrt{e^{2\Delta_2} - 1}]$ imposed immediately below in
  `sections/experiment.tex:78`). See `mul_sub_log_eq_one_add_iff`,
  `counterexample_parametric_eq_log_gt`, and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Asymptotics Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace Papers.arxiv_2602_02577

universe u

/-! ### 1. Small-divergence asymptotics (Theorem IV.4 and Appendix F) -/

private lemma two_mul_sqrt_eq_sqrt_four_mul (ε : ℝ) :
    √(2 * (2 * ε)) = 2 * √ε := by
  rw [show 2 * (2 * ε) = (2 : ℝ) ^ 2 * ε by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- **Appendix F intermediate expansion (`appendix/KLSupremumForEpsilon.tex:10-15`)**:
as $(\varepsilon_1, \varepsilon_2) \to (0^+, 0^+)$, $F(\varepsilon_1, \varepsilon_2) -
(\varepsilon_1 + \varepsilon_2 + 2\sqrt{\varepsilon_1\varepsilon_2}) =
o(\varepsilon_1) + o(\varepsilon_2)$ via explicit bivariate remainders. -/
theorem exists_isLittleO_auxF_decomp :
    ∃ R₁ R₂ : ℝ × ℝ → ℝ,
      R₁ =o[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] Prod.fst ∧
      R₂ =o[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] Prod.snd ∧
      ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → 0 < ε₂ →
        auxF ε₁ ε₂ = ε₁ + ε₂ + 2 * √(ε₁ * ε₂) + R₁ (ε₁, ε₂) + R₂ (ε₁, ε₂) := by
  let u : ℝ → ℝ := fun t ↦ (w2 t - 1) - √(2 * t)
  let R₁ : ℝ × ℝ → ℝ := fun p ↦ √(2 * p.2) * u p.1 + u p.1 * u p.2
  let R₂ : ℝ × ℝ → ℝ := fun p ↦ √(2 * p.1) * u p.2
  have hu_bounds : ∀ {t : ℝ}, 0 < t → 0 < u t ∧ u t < t := fun {t} ht ↦
    ⟨sub_pos.mpr (sqrt_two_mul_lt_w2_sub_one ht),
      by dsimp [u]; linarith [w2_sub_one_lt_sqrt_two_mul_add ht]⟩
  refine ⟨R₁, R₂, ?_, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    set δ₂ : ℝ := min ((c / 2) ^ 2 / 2) (c / 2)
    have hδ₂ : 0 < δ₂ := lt_min (by positivity) (by positivity)
    have hmem₁ : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
    have hmem₂ : Ioo (0 : ℝ) δ₂ ∈ 𝓝[>] (0 : ℝ) :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ₂))
    filter_upwards [Filter.prod_mem_prod hmem₁ hmem₂] with p hp
    rcases hp with ⟨hp₁, hp₂_pos, hp₂_lt⟩
    rw [mem_Ioi] at hp₁
    obtain ⟨hu₁_pos, hu₁_lt⟩ := hu_bounds hp₁
    obtain ⟨hu₂_pos, hu₂_lt⟩ := hu_bounds hp₂_pos
    have hR₁_pos : 0 < R₁ p := by dsimp [R₁]; positivity
    have hsqrt₂_lt : √(2 * p.2) < c / 2 := by
      have hlt : 2 * p.2 < (c / 2) ^ 2 := by
        have : p.2 < (c / 2) ^ 2 / 2 := hp₂_lt.trans_le (min_le_left _ _)
        linarith
      exact (Real.sqrt_lt_sqrt (by positivity) hlt).trans_eq (Real.sqrt_sq (by positivity))
    have hu₂_lt_c : u p.2 < c / 2 :=
      hu₂_lt.trans (hp₂_lt.trans_le (min_le_right _ _))
    have hR₁_lt : R₁ p < c * p.1 := by
      calc R₁ p = (√(2 * p.2) + u p.2) * u p.1 := by dsimp [R₁]; ring
        _ < (c / 2 + c / 2) * p.1 :=
          mul_lt_mul'' (add_lt_add hsqrt₂_lt hu₂_lt_c) hu₁_lt (by positivity) hu₁_pos.le
        _ = c * p.1 := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR₁_pos, abs_of_pos hp₁]
    exact hR₁_lt.le
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    set δ₁ : ℝ := c ^ 2 / 2
    have hδ₁ : 0 < δ₁ := by positivity
    have hmem₁ : Ioo (0 : ℝ) δ₁ ∈ 𝓝[>] (0 : ℝ) :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ₁))
    have hmem₂ : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ) := self_mem_nhdsWithin
    filter_upwards [Filter.prod_mem_prod hmem₁ hmem₂] with p hp
    rcases hp with ⟨⟨hp₁_pos, hp₁_lt⟩, hp₂⟩
    rw [mem_Ioi] at hp₂
    obtain ⟨hu₂_pos, hu₂_lt⟩ := hu_bounds hp₂
    have hR₂_pos : 0 < R₂ p := mul_pos (Real.sqrt_pos.mpr (by positivity)) hu₂_pos
    have hsqrt₁_lt : √(2 * p.1) < c := by
      have hlt : 2 * p.1 < c ^ 2 := by dsimp [δ₁] at hp₁_lt; linarith
      exact (Real.sqrt_lt_sqrt (by positivity) hlt).trans_eq (Real.sqrt_sq hc.le)
    have hR₂_lt : R₂ p < c * p.2 :=
      mul_lt_mul'' hsqrt₁_lt hu₂_lt (by positivity) hu₂_pos.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR₂_pos, abs_of_pos hp₂]
    exact hR₂_lt.le
  · intro ε₁ ε₂ hε₁ hε₂
    have hsqrt_prod : √(2 * ε₁) * √(2 * ε₂) = 2 * √(ε₁ * ε₂) := by
      calc √(2 * ε₁) * √(2 * ε₂) = √((2 * ε₁) * (2 * ε₂)) :=
            (Real.sqrt_mul (by positivity) _).symm
        _ = √((2 : ℝ) ^ 2 * (ε₁ * ε₂)) := by congr 1; ring
        _ = √((2 : ℝ) ^ 2) * √(ε₁ * ε₂) := Real.sqrt_mul (by positivity) _
        _ = 2 * √(ε₁ * ε₂) := by rw [Real.sqrt_sq (by norm_num)]
    dsimp [R₁, R₂, u]
    rw [auxF_def, ← hsqrt_prod]
    ring

/-- Combined bivariate little-$o$ form for $F(\varepsilon_1, \varepsilon_2)$
(`appendix/KLSupremumForEpsilon.tex:13`). -/
theorem isLittleO_auxF_sub_quad :
    (fun p : ℝ × ℝ ↦ auxF p.1 p.2 - (p.1 + p.2 + 2 * √(p.1 * p.2)))
      =o[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
  obtain ⟨R₁, R₂, hR₁, hR₂, hdecomp⟩ := exists_isLittleO_auxF_decomp
  have hfst_le : Prod.fst =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    rcases hp with ⟨hp₁, hp₂⟩
    rw [mem_Ioi] at hp₁ hp₂
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos hp₁,
      abs_of_pos (add_pos hp₁ hp₂)]
    linarith
  have hsnd_le : Prod.snd =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    rcases hp with ⟨hp₁, hp₂⟩
    rw [mem_Ioi] at hp₁ hp₂
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos hp₂,
      abs_of_pos (add_pos hp₁ hp₂)]
    linarith
  have hsum : (fun p : ℝ × ℝ ↦ R₁ p + R₂ p) =o[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)]
      (fun p : ℝ × ℝ ↦ p.1 + p.2) :=
    (hR₁.trans_isBigO hfst_le).add (hR₂.trans_isBigO hsnd_le)
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  rw [hdecomp hp.1 hp.2]
  ring

/-- Explicit univariate $o(\varepsilon)$ remainder function
$r(\varepsilon) = 2\varepsilon\sqrt{\varepsilon} + \varepsilon^2$ bounding the higher-order terms of
`klSupremumBound` in Theorem IV.4. -/
def klAsymptoticRemainder (ε : ℝ) : ℝ :=
  2 * ε * √ε + ε ^ 2

/-- Definitional unfolding of `klAsymptoticRemainder`. -/
theorem klAsymptoticRemainder_def (ε : ℝ) :
    klAsymptoticRemainder ε = 2 * ε * √ε + ε ^ 2 := by
  rfl

/-- As $\varepsilon \to 0^+$, `klAsymptoticRemainder ε = o(ε)`. -/
theorem isLittleO_klAsymptoticRemainder :
    klAsymptoticRemainder =o[𝓝[>] (0 : ℝ)] id := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set δ : ℝ := min ((c / 4) ^ 2) (c / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ε hε_pos hε_lt
  rw [mem_Ioi] at hε_pos
  rw [mem_Iio] at hε_lt
  have hsqrt_lt : √ε < c / 4 := by
    have hlt : ε < (c / 4) ^ 2 := hε_lt.trans_le (min_le_left _ _)
    exact (Real.sqrt_lt_sqrt hε_pos.le hlt).trans_eq (Real.sqrt_sq (by positivity))
  have hε_c : ε < c / 2 := hε_lt.trans_le (min_le_right _ _)
  have hrem_pos : 0 < klAsymptoticRemainder ε := by
    rw [klAsymptoticRemainder_def]; positivity
  have hrem_lt : klAsymptoticRemainder ε < c * ε := by
    rw [klAsymptoticRemainder_def]
    have h1 : 2 * ε * √ε < (c / 2) * ε := by nlinarith
    have h2 : ε ^ 2 < (c / 2) * ε := by nlinarith
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_pos hrem_pos, abs_of_pos hε_pos]
  exact hrem_lt.le

/-- **Two-sided non-asymptotic enclosure of $H^*(\varepsilon_1, \varepsilon_2)$**:
for all $\varepsilon_1, \varepsilon_2 > 0$,
$$\varepsilon_1 + \varepsilon_2 + 2\sqrt{\varepsilon_1\varepsilon_2}
  < H^*(\varepsilon_1, \varepsilon_2)
  < \varepsilon_1 + \varepsilon_2 + 2\sqrt{\varepsilon_1\varepsilon_2}
    + r(\varepsilon_1) + r(\varepsilon_2).$$ -/
theorem klSupremumBound_lt_add_klAsymptoticRemainder {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ε₁ + ε₂ + 2 * √(ε₁ * ε₂) < klSupremumBound ε₁ ε₂ ∧
      klSupremumBound ε₁ ε₂ <
        ε₁ + ε₂ + 2 * √(ε₁ * ε₂) + klAsymptoticRemainder ε₁ + klAsymptoticRemainder ε₂ := by
  have h2ε₁ : 0 < 2 * ε₁ := by positivity
  have h2ε₂ : 0 < 2 * ε₂ := by positivity
  have hlo₁ : 2 * √ε₁ < w2 (2 * ε₁) - 1 := by
    rw [← two_mul_sqrt_eq_sqrt_four_mul]
    exact sqrt_two_mul_lt_w2_sub_one h2ε₁
  have hlo₂ : 2 * √ε₂ < w2 (2 * ε₂) - 1 := by
    rw [← two_mul_sqrt_eq_sqrt_four_mul]
    exact sqrt_two_mul_lt_w2_sub_one h2ε₂
  have hhi₁ : w2 (2 * ε₁) - 1 < 2 * √ε₁ + 2 * ε₁ := by
    have h := w2_sub_one_lt_sqrt_two_mul_add h2ε₁
    rwa [two_mul_sqrt_eq_sqrt_four_mul] at h
  have hhi₂ : w2 (2 * ε₂) - 1 < 2 * √ε₂ + 2 * ε₂ := by
    have h := w2_sub_one_lt_sqrt_two_mul_add h2ε₂
    rwa [two_mul_sqrt_eq_sqrt_four_mul] at h
  have hsqrt_mul : √ε₁ * √ε₂ = √(ε₁ * ε₂) := (Real.sqrt_mul hε₁.le ε₂).symm
  refine ⟨?_, ?_⟩
  · rw [klSupremumBound_def]
    have hprod : (2 * √ε₁) * (2 * √ε₂) < (w2 (2 * ε₁) - 1) * (w2 (2 * ε₂) - 1) :=
      mul_lt_mul'' hlo₁ hlo₂ (by positivity) (by positivity)
    calc ε₁ + ε₂ + 2 * √(ε₁ * ε₂)
        = 2⁻¹ * ((2 * √ε₁) * (2 * √ε₂)) + ε₁ + ε₂ := by rw [← hsqrt_mul]; ring
      _ < 2⁻¹ * (w2 (2 * ε₁) - 1) * (w2 (2 * ε₂) - 1) + ε₁ + ε₂ := by linarith
  · rw [klSupremumBound_def, klAsymptoticRemainder_def, klAsymptoticRemainder_def]
    set a := √ε₁
    set b := √ε₂
    have ha : 0 < a := Real.sqrt_pos.mpr hε₁
    have hb : 0 < b := Real.sqrt_pos.mpr hε₂
    have ha_sq : a ^ 2 = ε₁ := Real.sq_sqrt hε₁.le
    have hb_sq : b ^ 2 = ε₂ := Real.sq_sqrt hε₂.le
    have hyoung₁ : (a - b) ^ 2 * (a + b) ≥ 0 := mul_nonneg (sq_nonneg _) (by positivity)
    have hyoung₂ : (a ^ 2 - b ^ 2) ^ 2 ≥ 0 := sq_nonneg _
    have halg : 2⁻¹ * ((2 * a + 2 * a ^ 2) * (2 * b + 2 * b ^ 2)) ≤
        2 * (a * b) + (2 * a ^ 2 * a + (a ^ 2) ^ 2) + (2 * b ^ 2 * b + (b ^ 2) ^ 2) := by
      nlinarith [hyoung₁, hyoung₂]
    rw [ha_sq, hb_sq, hsqrt_mul] at halg
    have hprod_hi : (w2 (2 * ε₁) - 1) * (w2 (2 * ε₂) - 1) <
        (2 * a + 2 * ε₁) * (2 * b + 2 * ε₂) :=
      mul_lt_mul'' hhi₁ hhi₂ (w2_sub_one_nonneg h2ε₁.le) (w2_sub_one_nonneg h2ε₂.le)
    calc 2⁻¹ * (w2 (2 * ε₁) - 1) * (w2 (2 * ε₂) - 1) + ε₁ + ε₂
        < 2⁻¹ * ((2 * a + 2 * ε₁) * (2 * b + 2 * ε₂)) + ε₁ + ε₂ := by linarith
      _ ≤ ε₁ + ε₂ + 2 * √(ε₁ * ε₂) + (2 * ε₁ * a + ε₁ ^ 2) + (2 * ε₂ * b + ε₂ ^ 2) := by
        linarith

/-- Bivariate `o(ε₁) + o(ε₂)` decomposition of $H^*(\varepsilon_1, \varepsilon_2)$ around
$(0^+, 0^+)$ (`appendix/KLSupremumForEpsilon.tex:19-22`). -/
theorem exists_isLittleO_klSupremumBound_decomp :
    ∃ r₁ r₂ : ℝ × ℝ → ℝ,
      r₁ =o[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] Prod.fst ∧
      r₂ =o[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] Prod.snd ∧
      ∀ {ε₁ ε₂ : ℝ}, 0 < ε₁ → 0 < ε₂ →
        klSupremumBound ε₁ ε₂ = ε₁ + ε₂ + 2 * √(ε₁ * ε₂) + r₁ (ε₁, ε₂) + r₂ (ε₁, ε₂) := by
  let v : ℝ → ℝ := fun ε ↦ (w2 (2 * ε) - 1) - 2 * √ε
  let r₁ : ℝ × ℝ → ℝ := fun p ↦ √p.2 * v p.1 + 2⁻¹ * v p.1 * v p.2
  let r₂ : ℝ × ℝ → ℝ := fun p ↦ √p.1 * v p.2
  have hv_bounds : ∀ {ε : ℝ}, 0 < ε → 0 < v ε ∧ v ε < 2 * ε := by
    intro ε hε
    have h2ε : 0 < 2 * ε := by positivity
    have h1 := sqrt_two_mul_lt_w2_sub_one h2ε
    have h2 := w2_sub_one_lt_sqrt_two_mul_add h2ε
    rw [two_mul_sqrt_eq_sqrt_four_mul] at h1 h2
    exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  refine ⟨r₁, r₂, ?_, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    set δ₂ : ℝ := min ((c / 4) ^ 2) (c / 4)
    have hδ₂ : 0 < δ₂ := lt_min (by positivity) (by positivity)
    have hmem₂ : Ioo (0 : ℝ) δ₂ ∈ 𝓝[>] (0 : ℝ) :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ₂))
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin hmem₂] with p hp
    rcases hp with ⟨hp₁, hp₂_pos, hp₂_lt⟩
    rw [mem_Ioi] at hp₁
    obtain ⟨hv₁_pos, hv₁_lt⟩ := hv_bounds hp₁
    obtain ⟨hv₂_pos, hv₂_lt⟩ := hv_bounds hp₂_pos
    have hr₁_pos : 0 < r₁ p := by dsimp [r₁]; positivity
    have hsqrt₂ : √p.2 < c / 4 := by
      have hlt : p.2 < (c / 4) ^ 2 := hp₂_lt.trans_le (min_le_left _ _)
      exact (Real.sqrt_lt_sqrt hp₂_pos.le hlt).trans_eq (Real.sqrt_sq (by positivity))
    have hp₂_c : p.2 < c / 4 := hp₂_lt.trans_le (min_le_right _ _)
    have hr₁_lt : r₁ p < c * p.1 := by
      calc r₁ p = (√p.2 + 2⁻¹ * v p.2) * v p.1 := by dsimp [r₁]; ring
        _ < (c / 4 + c / 4) * (2 * p.1) :=
          mul_lt_mul'' (by linarith) hv₁_lt (by positivity) (by positivity)
        _ = c * p.1 := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₁_pos, abs_of_pos hp₁]
    exact hr₁_lt.le
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    set δ₁ : ℝ := (c / 2) ^ 2
    have hδ₁ : 0 < δ₁ := by positivity
    have hmem₁ : Ioo (0 : ℝ) δ₁ ∈ 𝓝[>] (0 : ℝ) :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ₁))
    filter_upwards [Filter.prod_mem_prod hmem₁ self_mem_nhdsWithin] with p hp
    rcases hp with ⟨⟨hp₁_pos, hp₁_lt⟩, hp₂⟩
    rw [mem_Ioi] at hp₂
    obtain ⟨hv₂_pos, hv₂_lt⟩ := hv_bounds hp₂
    have hr₂_pos : 0 < r₂ p := mul_pos (Real.sqrt_pos.mpr hp₁_pos) hv₂_pos
    have hsqrt₁ : √p.1 < c / 2 :=
      (Real.sqrt_lt_sqrt hp₁_pos.le hp₁_lt).trans_eq (Real.sqrt_sq (by positivity))
    have hr₂_lt : r₂ p < c * p.2 := by
      calc r₂ p < (c / 2) * (2 * p.2) :=
            mul_lt_mul'' hsqrt₁ hv₂_lt (by positivity) hv₂_pos.le
        _ = c * p.2 := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₂_pos, abs_of_pos hp₂]
    exact hr₂_lt.le
  · intro ε₁ ε₂ hε₁ hε₂
    have hsqrt_mul : √ε₁ * √ε₂ = √(ε₁ * ε₂) := (Real.sqrt_mul hε₁.le ε₂).symm
    dsimp [r₁, r₂, v]
    rw [klSupremumBound_def, ← hsqrt_mul]
    ring

/-- Combined bivariate little-$o$ form for $H^*(\varepsilon_1, \varepsilon_2)$
(`appendix/KLSupremumForEpsilon.tex:21`). -/
theorem isLittleO_klSupremumBound_sub :
    (fun p : ℝ × ℝ ↦ klSupremumBound p.1 p.2 - (p.1 + p.2 + 2 * √(p.1 * p.2)))
      =o[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
  obtain ⟨r₁, r₂, hr₁, hr₂, hdecomp⟩ := exists_isLittleO_klSupremumBound_decomp
  have hfst_le : Prod.fst =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    rcases hp with ⟨hp₁, hp₂⟩
    rw [mem_Ioi] at hp₁ hp₂
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos hp₁,
      abs_of_pos (add_pos hp₁ hp₂)]
    linarith
  have hsnd_le : Prod.snd =O[𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)] (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    rcases hp with ⟨hp₁, hp₂⟩
    rw [mem_Ioi] at hp₁ hp₂
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos hp₂,
      abs_of_pos (add_pos hp₁ hp₂)]
    linarith
  refine ((hr₁.trans_isBigO hfst_le).add (hr₂.trans_isBigO hsnd_le)).congr' ?_ EventuallyEq.rfl
  filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
  rw [hdecomp hp.1 hp.2]
  ring

/-- **Theorem IV.4 explicit remainder bound (`\label{theorem_KLUpperBoundForEpsilon}`,
`sections/method.tex:212-226`)**:
for any three $n$-dimensional Gaussians $\mathcal{N}_1, \mathcal{N}_2, \mathcal{N}_3$ satisfying
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) = \varepsilon_1$ and
$\mathrm{KL}(\mathcal{N}_2 \| \mathcal{N}_3) = \varepsilon_2$ ($\varepsilon_1, \varepsilon_2 > 0$),
$$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3) \le
  \varepsilon_1 + \varepsilon_2 + 2\sqrt{\varepsilon_1\varepsilon_2}
  + r(\varepsilon_1) + r(\varepsilon_2)$$
where $r = \mathrm{klAsymptoticRemainder} = o(\varepsilon)$ as $\varepsilon \to 0^+$. -/
theorem toReal_klDiv_le_add_klAsymptoticRemainder {ι : Type u} [Fintype ι] [DecidableEq ι]
    {m₁ m₂ m₃ : EuclideanSpace ℝ ι} {S₁ S₂ S₃ : Matrix ι ι ℝ} {ε₁ ε₂ : ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hS₃ : S₃.PosDef)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hKL₁₂ : (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal = ε₁)
    (hKL₂₃ : (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃)).toReal = ε₂) :
    (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₃ S₃)).toReal ≤
      ε₁ + ε₂ + 2 * √(ε₁ * ε₂) + klAsymptoticRemainder ε₁ + klAsymptoticRemainder ε₂ :=
  (toReal_klDiv_le_klSupremumBound hS₁ hS₂ hS₃ hε₁ hε₂ hKL₁₂ hKL₂₃).trans
    (klSupremumBound_lt_add_klAsymptoticRemainder hε₁ hε₂).2.le

/-- **Theorem IV.4 uniform univariate `o(ε₁) + o(ε₂)` formulation
(`\label{theorem_KLUpperBoundForEpsilon}`, `sections/method.tex:212-226`,
`appendix/KLSupremumForEpsilon.tex:16-24`)**:
there exist dimension-independent functions $r_1, r_2 : \mathbb{R} \to \mathbb{R}$ with
$r_1(\varepsilon_1) = o(\varepsilon_1)$ and $r_2(\varepsilon_2) = o(\varepsilon_2)$ as
$\varepsilon_i \to 0^+$ such that for every finite index type $\iota$ and every triple of
nondegenerate multivariate Gaussians satisfying
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_2) = \varepsilon_1$ and
$\mathrm{KL}(\mathcal{N}_2 \| \mathcal{N}_3) = \varepsilon_2$ ($\varepsilon_1, \varepsilon_2 > 0$),
$\mathrm{KL}(\mathcal{N}_1 \| \mathcal{N}_3) \le \varepsilon_1 + \varepsilon_2 +
2\sqrt{\varepsilon_1\varepsilon_2} + r_1(\varepsilon_1) + r_2(\varepsilon_2)$. -/
theorem exists_isLittleO_klDiv_upper_bound :
    ∃ r₁ r₂ : ℝ → ℝ,
      r₁ =o[𝓝[>] (0 : ℝ)] id ∧
      r₂ =o[𝓝[>] (0 : ℝ)] id ∧
      ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
        {m₁ m₂ m₃ : EuclideanSpace ℝ ι} {S₁ S₂ S₃ : Matrix ι ι ℝ} {ε₁ ε₂ : ℝ},
        S₁.PosDef → S₂.PosDef → S₃.PosDef → 0 < ε₁ → 0 < ε₂ →
        (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal = ε₁ →
        (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃)).toReal = ε₂ →
        (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₃ S₃)).toReal ≤
          ε₁ + ε₂ + 2 * √(ε₁ * ε₂) + r₁ ε₁ + r₂ ε₂ :=
  ⟨klAsymptoticRemainder, klAsymptoticRemainder, isLittleO_klAsymptoticRemainder,
    isLittleO_klAsymptoticRemainder,
    fun hS₁ hS₂ hS₃ hε₁ hε₂ h₁₂ h₂₃ ↦
      toReal_klDiv_le_add_klAsymptoticRemainder hS₁ hS₂ hS₃ hε₁ hε₂ h₁₂ h₂₃⟩

/-! ### 2. Literature comparison (Eq. (2)) and Section V applications -/

/-- The prior relaxed triangle inequality upper bound of Zhang et al.\ (2023)
(Equation (2), `sections/intro.tex:24-28`). -/
def zhang2023RelaxedBound (ε₁ ε₂ : ℝ) : ℝ :=
  2⁻¹ * ((w2 (2 * ε₁) - 1) * (w2 (2 * ε₂) - 1) +
    w2 (2 * ε₂) * (√(2 * ε₁) + √(2 * ε₂ / w1 (2 * ε₂))) ^ 2) + ε₁ + ε₂

/-- Definitional unfolding of `zhang2023RelaxedBound`. -/
theorem zhang2023RelaxedBound_def (ε₁ ε₂ : ℝ) :
    zhang2023RelaxedBound ε₁ ε₂ =
      2⁻¹ * ((w2 (2 * ε₁) - 1) * (w2 (2 * ε₂) - 1) +
        w2 (2 * ε₂) * (√(2 * ε₁) + √(2 * ε₂ / w1 (2 * ε₂))) ^ 2) + ε₁ + ε₂ := by
  rfl

/-- **Strict tightness improvement over Zhang et al.\ (2023)
(`sections/intro.tex:24-28`, `sections/discusion_and_applications.tex:4-8`)**:
for all $\varepsilon_1, \varepsilon_2 \ge 0$ with $\varepsilon_1 + \varepsilon_2 > 0$,
`klSupremumBound ε₁ ε₂ < zhang2023RelaxedBound ε₁ ε₂`. -/
theorem klSupremumBound_lt_zhang2023RelaxedBound {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hpos : 0 < ε₁ + ε₂) :
    klSupremumBound ε₁ ε₂ < zhang2023RelaxedBound ε₁ ε₂ := by
  rw [klSupremumBound_def, zhang2023RelaxedBound_def]
  have hw2_pos : 0 < w2 (2 * ε₂) := w2_pos (by positivity)
  have hw1_pos : 0 < w1 (2 * ε₂) := w1_pos (by positivity)
  have hsum_sqrt_pos : 0 < √(2 * ε₁) + √(2 * ε₂ / w1 (2 * ε₂)) := by
    rcases eq_or_lt_of_le hε₁ with rfl | hε₁_pos
    · have hε₂_pos : 0 < ε₂ := by linarith
      have hdiv_pos : 0 < 2 * ε₂ / w1 (2 * ε₂) := div_pos (by positivity) hw1_pos
      exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hdiv_pos)
    · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
  have hextra : 0 < w2 (2 * ε₂) * (√(2 * ε₁) + √(2 * ε₂ / w1 (2 * ε₂))) ^ 2 :=
    mul_pos hw2_pos (sq_pos_of_pos hsum_sqrt_pos)
  linarith

/-- **Section V.B.1 out-of-distribution detection with flow-based models
(`sections/discusion_and_applications.tex:21-45`)**:
let $f$ be a smooth diffeomorphism on $\mathbb{R}^n$ pushing data distributions $p_X, p_X^r, q_X$
to latent Gaussian distributions $p_Z = \mathcal{N}(\mu_1, \Sigma_1)$,
$p_Z^r = \mathcal{N}(\mu_2, \Sigma_2)$, and $q_Z = \mathcal{N}(\mu_3, \Sigma_3)$. If maximum
likelihood training achieves $\mathrm{KL}(p_X \| p_X^r) \le \Delta_1$ ($\Delta_1 \ge 0$) while
in-distribution vs.\ OOD separation satisfies $\mathrm{KL}(p_X \| q_X) > H^*(\Delta_1, \Delta_2)$
($\Delta_2 \ge 0$), then necessarily $\mathrm{KL}(p_Z^r \| q_Z) > \Delta_2$. -/
theorem ood_flow_klDiv_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι ≃ₘ[ℝ] EuclideanSpace ℝ ι)
    {pX pXr qX : Measure (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure pX] [IsFiniteMeasure pXr] [IsFiniteMeasure qX]
    {m₁ m₂ m₃ : EuclideanSpace ℝ ι} {S₁ S₂ S₃ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef) (hS₃ : S₃.PosDef)
    (hpZ : pX.map f = multivariateGaussian m₁ S₁)
    (hpZr : pXr.map f = multivariateGaussian m₂ S₂)
    (hqZ : qX.map f = multivariateGaussian m₃ S₃)
    {Δ₁ Δ₂ : ℝ}
    (hid_small : (klDiv pX pXr).toReal ≤ Δ₁)
    (hood_large : klSupremumBound Δ₁ Δ₂ < (klDiv pX qX).toReal) :
    Δ₂ < (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃)).toReal := by
  have hpres_id : klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      klDiv pX pXr := by
    rw [← hpZ, ← hpZr, klDiv_map_diffeomorph f pX pXr]
  have hpres_ood : klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₃ S₃) =
      klDiv pX qX := by
    rw [← hpZ, ← hqZ, klDiv_map_diffeomorph f pX qX]
  by_contra hnot
  push Not at hnot
  have hle := toReal_klDiv_le_klSupremumBound_of_le (ε₁ := Δ₁) (ε₂ := Δ₂) hS₁ hS₂ hS₃
    (hpres_id.symm ▸ hid_small) hnot
  rw [hpres_ood] at hle
  linarith

/-- **Section V.B.2 equal-budget safe reinforcement learning asymptotics
(`sections/discusion_and_applications.tex:49-52`)**:
when $\varepsilon_1 = \varepsilon_2 = \varepsilon > 0$,
$H^*(\varepsilon, \varepsilon) = 4\varepsilon + o(\varepsilon)$ as $\varepsilon \to 0^+$ (halving
the leading constant $8\varepsilon + o(\varepsilon)$ of Zhang et al.\ (2023)). -/
theorem isLittleO_klSupremumBound_diag :
    (fun ε : ℝ ↦ klSupremumBound ε ε - 4 * ε) =o[𝓝[>] (0 : ℝ)] id := by
  have hrem2 : (fun ε : ℝ ↦ 2 * klAsymptoticRemainder ε) =o[𝓝[>] (0 : ℝ)] id :=
    isLittleO_klAsymptoticRemainder.const_mul_left 2
  rw [Asymptotics.isLittleO_iff] at hrem2 ⊢
  intro c hc
  filter_upwards [self_mem_nhdsWithin, hrem2 hc] with ε hε hle
  rw [mem_Ioi] at hε
  obtain ⟨hlo, hhi⟩ := klSupremumBound_lt_add_klAsymptoticRemainder hε hε
  have hdiag : ε + ε + 2 * √(ε * ε) = 4 * ε := by
    rw [Real.sqrt_mul_self hε.le]; ring
  rw [hdiag] at hlo hhi
  have hpos_diff : 0 < klSupremumBound ε ε - 4 * ε := by linarith
  have hpos_rem : 0 < 2 * klAsymptoticRemainder ε := by
    rw [klAsymptoticRemainder_def]; positivity
  rw [Real.norm_eq_abs, abs_of_pos hpos_diff]
  rw [Real.norm_eq_abs, abs_of_pos hpos_rem] at hle
  linarith

/-! ### 3. 1D parametric solution (Section IV.C.2) and 2D intended-domain witnesses -/

/-- **Parametric root classification (`sections/experiment.tex:66, 78`)**:
for $k > 0$, $x > 0$, and $\log k \le t$,
$$k x - \log x = 1 + t \iff x = \frac{w_1(t - \log k)}{k} \lor x = \frac{w_2(t - \log k)}{k}.$$ -/
theorem mul_sub_log_eq_one_add_iff {k x t : ℝ}
    (hk : 0 < k) (hx : 0 < x) (ht : Real.log k ≤ t) :
    k * x - Real.log x = 1 + t ↔
      x = w1 (t - Real.log k) / k ∨ x = w2 (t - Real.log k) / k := by
  have hkx : 0 < k * x := mul_pos hk hx
  have hrewrite : k * x - Real.log x = klAuxFun (k * x) + Real.log k := by
    rw [klAuxFun_def, Real.log_mul hk.ne' hx.ne']
    ring
  have hiff1 : k * x - Real.log x = 1 + t ↔ klAuxFun (k * x) = 1 + (t - Real.log k) := by
    rw [hrewrite]
    constructor <;> intro h <;> linarith
  rw [hiff1, klAuxFun_eq_one_add_iff hkx (sub_nonneg.mpr ht)]
  constructor
  · rintro (h | h)
    · left; exact eq_div_of_mul_eq hk.ne' (by linarith)
    · right; exact eq_div_of_mul_eq hk.ne' (by linarith)
  · rintro (rfl | rfl)
    · left; exact mul_div_cancel₀ _ hk.ne'
    · right; exact mul_div_cancel₀ _ hk.ne'

/-- **Counterexample for `sections/experiment.tex:66` without $\log k \le t$
(`README.md#formalization-notes`)**:
at $k = e > 0$ and $t = 0 \ge 0$ (where $\log k = 1 > 0 = t$), no positive real $x > 0$ satisfies
$k x - \log x = 1 + t$. -/
theorem counterexample_parametric_eq_log_gt :
    ∃ k t : ℝ, 0 < k ∧ 0 ≤ t ∧ ¬∃ x : ℝ, 0 < x ∧ k * x - Real.log x = 1 + t := by
  refine ⟨Real.exp 1, 0, Real.exp_pos 1, le_rfl, ?_⟩
  rintro ⟨x, hx, heq⟩
  have hkx : 0 < Real.exp 1 * x := mul_pos (Real.exp_pos 1) hx
  have hge : 1 ≤ klAuxFun (Real.exp 1 * x) := one_le_klAuxFun hkx
  rw [klAuxFun_def, Real.log_mul (Real.exp_pos 1).ne' hx.ne', Real.log_exp] at hge
  linarith

/-- **One-dimensional constrained Gaussian family (`\label{eq_sigmaSolution}`,
`sections/experiment.tex:46-101`)**:
for $\Delta_1, \Delta_2 > 0$, $\mu_1 \in [-\sqrt{2\Delta_1}, \sqrt{2\Delta_1}]$, and
$\mu_2 \in [-\sqrt{e^{2\Delta_2} - 1}, \sqrt{e^{2\Delta_2} - 1}]$, defining
$\sigma_1^2 = w_2(2\Delta_1 - \mu_1^2)$ and
$\sigma_2^2 = \frac{1 + \mu_2^2}{w_2(2\Delta_2 - \log(1 + \mu_2^2))}$ yields positive variances on
`ProbabilityTheory.gaussianReal` satisfying
$\mathrm{KL}(\mathcal{N}(\mu_1, \sigma_1^2) \| \mathcal{N}(0, 1)) = \Delta_1$,
$\mathrm{KL}(\mathcal{N}(0, 1) \| \mathcal{N}(\mu_2, \sigma_2^2)) = \Delta_2$, and
$\mathrm{KL}(\mathcal{N}(\mu_1, \sigma_1^2) \| \mathcal{N}(\mu_2, \sigma_2^2)) \le
H^*(\Delta_1, \Delta_2)$ with equality if and only if $\mu_1 = 0$ and $\mu_2 = 0$. -/
theorem oneDim_constrained_klDiv_gaussianReal {Δ₁ Δ₂ μ₁ μ₂ : ℝ}
    (hΔ₁ : 0 < Δ₁) (hΔ₂ : 0 < Δ₂)
    (hμ₁ : μ₁ ^ 2 ≤ 2 * Δ₁) (hμ₂ : Real.log (1 + μ₂ ^ 2) ≤ 2 * Δ₂) :
    let s₁ : ℝ := w2 (2 * Δ₁ - μ₁ ^ 2)
    let s₂ : ℝ := (1 + μ₂ ^ 2) / w2 (2 * Δ₂ - Real.log (1 + μ₂ ^ 2))
    0 < s₁ ∧ 0 < s₂ ∧
      (klDiv (gaussianReal μ₁ s₁.toNNReal) (gaussianReal 0 1)).toReal = Δ₁ ∧
      (klDiv (gaussianReal 0 1) (gaussianReal μ₂ s₂.toNNReal)).toReal = Δ₂ ∧
      (klDiv (gaussianReal μ₁ s₁.toNNReal) (gaussianReal μ₂ s₂.toNNReal)).toReal ≤
        klSupremumBound Δ₁ Δ₂ ∧
      ((klDiv (gaussianReal μ₁ s₁.toNNReal) (gaussianReal μ₂ s₂.toNNReal)).toReal =
        klSupremumBound Δ₁ Δ₂ ↔ μ₁ = 0 ∧ μ₂ = 0) := by
  intro s₁ s₂
  set x₀ : ℝ := 2 * Δ₁ - μ₁ ^ 2
  set t₂ : ℝ := 2 * Δ₂ - Real.log (1 + μ₂ ^ 2)
  have hx₀ : 0 ≤ x₀ := sub_nonneg.mpr hμ₁
  have ht₂ : 0 ≤ t₂ := sub_nonneg.mpr hμ₂
  have h1μ₂ : 0 < 1 + μ₂ ^ 2 := by positivity
  have hs₁ : 0 < s₁ := w2_pos hx₀
  have hw2_t₂ : 0 < w2 t₂ := w2_pos ht₂
  have hs₂ : 0 < s₂ := div_pos h1μ₂ hw2_t₂
  have hv₁_ne : s₁.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs₁).ne'
  have hv₂_ne : s₂.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs₂).ne'
  have hcoe₁ : (s₁.toNNReal : ℝ) = s₁ := Real.coe_toNNReal s₁ hs₁.le
  have hcoe₂ : (s₂.toNNReal : ℝ) = s₂ := Real.coe_toNNReal s₂ hs₂.le
  have hkl₁ : (klDiv (gaussianReal μ₁ s₁.toNNReal) (gaussianReal 0 1)).toReal = Δ₁ := by
    rw [toReal_klDiv_gaussianReal μ₁ 0 hv₁_ne one_ne_zero]
    simp only [NNReal.coe_one, one_div, Real.log_inv, div_one, sub_zero]
    rw [hcoe₁]
    have hlog₁ : Real.log s₁ = s₁ - (1 + x₀) := log_w2 hx₀
    rw [hlog₁]
    dsimp [x₀]
    ring
  have hkl₂ : (klDiv (gaussianReal 0 1) (gaussianReal μ₂ s₂.toNNReal)).toReal = Δ₂ := by
    rw [toReal_klDiv_gaussianReal 0 μ₂ one_ne_zero hv₂_ne]
    simp only [NNReal.coe_one, div_one, zero_sub, neg_sq]
    rw [hcoe₂]
    have hs₂_inv : (1 + μ₂ ^ 2) / s₂ = w2 t₂ := by
      change (1 + μ₂ ^ 2) / ((1 + μ₂ ^ 2) / w2 t₂) = w2 t₂
      field_simp [h1μ₂.ne', hw2_t₂.ne']
    have hlog₂ : Real.log s₂ = Real.log (1 + μ₂ ^ 2) - (w2 t₂ - (1 + t₂)) := by
      change Real.log ((1 + μ₂ ^ 2) / w2 t₂) = Real.log (1 + μ₂ ^ 2) - (w2 t₂ - (1 + t₂))
      rw [Real.log_div h1μ₂.ne' hw2_t₂.ne', log_w2 ht₂]
    rw [hs₂_inv, hlog₂]
    dsimp [t₂]
    ring
  set y₀ : ℝ := s₂⁻¹ - Real.log s₂⁻¹ - 1
  have hs₂_inv_pos : 0 < s₂⁻¹ := inv_pos.mpr hs₂
  have hy₀_nn : 0 ≤ y₀ := by
    have h := one_le_klAuxFun hs₂_inv_pos
    rw [klAuxFun_def] at h
    dsimp [y₀]
    linarith
  have hy₀_add : y₀ + μ₂ ^ 2 * s₂⁻¹ = 2 * Δ₂ := by
    have h := hkl₂
    rw [toReal_klDiv_gaussianReal 0 μ₂ one_ne_zero hv₂_ne] at h
    simp only [NNReal.coe_one, div_one, zero_sub, neg_sq] at h
    have hlog_s₂ : Real.log s₂ = -Real.log s₂⁻¹ := by rw [Real.log_inv, neg_neg]
    rw [hcoe₂, hlog_s₂] at h
    have hdiv : (1 + μ₂ ^ 2) / s₂ = s₂⁻¹ + μ₂ ^ 2 * s₂⁻¹ := by field_simp [hs₂.ne']
    rw [hdiv] at h
    dsimp [y₀]
    linarith
  have hy₀_le : y₀ ≤ 2 * Δ₂ := by
    have hnn : 0 ≤ μ₂ ^ 2 * s₂⁻¹ := mul_nonneg (sq_nonneg _) hs₂_inv_pos.le
    linarith
  have hx₀_le : x₀ ≤ 2 * Δ₁ := by dsimp [x₀]; linarith [sq_nonneg μ₁]
  have hmem : (x₀, y₀) ∈ omegaDomain Δ₁ Δ₂ :=
    mem_omegaDomain_iff.mpr ⟨⟨hx₀, hx₀_le⟩, ⟨hy₀_nn, hy₀_le⟩⟩
  have hs₂_inv_le : s₂⁻¹ ≤ w2 y₀ :=
    le_w2_of_klAuxFun_le hy₀_nn (by rw [klAuxFun_def]; dsimp [y₀]; linarith)
  have hkl₁₂_formula :
      (klDiv (gaussianReal μ₁ s₁.toNNReal) (gaussianReal μ₂ s₂.toNNReal)).toReal =
        2⁻¹ * ((s₁ - 1) * (s₂⁻¹ - 1) + x₀ + y₀ + (μ₂ - μ₁) ^ 2 * s₂⁻¹) := by
    rw [toReal_klDiv_gaussianReal μ₁ μ₂ hv₁_ne hv₂_ne, hcoe₁, hcoe₂]
    have hlog_div : Real.log (s₂ / s₁) = -Real.log s₂⁻¹ - Real.log s₁ := by
      rw [Real.log_div hs₂.ne' hs₁.ne', Real.log_inv]
      ring
    have hlog₁ : Real.log s₁ = s₁ - (1 + x₀) := log_w2 hx₀
    have hdiv_eq : (s₁ + (μ₁ - μ₂) ^ 2) / s₂ = s₁ * s₂⁻¹ + (μ₂ - μ₁) ^ 2 * s₂⁻¹ := by
      field_simp [hs₂.ne']; ring
    rw [hlog_div, hlog₁, hdiv_eq]
    dsimp [y₀]
    ring
  have hcov_part : (s₁ - 1) * (s₂⁻¹ - 1) + x₀ + y₀ ≤ auxF x₀ y₀ := by
    rw [auxF_def]
    have hs₁_ge : 0 ≤ s₁ - 1 := w2_sub_one_nonneg hx₀
    have hmul_le : (s₁ - 1) * (s₂⁻¹ - 1) ≤ (w2 x₀ - 1) * (w2 y₀ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hs₁_ge
    linarith
  have hmean_part : (μ₂ - μ₁) ^ 2 * s₂⁻¹ ≤ auxG x₀ y₀ Δ₁ Δ₂ := by
    rw [auxG_def]
    have h1 : |μ₁| = √(2 * Δ₁ - x₀) := by
      have hsq : μ₁ ^ 2 = 2 * Δ₁ - x₀ := by dsimp [x₀]; ring
      rw [← hsq, Real.sqrt_sq_eq_abs]
    have h2 : |μ₂| * √(s₂⁻¹) = √(2 * Δ₂ - y₀) := by
      have hsq : μ₂ ^ 2 * s₂⁻¹ = 2 * Δ₂ - y₀ := by linarith
      rw [← hsq, Real.sqrt_mul (sq_nonneg μ₂), Real.sqrt_sq_eq_abs]
    have htri : |(μ₂ - μ₁) * √(s₂⁻¹)| ≤ √(w2 y₀ * (2 * Δ₁ - x₀)) + √(2 * Δ₂ - y₀) := by
      calc |(μ₂ - μ₁) * √(s₂⁻¹)|
          = |μ₂ * √(s₂⁻¹) - μ₁ * √(s₂⁻¹)| := by congr 1; ring
        _ ≤ |μ₂ * √(s₂⁻¹)| + |μ₁ * √(s₂⁻¹)| := abs_sub _ _
        _ = |μ₂| * √(s₂⁻¹) + |μ₁| * √(s₂⁻¹) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ = √(2 * Δ₂ - y₀) + √(2 * Δ₁ - x₀) * √(s₂⁻¹) := by rw [h1, h2]
        _ ≤ √(2 * Δ₂ - y₀) + √(2 * Δ₁ - x₀) * √(w2 y₀) := by
          gcongr
        _ = √(w2 y₀ * (2 * Δ₁ - x₀)) + √(2 * Δ₂ - y₀) := by
          rw [← Real.sqrt_mul (sub_nonneg.mpr hx₀_le), mul_comm (2 * Δ₁ - x₀), add_comm]
    have hsq_le := mul_self_le_mul_self (abs_nonneg _) htri
    have hLHS : |(μ₂ - μ₁) * √(s₂⁻¹)| * |(μ₂ - μ₁) * √(s₂⁻¹)| = (μ₂ - μ₁) ^ 2 * s₂⁻¹ := by
      calc |(μ₂ - μ₁) * √(s₂⁻¹)| * |(μ₂ - μ₁) * √(s₂⁻¹)|
          = ((μ₂ - μ₁) * √(s₂⁻¹)) * ((μ₂ - μ₁) * √(s₂⁻¹)) := abs_mul_abs_self _
        _ = (μ₂ - μ₁) ^ 2 * (√(s₂⁻¹) * √(s₂⁻¹)) := by ring
        _ = (μ₂ - μ₁) ^ 2 * s₂⁻¹ := by rw [Real.mul_self_sqrt hs₂_inv_pos.le]
    linarith
  have hH_le : (klDiv (gaussianReal μ₁ s₁.toNNReal) (gaussianReal μ₂ s₂.toNNReal)).toReal ≤
      auxH x₀ y₀ Δ₁ Δ₂ := by
    rw [hkl₁₂_formula, auxH_def]
    linarith
  have hbound : (klDiv (gaussianReal μ₁ s₁.toNNReal) (gaussianReal μ₂ s₂.toNNReal)).toReal ≤
      klSupremumBound Δ₁ Δ₂ := by
    rw [klSupremumBound_eq_half_auxF]
    exact hH_le.trans (auxH_le_half_auxF hΔ₁ hΔ₂ hmem)
  refine ⟨hs₁, hs₂, hkl₁, hkl₂, hbound, ?_⟩
  constructor
  · intro heq
    rw [klSupremumBound_eq_half_auxF] at heq
    have hH_ub := auxH_le_half_auxF hΔ₁ hΔ₂ hmem
    have hH_eq : auxH x₀ y₀ Δ₁ Δ₂ = 2⁻¹ * auxF (2 * Δ₁) (2 * Δ₂) := by linarith
    obtain ⟨hx₀_eq, hy₀_eq⟩ := (auxH_eq_half_auxF_iff hΔ₁ hΔ₂ hmem).mp hH_eq
    have hμ₁_zero : μ₁ = 0 := sq_eq_zero_iff.mp (by dsimp [x₀] at hx₀_eq; linarith)
    have hμ₂_sq_mul : μ₂ ^ 2 * s₂⁻¹ = 0 := by linarith
    have hμ₂_zero : μ₂ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hμ₂_sq_mul).resolve_right hs₂_inv_pos.ne')
    exact ⟨hμ₁_zero, hμ₂_zero⟩
  · rintro ⟨rfl, rfl⟩
    have hx₀_2 : x₀ = 2 * Δ₁ := by dsimp [x₀]; ring
    have hs₁_eq : s₁ = w2 (2 * Δ₁) := by dsimp [s₁]; simp
    have hs₂_inv_eq : s₂⁻¹ = w2 (2 * Δ₂) := by dsimp [s₂]; simp
    have hy₀_2 : y₀ = 2 * Δ₂ := by
      dsimp [y₀]
      rw [hs₂_inv_eq, log_w2 (by positivity : (0 : ℝ) ≤ 2 * Δ₂)]
      ring
    rw [hkl₁₂_formula, klSupremumBound_def, hs₁_eq, hx₀_2, hs₂_inv_eq, hy₀_2]
    ring

/-- **Two-dimensional standard-normal benchmark (`sections/experiment.tex:112-145`)**:
on `EuclideanSpace ℝ (Fin 2)` with $\Delta_1 = \Delta_2 = 1/10$ and $Q = I_2$,
$\Sigma_1 = \mathrm{diag}(w_2(1/5), 1)$ and $\Sigma_2 = \mathrm{diag}(w_2(1/5)^{-1}, 1)$ satisfy
$\Sigma_{1,00} > 1 > \Sigma_{2,00}$ (stretching vs.\ compression along the first coordinate axis),
meet both standard-normal KL constraints, and achieve exact equality in Lemma IV.1. -/
theorem twoDim_stdGaussian_benchmark :
    let Δ : ℝ := 1 / 10
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := spikeDiag 0 (w2 (1 / 5))
    let S₂ : Matrix (Fin 2) (Fin 2) ℝ := spikeDiag 0 (w2 (1 / 5))⁻¹
    S₁.PosDef ∧ S₂.PosDef ∧
      S₂ 0 0 < 1 ∧ 1 < S₁ 0 0 ∧ S₁ 1 1 = 1 ∧ S₂ 1 1 = 1 ∧
      (klDiv (multivariateGaussian 0 S₁) (stdGaussian (EuclideanSpace ℝ (Fin 2)))).toReal = Δ ∧
      (klDiv (stdGaussian (EuclideanSpace ℝ (Fin 2))) (multivariateGaussian 0 S₂)).toReal = Δ ∧
      (klDiv (multivariateGaussian 0 S₁) (multivariateGaussian 0 S₂)).toReal =
        klSupremumBound Δ Δ := by
  intro Δ S₁ S₂
  have hQ₁ : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    one_mem (Matrix.orthogonalGroup (Fin 2) ℝ)
  have h15 : (2 : ℝ) * Δ = 1 / 5 := by dsimp [Δ]; norm_num
  have hatt := klDiv_spikeDiag_stdGaussian_attainment hQ₁ (0 : Fin 2)
    (Δ₁ := Δ) (Δ₂ := Δ) (by dsimp [Δ]; norm_num) (by dsimp [Δ]; norm_num)
  dsimp only at hatt
  simp only [one_mul, transpose_one, mul_one, h15] at hatt
  rcases hatt with ⟨hS₁, hS₂, hKL₁, hKL₂, hEq⟩
  have hw_gt1 : 1 < w2 (1 / 5) := one_lt_w2 (by norm_num)
  have hinv_lt1 : (w2 (1 / 5))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw_gt1
  refine ⟨hS₁, hS₂, ?_, ?_, ?_, ?_, hKL₁, hKL₂, hEq⟩
  · simpa [S₂] using hinv_lt1
  · simpa [S₁] using hw_gt1
  · simp [S₁]
  · simp [S₂]

/-- **Joint intended-domain non-vacuity for Theorem IV.2**:
on `EuclideanSpace ℝ (Fin 2)`, there exist a nonzero mean $\mu_2 = (1, -2)^\top \ne 0$, a
non-diagonal correlated positive-definite covariance $\Sigma_2 = B_2 B_2^\top$
($\Sigma_{2, 01} \ne 0$), a non-identity orthogonal rotation $Q \in O(2)$ ($Q \ne I_2$), distinct
positive divergences $\Delta_1 = 1/10 \ne \Delta_2 = 1/5$, and positive-definite covariances
$\Sigma_1, \Sigma_3$ that jointly satisfy all hypotheses and equality conditions of Theorem IV.2. -/
theorem intended_domain_nonvacuity_general_fin2 :
    ∃ (m₁ m₂ m₃ : EuclideanSpace ℝ (Fin 2))
      (S₁ S₂ S₃ B₂ Q : Matrix (Fin 2) (Fin 2) ℝ) (Δ₁ Δ₂ : ℝ),
      m₂ ≠ 0 ∧ S₂ 0 1 ≠ 0 ∧ Q ≠ 1 ∧ Δ₁ ≠ Δ₂ ∧ 0 < Δ₁ ∧ 0 < Δ₂ ∧
      S₁.PosDef ∧ S₂.PosDef ∧ S₃.PosDef ∧
      IsUnit B₂ ∧ S₂ = B₂ * B₂ᵀ ∧ Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal = Δ₁ ∧
      (klDiv (multivariateGaussian m₂ S₂) (multivariateGaussian m₃ S₃)).toReal = Δ₂ ∧
      (klDiv (multivariateGaussian m₁ S₁) (multivariateGaussian m₃ S₃)).toReal =
        klSupremumBound Δ₁ Δ₂ ∧
      m₁ = m₂ ∧ m₃ = m₂ ∧
      S₁ = B₂ * Q * spikeDiag 0 (w2 (2 * Δ₁)) * Qᵀ * B₂ᵀ ∧
      S₃ = B₂ * Q * spikeDiag 0 (w2 (2 * Δ₂))⁻¹ * Qᵀ * B₂ᵀ := by
  let m₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else -2)
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else 1)
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := B₂ * B₂ᵀ
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 0 else -1) else (if j = 0 then 1 else 0)
  let Δ₁ : ℝ := 1 / 10
  let Δ₂ : ℝ := 1 / 5
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := B₂ * (Q * spikeDiag 0 (w2 (2 * Δ₁)) * Qᵀ) * B₂ᵀ
  let S₃ : Matrix (Fin 2) (Fin 2) ℝ := B₂ * (Q * spikeDiag 0 (w2 (2 * Δ₂))⁻¹ * Qᵀ) * B₂ᵀ
  have hm₂_ne : m₂ ≠ 0 := by
    intro h0
    have h := congr_fun (congrArg WithLp.ofLp h0) 0
    dsimp [m₂] at h
    norm_num at h
  have hS₂_01 : S₂ 0 1 ≠ 0 := by
    dsimp [S₂, B₂]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hQ_ne : Q ≠ 1 := by
    intro h1
    have h := congr_fun (congr_fun h1 0) 0
    dsimp [Q] at h
    norm_num at h
  have hB₂_det : B₂.det = 2 := by
    dsimp [B₂]
    rw [Matrix.det_fin_two]
    norm_num
  have hB₂_unit : IsUnit B₂ :=
    (Matrix.isUnit_iff_isUnit_det B₂).mpr (isUnit_iff_ne_zero.mpr (by rw [hB₂_det]; norm_num))
  have hS₂_pos : S₂.PosDef := by
    have h := posDef_mul_transpose_of_isUnit (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef)
      hB₂_unit
    simpa [S₂] using h
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  have hΔ₁_pos : 0 < Δ₁ := by dsimp [Δ₁]; norm_num
  have hΔ₂_pos : 0 < Δ₂ := by dsimp [Δ₂]; norm_num
  obtain ⟨hS₁, hS₃, hKL₁₂, hKL₂₃, hEq⟩ :=
    klDiv_general_attainment m₂ hS₂_pos hB₂_unit rfl hQ_orth 0 hΔ₁_pos.le hΔ₂_pos.le
  refine ⟨m₂, m₂, m₂, S₁, S₂, S₃, B₂, Q, Δ₁, Δ₂, hm₂_ne, hS₂_01, hQ_ne,
    by dsimp [Δ₁, Δ₂]; norm_num, hΔ₁_pos, hΔ₂_pos, hS₁, hS₂_pos, hS₃, hB₂_unit, rfl, hQ_orth,
    hKL₁₂, hKL₂₃, hEq, rfl, rfl, ?_, ?_⟩
  · dsimp [S₁]; simp only [mul_assoc]
  · dsimp [S₃]; simp only [mul_assoc]

end Papers.arxiv_2602_02577

end
