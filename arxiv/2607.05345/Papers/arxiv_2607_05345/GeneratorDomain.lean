module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Pedrotti, Justin Salez, "The
   local product condition implies cutoff", arXiv:2607.05345, https://arxiv.org/abs/2607.05345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05345.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Generator Domain Calculus, Bilinear $L^1$ Bounds, and `subCommConst` Regularity

Internal support module for `Papers.arxiv_2607_05345.CurvatureAndSubcommutation`, providing
$L^2(\pi)$-generator domain calculus (`IsGeneratorDomain`), $L^1(\pi)$ semigroup continuity,
Cauchy–Schwarz $L^1(\pi)$ bounds on `bilinearCarreDuChamp L a b` without requiring $b \in
L^\infty(\pi)$ or $b^2 \in \mathrm{Dom}(L)$, and lower semicontinuity / reflection finiteness of
`subCommConst`.

## Main declarations

* `Papers.arxiv_2607_05345.IsGeneratorAlgebra.tendsto_markovStepOp_zero_one`: $L^1(\pi)$
  right-continuity at $0$ for all measurable $g \in L^1(\pi)$.
* `Papers.arxiv_2607_05345.IsGeneratorAlgebra.eLpNorm_one_bilinearCarreDuChamp_le_of_domain`:
  $L^1(\pi)$ bound $\|\Gamma(a, b)\|_1 \le (\|a\|_2 \|L a\|_2)^{1/2} (\|b\|_2 \|L b\|_2)^{1/2}$
  for $a \in \mathcal{A}$ and $b, a b \in D$ under `IsGeneratorDomain P L π D`.
* `Papers.arxiv_2607_05345.IsGeneratorAlgebra.subCommConst_ne_top_of_lintegral_ne_top`,
  `Papers.arxiv_2607_05345.IsGeneratorAlgebra.subCommConst_eq_zero_of_lintegral_eq_zero`:
  finiteness and vanishing of $\psi(t)$ from its Lebesgue integral on $(0, t]$.

## Source correspondence

* Supports Section 2, Proposition 1 and Bakry–Émery curvature (`arXiv:2607.05345v2`, `main.tex`
  lines 258–285).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_05345

section DomainHelpers

variable {X : Type*} [MeasurableSpace X]
variable {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}

lemma eLpNorm_sq_one_eq_eLpNorm_two_sq' {u : X → ℝ} (hu : Measurable u) :
    eLpNorm (u ^ 2) 1 π = (eLpNorm u 2 π) ^ (2 : ℝ) := by
  have hu2 : Measurable (u ^ 2) := hu.pow_const 2
  rw [eLpNorm_one_eq_lintegral_eNorm hu2.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hu.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  refine lintegral_congr fun x ↦ ?_
  rw [Pi.pow_apply, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_sq, ← sq_abs (u x),
    ENNReal.ofReal_pow (abs_nonneg _), ENNReal.rpow_two]

lemma integrable_sq_of_memLp_two' {u : X → ℝ} (hu : MemLp u 2 π) :
    Integrable (u ^ 2) π := by
  have h := hu.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  rw [ENNReal.toReal_ofNat] at h
  exact h.congr (ae_of_all _ fun x ↦ by
    change ‖u x‖ ^ (2 : ℝ) = u x ^ 2; rw [Real.rpow_two, Real.norm_eq_abs, sq_abs])

lemma abs_integral_mul_le_eLpNorm_one' {φ g : X → ℝ} {C : ℝ} (hφ : ∀ x, |φ x| ≤ C)
    (hg_meas : Measurable g) (hg_int : Integrable g π) :
    |∫ x, φ x * g x ∂π| ≤ C * (eLpNorm g 1 π).toReal := by
  calc |∫ x, φ x * g x ∂π|
      = ‖∫ x, φ x * g x ∂π‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖φ x * g x‖ ∂π := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * ‖g x‖ ∂π := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (hg_int.norm.const_mul C) (ae_of_all _ fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hφ x) (abs_nonneg _))
    _ = C * ∫ x, ‖g x‖ ∂π := integral_const_mul C _
    _ = C * (eLpNorm g 1 π).toReal := by
        congr 1; rw [eLpNorm_one_eq_lintegral_eNorm hg_meas.aestronglyMeasurable,
          integral_norm_eq_lintegral_eNorm hg_meas.aestronglyMeasurable]

lemma ae_le_of_forall_indicator_integral_le' {lhs rhs : X → ℝ}
    (hlhs_m : Measurable lhs) (hrhs_m : Measurable rhs)
    (hlhs_int : Integrable lhs π) (hrhs_int : Integrable rhs π)
    (hbd : ∀ {φ : X → ℝ}, Measurable φ → (∀ x, 0 ≤ φ x) → (∀ x, |φ x| ≤ 1) →
      ∫ x, φ x * lhs x ∂π ≤ ∫ x, φ x * rhs x ∂π) :
    ∀ᵐ x ∂π, lhs x ≤ rhs x := by
  let E : Set X := {x | rhs x < lhs x}
  have hE_meas : MeasurableSet E := measurableSet_lt hrhs_m hlhs_m
  let φ : X → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hφ_m : Measurable φ := measurable_const.indicator hE_meas
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hφ_bd : ∀ x, |φ x| ≤ 1 := fun x ↦ by dsimp [φ]; rw [indicator_apply]; split_ifs <;> norm_num
  have hind : ∀ u : X → ℝ, Integrable u π → ∫ x in E, u x ∂π = ∫ x, φ x * u x ∂π := fun u _ ↦ by
    rw [← integral_indicator hE_meas]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp [φ]; rw [indicator_apply, indicator_apply]; split_ifs <;> ring
  have h_sub_nonpos : ∫ x in E, (lhs x - rhs x) ∂π ≤ 0 := by
    rw [integral_sub hlhs_int.integrableOn hrhs_int.integrableOn, hind lhs hlhs_int,
      hind rhs hrhs_int]
    linarith [hbd hφ_m hφ_nn hφ_bd]
  have hae_pos : ∀ᵐ x ∂(π.restrict E), 0 ≤ lhs x - rhs x := by
    rw [ae_restrict_iff' hE_meas]; exact ae_of_all _ fun x hx ↦ sub_nonneg.mpr (le_of_lt hx)
  have hae_zero : ∀ᵐ x ∂(π.restrict E), lhs x - rhs x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_pos (hlhs_int.sub hrhs_int).integrableOn).mp
      (le_antisymm h_sub_nonpos (integral_nonneg_of_ae hae_pos))
  rw [ae_restrict_iff' hE_meas] at hae_zero
  filter_upwards [hae_zero] with x hx
  by_contra hlt; push Not at hlt; exact absurd (hx hlt) (sub_ne_zero.mpr hlt.ne')

private lemma IsGeneratorAlgebra.ae_markovStepOp_integrable' (h : IsGeneratorAlgebra P L π A)
    {t : ℝ} (ht : 0 ≤ t) {g : X → ℝ} (hgm : Measurable g) (hg : Integrable g π) :
    ∀ᵐ x ∂π, Integrable g (P t x) := by
  have hcomp : Integrable g ((P t) ∘ₘ π) := by rwa [(h.invariant ht).def]
  exact ((Measure.integrable_comp_iff hgm.aestronglyMeasurable).mp hcomp).1

private lemma IsGeneratorAlgebra.measurable_markovStepOp' (h : IsGeneratorAlgebra P L π A)
    {s : ℝ} (hs : 0 ≤ s) {g : X → ℝ} (hg : Measurable g) :
    Measurable (markovStepOp (P s) g) := by
  have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs
  exact hg.stronglyMeasurable.integral_kernel.measurable

private lemma IsGeneratorAlgebra.integrable_markovStepOp' (h : IsGeneratorAlgebra P L π A)
    {s : ℝ} (hs : 0 ≤ s) {g : X → ℝ} (hgm : Measurable g) (hg : Integrable g π) :
    Integrable (markovStepOp (P s) g) π := by
  have hcomp : Integrable g ((P s) ∘ₘ π) := by rwa [(h.invariant hs).def]
  refine (((Measure.integrable_comp_iff hgm.aestronglyMeasurable).mp hcomp).2).mono'
    (h.measurable_markovStepOp' hs hgm).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [markovStepOp_apply]; exact norm_integral_le_integral_norm g

/-- $L^1(\pi)$ right-continuity at $0$ of `markovStepOp (P t)` for any measurable $g \in L^1(\pi)$.
-/
lemma IsGeneratorAlgebra.tendsto_markovStepOp_zero_one (h : IsGeneratorAlgebra P L π A)
    {g : X → ℝ} (hg_m : Measurable g) (hg : Integrable g π) :
    Tendsto (fun t ↦ eLpNorm (markovStepOp (P t) g - g) 1 π) (𝓝[>] 0) (𝓝 0) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  let trunc : ℕ → X → ℝ := fun N x ↦ max (-(N : ℝ)) (min (N : ℝ) (g x))
  have htrunc_m : ∀ N, Measurable (trunc N) := fun N ↦
    measurable_const.max (measurable_const.min hg_m)
  have htrunc_bd : ∀ N x, |trunc N x| ≤ (N : ℝ) := fun N x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have htrunc_lp2 : ∀ N, MemLp (trunc N) 2 π := fun N ↦
    (memLp_top_of_bound (htrunc_m N).aestronglyMeasurable (N : ℝ)
      (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le (htrunc_bd N x))).mono_exponent le_top
  have hdiff_tend : Tendsto (fun N : ℕ ↦ eLpNorm (g - trunc N) 1 π) atTop (𝓝 0) := by
    have hint_tend : Tendsto (fun N : ℕ ↦ ∫ x, ‖g x - trunc N x‖ ∂π) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ x, (0 : ℝ) ∂π := (integral_zero _ _).symm
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x ↦ 2 * ‖g x‖)
        (fun N ↦ (hg_m.sub (htrunc_m N)).norm.aestronglyMeasurable) (hg.norm.const_mul 2)
        (fun N ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs]
        have hleN : |trunc N x| ≤ |g x| := by
          rw [abs_le]; constructor
          · exact le_max_iff.mpr (by
              by_cases h1 : -(N : ℝ) ≤ g x
              · right; exact le_min (by linarith [abs_nonneg (g x)]) (neg_abs_le (g x))
              · left; linarith [neg_abs_le (g x)])
          · exact max_le (by linarith [abs_nonneg (g x)])
              (min_le_of_right_le (le_abs_self (g x)))
        rw [Real.norm_eq_abs]
        linarith [abs_sub (g x) (trunc N x)]
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt |g x|
        filter_upwards [eventually_ge_atTop N₀] with N hN
        have hle : |g x| ≤ (N : ℝ) := hN₀.le.trans (Nat.cast_le.mpr hN)
        have heq : trunc N x = g x := by
          dsimp [trunc]; rw [min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
        simp [heq]
    have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint_tend)
    rw [Function.comp_def, ENNReal.ofReal_zero] at hcomp
    refine hcomp.congr fun N ↦ ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (hg_m.sub (htrunc_m N)).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hg.sub ((htrunc_lp2 N).integrable one_le_two))]
    rfl
  rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
  let δ₀ : ℝ≥0∞ := min δ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  have hδ3 : (0 : ℝ≥0∞) < δ₀ / 3 := ENNReal.div_pos hδ₀_pos.ne' ENNReal.ofNat_ne_top
  obtain ⟨N, hN⟩ := (hdiff_tend.eventually (Iio_mem_nhds hδ3)).exists
  have ht2 := ((h.tendsto_markovStepOp_zero (htrunc_m N) (htrunc_lp2 N)).eventually
    (Iio_mem_nhds hδ3))
  filter_upwards [self_mem_nhdsWithin, ht2] with t (ht : 0 < t) htf
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
  have hg_comp : Integrable g ((P t) ∘ₘ π) := by rwa [(h.invariant ht.le).def]
  have hf_comp : Integrable (trunc N) ((P t) ∘ₘ π) := by
    rw [(h.invariant ht.le).def]; exact (htrunc_lp2 N).integrable one_le_two
  have hae_g := ((Measure.integrable_comp_iff hg_m.aestronglyMeasurable).mp hg_comp).1
  have hae_f := ((Measure.integrable_comp_iff (htrunc_m N).aestronglyMeasurable).mp hf_comp).1
  have hae_eq : markovStepOp (P t) g - g =ᵐ[π]
      (markovStepOp (P t) (g - trunc N) + (markovStepOp (P t) (trunc N) - trunc N)) -
        (g - trunc N) := by
    filter_upwards [hae_g, hae_f] with x hxg hxf
    simp only [Pi.sub_apply, Pi.add_apply]; rw [markovStepOp_sub (P t) hxg hxf]; ring
  have htri : eLpNorm (markovStepOp (P t) g - g) 1 π ≤
      (eLpNorm (markovStepOp (P t) (g - trunc N)) 1 π +
        eLpNorm (markovStepOp (P t) (trunc N) - trunc N) 1 π) +
      eLpNorm (g - trunc N) 1 π := by
    rw [eLpNorm_congr_ae hae_eq]
    exact (eLpNorm_sub_le le_rfl).trans (add_le_add (eLpNorm_add_le le_rfl) le_rfl)
  have hcontr := h.eLpNorm_markovStepOp_one_le ht.le (hg_m.sub (htrunc_m N))
  have h12 : eLpNorm (markovStepOp (P t) (trunc N) - trunc N) 1 π ≤
      eLpNorm (markovStepOp (P t) (trunc N) - trunc N) 2 π :=
    eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  calc eLpNorm (markovStepOp (P t) g - g) 1 π
      ≤ (δ₀ / 3 + δ₀ / 3) + δ₀ / 3 :=
        htri.trans (add_le_add (add_le_add (hcontr.trans hN.le) (h12.trans htf.le)) hN.le)
    _ = 3 * (δ₀ / 3) := by ring
    _ = δ₀ := ENNReal.mul_div_cancel' (by norm_num) (by simp)
    _ ≤ δ := min_le_left _ _

section DomainProjections
variable {D : Submodule ℝ (X → ℝ)}

lemma IsGeneratorDomain.integrable (h : IsGeneratorAlgebra P L π A)
    (hD : IsGeneratorDomain P L π D) {w : X → ℝ} (hw : w ∈ D) : Integrable w π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  exact (hD.memLp_two hw).integrable one_le_two
lemma IsGeneratorDomain.integrable_gen (h : IsGeneratorAlgebra P L π A)
    (hD : IsGeneratorDomain P L π D) {w : X → ℝ} (hw : w ∈ D) : Integrable (L w) π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  exact (hD.memLp_gen hw).integrable one_le_two

private noncomputable def domGenDiffRem (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ)
    (w : X → ℝ) (t : ℝ) (x : X) : ℝ := t⁻¹ * (markovStepOp (P t) w x - w x) - L w x

lemma IsGeneratorAlgebra.gen_congr_ae_of_domain (h : IsGeneratorAlgebra P L π A)
    (hD : IsGeneratorDomain P L π D) {u v : X → ℝ} (hu : u ∈ D) (hv : v ∈ D)
    (huv : u =ᵐ[π] v) : L u =ᵐ[π] L v := by
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      eLpNorm (L u - L v) 2 π ≤
        eLpNorm (domGenDiffRem P L u t) 2 π + eLpNorm (domGenDiffRem P L v t) 2 π := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hae : L u - L v =ᵐ[π] domGenDiffRem P L v t - domGenDiffRem P L u t := by
      filter_upwards [h.markovStepOp_congr_ae ht.le huv, huv] with x hx1 hx2
      dsimp only [domGenDiffRem, Pi.sub_apply]; rw [hx1, hx2]; ring
    rw [eLpNorm_congr_ae hae]; exact (eLpNorm_sub_le one_le_two).trans_eq (add_comm _ _)
  have htend : Tendsto (fun t ↦ eLpNorm (domGenDiffRem P L u t) 2 π +
      eLpNorm (domGenDiffRem P L v t) 2 π) (𝓝[>] 0) (𝓝 0) := by
    have ha := (hD.tendsto_gen hu).add (hD.tendsto_gen hv); rwa [add_zero] at ha
  have hzero : eLpNorm (L u - L v) 2 π = 0 := le_antisymm (ge_of_tendsto htend hle) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hzero] with _ hx using sub_eq_zero.mp hx

lemma IsGeneratorAlgebra.gen_add_ae_of_domain (h : IsGeneratorAlgebra P L π A)
    (hD : IsGeneratorDomain P L π D) {u v : X → ℝ} (hu : u ∈ D) (hv : v ∈ D) :
    L (u + v) =ᵐ[π] L u + L v := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (L (u + v) - (L u + L v)) 2 π ≤
      (eLpNorm (domGenDiffRem P L u t) 2 π + eLpNorm (domGenDiffRem P L v t) 2 π) +
        eLpNorm (domGenDiffRem P L (u + v) t) 2 π := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hae_u := h.ae_markovStepOp_integrable' ht.le (hD.measurable_of_mem hu)
      (hD.integrable h hu)
    have hae_v := h.ae_markovStepOp_integrable' ht.le (hD.measurable_of_mem hv)
      (hD.integrable h hv)
    have hae : L (u + v) - (L u + L v) =ᵐ[π]
        (domGenDiffRem P L u t + domGenDiffRem P L v t) - domGenDiffRem P L (u + v) t := by
      filter_upwards [hae_u, hae_v] with x hxu hxv
      simp only [Pi.sub_apply, Pi.add_apply, domGenDiffRem]
      rw [markovStepOp_add (P t) hxu hxv]; ring
    rw [eLpNorm_congr_ae hae]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add (eLpNorm_add_le one_le_two) le_rfl)
  have htend : Tendsto (fun t ↦ (eLpNorm (domGenDiffRem P L u t) 2 π +
      eLpNorm (domGenDiffRem P L v t) 2 π) + eLpNorm (domGenDiffRem P L (u + v) t) 2 π)
      (𝓝[>] 0) (𝓝 0) := by
    have ha := ((hD.tendsto_gen hu).add (hD.tendsto_gen hv)).add (hD.tendsto_gen (D.add_mem hu hv))
    rwa [add_zero, add_zero] at ha
  have hzero : eLpNorm (L (u + v) - (L u + L v)) 2 π = 0 :=
    le_antisymm (ge_of_tendsto htend hle) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hzero] with _ hx using sub_eq_zero.mp hx

lemma IsGeneratorAlgebra.gen_smul_ae_of_domain (_h : IsGeneratorAlgebra P L π A)
    (hD : IsGeneratorDomain P L π D) (c : ℝ) {w : X → ℝ} (hw : w ∈ D) :
    L (c • w) =ᵐ[π] c • L w := by
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (L (c • w) - c • L w) 2 π ≤
      ENNReal.ofReal |c| * eLpNorm (domGenDiffRem P L w t) 2 π +
        eLpNorm (domGenDiffRem P L (c • w) t) 2 π := by
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    have hdiff : L (c • w) - c • L w = c • domGenDiffRem P L w t - domGenDiffRem P L (c • w) t := by
      ext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, domGenDiffRem]
      rw [show c • w = fun y ↦ c * w y from rfl, markovStepOp_const_mul]
      ring
    rw [hdiff]; refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ le_rfl)
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  have htend : Tendsto (fun t ↦ ENNReal.ofReal |c| * eLpNorm (domGenDiffRem P L w t) 2 π +
      eLpNorm (domGenDiffRem P L (c • w) t) 2 π) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (hD.tendsto_gen hw)
      (Or.inr (ENNReal.ofReal_ne_top (r := |c|)))
    rw [mul_zero] at h1
    have ha := h1.add (hD.tendsto_gen (D.smul_mem c hw)); rwa [add_zero] at ha
  have hzero : eLpNorm (L (c • w) - c • L w) 2 π = 0 :=
    le_antisymm (ge_of_tendsto htend hle) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hzero] with _ hx using sub_eq_zero.mp hx

lemma IsGeneratorAlgebra.gen_sub_ae_of_domain (h : IsGeneratorAlgebra P L π A)
    (hD : IsGeneratorDomain P L π D) {u v : X → ℝ} (hu : u ∈ D) (hv : v ∈ D) :
    L (u - v) =ᵐ[π] L u - L v := by
  have h1 := h.gen_add_ae_of_domain hD hu (D.neg_mem hv)
  have h2 := h.gen_smul_ae_of_domain hD (-1 : ℝ) hv
  rw [show (-1 : ℝ) • v = -v from neg_one_smul ℝ v,
    show (-1 : ℝ) • L v = -L v from neg_one_smul ℝ (L v)] at h2
  filter_upwards [h1, h2] with x hx1 hx2
  rw [show u - v = u + (-v) from sub_eq_add_neg u v]
  change L (u + -v) x = L u x - L v x
  rw [hx1]; simp only [Pi.add_apply, hx2, Pi.neg_apply, sub_eq_add_neg]

lemma IsGeneratorAlgebra.gen_markovStepOp_ae_of_domain (h : IsGeneratorAlgebra P L π A)
    (hD : IsGeneratorDomain P L π D) {t : ℝ} (ht : 0 ≤ t) {w : X → ℝ} (hw : w ∈ D) :
    L (markovStepOp (P t) w) =ᵐ[π] markovStepOp (P t) (L w) := by
  let g : X → ℝ := markovStepOp (P t) w
  have hgD : g ∈ D := hD.step_mem ht hw
  have hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), eLpNorm (L g - markovStepOp (P t) (L w)) 2 π ≤
      eLpNorm (domGenDiffRem P L g s) 2 π + eLpNorm (domGenDiffRem P L w s) 2 π := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hcomm : markovStepOp (P s) g =ᵐ[π] markovStepOp (P t) (markovStepOp (P s) w) := by
      have h1 :=
        (h.markovStepOp_add_ae hs.le ht (hD.measurable_of_mem hw) (hD.integrable h hw)).symm
      have h2 := h.markovStepOp_add_ae ht hs.le (hD.measurable_of_mem hw) (hD.integrable h hw)
      have hst : markovStepOp (P (s + t)) w = markovStepOp (P (t + s)) w := by rw [add_comm]
      exact h1.trans (hst ▸ h2)
    have hae1 := h.ae_markovStepOp_integrable' ht (hD.measurable_of_mem (hD.step_mem hs.le hw))
      (hD.integrable h (hD.step_mem hs.le hw))
    have hae2 := h.ae_markovStepOp_integrable' ht (hD.measurable_of_mem hw) (hD.integrable h hw)
    have hae3 := h.ae_markovStepOp_integrable' ht (hD.measurable_gen hw) (hD.integrable_gen h hw)
    have hΔ_comm : (fun x ↦ s⁻¹ * (markovStepOp (P s) g x - g x) - markovStepOp (P t) (L w) x) =ᵐ[π]
        markovStepOp (P t) (domGenDiffRem P L w s) := by
      filter_upwards [hcomm, hae1, hae2, hae3] with x hc hx1 hx2 hx3
      have hΔx : Integrable (fun y ↦ s⁻¹ * (markovStepOp (P s) w y - w y)) (P t x) :=
        (hx1.sub hx2).const_mul s⁻¹
      have hsub_eq : (fun y ↦ markovStepOp (P s) w y - w y) = markovStepOp (P s) w - w := rfl
      have hΔ_eq : domGenDiffRem P L w s =
          (fun y ↦ s⁻¹ * (markovStepOp (P s) w y - w y)) - L w := rfl
      rw [hc, hΔ_eq, markovStepOp_sub (P t) hΔx hx3, markovStepOp_const_mul, hsub_eq,
        markovStepOp_sub (P t) hx1 hx2]
    have hae_split : L g - markovStepOp (P t) (L w) =ᵐ[π]
        (fun x ↦ s⁻¹ * (markovStepOp (P s) g x - g x) - markovStepOp (P t) (L w) x) -
          domGenDiffRem P L g s := by
      filter_upwards with x; simp only [Pi.sub_apply, domGenDiffRem]; ring
    rw [eLpNorm_congr_ae hae_split]
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [eLpNorm_congr_ae hΔ_comm, add_comm]
    have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs.le
    have hmΔ : Measurable (domGenDiffRem P L w s) :=
      (measurable_const.mul ((h.measurable_markovStepOp' hs.le (hD.measurable_of_mem hw)).sub
        (hD.measurable_of_mem hw))).sub (hD.measurable_gen hw)
    exact add_le_add le_rfl (h.eLpNorm_markovStepOp_two_le ht hmΔ)
  have htend : Tendsto (fun s ↦ eLpNorm (domGenDiffRem P L g s) 2 π +
      eLpNorm (domGenDiffRem P L w s) 2 π) (𝓝[>] 0) (𝓝 0) := by
    have ha := (hD.tendsto_gen hgD).add (hD.tendsto_gen hw); rwa [add_zero] at ha
  have hzero : eLpNorm (L g - markovStepOp (P t) (L w)) 2 π = 0 :=
    le_antisymm (ge_of_tendsto htend hle) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff two_ne_zero).mp hzero] with _ hx using sub_eq_zero.mp hx

lemma IsGeneratorAlgebra.eLpNorm_markovStepOp_sub_two_le_of_domain
    (h : IsGeneratorAlgebra P L π A) (hD : IsGeneratorDomain P L π D)
    {w : X → ℝ} (hw : w ∈ D) {t : ℝ} (ht : 0 ≤ t) :
    eLpNorm (markovStepOp (P t) w - w) 2 π ≤ ENNReal.ofReal t * eLpNorm (L w) 2 π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [h.markovStepOp_zero_time (hD.measurable_of_mem hw)]
  have hε_bd : ∀ ε : ℝ, 0 < ε →
      eLpNorm (markovStepOp (P t) w - w) 2 π ≤
        ENNReal.ofReal t * (eLpNorm (L w) 2 π + ENNReal.ofReal ε) := fun ε hε ↦ by
    have h_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), eLpNorm (domGenDiffRem P L w s) 2 π < ENNReal.ofReal ε :=
      (hD.tendsto_gen hw).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp h_ev
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (t / δ)
    have hN_pos : 0 < N := by
      by_contra hN0; have h0 : N = 0 := Nat.eq_zero_of_not_pos hN0
      rw [h0, Nat.cast_zero] at hN_gt; linarith [div_pos ht_pos hδ_pos]
    let s : ℝ := t / N
    have hs_pos : 0 < s := div_pos ht_pos (Nat.cast_pos.mpr hN_pos)
    have hs_lt : s < δ := by
      dsimp [s]; rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      nlinarith [(div_lt_iff₀ hδ_pos).mp hN_gt]
    have hs_mem : s ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]; exact hs_lt, hs_pos⟩
    have hrem_lt : eLpNorm (domGenDiffRem P L w s) 2 π < ENNReal.ofReal ε := hδ hs_mem
    have hs_step : eLpNorm (markovStepOp (P s) w - w) 2 π ≤
        ENNReal.ofReal s * (eLpNorm (L w) 2 π + ENNReal.ofReal ε) := by
      have hrew : markovStepOp (P s) w - w = s • (domGenDiffRem P L w s + L w) := by
        ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, domGenDiffRem]
        field_simp [hs_pos.ne']; ring
      rw [hrew, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hs_pos]
      exact mul_le_mul_of_nonneg_left
        ((eLpNorm_add_le one_le_two).trans
          ((add_le_add hrem_lt.le le_rfl).trans_eq (add_comm _ _))) zero_le
    have hind : ∀ k : ℕ, eLpNorm (markovStepOp (P ((k : ℝ) * s)) w - w) 2 π ≤
        (k : ℝ≥0∞) * eLpNorm (markovStepOp (P s) w - w) 2 π := fun k ↦ by
      induction k with
      | zero => simp [h.markovStepOp_zero_time (hD.measurable_of_mem hw)]
      | succ k ih =>
        have hks : 0 ≤ (k : ℝ) * s := mul_nonneg (Nat.cast_nonneg k) hs_pos.le
        have hsucc : ((k + 1 : ℕ) : ℝ) * s = (k : ℝ) * s + s := by push_cast; ring
        have : IsMarkovKernel (P ((k : ℝ) * s)) := h.isMarkovSemigroup.isMarkovKernel hks
        have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs_pos.le
        have hadd := h.markovStepOp_add_ae hks hs_pos.le (hD.measurable_of_mem hw)
          (hD.integrable h hw)
        have hae1 := h.ae_markovStepOp_integrable' hks
          (hD.measurable_of_mem (hD.step_mem hs_pos.le hw))
          (hD.integrable h (hD.step_mem hs_pos.le hw))
        have hae2 := h.ae_markovStepOp_integrable' hks (hD.measurable_of_mem hw)
          (hD.integrable h hw)
        have hae_eq : markovStepOp (P (((k + 1 : ℕ) : ℝ) * s)) w - w =ᵐ[π]
            markovStepOp (P ((k : ℝ) * s)) (markovStepOp (P s) w - w) +
              (markovStepOp (P ((k : ℝ) * s)) w - w) := by
          filter_upwards [hadd, hae1, hae2] with x hxadd hx1 hx2
          simp only [Pi.sub_apply, Pi.add_apply]
          rw [hsucc, hxadd, markovStepOp_sub (P ((k : ℝ) * s)) hx1 hx2]; ring
        rw [eLpNorm_congr_ae hae_eq]
        have hcontr := h.eLpNorm_markovStepOp_two_le hks
          ((h.measurable_markovStepOp' hs_pos.le (hD.measurable_of_mem hw)).sub
            (hD.measurable_of_mem hw))
        calc eLpNorm (markovStepOp (P ((k : ℝ) * s)) (markovStepOp (P s) w - w) +
              (markovStepOp (P ((k : ℝ) * s)) w - w)) 2 π
            ≤ eLpNorm (markovStepOp (P ((k : ℝ) * s)) (markovStepOp (P s) w - w)) 2 π +
                eLpNorm (markovStepOp (P ((k : ℝ) * s)) w - w) 2 π := eLpNorm_add_le one_le_two
          _ ≤ eLpNorm (markovStepOp (P s) w - w) 2 π +
                (k : ℝ≥0∞) * eLpNorm (markovStepOp (P s) w - w) 2 π := add_le_add hcontr ih
          _ = ((k + 1 : ℕ) : ℝ≥0∞) * eLpNorm (markovStepOp (P s) w - w) 2 π := by
              push_cast; ring
    have hNt : (N : ℝ) * s = t := by dsimp [s]; field_simp [(Nat.cast_ne_zero.mpr hN_pos.ne')]
    have hN_ofReal : (N : ℝ≥0∞) * ENNReal.ofReal s = ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), hNt]
    calc eLpNorm (markovStepOp (P t) w - w) 2 π
        = eLpNorm (markovStepOp (P ((N : ℝ) * s)) w - w) 2 π := by rw [hNt]
      _ ≤ (N : ℝ≥0∞) * eLpNorm (markovStepOp (P s) w - w) 2 π := hind N
      _ ≤ (N : ℝ≥0∞) * (ENNReal.ofReal s * (eLpNorm (L w) 2 π + ENNReal.ofReal ε)) :=
          mul_le_mul_of_nonneg_left hs_step zero_le
      _ = ENNReal.ofReal t * (eLpNorm (L w) 2 π + ENNReal.ofReal ε) := by
          rw [← mul_assoc, hN_ofReal]
  have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal t * (eLpNorm (L w) 2 π + ENNReal.ofReal ε))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal t * eLpNorm (L w) 2 π)) := by
    have hc : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ENNReal.ofReal (0 : ℝ) = 0 := ENNReal.ofReal_zero
      exact h0 ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ha := tendsto_const_nhds (x := eLpNorm (L w) 2 π).add hc
    rw [add_zero] at ha
    exact ENNReal.Tendsto.const_mul ha (Or.inr ENNReal.ofReal_ne_top)
  exact ge_of_tendsto htend (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ hε_bd ε hε)

private noncomputable def approxGamma (P : ℝ → Kernel X X) (u v : X → ℝ) (t : ℝ) (x : X) : ℝ :=
  (2 * t)⁻¹ * (markovStepOp (P t) (u * v) x - markovStepOp (P t) u x * markovStepOp (P t) v x)

private lemma IsGeneratorAlgebra.eLpNorm_approxGamma_diag_le (h : IsGeneratorAlgebra P L π A)
    {w : X → ℝ} (hw_m : Measurable w) (hw2 : MemLp w 2 π) {t : ℝ} (ht : 0 < t)
    (hsub : eLpNorm (markovStepOp (P t) w - w) 2 π ≤ ENNReal.ofReal t * eLpNorm (L w) 2 π) :
    eLpNorm (approxGamma P w w t) 1 π ≤ eLpNorm w 2 π * eLpNorm (L w) 2 π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
  have hw_sq_int : Integrable (w ^ 2) π := integrable_sq_of_memLp_two' hw2
  have hPw_lp2 : MemLp (markovStepOp (P t) w) 2 π := h.memLp_two_markovStepOp ht.le hw_m hw2
  have hPw_sq_int : Integrable ((markovStepOp (P t) w) ^ 2) π :=
    integrable_sq_of_memLp_two' hPw_lp2
  have hP_w2_int : Integrable (markovStepOp (P t) (w ^ 2)) π :=
    h.integrable_markovStepOp' ht.le (hw_m.pow_const 2) hw_sq_int
  have hcomp_w2 : Integrable (w ^ 2) ((P t) ∘ₘ π) := by rwa [(h.invariant ht.le).def]
  have hae_nn : ∀ᵐ x ∂π, 0 ≤ approxGamma P w w t x := by
    filter_upwards [h.ae_markovStepOp_integrable' ht.le hw_m (hw2.integrable one_le_two),
      h.ae_markovStepOp_integrable' ht.le (hw_m.pow_const 2) hw_sq_int] with x hx1 hx2
    have hsq := sq_markovStepOp_le (P t) hx1 hx2
    dsimp only [approxGamma, Pi.mul_apply]; simp only [← sq]
    exact mul_nonneg (inv_nonneg.mpr (by linarith)) (sub_nonneg.mpr hsq)
  have happrox_m : Measurable (approxGamma P w w t) :=
    measurable_const.mul ((h.measurable_markovStepOp' ht.le (hw_m.mul hw_m)).sub
      ((h.measurable_markovStepOp' ht.le hw_m).mul (h.measurable_markovStepOp' ht.le hw_m)))
  have happrox_int : Integrable (approxGamma P w w t) π := by
    have h1 := (hP_w2_int.sub hPw_sq_int).const_mul (2 * t)⁻¹
    refine h1.congr (ae_of_all _ fun x ↦ ?_)
    simp only [approxGamma, Pi.sub_apply, Pi.mul_apply, sq]
  have heq_eLp : eLpNorm (approxGamma P w w t) 1 π =
      ENNReal.ofReal (∫ x, approxGamma P w w t x ∂π) := by
    rw [eLpNorm_one_eq_lintegral_eNorm happrox_m.aestronglyMeasurable]
    conv_rhs => rw [ofReal_integral_eq_lintegral_ofReal happrox_int hae_nn]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_nn] with x hx; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
  have hint_eq : ∫ x, approxGamma P w w t x ∂π =
      (2 * t)⁻¹ * ∫ x, (w x - markovStepOp (P t) w x) * (w x + markovStepOp (P t) w x) ∂π := by
    have hsub1 : ∫ x, (markovStepOp (P t) (w ^ 2) x - markovStepOp (P t) w x ^ 2) ∂π =
        ∫ x, markovStepOp (P t) (w ^ 2) x ∂π - ∫ x, markovStepOp (P t) w x ^ 2 ∂π :=
      integral_sub hP_w2_int hPw_sq_int
    have hsub2 : ∫ x, ((w ^ 2) x - (markovStepOp (P t) w ^ 2) x) ∂π =
        ∫ x, (w ^ 2) x ∂π - ∫ x, (markovStepOp (P t) w ^ 2) x ∂π :=
      integral_sub hw_sq_int hPw_sq_int
    have hsub_int : ∫ x, (markovStepOp (P t) (w ^ 2) x - markovStepOp (P t) w x ^ 2) ∂π =
        ∫ x, (w x - markovStepOp (P t) w x) * (w x + markovStepOp (P t) w x) ∂π := by
      rw [hsub1, ← integral_comp_eq_integral_markovStepOp (P t) π hcomp_w2, (h.invariant ht.le).def]
      change ∫ x, (w ^ 2) x ∂π - ∫ x, (markovStepOp (P t) w ^ 2) x ∂π = _
      rw [← hsub2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); simp only [Pi.pow_apply]; ring
    rw [← hsub_int, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [approxGamma, ← sq]
  have hmul_le : ENNReal.ofReal (∫ x, approxGamma P w w t x ∂π) ≤
      ENNReal.ofReal (2 * t)⁻¹ *
        (eLpNorm (w - markovStepOp (P t) w) 2 π * eLpNorm (w + markovStepOp (P t) w) 2 π) := by
    rw [hint_eq, ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith))]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have h1 : ENNReal.ofReal (∫ x, (w x - markovStepOp (P t) w x) *
          (w x + markovStepOp (P t) w x) ∂π) ≤
        eLpNorm ((w - markovStepOp (P t) w) * (w + markovStepOp (P t) w)) 1 π := by
      have hint_p : Integrable ((w - markovStepOp (P t) w) * (w + markovStepOp (P t) w)) π :=
        (hw2.sub hPw_lp2).integrable_mul (hw2.add hPw_lp2)
      rw [eLpNorm_one_eq_lintegral_eNorm
          (((hw_m.sub (h.measurable_markovStepOp' ht.le hw_m)).mul
            (hw_m.add (h.measurable_markovStepOp' ht.le hw_m))).aestronglyMeasurable),
        ← ofReal_integral_norm_eq_lintegral_eNorm hint_p]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) ?_)
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans_eq (by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); rfl)
    refine h1.trans ?_
    rw [show (w - markovStepOp (P t) w) * (w + markovStepOp (P t) w) =
      (w - markovStepOp (P t) w) • (w + markovStepOp (P t) w) from rfl]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) zero_lt_one
  have hdiff_le :
      eLpNorm (w - markovStepOp (P t) w) 2 π ≤ ENNReal.ofReal t * eLpNorm (L w) 2 π := by
    rwa [← eLpNorm_neg, neg_sub]
  have hsum_le : eLpNorm (w + markovStepOp (P t) w) 2 π ≤ 2 * eLpNorm w 2 π :=
    (eLpNorm_add_le one_le_two).trans
      ((add_le_add le_rfl (h.eLpNorm_markovStepOp_two_le ht.le hw_m)).trans_eq (two_mul _).symm)
  rw [heq_eLp]
  refine hmul_le.trans ?_
  calc ENNReal.ofReal (2 * t)⁻¹ *
        (eLpNorm (w - markovStepOp (P t) w) 2 π * eLpNorm (w + markovStepOp (P t) w) 2 π)
      ≤ ENNReal.ofReal (2 * t)⁻¹ *
          ((ENNReal.ofReal t * eLpNorm (L w) 2 π) * (2 * eLpNorm w 2 π)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul' hdiff_le hsum_le) zero_le
    _ = (ENNReal.ofReal (2 * t)⁻¹ * (ENNReal.ofReal t * 2)) *
          (eLpNorm w 2 π * eLpNorm (L w) 2 π) := by ring
    _ = 1 * (eLpNorm w 2 π * eLpNorm (L w) 2 π) := by
        congr 1
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul ht.le,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith)), mul_comm t 2,
          inv_mul_cancel₀ (by linarith : 2 * t ≠ 0), ENNReal.ofReal_one]
    _ = eLpNorm w 2 π * eLpNorm (L w) 2 π := one_mul _

lemma IsGeneratorAlgebra.eLpNorm_one_bilinearCarreDuChamp_le_of_domain
    (h : IsGeneratorAlgebra P L π A) (hD : IsGeneratorDomain P L π D)
    {a b : X → ℝ} (ha : a ∈ A) (hb : b ∈ D) (hab : a * b ∈ D) :
    eLpNorm (bilinearCarreDuChamp L a b) 1 π ≤
      (eLpNorm a 2 π * eLpNorm (L a) 2 π) ^ (1 / 2 : ℝ) *
        (eLpNorm b 2 π * eLpNorm (L b) 2 π) ^ (1 / 2 : ℝ) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have ha_m : Measurable a := h.measurable_of_mem ha
  have hb_m : Measurable b := hD.measurable_of_mem hb
  have ha2 : MemLp a 2 π := h.memLp_two ha
  have hb2 : MemLp b 2 π := hD.memLp_two hb
  have hab_m : Measurable (a * b) := ha_m.mul hb_m
  have hab_int : Integrable (a * b) π := ha2.integrable_mul hb2
  have hcs_t : ∀ {t : ℝ}, 0 < t →
      eLpNorm (approxGamma P a b t) 1 π ≤
        (eLpNorm (approxGamma P a a t) 1 π) ^ (1 / 2 : ℝ) *
          (eLpNorm (approxGamma P b b t) 1 π) ^ (1 / 2 : ℝ) := fun {t} ht ↦ by
    have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
    have hae_cs : ∀ᵐ x ∂π, 0 ≤ approxGamma P a a t x ∧ 0 ≤ approxGamma P b b t x ∧
        (approxGamma P a b t x) ^ 2 ≤ approxGamma P a a t x * approxGamma P b b t x := by
      filter_upwards [h.ae_markovStepOp_integrable' ht.le ha_m (h.integrable ha),
        h.ae_markovStepOp_integrable' ht.le hb_m (hD.integrable h hb),
        h.ae_markovStepOp_integrable' ht.le (ha_m.pow_const 2) (integrable_sq_of_memLp_two' ha2),
        h.ae_markovStepOp_integrable' ht.le (hb_m.pow_const 2) (integrable_sq_of_memLp_two' hb2),
        h.ae_markovStepOp_integrable' ht.le hab_m hab_int]
        with x hxa hxb hxa2 hxb2 hxab
      have hquad : ∀ r : ℝ,
          0 ≤ approxGamma P a a t x + 2 * r * approxGamma P a b t x +
            r ^ 2 * approxGamma P b b t x := fun r ↦ by
        have hnn : 0 ≤ (2 * t)⁻¹ * ∫ y, ((a y - markovStepOp (P t) a x) +
            r * (b y - markovStepOp (P t) b x)) ^ 2 ∂(P t x) :=
          mul_nonneg (inv_nonneg.mpr (by linarith)) (integral_nonneg fun _ ↦ sq_nonneg _)
        let c₀ : ℝ := markovStepOp (P t) a x + r * markovStepOp (P t) b x
        let p₁ : X → ℝ := fun y ↦ a y ^ 2 + 2 * r * (a y * b y) + r ^ 2 * b y ^ 2
        let p₂ : X → ℝ := fun y ↦ 2 * c₀ * a y + 2 * r * c₀ * b y
        have hxa2' : Integrable (fun y ↦ a y ^ 2) (P t x) := hxa2
        have hxb2' : Integrable (fun y ↦ b y ^ 2) (P t x) := hxb2
        have hxab' : Integrable (fun y ↦ a y * b y) (P t x) := hxab
        have hp1a : Integrable (fun y ↦ a y ^ 2 + 2 * r * (a y * b y)) (P t x) :=
          hxa2'.add (hxab'.const_mul (2 * r))
        have hp₁ : Integrable p₁ (P t x) := hp1a.add (hxb2'.const_mul (r ^ 2))
        have hp₂ : Integrable p₂ (P t x) :=
          (hxa.const_mul (2 * c₀)).add (hxb.const_mul (2 * r * c₀))
        have hp12 : Integrable (fun y ↦ p₁ y - p₂ y) (P t x) := hp₁.sub hp₂
        have hrew : (fun y ↦ ((a y - markovStepOp (P t) a x) +
            r * (b y - markovStepOp (P t) b x)) ^ 2) = fun y ↦ (p₁ y - p₂ y) + c₀ ^ 2 := by
          ext y; dsimp only [p₁, p₂, c₀]; ring
        have hint_sub : ∫ y, (p₁ y - p₂ y) ∂(P t x) =
            ∫ y, p₁ y ∂(P t x) - ∫ y, p₂ y ∂(P t x) := integral_sub hp₁ hp₂
        have hint_p1 : ∫ y, p₁ y ∂(P t x) =
            markovStepOp (P t) (a ^ 2) x + 2 * r * markovStepOp (P t) (a * b) x +
              r ^ 2 * markovStepOp (P t) (b ^ 2) x := by
          dsimp only [p₁]
          rw [integral_add hp1a (hxb2'.const_mul (r ^ 2)),
            integral_add hxa2' (hxab'.const_mul (2 * r)), integral_const_mul, integral_const_mul,
            ← markovStepOp_apply, ← markovStepOp_apply, ← markovStepOp_apply]
          rfl
        have hint_p2 : ∫ y, p₂ y ∂(P t x) =
            2 * c₀ * markovStepOp (P t) a x + 2 * r * c₀ * markovStepOp (P t) b x := by
          dsimp only [p₂]
          rw [integral_add (hxa.const_mul (2 * c₀)) (hxb.const_mul (2 * r * c₀)),
            integral_const_mul, integral_const_mul, ← markovStepOp_apply, ← markovStepOp_apply]
        have hint_tot : ∫ y, ((p₁ y - p₂ y) + c₀ ^ 2) ∂(P t x) =
            (∫ y, p₁ y ∂(P t x) - ∫ y, p₂ y ∂(P t x)) + c₀ ^ 2 := by
          rw [integral_add hp12 (integrable_const _), hint_sub, integral_const,
            probReal_univ, one_smul]
        rw [hrew, hint_tot, hint_p1, hint_p2] at hnn
        refine hnn.trans_eq ?_
        simp only [approxGamma, c₀, sq]
        field_simp [ht.ne']; ring
      have hA0 : 0 ≤ approxGamma P a a t x := by simpa using hquad 0
      have hC0 : 0 ≤ approxGamma P b b t x := by
        have h1 : 0 ≤ (2 * t)⁻¹ * ∫ y, (b y - markovStepOp (P t) b x) ^ 2 ∂(P t x) :=
          mul_nonneg (inv_nonneg.mpr (by linarith)) (integral_nonneg fun _ ↦ sq_nonneg _)
        let q₁ : X → ℝ := fun y ↦ b y ^ 2 - 2 * markovStepOp (P t) b x * b y
        have hxb2' : Integrable (fun y ↦ b y ^ 2) (P t x) := hxb2
        have hq₁ : Integrable q₁ (P t x) := hxb2'.sub (hxb.const_mul (2 * markovStepOp (P t) b x))
        have hrew : (fun y ↦ (b y - markovStepOp (P t) b x) ^ 2) =
            fun y ↦ q₁ y + markovStepOp (P t) b x ^ 2 := by
          ext y; dsimp only [q₁]; ring
        have hint_q : ∫ y, (q₁ y + markovStepOp (P t) b x ^ 2) ∂(P t x) =
            (markovStepOp (P t) (b ^ 2) x - 2 * markovStepOp (P t) b x * markovStepOp (P t) b x) +
              markovStepOp (P t) b x ^ 2 := by
          rw [integral_add hq₁ (integrable_const _),
            integral_sub hxb2' (hxb.const_mul (2 * markovStepOp (P t) b x)),
            integral_const_mul, integral_const, probReal_univ, one_smul,
            ← markovStepOp_apply, ← markovStepOp_apply]
          rfl
        rw [hrew, hint_q] at h1
        refine h1.trans_eq ?_
        simp only [approxGamma, sq]; field_simp [ht.ne']; ring
      refine ⟨hA0, hC0, ?_⟩
      set A₀ := approxGamma P a a t x; set B₀ := approxGamma P a b t x
      set C₀ := approxGamma P b b t x
      rcases hC0.eq_or_lt with hC_eq | hC_pos
      · have hB0 : B₀ = 0 := by
          by_contra hne
          have h1 := hquad (-(A₀ + 1) / (2 * B₀))
          rw [← hC_eq, mul_zero, add_zero] at h1
          have hne2 : 2 * B₀ ≠ 0 := mul_ne_zero two_ne_zero hne
          have hs : A₀ + 2 * (-(A₀ + 1) / (2 * B₀)) * B₀ = -1 := by field_simp [hne2]; ring
          linarith
        rw [hB0, ← hC_eq]; norm_num
      · have h1 := hquad (-B₀ / C₀)
        have hs : A₀ + 2 * (-B₀ / C₀) * B₀ + (-B₀ / C₀) ^ 2 * C₀ = A₀ - B₀ ^ 2 / C₀ := by
          field_simp [hC_pos.ne']; ring
        rw [hs, sub_nonneg, div_le_iff₀ hC_pos] at h1; linarith
    have hm_approx : ∀ {u v : X → ℝ}, Measurable u → Measurable v →
        Measurable (approxGamma P u v t) := fun hum hvm ↦
      measurable_const.mul ((h.measurable_markovStepOp' ht.le (hum.mul hvm)).sub
        ((h.measurable_markovStepOp' ht.le hum).mul (h.measurable_markovStepOp' ht.le hvm)))
    let sA : X → ℝ := fun x ↦ Real.sqrt (approxGamma P a a t x)
    let sB : X → ℝ := fun x ↦ Real.sqrt (approxGamma P b b t x)
    have hsA_m : Measurable sA := (hm_approx ha_m ha_m).sqrt
    have hsB_m : Measurable sB := (hm_approx hb_m hb_m).sqrt
    have hsA_norm : eLpNorm sA 2 π = (eLpNorm (approxGamma P a a t) 1 π) ^ (1 / 2 : ℝ) := by
      have hae : sA ^ 2 =ᵐ[π] approxGamma P a a t := by
        filter_upwards [hae_cs] with x hx; exact Real.sq_sqrt hx.1
      rw [← eLpNorm_congr_ae hae, eLpNorm_sq_one_eq_eLpNorm_two_sq' hsA_m, ← ENNReal.rpow_mul,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    have hsB_norm : eLpNorm sB 2 π = (eLpNorm (approxGamma P b b t) 1 π) ^ (1 / 2 : ℝ) := by
      have hae : sB ^ 2 =ᵐ[π] approxGamma P b b t := by
        filter_upwards [hae_cs] with x hx; exact Real.sq_sqrt hx.2.1
      rw [← eLpNorm_congr_ae hae, eLpNorm_sq_one_eq_eLpNorm_two_sq' hsB_m, ← ENNReal.rpow_mul,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    have hae_norm : ∀ᵐ x ∂π, ‖approxGamma P a b t x‖ ≤ ‖(sA * sB) x‖ := by
      filter_upwards [hae_cs] with x hx
      rw [Pi.mul_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
        ← Real.sqrt_mul hx.1, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hx.2.2
    have hsmul : eLpNorm (sA * sB) 1 π ≤ eLpNorm sA 2 π * eLpNorm sB 2 π := by
      rw [show sA * sB = sA • sB from rfl]
      exact eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) zero_lt_one
    exact (eLpNorm_mono_ae (hm_approx ha_m hb_m).aestronglyMeasurable hae_norm).trans
      (hsmul.trans_eq (by rw [hsA_norm, hsB_norm]))
  have happrox_tend :
      Tendsto (fun t ↦ eLpNorm (approxGamma P a b t - bilinearCarreDuChamp L a b) 1 π)
        (𝓝[>] 0) (𝓝 0) := by
    let B : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (1 / 2) *
      (eLpNorm (domGenDiffRem P L (a * b) t) 2 π +
        eLpNorm (domGenDiffRem P L b t) 2 π * eLpNorm a ⊤ π +
        eLpNorm (domGenDiffRem P L a t) 2 π * eLpNorm b 2 π +
        eLpNorm (markovStepOp (P t) b - b) 2 π * eLpNorm (L a) 2 π)
    have ht1 : Tendsto (fun t ↦ eLpNorm (domGenDiffRem P L (a * b) t) 2 π) (𝓝[>] 0) (𝓝 0) :=
      hD.tendsto_gen hab
    have ht2 : Tendsto (fun t ↦ eLpNorm (domGenDiffRem P L b t) 2 π * eLpNorm a ⊤ π)
        (𝓝[>] 0) (𝓝 0) := by
      have hm := ENNReal.Tendsto.mul_const (hD.tendsto_gen hb)
        (Or.inr (h.memLp_top ha).eLpNorm_lt_top.ne)
      rwa [zero_mul] at hm
    have ht3 : Tendsto (fun t ↦ eLpNorm (domGenDiffRem P L a t) 2 π * eLpNorm b 2 π)
        (𝓝[>] 0) (𝓝 0) := by
      have hm := ENNReal.Tendsto.mul_const (h.tendsto_gen ha) (Or.inr hb2.eLpNorm_lt_top.ne)
      rwa [zero_mul] at hm
    have ht4 : Tendsto (fun t ↦ eLpNorm (markovStepOp (P t) b - b) 2 π * eLpNorm (L a) 2 π)
        (𝓝[>] 0) (𝓝 0) := by
      have hm := ENNReal.Tendsto.mul_const (h.tendsto_markovStepOp_zero hb_m hb2)
        (Or.inr (h.memLp_gen ha).eLpNorm_lt_top.ne)
      rwa [zero_mul] at hm
    have hB_tend : Tendsto B (𝓝[>] 0) (𝓝 0) := by
      have hsum := ((ht1.add ht2).add ht3).add ht4
      rw [add_zero, add_zero, add_zero] at hsum
      have hm := ENNReal.Tendsto.const_mul hsum (Or.inr (ENNReal.ofReal_ne_top (r := (1 / 2 : ℝ))))
      rwa [mul_zero] at hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tend
      (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ ?_)
    have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht.le
    let u1 : X → ℝ := (1 / 2 : ℝ) • domGenDiffRem P L (a * b) t
    let u2 : X → ℝ := (-(1 / 2 : ℝ)) • (domGenDiffRem P L b t • a)
    let u3 : X → ℝ := (-(1 / 2 : ℝ)) • (domGenDiffRem P L a t • markovStepOp (P t) b)
    let u4 : X → ℝ := (-(1 / 2 : ℝ)) • ((markovStepOp (P t) b - b) • L a)
    have hrew : approxGamma P a b t - bilinearCarreDuChamp L a b = ((u1 + u2) + u3) + u4 := by
      ext x
      change (2 * t)⁻¹ * (markovStepOp (P t) (a * b) x -
          markovStepOp (P t) a x * markovStepOp (P t) b x) -
          (1 / 2 : ℝ) * (L (a * b) x - a x * L b x - b x * L a x) =
        (((1 / 2 : ℝ) * (t⁻¹ * (markovStepOp (P t) (a * b) x - (a * b) x) - L (a * b) x) +
          (-(1 / 2 : ℝ)) * ((t⁻¹ * (markovStepOp (P t) b x - b x) - L b x) * a x)) +
          (-(1 / 2 : ℝ)) * ((t⁻¹ * (markovStepOp (P t) a x - a x) - L a x) *
            markovStepOp (P t) b x)) +
          (-(1 / 2 : ℝ)) * ((markovStepOp (P t) b x - b x) * L a x)
      simp only [Pi.mul_apply]; field_simp [ht.ne']; ring
    have hc : (‖(1 / 2 : ℝ)‖ₑ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by norm_num)]
    have hc_neg : (‖(-(1 / 2 : ℝ))‖ₑ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_neg, abs_of_nonneg (by norm_num)]
    have hb1 : eLpNorm u1 1 π ≤
        ENNReal.ofReal (1 / 2) * eLpNorm (domGenDiffRem P L (a * b) t) 2 π := by
      rw [eLpNorm_const_smul, hc]
      exact mul_le_mul_of_nonneg_left (eLpNorm_le_eLpNorm_of_exponent_le one_le_two) zero_le
    have hb2 : eLpNorm u2 1 π ≤
        ENNReal.ofReal (1 / 2) * (eLpNorm (domGenDiffRem P L b t) 2 π * eLpNorm a ⊤ π) := by
      rw [eLpNorm_const_smul, hc_neg]
      exact mul_le_mul_of_nonneg_left
        ((eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans
          (eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos 2 two_pos)) zero_le
    have hb3 : eLpNorm u3 1 π ≤
        ENNReal.ofReal (1 / 2) * (eLpNorm (domGenDiffRem P L a t) 2 π * eLpNorm b 2 π) := by
      rw [eLpNorm_const_smul, hc_neg]
      exact mul_le_mul_of_nonneg_left
        ((eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) zero_lt_one).trans
          (mul_le_mul_of_nonneg_left (h.eLpNorm_markovStepOp_two_le ht.le hb_m) zero_le)) zero_le
    have hb4 : eLpNorm u4 1 π ≤
        ENNReal.ofReal (1 / 2) * (eLpNorm (markovStepOp (P t) b - b) 2 π * eLpNorm (L a) 2 π) := by
      rw [eLpNorm_const_smul, hc_neg]
      exact mul_le_mul_of_nonneg_left
        (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) zero_lt_one) zero_le
    rw [hrew]
    refine ((eLpNorm_add_le le_rfl).trans (add_le_add
      ((eLpNorm_add_le le_rfl).trans (add_le_add (eLpNorm_add_le le_rfl) le_rfl)) le_rfl)).trans ?_
    refine (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4).trans_eq ?_
    dsimp only [B]; ring
  have hnorm_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), eLpNorm (bilinearCarreDuChamp L a b) 1 π ≤
      (eLpNorm a 2 π * eLpNorm (L a) 2 π) ^ (1 / 2 : ℝ) *
        (eLpNorm b 2 π * eLpNorm (L b) 2 π) ^ (1 / 2 : ℝ) +
      eLpNorm (approxGamma P a b t - bilinearCarreDuChamp L a b) 1 π := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have htri : eLpNorm (bilinearCarreDuChamp L a b) 1 π ≤
        eLpNorm (approxGamma P a b t) 1 π +
          eLpNorm (approxGamma P a b t - bilinearCarreDuChamp L a b) 1 π := by
      conv_lhs =>
        rw [show bilinearCarreDuChamp L a b =
          approxGamma P a b t - (approxGamma P a b t - bilinearCarreDuChamp L a b) by ext x; simp]
      exact eLpNorm_sub_le le_rfl
    have haD := h.eLpNorm_approxGamma_diag_le ha_m ha2 ht
      (h.eLpNorm_markovStepOp_sub_two_le_of_domain h.isGeneratorDomain ha ht.le)
    have hbD := h.eLpNorm_approxGamma_diag_le hb_m hb2 ht
      (h.eLpNorm_markovStepOp_sub_two_le_of_domain hD hb ht.le)
    have hpow := mul_le_mul' (ENNReal.rpow_le_rpow haD (z := (1 / 2 : ℝ)) (by norm_num))
      (ENNReal.rpow_le_rpow hbD (z := (1 / 2 : ℝ)) (by norm_num))
    exact htri.trans (add_le_add ((hcs_t ht).trans hpow) le_rfl)
  have htend_rhs : Tendsto (fun t ↦
      (eLpNorm a 2 π * eLpNorm (L a) 2 π) ^ (1 / 2 : ℝ) *
        (eLpNorm b 2 π * eLpNorm (L b) 2 π) ^ (1 / 2 : ℝ) +
      eLpNorm (approxGamma P a b t - bilinearCarreDuChamp L a b) 1 π) (𝓝[>] 0)
      (𝓝 ((eLpNorm a 2 π * eLpNorm (L a) 2 π) ^ (1 / 2 : ℝ) *
        (eLpNorm b 2 π * eLpNorm (L b) 2 π) ^ (1 / 2 : ℝ))) := by
    have ha := (tendsto_const_nhds (x :=
      (eLpNorm a 2 π * eLpNorm (L a) 2 π) ^ (1 / 2 : ℝ) *
        (eLpNorm b 2 π * eLpNorm (L b) 2 π) ^ (1 / 2 : ℝ))).add happrox_tend
    rwa [add_zero] at ha
  exact ge_of_tendsto htend_rhs hnorm_le

lemma IsGeneratorAlgebra.bilinearCarreDuChamp_sub_right_ae_of_domain
    (h : IsGeneratorAlgebra P L π A) (hD : IsGeneratorDomain P L π D)
    {a b c : X → ℝ} (hb : b ∈ D) (hc : c ∈ D)
    (hab : a * b ∈ D) (hac : a * c ∈ D) :
    bilinearCarreDuChamp L a (b - c) =ᵐ[π]
      bilinearCarreDuChamp L a b - bilinearCarreDuChamp L a c := by
  have h1 := h.gen_sub_ae_of_domain hD hab hac
  have h2 := h.gen_sub_ae_of_domain hD hb hc
  have hmul : a * (b - c) = a * b - a * c := by ext x; simp [mul_sub]
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [Pi.sub_apply, bilinearCarreDuChamp_apply] at hx1 hx2 ⊢
  rw [hmul, hx1, hx2]
  ring

lemma IsGeneratorAlgebra.bilinearCarreDuChamp_sub_left_ae_of_domain
    (h : IsGeneratorAlgebra P L π A) (hD : IsGeneratorDomain P L π D)
    {a b c : X → ℝ} (ha : a ∈ D) (hb : b ∈ D)
    (hac : a * c ∈ D) (hbc : b * c ∈ D) :
    bilinearCarreDuChamp L (a - b) c =ᵐ[π]
      bilinearCarreDuChamp L a c - bilinearCarreDuChamp L b c := by
  have hca : c * a ∈ D := by rwa [mul_comm]
  have hcb : c * b ∈ D := by rwa [mul_comm]
  filter_upwards [h.bilinearCarreDuChamp_sub_right_ae_of_domain hD ha hb hca hcb] with x hx
  simpa only [Pi.sub_apply, bilinearCarreDuChamp_symm L c] using hx

lemma IsGeneratorAlgebra.bilinearCarreDuChamp_smul_left_ae_of_domain
    (h : IsGeneratorAlgebra P L π A) (hD : IsGeneratorDomain P L π D)
    (r : ℝ) {a b : X → ℝ} (ha : a ∈ D) (hab : a * b ∈ D) :
    bilinearCarreDuChamp L (r • a) b =ᵐ[π] r • bilinearCarreDuChamp L a b := by
  have hrab : (r • a) * b = r • (a * b) := by ext x; simp [mul_assoc]
  have h1 := h.gen_smul_ae_of_domain hD r hab
  have h2 := h.gen_smul_ae_of_domain hD r ha
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [Pi.smul_apply, smul_eq_mul, bilinearCarreDuChamp_apply] at hx1 hx2 ⊢
  rw [hrab, hx1, hx2]
  ring

end DomainProjections

section SubCommConstRegularity

/-- Continuity of $v \mapsto \Gamma(P_v g)$ in $L^1(\pi)$ on $[0, \infty)$ for $g \in \mathcal{A}$.
-/
lemma IsGeneratorAlgebra.tendsto_eLpNorm_one_carreDuChamp_markovStepOp
    (h : IsGeneratorAlgebra P L π A) {g : X → ℝ} (hg : g ∈ A) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun v ↦ eLpNorm (carreDuChamp L (markovStepOp (P v) g) -
      carreDuChamp L (markovStepOp (P u) g)) 1 π) (𝓝[Ici 0] u) (𝓝 0) := by
  let gu : X → ℝ := markovStepOp (P u) g
  have hgu : gu ∈ A := h.step_mem hu hg
  let K : ℝ≥0∞ :=
    (2 * eLpNorm (L g) 2 π) ^ (1 / 2 : ℝ) *
      ((2 * eLpNorm g 2 π) * (2 * eLpNorm (L g) 2 π)) ^ (1 / 2 : ℝ)
  have hK_ne : K ≠ ⊤ := by
    have hg2 : eLpNorm g 2 π ≠ ⊤ := (h.memLp_two hg).eLpNorm_lt_top.ne
    have hLg2 : eLpNorm (L g) 2 π ≠ ⊤ := (h.memLp_gen hg).eLpNorm_lt_top.ne
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hLg2))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hg2)
          (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hLg2)))
  have hB_tend : Tendsto
      (fun v ↦ (eLpNorm (markovStepOp (P v) g - gu) 2 π) ^ (1 / 2 : ℝ) * K)
      (𝓝[Ici 0] u) (𝓝 0) := by
    have h0 : Tendsto (fun v ↦ eLpNorm (markovStepOp (P v) g - gu) 2 π) (𝓝[Ici 0] u) (𝓝 0) :=
      h.tendsto_markovStepOp_nhdsWithin_Ici hu (h.measurable_of_mem hg) (h.memLp_two hg)
    have hrpow : Tendsto (fun v ↦ (eLpNorm (markovStepOp (P v) g - gu) 2 π) ^ (1 / 2 : ℝ))
        (𝓝[Ici 0] u) (𝓝 0) := by
      have hc := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp h0
      dsimp only [Function.comp_def] at hc
      simpa using hc
    have hmul := ENNReal.Tendsto.mul_const hrpow (Or.inr hK_ne)
    rwa [zero_mul] at hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tend
    (Eventually.of_forall fun _ ↦ zero_le)
    (Eventually.mono self_mem_nhdsWithin fun v (hv : 0 ≤ v) ↦ ?_)
  let gv : X → ℝ := markovStepOp (P v) g
  have hgv : gv ∈ A := h.step_mem hv hg
  rw [eLpNorm_congr_ae (h.bilinearCarreDuChamp_sub_add_ae hgv hgu)]
  have hsub_mem : gv - gu ∈ A := A.sub_mem hgv hgu
  have hadd_mem : gv + gu ∈ A := A.add_mem hgv hgu
  refine (h.eLpNorm_one_bilinearCarreDuChamp_le_of_domain h.isGeneratorDomain
    hsub_mem hadd_mem (A.mul_mem hsub_mem hadd_mem)).trans ?_
  have hLg_bd : ∀ {w : ℝ}, 0 ≤ w → eLpNorm (L (markovStepOp (P w) g)) 2 π ≤ eLpNorm (L g) 2 π :=
    fun {w} hw ↦ (eLpNorm_congr_ae (h.gen_markovStepOp_ae hw hg)).trans_le
      (h.eLpNorm_markovStepOp_two_le hw (h.measurable_gen hg))
  have hg_bd : ∀ {w : ℝ}, 0 ≤ w → eLpNorm (markovStepOp (P w) g) 2 π ≤ eLpNorm g 2 π :=
    fun {w} hw ↦ h.eLpNorm_markovStepOp_two_le hw (h.measurable_of_mem hg)
  have hLsub : eLpNorm (L (gv - gu)) 2 π ≤ 2 * eLpNorm (L g) 2 π := by
    rw [eLpNorm_congr_ae (h.gen_sub_ae hgv hgu)]
    exact (eLpNorm_sub_le one_le_two).trans ((add_le_add (hLg_bd hv) (hLg_bd hu)).trans_eq
      (two_mul _).symm)
  have hadd : eLpNorm (gv + gu) 2 π ≤ 2 * eLpNorm g 2 π :=
    (eLpNorm_add_le one_le_two).trans ((add_le_add (hg_bd hv) (hg_bd hu)).trans_eq
      (two_mul _).symm)
  have hLadd : eLpNorm (L (gv + gu)) 2 π ≤ 2 * eLpNorm (L g) 2 π := by
    rw [eLpNorm_congr_ae (h.gen_add_ae hgv hgu)]
    exact (eLpNorm_add_le one_le_two).trans ((add_le_add (hLg_bd hv) (hLg_bd hu)).trans_eq
      (two_mul _).symm)
  calc (eLpNorm (gv - gu) 2 π * eLpNorm (L (gv - gu)) 2 π) ^ (1 / 2 : ℝ) *
        (eLpNorm (gv + gu) 2 π * eLpNorm (L (gv + gu)) 2 π) ^ (1 / 2 : ℝ)
      ≤ (eLpNorm (gv - gu) 2 π * (2 * eLpNorm (L g) 2 π)) ^ (1 / 2 : ℝ) *
          ((2 * eLpNorm g 2 π) * (2 * eLpNorm (L g) 2 π)) ^ (1 / 2 : ℝ) :=
        mul_le_mul'
          (ENNReal.rpow_le_rpow (mul_le_mul_of_nonneg_left hLsub zero_le) (by norm_num))
          (ENNReal.rpow_le_rpow (mul_le_mul' hadd hLadd) (by norm_num))
    _ = (eLpNorm (gv - gu) 2 π) ^ (1 / 2 : ℝ) * K := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc]

/-- Lower semicontinuity of `subCommConst` on $[0, \infty)$: every sublevel set
$\{s \ge 0 : \psi(s) \le c\}$ is closed in $\mathbb{R}$. -/
lemma IsGeneratorAlgebra.isClosed_subCommConst_le (h : IsGeneratorAlgebra P L π A)
    (c : ℝ≥0∞) : IsClosed {s : ℝ | 0 ≤ s ∧ subCommConst P L π A s ≤ c} := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ subCommConst P L π A s ≤ c}
  rw [← closure_subset_iff_isClosed]
  intro s hs
  have hs0 : 0 ≤ s := isClosed_Ici.closure_subset (closure_mono (fun _ (hx : _ ∈ S) ↦ hx.1) hs)
  refine ⟨hs0, ?_⟩
  rcases eq_top_or_lt_top c with rfl | hc_lt
  · exact le_top
  refine subCommConst_le_of_forall fun f hf ↦ ?_
  have hΓf_m := h.measurable_carreDuChamp hf
  have hΓf_int := h.integrable_carreDuChamp hf
  have hΓf_2 := h.memLp_two_carreDuChamp hf
  have hΓPf_m := h.measurable_carreDuChamp (h.step_mem hs0 hf)
  have hΓPf_int := h.integrable_carreDuChamp (h.step_mem hs0 hf)
  have hPΓf_m := h.measurable_markovStepOp' hs0 hΓf_m
  have hPΓf_int := h.integrable_markovStepOp' hs0 hΓf_m hΓf_int
  have hae_pt : ∀ᵐ x ∂π, carreDuChamp L (markovStepOp (P s) f) x ≤
      c.toReal * markovStepOp (P s) (carreDuChamp L f) x := by
    refine ae_le_of_forall_indicator_integral_le' hΓPf_m (measurable_const.mul hPΓf_m)
      hΓPf_int (hPΓf_int.const_mul c.toReal) fun {φ} hφ_m hφ_nn hφ_bd ↦ ?_
    let Lhs : ℝ → ℝ := fun u ↦ ∫ x, φ x * carreDuChamp L (markovStepOp (P u) f) x ∂π
    let Rhs : ℝ → ℝ := fun u ↦ c.toReal * ∫ x, φ x * markovStepOp (P u) (carreDuChamp L f) x ∂π
    have hL_tend : Tendsto Lhs (𝓝[Ici 0] s) (𝓝 (Lhs s)) := by
      have hB : Tendsto (fun u ↦ (eLpNorm (carreDuChamp L (markovStepOp (P u) f) -
          carreDuChamp L (markovStepOp (P s) f)) 1 π).toReal) (𝓝[Ici 0] s) (𝓝 0) := by
        have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (h.tendsto_eLpNorm_one_carreDuChamp_markovStepOp hf hs0)
        rwa [ENNReal.toReal_zero] at ht
      refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hB (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.mono self_mem_nhdsWithin fun u (hu : 0 ≤ u) ↦ ?_))
      have hΓPu_m := h.measurable_carreDuChamp (h.step_mem hu hf)
      have hΓPu_int := h.integrable_carreDuChamp (h.step_mem hu hf)
      have hmul_int : ∀ {g : X → ℝ}, Measurable g → Integrable g π →
          Integrable (fun x ↦ φ x * g x) π := fun {g} hgm hg_int ↦
        (hg_int.norm.const_mul 1).mono' (hφ_m.aestronglyMeasurable.mul hgm.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hφ_bd x) (abs_nonneg _))
      rw [Real.norm_eq_abs, show Lhs u - Lhs s =
          ∫ x, φ x * (carreDuChamp L (markovStepOp (P u) f) -
            carreDuChamp L (markovStepOp (P s) f)) x ∂π by
        dsimp [Lhs]; rw [← integral_sub (hmul_int hΓPu_m hΓPu_int) (hmul_int hΓPf_m hΓPf_int)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; ring]
      exact (abs_integral_mul_le_eLpNorm_one' hφ_bd (hΓPu_m.sub hΓPf_m)
        (hΓPu_int.sub hΓPf_int)).trans (by rw [one_mul])
    have hR_tend : Tendsto Rhs (𝓝[Ici 0] s) (𝓝 (Rhs s)) := by
      have hB : Tendsto (fun u ↦ (eLpNorm (markovStepOp (P u) (carreDuChamp L f) -
          markovStepOp (P s) (carreDuChamp L f)) 2 π).toReal) (𝓝[Ici 0] s) (𝓝 0) := by
        have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
          (h.tendsto_markovStepOp_nhdsWithin_Ici hs0 hΓf_m hΓf_2)
        rwa [ENNReal.toReal_zero] at ht
      have hI_tend : Tendsto (fun u ↦ ∫ x, φ x * markovStepOp (P u) (carreDuChamp L f) x ∂π)
          (𝓝[Ici 0] s) (𝓝 (∫ x, φ x * markovStepOp (P s) (carreDuChamp L f) x ∂π)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds hB (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.mono self_mem_nhdsWithin fun u (hu : 0 ≤ u) ↦ ?_))
        have hPu_m := h.measurable_markovStepOp' hu hΓf_m
        have hPu_2 := h.memLp_two_markovStepOp hu hΓf_m hΓf_2
        have hPu_int := hPu_2.integrable one_le_two
        have hPs_2 := h.memLp_two_markovStepOp hs0 hΓf_m hΓf_2
        have hmul_int : ∀ {g : X → ℝ}, Measurable g → Integrable g π →
            Integrable (fun x ↦ φ x * g x) π := fun {g} hgm hg_int ↦
          (hg_int.norm.const_mul 1).mono' (hφ_m.aestronglyMeasurable.mul hgm.aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hφ_bd x) (abs_nonneg _))
        rw [Real.norm_eq_abs, show (∫ x, φ x * markovStepOp (P u) (carreDuChamp L f) x ∂π) -
            (∫ x, φ x * markovStepOp (P s) (carreDuChamp L f) x ∂π) =
            ∫ x, φ x * (markovStepOp (P u) (carreDuChamp L f) -
              markovStepOp (P s) (carreDuChamp L f)) x ∂π by
          rw [← integral_sub (hmul_int hPu_m hPu_int) (hmul_int hPΓf_m hPΓf_int)]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); simp only [Pi.sub_apply]; ring]
        calc |∫ x, φ x * (markovStepOp (P u) (carreDuChamp L f) -
              markovStepOp (P s) (carreDuChamp L f)) x ∂π|
            ≤ 1 * (eLpNorm (markovStepOp (P u) (carreDuChamp L f) -
                markovStepOp (P s) (carreDuChamp L f)) 1 π).toReal :=
              abs_integral_mul_le_eLpNorm_one' hφ_bd (hPu_m.sub hPΓf_m) (hPu_int.sub hPΓf_int)
          _ ≤ (eLpNorm (markovStepOp (P u) (carreDuChamp L f) -
                markovStepOp (P s) (carreDuChamp L f)) 2 π).toReal := by
              rw [one_mul]
              exact ENNReal.toReal_mono (hPu_2.sub hPs_2).eLpNorm_lt_top.ne
                (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
      exact tendsto_const_nhds.mul hI_tend
    have hS_nhds : 𝓝[S] s ≤ 𝓝[Ici 0] s := nhdsWithin_mono s (fun _ hx ↦ hx.1)
    have : NeBot (𝓝[S] s) := mem_closure_iff_nhdsWithin_neBot.mp hs
    have hLR : Lhs s ≤ Rhs s := by
      refine le_of_tendsto_of_tendsto (hL_tend.mono_left hS_nhds) (hR_tend.mono_left hS_nhds) ?_
      filter_upwards [eventually_mem_nhdsWithin] with u (hu : u ∈ S)
      have hu0 : 0 ≤ u := hu.1
      have hψu_ne : subCommConst P L π A u ≠ ⊤ := (hu.2.trans_lt hc_lt).ne
      have hΓPu_m := h.measurable_carreDuChamp (h.step_mem hu0 hf)
      have hΓPu_int := h.integrable_carreDuChamp (h.step_mem hu0 hf)
      have hPuΓf_m := h.measurable_markovStepOp' hu0 hΓf_m
      have hPuΓf_int := h.integrable_markovStepOp' hu0 hΓf_m hΓf_int
      have hae_u : ∀ᵐ x ∂π, carreDuChamp L (markovStepOp (P u) f) x ≤
          c.toReal * markovStepOp (P u) (carreDuChamp L f) x := by
        filter_upwards [carreDuChamp_markovStepOp_le_subCommConst h hu0 hψu_ne hf,
          h.carreDuChamp_ae_nonneg (h.step_mem hu0 hf),
          h.ae_markovStepOp_integrable' hu0 hΓf_m hΓf_int,
          h.ae_kernel_of_ae hu0 (h.carreDuChamp_ae_nonneg hf)] with x hx hnn_u hx_int hx_nn
        have : IsMarkovKernel (P u) := h.isMarkovSemigroup.isMarkovKernel hu0
        have hlint_eq : ∫⁻ y, ENNReal.ofReal (carreDuChamp L f y) ∂(P u x) =
            ENNReal.ofReal (markovStepOp (P u) (carreDuChamp L f) x) := by
          rw [markovStepOp_apply, ofReal_integral_eq_lintegral_ofReal hx_int hx_nn]
        have hP_nn : 0 ≤ markovStepOp (P u) (carreDuChamp L f) x :=
          integral_nonneg_of_ae hx_nn
        have hle_c : ENNReal.ofReal (carreDuChamp L (markovStepOp (P u) f) x) ≤
            ENNReal.ofReal (c.toReal * markovStepOp (P u) (carreDuChamp L f) x) := by
          refine hx.trans ?_
          rw [hlint_eq, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc_lt.ne]
          exact mul_le_mul_of_nonneg_right hu.2 zero_le
        exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hP_nn)).mp hle_c
      have hL_int : Integrable (fun x ↦ φ x * carreDuChamp L (markovStepOp (P u) f) x) π :=
        (hΓPu_int.norm.const_mul 1).mono'
          (hφ_m.aestronglyMeasurable.mul hΓPu_m.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hφ_bd x) (abs_nonneg _))
      have hP_int : Integrable (fun x ↦ φ x * markovStepOp (P u) (carreDuChamp L f) x) π :=
        (hPuΓf_int.norm.const_mul 1).mono'
          (hφ_m.aestronglyMeasurable.mul hPuΓf_m.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hφ_bd x) (abs_nonneg _))
      have hR_int :
          Integrable (fun x ↦ φ x * (c.toReal * markovStepOp (P u) (carreDuChamp L f) x)) π := by
        simpa only [← mul_assoc, mul_comm (φ _) c.toReal] using hP_int.const_mul c.toReal
      refine (integral_mono_ae hL_int hR_int
        (hae_u.mono fun x hx ↦ mul_le_mul_of_nonneg_left hx (hφ_nn x))).trans_eq ?_
      dsimp only [Rhs]
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); ring
    refine hLR.trans_eq ?_
    dsimp only [Rhs]; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); ring
  filter_upwards [hae_pt, h.ae_markovStepOp_integrable' hs0 hΓf_m hΓf_int,
    h.ae_kernel_of_ae hs0 (h.carreDuChamp_ae_nonneg hf)] with x hx hx_int hx_nn
  have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs0
  have hlint_eq : ∫⁻ y, ENNReal.ofReal (carreDuChamp L f y) ∂(P s x) =
      ENNReal.ofReal (markovStepOp (P s) (carreDuChamp L f) x) := by
    rw [markovStepOp_apply, ofReal_integral_eq_lintegral_ofReal hx_int hx_nn]
  rw [hlint_eq, ← ENNReal.ofReal_toReal hc_lt.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal hx

/-- If $\int_{(0, t]} \psi(s)\,\mathrm{d}s < \infty$ for $t > 0$, then $\psi(t) < \infty$. -/
lemma IsGeneratorAlgebra.subCommConst_ne_top_of_lintegral_ne_top (h : IsGeneratorAlgebra P L π A)
    {t : ℝ} (ht : 0 < t)
    (hI : (∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s) ≠ ⊤) :
    subCommConst P L π A t ≠ ⊤ := by
  by_contra htop
  let ψ : ℝ → ℝ≥0∞ := subCommConst P L π A
  let C : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 ≤ s ∧ ψ s ≤ (n : ℝ≥0∞)}
  have hC_meas : ∀ n : ℕ, MeasurableSet (C n) := fun n ↦
    (h.isClosed_subCommConst_le (n : ℝ≥0∞)).measurableSet
  let E_top : Set ℝ := Ioo 0 t ∩ (⋂ n : ℕ, (C n)ᶜ)
  have hE_meas : MeasurableSet E_top :=
    measurableSet_Ioo.inter (MeasurableSet.iInter fun n ↦ (hC_meas n).compl)
  have hE_top : ∀ s ∈ E_top, ψ s = ⊤ := by
    intro s hs
    by_contra hne
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
    exact (mem_iInter.mp hs.2 n) ⟨hs.1.1.le, hn.le⟩
  have hsub_top : ∀ s ∈ Ioo 0 t, s ∈ E_top ∨ (t - s) ∈ E_top := by
    intro s hs
    by_cases hsE : s ∈ E_top
    · exact Or.inl hsE
    · right
      have hts_mem : t - s ∈ Ioo 0 t := ⟨sub_pos.mpr hs.2, sub_lt_self t hs.1⟩
      refine ⟨hts_mem, mem_iInter.mpr fun n hCn ↦ ?_⟩
      have hns_not : ¬ s ∈ ⋂ k : ℕ, (C k)ᶜ := fun hmem ↦ hsE ⟨hs, hmem⟩
      simp only [mem_iInter, mem_compl_iff, not_forall, not_not] at hns_not
      obtain ⟨m, hm⟩ := hns_not
      have hm_le : ψ s ≤ (m : ℝ≥0∞) := hm.2
      have hmul := (subCommConst_add_le_mul h hs.1.le hts_mem.1.le).trans
        (mul_le_mul' hm_le hCn.2)
      rw [add_sub_cancel, htop] at hmul
      have hlt_top : (m : ℝ≥0∞) * (n : ℝ≥0∞) < ⊤ :=
        ENNReal.mul_lt_top (ENNReal.natCast_lt_top m) (ENNReal.natCast_lt_top n)
      exact absurd hmul (not_le_of_gt hlt_top)
  have hrefl_mp : MeasurePreserving (fun s : ℝ ↦ t - s) volume volume :=
    volume.measurePreserving_sub_left t
  have hE_vol : volume E_top ≠ 0 := by
    intro h0
    have hpre_eq : volume ((fun s : ℝ ↦ t - s) ⁻¹' E_top) = 0 := by
      rw [hrefl_mp.measure_preimage hE_meas.nullMeasurableSet, h0]
    have hcov : Ioo 0 t ⊆ E_top ∪ (fun s : ℝ ↦ t - s) ⁻¹' E_top := fun s hs ↦ hsub_top s hs
    have hvol_le : volume (Ioo 0 t) ≤ 0 := by
      calc volume (Ioo 0 t)
          ≤ volume (E_top ∪ (fun s : ℝ ↦ t - s) ⁻¹' E_top) := measure_mono hcov
        _ ≤ volume E_top + volume ((fun s : ℝ ↦ t - s) ⁻¹' E_top) := measure_union_le _ _
        _ = 0 := by rw [h0, hpre_eq, add_zero]
    rw [Real.volume_Ioo, sub_zero, le_zero_iff, ENNReal.ofReal_eq_zero] at hvol_le
    linarith
  have hE_sub : E_top ⊆ Ioc 0 t := inter_subset_left.trans Ioo_subset_Ioc_self
  have htop_le : ⊤ ≤ ∫⁻ s in Set.Ioc (0 : ℝ) t, ψ s := by
    calc ⊤
        = ⊤ * volume E_top := (ENNReal.top_mul hE_vol).symm
      _ = ∫⁻ _ in E_top, (⊤ : ℝ≥0∞) := (setLIntegral_const E_top ⊤).symm
      _ = ∫⁻ s in E_top, ψ s := setLIntegral_congr_fun hE_meas (fun s hs ↦ (hE_top s hs).symm)
      _ ≤ ∫⁻ s in Set.Ioc (0 : ℝ) t, ψ s := lintegral_mono_set hE_sub
  exact hI (top_unique htop_le)

/-- If $\int_{(0, t]} \psi(s)\,\mathrm{d}s = 0$ for $t > 0$, then $\psi(t) = 0$. -/
lemma IsGeneratorAlgebra.subCommConst_eq_zero_of_lintegral_eq_zero (h : IsGeneratorAlgebra P L π A)
    {t : ℝ} (ht : 0 < t)
    (hI : (∫⁻ s in Set.Ioc (0 : ℝ) t, subCommConst P L π A s) = 0) :
    subCommConst P L π A t = 0 := by
  let ψ : ℝ → ℝ≥0∞ := subCommConst P L π A
  let C : ℕ → Set ℝ := fun n ↦ {s : ℝ | 0 ≤ s ∧ ψ s ≤ ((n : ℝ≥0∞) + 1)⁻¹}
  have hC_meas : ∀ n : ℕ, MeasurableSet (C n) := fun n ↦
    (h.isClosed_subCommConst_le ((n : ℝ≥0∞) + 1)⁻¹).measurableSet
  let F : ℕ → Set ℝ := fun n ↦ Ioo 0 t ∩ (C n)ᶜ
  have hF_meas : ∀ n : ℕ, MeasurableSet (F n) := fun n ↦
    measurableSet_Ioo.inter (hC_meas n).compl
  have hF_vol : ∀ n : ℕ, volume (F n) = 0 := by
    intro n
    have hinv_ne : ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr
        (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    have hle0 : ((n : ℝ≥0∞) + 1)⁻¹ * volume (F n) ≤ 0 := by
      calc ((n : ℝ≥0∞) + 1)⁻¹ * volume (F n)
          = ∫⁻ _ in F n, ((n : ℝ≥0∞) + 1)⁻¹ := (setLIntegral_const (F n) _).symm
        _ ≤ ∫⁻ s in F n, ψ s := by
            refine setLIntegral_mono' (hF_meas n) fun s hs ↦ ?_
            have hnot : ¬ (0 ≤ s ∧ ψ s ≤ ((n : ℝ≥0∞) + 1)⁻¹) := hs.2
            by_contra hlt; push Not at hlt
            exact hnot ⟨hs.1.1.le, hlt.le⟩
        _ ≤ ∫⁻ s in Set.Ioc (0 : ℝ) t, ψ s :=
            lintegral_mono_set (inter_subset_left.trans Ioo_subset_Ioc_self)
        _ = 0 := hI
    rcases mul_eq_zero.mp (le_zero_iff.mp hle0) with h0 | h0
    · exact absurd h0 hinv_ne
    · exact h0
  have hU_vol : volume (⋃ n : ℕ, F n) = 0 := measure_iUnion_null hF_vol
  have hex : ∃ s ∈ Ioo 0 t, s ∉ ⋃ n : ℕ, F n := by
    by_contra hnone; push Not at hnone
    have hsub : Ioo 0 t ⊆ ⋃ n : ℕ, F n := hnone
    have hvol0 : volume (Ioo 0 t) ≤ 0 := (measure_mono hsub).trans hU_vol.le
    rw [Real.volume_Ioo, sub_zero, le_zero_iff, ENNReal.ofReal_eq_zero] at hvol0
    linarith
  obtain ⟨s, hs, hs_not⟩ := hex
  have hψs : ψ s = 0 := by
    have hle_inv : ∀ n : ℕ, ψ s ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
      intro n
      have hnotF : s ∉ F n := fun hn ↦ hs_not (mem_iUnion.mpr ⟨n, hn⟩)
      by_contra hgt; push Not at hgt
      exact hnotF ⟨hs, fun hc ↦ (not_le_of_gt hgt) hc.2⟩
    have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) :=
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp
    exact le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall hle_inv))
  have hmul := subCommConst_add_le_mul h hs.1.le (sub_pos.mpr hs.2).le
  rw [add_sub_cancel, show subCommConst P L π A s = 0 from hψs, zero_mul] at hmul
  exact le_zero_iff.mp hmul

end SubCommConstRegularity

end DomainHelpers

end Papers.arxiv_2607_05345

end
