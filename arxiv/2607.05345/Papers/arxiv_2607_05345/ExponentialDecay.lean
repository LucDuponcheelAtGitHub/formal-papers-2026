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
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import Papers.arxiv_2607_05345.DivergenceAndInterpolation
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.ODE.Gronwall

/-!
# Integral Identity, Grönwall Variance Decay, and Exponential $\chi^2$ Decay

This module formalizes Section 3 (Lemma 1 and Eqs. (19)–(22)) of Francesco Pedrotti and Justin
Salez, *The local product condition implies cutoff* (`arXiv:2607.05345v2`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2607_05345.IsGeneratorAlgebra.intervalIntegrable_integral_carreDuChamp`,
  `Papers.arxiv_2607_05345.IsGeneratorAlgebra.integral_markovStepOp_sq_sub_sq_eq`,
  `Papers.arxiv_2607_05345.IsGeneratorAlgebra.variance_comp_sub_variance_markovStepOp_eq`:
  non-equilibrium semigroup variance-dissipation integral identity
  $\int (P_t(f^2) - (P_t f)^2)\,\mathrm{d}\mu = 2 \int_0^t \int \Gamma(P_{t-s} f)\,\mathrm{d}(\mu
  P_s)\,\mathrm{d}s$ for $\mu \ll \pi$ and $f \in \mathcal{A}$.
* `Papers.arxiv_2607_05345.IsGeneratorAlgebra.evariance_markovStepOp_le_of_mem`,
  `Papers.arxiv_2607_05345.IsGeneratorAlgebra.variance_markovStepOp_le_of_mem`:
  Grönwall exponential variance decay along $(P_t)_{t \ge 0}$ for observables $f \in \mathcal{A}$
  controlled by the integrated generalized Poincaré constant
  $\int_0^T \gamma(\mu P_s)\,\mathrm{d}s$.
* `Papers.arxiv_2607_05345.IsGeneratorAlgebra.dense_memLp_two_of_ac`,
  `Papers.arxiv_2607_05345.IsGeneratorAlgebra.evariance_markovStepOp_le`,
  `Papers.arxiv_2607_05345.IsGeneratorAlgebra.variance_markovStepOp_le`:
  density of the observable subalgebra $\mathcal{A}$ in $L^2(\nu)$ for any probability measure
  $\nu \ll \pi$ via truncation and Weierstrass polynomial approximation, and extension of
  exponential variance decay to all measurable $g \in L^2(\mu P_T)$.
* `Papers.arxiv_2607_05345.IsGeneratorAlgebra.chiSqDiv_comp_le_mul_exp_lintegral_poincareConst`,
  `Papers.arxiv_2607_05345.IsGeneratorAlgebra.toReal_chiSqDiv_comp_le_mul_exp`,
  `Papers.arxiv_2607_05345.IsGeneratorAlgebra.chiSqDiv_comp_le_mul_exp_localPoincareConst`:
  Lemma 1, proving exponential contraction of Pearson $\chi^2$-divergence
  $\chi^2(\nu P_t \Vert \mu P_t) \le \chi^2(\nu \Vert \mu)\,
  \exp(-2 \int_0^t \gamma(\mu P_s)\,\mathrm{d}s)$ and its local Poincaré constant corollary.

## Source correspondence

In `main.tex` (`arXiv:2607.05345v2`):
* Section 3, Proof of Lemma 1 (Eq. (19), lines 361–374):
  `IsGeneratorAlgebra.intervalIntegrable_integral_carreDuChamp`,
  `IsGeneratorAlgebra.integral_markovStepOp_sq_sub_sq_eq`,
  `IsGeneratorAlgebra.variance_comp_sub_variance_markovStepOp_eq`.
* Section 3, Proof of Lemma 1 (Eq. (20), lines 375–380):
  `IsGeneratorAlgebra.evariance_markovStepOp_le_of_mem`,
  `IsGeneratorAlgebra.variance_markovStepOp_le_of_mem`.
* Section 3, Proof of Lemma 1 (lines 381–382):
  `IsGeneratorAlgebra.dense_memLp_two_of_ac`,
  `IsGeneratorAlgebra.evariance_markovStepOp_le`,
  `IsGeneratorAlgebra.variance_markovStepOp_le`.
* Section 3, Lemma 1 (lines 350–354, 383–394):
  `IsGeneratorAlgebra.chiSqDiv_comp_le_mul_exp_lintegral_poincareConst`,
  `IsGeneratorAlgebra.toReal_chiSqDiv_comp_le_mul_exp`,
  `IsGeneratorAlgebra.chiSqDiv_comp_le_mul_exp_localPoincareConst`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2607_05345

variable {X : Type*} [MeasurableSpace X]
variable {P : ℝ → Kernel X X} {L : (X → ℝ) → X → ℝ} {π : Measure X} {A : Subalgebra ℝ (X → ℝ)}

/-! ### 1. Semigroup Calculus and Bounded-Density Integral Identity -/

private noncomputable def diffQuotRem (P : ℝ → Kernel X X) (L : (X → ℝ) → X → ℝ) (f : X → ℝ)
    (t : ℝ) (x : X) : ℝ :=
  t⁻¹ * (markovStepOp (P t) f x - f x) - L f x

private lemma tendsto_sub_nhdsWithin_Ioi (s : ℝ) :
    Tendsto (fun r : ℝ ↦ r - s) (𝓝[>] s) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((by simp : s - s = 0) ▸
      (continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ hr ↦ sub_pos.mpr hr)

private lemma ae_norm_le_eLpNorm_top_toReal {μ : Measure X} {u : X → ℝ} (hu : MemLp u ⊤ μ) :
    ∀ᵐ x ∂μ, ‖u x‖ ≤ (eLpNorm u ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := u) (μ := μ)] with x hx
  have h1 : ‖u x‖ₑ ≤ eLpNorm u ⊤ μ := by rwa [eLpNorm_exponent_top hu.aestronglyMeasurable]
  simpa only [toReal_eNorm] using ENNReal.toReal_mono hu.eLpNorm_lt_top.ne h1

private lemma memLp_two_of_ae_bound {ν : Measure X} [IsProbabilityMeasure ν] {u : X → ℝ}
    (hu : Measurable u) (C : ℝ) (h : ∀ᵐ x ∂ν, ‖u x‖ ≤ C) : MemLp u 2 ν :=
  (memLp_top_of_bound hu.aestronglyMeasurable C h).mono_exponent le_top

private lemma IsGeneratorAlgebra.step_sq_mem (h : IsGeneratorAlgebra P L π A) {t s : ℝ}
    (hs : s ≤ t) {f : X → ℝ} (hf : f ∈ A) : markovStepOp (P (t - s)) f ^ 2 ∈ A :=
  A.pow_mem (h.step_mem (sub_nonneg.mpr hs) hf) 2

private lemma IsGeneratorAlgebra.tendsto_eLpNorm_rev_step (h : IsGeneratorAlgebra P L π A)
    {t s₀ : ℝ} {l : Filter ℝ} (hl : Tendsto id l (𝓝 s₀)) (hlt : ∀ᶠ s in l, s ≤ t)
    (hs₀ : s₀ ≤ t) {g : X → ℝ} (hg_m : Measurable g) (hg_lp : MemLp g 2 π) :
    Tendsto (fun s ↦ eLpNorm (markovStepOp (P (t - s)) g - markovStepOp (P (t - s₀)) g) 2 π)
      l (𝓝 0) :=
  (h.tendsto_markovStepOp_nhdsWithin_Ici (sub_nonneg.mpr hs₀) hg_m hg_lp).comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_const_nhds.sub hl)
      (hlt.mono fun _ hs ↦ sub_nonneg.mpr hs))

private lemma IsGeneratorAlgebra.ae_integrable_kernel (h : IsGeneratorAlgebra P L π A) {s : ℝ}
    (hs : 0 ≤ s) {u : X → ℝ} (hu_m : Measurable u) (hu_int : Integrable u π) :
    ∀ᵐ x ∂π, Integrable u (P s x) := by
  have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs
  have hi : Integrable u ((P s) ∘ₘ π) := by rwa [(h.invariant hs).def]
  exact ((Measure.integrable_comp_iff hu_m.aestronglyMeasurable).mp hi).1

private lemma integrable_mul_of_bounded_nonneg {φ u : X → ℝ} {K : ℝ}
    (hφ_m : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_le : ∀ x, φ x ≤ K) (hu : Integrable u π) :
    Integrable (fun x ↦ φ x * u x) π :=
  (hu.norm.const_mul K).mono' (hφ_m.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn x), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hφ_le x) (abs_nonneg _))

private lemma tendsto_integral_mul_of_tendsto_eLpNorm_one {φ : X → ℝ} {K : ℝ}
    (hφ_m : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_le : ∀ x, φ x ≤ K) {ι : Type*}
    {l : Filter ι} {u : ι → X → ℝ} {v : X → ℝ} (hu : ∀ᶠ i in l, Integrable (u i) π)
    (hv : Integrable v π) (htend : Tendsto (fun i ↦ eLpNorm (u i - v) 1 π) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, φ x * u i x ∂π) l (𝓝 (∫ x, φ x * v x ∂π)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
  rw [ENNReal.toReal_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds (x := K).mul hc)
    (Eventually.of_forall fun _ ↦ dist_nonneg) (hu.mono fun i hui ↦ ?_)
  rw [Real.dist_eq, ← integral_sub (integrable_mul_of_bounded_nonneg hφ_m hφ_nn hφ_le hui)
    (integrable_mul_of_bounded_nonneg hφ_m hφ_nn hφ_le hv),
    show (fun x ↦ φ x * u i x - φ x * v x) = fun x ↦ φ x * (u i - v) x by ext x; simp [mul_sub],
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    (integrable_mul_of_bounded_nonneg hφ_m hφ_nn hφ_le (hui.sub hv)).norm
    ((hui.sub hv).norm.const_mul K) fun x ↦ ?_).trans_eq ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn x), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hφ_le x) (abs_nonneg _)
  · rw [integral_const_mul, eLpNorm_one_eq_lintegral_eNorm (hui.sub hv).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hui.sub hv).norm.aestronglyMeasurable]
    simp [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]

private lemma tendsto_eLpNorm_one_mul_of_tendsto_two {u v : ℝ → X → ℝ} {u₀ v₀ : X → ℝ}
    {l : Filter ℝ} (hu₂ : ∀ᶠ s in l, MemLp (u s) 2 π) (hu₀₂ : MemLp u₀ 2 π)
    (hv₂ : ∀ᶠ s in l, MemLp (v s) 2 π)
    (hu_tend : Tendsto (fun s ↦ eLpNorm (u s - u₀) 2 π) l (𝓝 0))
    (hv_tend : Tendsto (fun s ↦ eLpNorm (v s - v₀) 2 π) l (𝓝 0))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (hv_bdd : ∀ᶠ s in l, eLpNorm (v s) 2 π ≤ C) :
    Tendsto (fun s ↦ eLpNorm (u s * v s - u₀ * v₀) 1 π) l (𝓝 0) := by
  have ht1 : Tendsto (fun s ↦ eLpNorm (u s - u₀) 2 π * C) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hu_tend (Or.inr hC)
  have ht2 : Tendsto (fun s ↦ eLpNorm u₀ 2 π * eLpNorm (v s - v₀) 2 π) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hv_tend (Or.inr hu₀₂.eLpNorm_lt_top.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using ht1.add ht2) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hu₂, hv₂, hv_bdd] with s _ _ hvb
  rw [show u s * v s - u₀ * v₀ = (u s - u₀) • v s + u₀ • (v s - v₀) by
    ext x; simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul]; ring]
  exact (eLpNorm_add_le le_rfl).trans (add_le_add
    ((eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) zero_lt_one).trans
      (mul_le_mul_of_nonneg_left hvb zero_le))
    (eLpNorm_smul_le_mul_eLpNorm_of_pos (p := 2) (q := 2) zero_lt_one))

private noncomputable def boundedDensityVarianceAux (P : ℝ → Kernel X X) (π : Measure X)
    (t : ℝ) (f φ : X → ℝ) (s : ℝ) : ℝ :=
  ∫ x, φ x * markovStepOp (P s) ((markovStepOp (P (t - s)) f) ^ 2) x ∂π

private lemma IsGeneratorAlgebra.tendsto_eLpNorm_one_markovStepOp_sub
    (h : IsGeneratorAlgebra P L π A) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) {l : Filter ℝ}
    (hl : Tendsto (fun s : ℝ ↦ s) l (𝓝[Ici 0] s₀)) {U : ℝ → X → ℝ} {V₀ : X → ℝ}
    (hUA : ∀ᶠ s in l, U s ∈ A) (hV₀_m : Measurable V₀) (hV₀_lp : MemLp V₀ 2 π)
    (hU_tend : Tendsto (fun s ↦ eLpNorm (U s - V₀) 1 π) l (𝓝 0)) :
    Tendsto
      (fun s ↦ eLpNorm (markovStepOp (P s) (U s) - markovStepOp (P s₀) V₀) 1 π) l (𝓝 0) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [Function.comp_apply, add_zero] using
      hU_tend.add ((h.tendsto_markovStepOp_nhdsWithin_Ici hs₀ hV₀_m hV₀_lp).comp hl))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hUA, hl (self_mem_nhdsWithin)] with s hsA (hs0 : 0 ≤ s)
  have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs0
  have hae_eq : markovStepOp (P s) (U s) - markovStepOp (P s₀) V₀ =ᵐ[π]
      markovStepOp (P s) (U s - V₀) + (markovStepOp (P s) V₀ - markovStepOp (P s₀) V₀) := by
    filter_upwards [h.ae_integrable_kernel hs0 (h.measurable_of_mem hsA) (h.integrable hsA),
      h.ae_integrable_kernel hs0 hV₀_m (hV₀_lp.integrable one_le_two)] with x hx1 hx2
    dsimp only [Pi.sub_apply, Pi.add_apply]; rw [markovStepOp_sub (P s) hx1 hx2]; ring
  rw [eLpNorm_congr_ae hae_eq]
  exact (eLpNorm_add_le le_rfl).trans (add_le_add
    (h.eLpNorm_markovStepOp_one_le hs0 ((h.measurable_of_mem hsA).sub hV₀_m))
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two))

private lemma IsGeneratorAlgebra.continuousOn_boundedDensityVarianceAux
    (h : IsGeneratorAlgebra P L π A) {t : ℝ} {f : X → ℝ} (hf : f ∈ A)
    {φ : X → ℝ} {K : ℝ} (hφ_m : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_le : ∀ x, φ x ≤ K) :
    ContinuousOn (boundedDensityVarianceAux P π t f φ) (Icc 0 t) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  let C : ℝ≥0∞ := 2 * ENNReal.ofReal (eLpNorm f ⊤ π).toReal + 1
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  intro s₀ hs₀
  have hg₀A := h.step_mem (sub_nonneg.mpr hs₀.2) hf
  have h_eLp_g := h.tendsto_eLpNorm_rev_step (tendsto_id.mono_left nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin fun _ (hs : _ ∈ Icc 0 t) ↦ hs.2) hs₀.2
    (h.measurable_of_mem hf) (h.memLp_two hf)
  have h_sq_one : Tendsto (fun s ↦ eLpNorm ((markovStepOp (P (t - s)) f) ^ 2 -
      (markovStepOp (P (t - s₀)) f) ^ 2) 1 π) (𝓝[Icc 0 t] s₀) (𝓝 0) := by
    simp_rw [sq]
    exact tendsto_eLpNorm_one_mul_of_tendsto_two
      (Eventually.mono self_mem_nhdsWithin fun _ (hs : _ ∈ Icc 0 t) ↦
        h.memLp_two (h.step_mem (sub_nonneg.mpr hs.2) hf)) (h.memLp_two hg₀A)
      (Eventually.mono self_mem_nhdsWithin fun _ (hs : _ ∈ Icc 0 t) ↦
        h.memLp_two (h.step_mem (sub_nonneg.mpr hs.2) hf)) h_eLp_g h_eLp_g hC
      (Eventually.mono self_mem_nhdsWithin fun s (hs : s ∈ Icc 0 t) ↦
        (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans
          ((h.eLpNorm_markovStepOp_top_le (sub_nonneg.mpr hs.2) hf).trans
            (le_trans (ENNReal.ofReal_toReal (h.memLp_top hf).eLpNorm_lt_top.ne).ge
              (le_add_of_le_of_nonneg (le_mul_of_one_le_left zero_le one_le_two) zero_le))))
  exact tendsto_integral_mul_of_tendsto_eLpNorm_one hφ_m hφ_nn hφ_le
    (Eventually.mono self_mem_nhdsWithin fun s (hs : s ∈ Icc 0 t) ↦
      h.integrable (h.step_mem hs.1 (h.step_sq_mem hs.2 hf)))
    (h.integrable (h.step_mem hs₀.1 (A.pow_mem hg₀A 2)))
    (h.tendsto_eLpNorm_one_markovStepOp_sub hs₀.1
      (tendsto_id.mono_left (nhdsWithin_mono s₀ fun _ (hx : _ ∈ Icc 0 t) ↦ hx.1))
      (Eventually.mono self_mem_nhdsWithin fun _ (hs : _ ∈ Icc 0 t) ↦ h.step_sq_mem hs.2 hf)
      (h.measurable_of_mem (A.pow_mem hg₀A 2)) (h.memLp_two (A.pow_mem hg₀A 2)) h_sq_one)

private lemma IsGeneratorAlgebra.tendsto_eLpNorm_slope_markovStepOp_sq
    (h : IsGeneratorAlgebra P L π A) {t s : ℝ} (hs : s ∈ Ioo 0 t) {f : X → ℝ} (hf : f ∈ A) :
    Tendsto (fun r ↦ eLpNorm
      ((r - s)⁻¹ • (markovStepOp (P r) ((markovStepOp (P (t - r)) f) ^ 2) -
        markovStepOp (P s) ((markovStepOp (P (t - s)) f) ^ 2)) -
        (2 : ℝ) • markovStepOp (P s) (carreDuChamp L (markovStepOp (P (t - s)) f))) 1 π)
      (𝓝[>] s) (𝓝 0) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have hIoo : Ioo s t ∈ 𝓝[>] s := inter_mem_nhdsWithin (Ioi s) (Iio_mem_nhds hs.2)
  have h_dq_fixed : ∀ {w : X → ℝ}, w ∈ A → Tendsto (fun r ↦ eLpNorm
      ((r - s)⁻¹ • (markovStepOp (P r) w - markovStepOp (P s) w) - markovStepOp (P s) (L w))
      1 π) (𝓝[>] s) (𝓝 0) := fun {w} hw ↦ by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((h.tendsto_gen hw).comp (tendsto_sub_nhdsWithin_Ioi s))
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.mono self_mem_nhdsWithin fun r hr ↦ ?_)
    have hδ : 0 < r - s := sub_pos.mpr hr
    have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs.1.le
    have : IsMarkovKernel (P (r - s)) := h.isMarkovSemigroup.isMarkovKernel hδ.le
    have hadd := h.markovStepOp_add_ae hs.1.le hδ.le (h.measurable_of_mem hw) (h.integrable hw)
    rw [show s + (r - s) = r by ring] at hadd
    have hae_eq : (r - s)⁻¹ • (markovStepOp (P r) w - markovStepOp (P s) w) -
        markovStepOp (P s) (L w) =ᵐ[π] markovStepOp (P s) (diffQuotRem P L w (r - s)) := by
      filter_upwards [hadd,
        h.ae_integrable_kernel hs.1.le (h.measurable_of_mem (h.step_mem hδ.le hw))
          (h.integrable (h.step_mem hδ.le hw)),
        h.ae_integrable_kernel hs.1.le (h.measurable_of_mem hw) (h.integrable hw),
        h.ae_integrable_kernel hs.1.le (h.measurable_gen hw) (h.integrable_gen hw)]
        with x hxa hx1 hx2 hx3
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hxa, show diffQuotRem P L w (r - s) =
        (r - s)⁻¹ • (markovStepOp (P (r - s)) w - w) - L w from rfl,
        markovStepOp_sub (P s) ((hx1.sub hx2).smul _) hx3,
        markovStepOp_smul (P s), markovStepOp_sub (P s) hx1 hx2]
    rw [eLpNorm_congr_ae hae_eq]
    exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans (h.eLpNorm_markovStepOp_two_le
      hs.1.le ((measurable_const.mul (((h.measurable_of_mem hw).stronglyMeasurable.integral_kernel
        |>.measurable).sub (h.measurable_of_mem hw))).sub (h.measurable_gen hw)))
  have h_dq_rev : Tendsto (fun r ↦ eLpNorm
      ((r - s)⁻¹ • (markovStepOp (P (t - r)) f - markovStepOp (P (t - s)) f) -
        (-L (markovStepOp (P (t - s)) f))) 2 π) (𝓝[>] s) (𝓝 0) := by
    have ht2 := h.tendsto_eLpNorm_rev_step (tendsto_id.mono_left nhdsWithin_le_nhds)
      (Eventually.mono hIoo fun _ hr ↦ hr.2.le) hs.2.le (h.measurable_gen hf) (h.memLp_gen hf)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [add_zero] using
        ((h.tendsto_gen hf).comp (tendsto_sub_nhdsWithin_Ioi s)).add ht2)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.mono hIoo fun r hr ↦ ?_)
    have hδ : 0 < r - s := sub_pos.mpr hr.1; have htr : 0 < t - r := sub_pos.mpr hr.2
    have : IsMarkovKernel (P (t - r)) := h.isMarkovSemigroup.isMarkovKernel htr.le
    have : IsMarkovKernel (P (r - s)) := h.isMarkovSemigroup.isMarkovKernel hδ.le
    have hadd := h.markovStepOp_add_ae htr.le hδ.le (h.measurable_of_mem hf) (h.integrable hf)
    rw [show (t - r) + (r - s) = t - s by ring] at hadd
    have hae_eq : (r - s)⁻¹ • (markovStepOp (P (t - r)) f - markovStepOp (P (t - s)) f) -
        (-L (markovStepOp (P (t - s)) f)) =ᵐ[π]
          -markovStepOp (P (t - r)) (diffQuotRem P L f (r - s)) -
            (markovStepOp (P (t - r)) (L f) - markovStepOp (P (t - s)) (L f)) := by
      filter_upwards [hadd,
        h.ae_integrable_kernel htr.le (h.measurable_of_mem (h.step_mem hδ.le hf))
          (h.integrable (h.step_mem hδ.le hf)),
        h.ae_integrable_kernel htr.le (h.measurable_of_mem hf) (h.integrable hf),
        h.ae_integrable_kernel htr.le (h.measurable_gen hf) (h.integrable_gen hf),
        h.gen_markovStepOp_ae (sub_pos.mpr hs.2).le hf] with x hxa hx1 hx2 hx3 hcx
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      rw [hxa, hcx, show diffQuotRem P L f (r - s) =
        (r - s)⁻¹ • (markovStepOp (P (r - s)) f - f) - L f from rfl,
        markovStepOp_sub (P (t - r)) ((hx1.sub hx2).smul _) hx3,
        markovStepOp_smul (P (t - r)), markovStepOp_sub (P (t - r)) hx1 hx2]; ring
    rw [eLpNorm_congr_ae hae_eq]
    refine (eLpNorm_sub_le one_le_two).trans (add_le_add ?_ le_rfl)
    rw [eLpNorm_neg]; exact h.eLpNorm_markovStepOp_two_le htr.le ((measurable_const.mul
      (((h.measurable_of_mem hf).stronglyMeasurable.integral_kernel.measurable).sub
        (h.measurable_of_mem hf))).sub (h.measurable_gen hf))
  have h_term1 := h_dq_fixed (h.step_sq_mem hs.2.le hf)
  have h_rev := h.tendsto_eLpNorm_rev_step (tendsto_id.mono_left nhdsWithin_le_nhds)
    (Eventually.mono hIoo fun _ hr ↦ hr.2.le) hs.2.le (h.measurable_of_mem hf) (h.memLp_two hf)
  let C : ℝ≥0∞ := 2 * ENNReal.ofReal (eLpNorm f ⊤ π).toReal + 1
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  have hM_step : ∀ {r : ℝ}, 0 ≤ r →
      eLpNorm (markovStepOp (P r) f) 2 π ≤ ENNReal.ofReal (eLpNorm f ⊤ π).toReal :=
    fun hr ↦ (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans
      ((h.eLpNorm_markovStepOp_top_le hr hf).trans
        (ENNReal.ofReal_toReal (h.memLp_top hf).eLpNorm_lt_top.ne).ge)
  have hh₀A := h.step_mem (sub_pos.mpr hs.2).le hf
  generalize hh₀_def : markovStepOp (P (t - s)) f = h₀ at hh₀A h_term1 h_dq_rev h_rev ⊢
  let u : ℝ → X → ℝ := fun r ↦ markovStepOp (P (t - r)) f
  have h_sum_g : Tendsto (fun r ↦ eLpNorm ((u r + h₀) - (2 : ℝ) • h₀) 2 π) (𝓝[>] s) (𝓝 0) := by
    simpa only [show ∀ r, (u r + h₀) - (2 : ℝ) • h₀ = u r - h₀ from fun r ↦ by
      ext x; simp [smul_eq_mul]; ring] using h_rev
  have h_sq_quot : Tendsto
      (fun r ↦ eLpNorm ((r - s)⁻¹ • (u r ^ 2 - h₀ ^ 2) - (-2 : ℝ) • (h₀ * L h₀)) 1 π)
      (𝓝[>] s) (𝓝 0) := by
    rw [show (fun r ↦ eLpNorm ((r - s)⁻¹ • (u r ^ 2 - h₀ ^ 2) - (-2 : ℝ) • (h₀ * L h₀)) 1 π) =
        fun r ↦ eLpNorm (((r - s)⁻¹ • (u r - h₀)) * (u r + h₀) - (-L h₀) * ((2 : ℝ) • h₀)) 1 π by
      ext r; congr 1; ext x; simp [smul_eq_mul]; ring]
    exact tendsto_eLpNorm_one_mul_of_tendsto_two
      (Eventually.mono hIoo fun r hr ↦ ((h.memLp_two (h.step_mem (sub_pos.mpr hr.2).le hf)).sub
        (h.memLp_two hh₀A)).const_mul (r - s)⁻¹) (h.memLp_gen hh₀A).neg
      (Eventually.mono hIoo fun r hr ↦
        (h.memLp_two (h.step_mem (sub_pos.mpr hr.2).le hf)).add (h.memLp_two hh₀A))
      h_dq_rev h_sum_g hC (Eventually.mono hIoo fun r hr ↦ (eLpNorm_add_le one_le_two).trans
        ((add_le_add (hM_step (sub_pos.mpr hr.2).le)
          (hh₀_def ▸ hM_step (sub_pos.mpr hs.2).le)).trans
          (by rw [← two_mul]; exact le_add_of_le_of_nonneg le_rfl zero_le)))
  generalize hV₀_def : (-2 : ℝ) • (h₀ * L h₀) = V₀ at h_sq_quot
  have hV₀_lp : MemLp V₀ 2 π :=
    hV₀_def ▸ (((h.memLp_top hh₀A).fun_mul (h.memLp_gen hh₀A)).const_smul (-2 : ℝ))
  have hV₀_m : Measurable V₀ :=
    hV₀_def ▸ (((h.measurable_of_mem hh₀A).mul (h.measurable_gen hh₀A)).const_smul (-2 : ℝ))
  have h_term2 := h.tendsto_eLpNorm_one_markovStepOp_sub hs.1.le
    (tendsto_id.mono_left (nhdsWithin_mono s (Ioi_subset_Ici hs.1.le)))
    (Eventually.mono hIoo fun r (hr : r ∈ Ioo s t) ↦
      Subalgebra.smul_mem A
        (Subalgebra.sub_mem A (h.step_sq_mem hr.2.le hf) (A.pow_mem hh₀A 2)) (r - s)⁻¹)
    hV₀_m hV₀_lp h_sq_quot
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using h_term1.add h_term2)
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.mono hIoo fun r hr ↦ ?_)
  have hr0 : 0 ≤ r := (hs.1.trans hr.1).le
  have : IsMarkovKernel (P r) := h.isMarkovSemigroup.isMarkovKernel hr0
  have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs.1.le
  have hae_eq : (r - s)⁻¹ • (markovStepOp (P r) (u r ^ 2) - markovStepOp (P s) (h₀ ^ 2)) -
      (2 : ℝ) • markovStepOp (P s) (carreDuChamp L h₀) =ᵐ[π]
        ((r - s)⁻¹ • (markovStepOp (P r) (h₀ ^ 2) - markovStepOp (P s) (h₀ ^ 2)) -
          markovStepOp (P s) (L (h₀ ^ 2))) +
        (markovStepOp (P r) ((r - s)⁻¹ • (u r ^ 2 - h₀ ^ 2)) - markovStepOp (P s) V₀) := by
    filter_upwards [h.ae_integrable_kernel hr0 (h.measurable_of_mem (h.step_sq_mem hr.2.le hf))
        (h.integrable (h.step_sq_mem hr.2.le hf)),
      h.ae_integrable_kernel hr0 (h.measurable_of_mem (A.pow_mem hh₀A 2))
        (h.integrable (A.pow_mem hh₀A 2)),
      h.ae_integrable_kernel hs.1.le (h.measurable_gen (A.pow_mem hh₀A 2))
        (h.integrable_gen (A.pow_mem hh₀A 2)),
      h.ae_integrable_kernel hs.1.le hV₀_m (hV₀_lp.integrable one_le_two)] with x hx1 hx2 hx3 hx4
    have hΓ_eq : L (h₀ ^ 2) + V₀ = (2 : ℝ) • carreDuChamp L h₀ := by
      ext y; rw [← hV₀_def]; simp [smul_eq_mul, carreDuChamp_apply]; ring
    dsimp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul,
      markovStepOp_smul (P r), markovStepOp_sub (P r) hx1 hx2]
    have hsum : markovStepOp (P s) (L (h₀ ^ 2)) x + markovStepOp (P s) V₀ x =
        (2 : ℝ) * markovStepOp (P s) (carreDuChamp L h₀) x := by
      rw [← markovStepOp_add (P s) hx3 hx4, hΓ_eq, markovStepOp_smul (P s)]
    linarith only [hsum]
  rw [eLpNorm_congr_ae hae_eq]; exact eLpNorm_add_le le_rfl

private lemma IsGeneratorAlgebra.hasDerivWithinAt_boundedDensityVarianceAux
    (h : IsGeneratorAlgebra P L π A) {t : ℝ} {f : X → ℝ} (hf : f ∈ A)
    {φ : X → ℝ} {K : ℝ} (hφ_m : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x)
    (hφ_le : ∀ x, φ x ≤ K) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    HasDerivWithinAt (boundedDensityVarianceAux P π t f φ)
      (2 * ∫ x, φ x * markovStepOp (P s) (carreDuChamp L (markovStepOp (P (t - s)) f)) x ∂π)
      (Ioi s) s := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have hIoo : Ioo s t ∈ 𝓝[>] s := inter_mem_nhdsWithin (Ioi s) (Iio_mem_nhds hs.2)
  let u : ℝ → X → ℝ := fun r ↦ markovStepOp (P (t - r)) f
  have hh₀A : u s ∈ A := h.step_mem (sub_pos.mpr hs.2).le hf
  let Ψ : X → ℝ := (2 : ℝ) • markovStepOp (P s) (carreDuChamp L (u s))
  have h_goal_eq : 2 * ∫ x, φ x * markovStepOp (P s) (carreDuChamp L (u s)) x ∂π =
      ∫ x, φ x * Ψ x ∂π := by rw [← integral_const_mul]; congr 1 with x; dsimp [Ψ]; ring
  rw [hasDerivWithinAt_iff_tendsto_slope,
    sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr (lt_irrefl s)), h_goal_eq]
  have h_slope_eq : ∀ᶠ r in 𝓝[>] s, slope (boundedDensityVarianceAux P π t f φ) s r =
      ∫ x, φ x * ((r - s)⁻¹ • (markovStepOp (P r) (u r ^ 2) -
        markovStepOp (P s) (u s ^ 2))) x ∂π := by
    filter_upwards [hIoo] with r (hr : r ∈ Ioo s t)
    rw [slope_def_field, div_eq_inv_mul, boundedDensityVarianceAux, boundedDensityVarianceAux,
      ← integral_sub
        (integrable_mul_of_bounded_nonneg hφ_m hφ_nn hφ_le
          (h.integrable (h.step_mem (hs.1.trans hr.1).le (h.step_sq_mem hr.2.le hf))))
        (integrable_mul_of_bounded_nonneg hφ_m hφ_nn hφ_le
          (h.integrable (h.step_mem hs.1.le (A.pow_mem hh₀A 2)))),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change (r - s)⁻¹ * (φ x * markovStepOp (P r) (u r ^ 2) x -
        φ x * markovStepOp (P s) (u s ^ 2) x) =
      φ x * ((r - s)⁻¹ * (markovStepOp (P r) (u r ^ 2) x - markovStepOp (P s) (u s ^ 2) x))
    ring
  exact Tendsto.congr' (h_slope_eq.mono fun _ hq ↦ hq.symm)
    (tendsto_integral_mul_of_tendsto_eLpNorm_one hφ_m hφ_nn hφ_le
      (Eventually.mono hIoo fun r hr ↦ Integrable.smul (r - s)⁻¹ (Integrable.sub
        (h.integrable (h.step_mem (hs.1.trans hr.1).le (h.step_sq_mem hr.2.le hf)))
        (h.integrable (h.step_mem hs.1.le (A.pow_mem hh₀A 2)))))
      (Integrable.smul (2 : ℝ) ((h.memLp_two_markovStepOp hs.1.le
        (h.measurable_carreDuChamp hh₀A) (h.memLp_two_carreDuChamp hh₀A)).integrable one_le_two))
      (h.tendsto_eLpNorm_slope_markovStepOp_sq hs hf))

private lemma IsGeneratorAlgebra.withDensity_ofReal_comp_le_smul
    (h : IsGeneratorAlgebra P L π A) {s : ℝ} (hs : 0 ≤ s) {φ : X → ℝ} {K : ℝ}
    (hφ_le : ∀ x, φ x ≤ K) :
    (P s) ∘ₘ (π.withDensity (fun x ↦ ENNReal.ofReal (φ x))) ≤ (ENNReal.ofReal K) • π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs
  have hμ_le : π.withDensity (fun x ↦ ENNReal.ofReal (φ x)) ≤ (ENNReal.ofReal K) • π :=
    (withDensity_mono (Eventually.of_forall fun x ↦ ENNReal.ofReal_le_ofReal (hφ_le x))).trans_eq
      (withDensity_const (ENNReal.ofReal K))
  have : IsFiniteMeasure ((ENNReal.ofReal K) • π) := ⟨by simp⟩
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  calc ((P s) ∘ₘ (π.withDensity fun x ↦ ENNReal.ofReal (φ x))) E
      = ∫⁻ a, P s a E ∂π.withDensity (fun x ↦ ENNReal.ofReal (φ x)) :=
        Measure.bind_apply hE (P s).aemeasurable
    _ ≤ ∫⁻ a, P s a E ∂((ENNReal.ofReal K) • π) := lintegral_mono' hμ_le le_rfl
    _ = ENNReal.ofReal K * ((P s) ∘ₘ π) E := by
        rw [lintegral_smul_measure, smul_eq_mul, Measure.bind_apply hE (P s).aemeasurable]
    _ = ((ENNReal.ofReal K) • π) E := by rw [(h.invariant hs).def, smul_apply, smul_eq_mul]

private lemma IsGeneratorAlgebra.boundedDensity_integral_identity
    (h : IsGeneratorAlgebra P L π A) {t : ℝ} (ht : 0 ≤ t) {f : X → ℝ} (hf : f ∈ A)
    {φ : X → ℝ} {K : ℝ} (hφ_m : Measurable φ) (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_le : ∀ x, φ x ≤ K) :
    ∫ x, φ x * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂π =
      2 * ∫ s in (0 : ℝ)..t,
        ∫ x, φ x * markovStepOp (P s) (carreDuChamp L (markovStepOp (P (t - s)) f)) x ∂π := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have hcont := h.continuousOn_boundedDensityVarianceAux (t := t) hf hφ_m hφ_nn hφ_le
  have hderiv : ∀ s ∈ Ioo 0 t, HasDerivWithinAt (boundedDensityVarianceAux P π t f φ)
      (2 * ∫ x, φ x * markovStepOp (P s) (carreDuChamp L (markovStepOp (P (t - s)) f)) x ∂π)
      (Ioi s) s := fun s hs ↦
    h.hasDerivWithinAt_boundedDensityVarianceAux hf hφ_m hφ_nn hφ_le hs
  have hint : IntervalIntegrable (fun s ↦
      2 * ∫ x, φ x * markovStepOp (P s) (carreDuChamp L (markovStepOp (P (t - s)) f)) x ∂π)
      volume 0 t :=
    ⟨intervalIntegral.integrableOn_deriv_right_of_nonneg hcont hderiv (fun s hs ↦
      mul_nonneg (by norm_num) (integral_nonneg_of_ae (by
        filter_upwards [h.ae_kernel_of_ae hs.1.le
          (h.carreDuChamp_ae_nonneg (h.step_mem (sub_pos.mpr hs.2).le hf))] with x hx
        exact mul_nonneg (hφ_nn x) (integral_nonneg_of_ae hx)))),
      by rw [Ioc_eq_empty_of_le ht]; exact integrableOn_empty⟩
  have hdiff : boundedDensityVarianceAux P π t f φ t - boundedDensityVarianceAux P π t f φ 0 =
      ∫ x, φ x * (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂π := by
    dsimp only [boundedDensityVarianceAux]
    rw [sub_self, sub_zero, h.markovStepOp_zero_time (h.measurable_of_mem hf),
      h.markovStepOp_zero_time (h.measurable_of_mem (A.pow_mem (h.step_mem ht hf) 2)),
      ← integral_sub
        (integrable_mul_of_bounded_nonneg hφ_m hφ_nn hφ_le
          (h.integrable (h.step_mem ht (A.pow_mem hf 2))))
        (integrable_mul_of_bounded_nonneg hφ_m hφ_nn hφ_le
          (h.integrable (A.pow_mem (h.step_mem ht hf) 2)))]
    congr 1 with x; simp [mul_sub]
  rw [← hdiff, ← intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hcont hderiv hint,
    ← intervalIntegral.integral_const_mul]

/-! ### 2. Extension of the Integral Identity to General $\mu \ll \pi$ -/

private noncomputable def rnDerivTrunc (μ π : Measure X) (n : ℕ) (x : X) : ℝ :=
  (min (μ.rnDeriv π x) (ENNReal.ofReal (n : ℝ))).toReal

private lemma measurable_rnDerivTrunc (μ π : Measure X) (n : ℕ) :
    Measurable (rnDerivTrunc μ π n) :=
  ((μ.measurable_rnDeriv π).min measurable_const).ennreal_toReal

private lemma rnDerivTrunc_le_nat (μ π : Measure X) (n : ℕ) (x : X) :
    rnDerivTrunc μ π n x ≤ (n : ℝ) := by
  have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (min_le_right (μ.rnDeriv π x) (ENNReal.ofReal n))
  rwa [ENNReal.toReal_ofReal (Nat.cast_nonneg n)] at h1

private lemma iSup_ofReal_rnDerivTrunc_mul (μ π : Measure X) (x : X) (c : ℝ≥0∞) :
    (⨆ n : ℕ, ENNReal.ofReal (rnDerivTrunc μ π n x) * c) = μ.rnDeriv π x * c := by
  simp_rw [rnDerivTrunc,
    ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne]
  refine le_antisymm (iSup_le fun n ↦ mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le) ?_
  by_cases hc0 : c = 0
  · simp [hc0]
  by_cases htop : μ.rnDeriv π x = ⊤
  · rw [htop, ENNReal.top_mul hc0]
    by_cases hctop : c = ⊤
    · refine le_iSup_of_le 1 ?_; simp [hctop]
    · have ht_nat : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (n : ℝ)) atTop (𝓝 ⊤) := by
        simp_rw [ENNReal.ofReal_natCast]; exact ENNReal.tendsto_nat_nhds_top
      have hm := ENNReal.Tendsto.mul_const ht_nat (Or.inr hctop); rw [ENNReal.top_mul hc0] at hm
      exact (top_unique (le_of_tendsto' hm fun n ↦
        (by rw [min_eq_right le_top] : ENNReal.ofReal (n : ℝ) * c ≤
          min ⊤ (ENNReal.ofReal (n : ℝ)) * c).trans
          (le_iSup (fun m : ℕ ↦ min ⊤ (ENNReal.ofReal (m : ℝ)) * c) n))).ge
  · exact le_iSup_of_le (Nat.ceil (μ.rnDeriv π x).toReal) (by
      rw [min_eq_left ((ENNReal.ofReal_toReal htop).symm.trans_le
        (ENNReal.ofReal_le_ofReal (Nat.le_ceil _)))])

private lemma tendsto_integral_rnDerivTrunc_mul {μ π : Measure X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure π] (hμπ : μ ≪ π) {D : X → ℝ} (hD_m : Measurable D)
    (hD_top : MemLp D ⊤ π) :
    Tendsto (fun n : ℕ ↦ ∫ x, rnDerivTrunc μ π n x * D x ∂π) atTop (𝓝 (∫ x, D x ∂μ)) := by
  rw [show ∫ x, D x ∂μ = ∫ x, (μ.rnDeriv π x).toReal * D x ∂π by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ π hμπ]
    exact integral_withDensity_eq_integral_toReal_smul (μ.measurable_rnDeriv π)
      (Measure.rnDeriv_lt_top μ π) D]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ (μ.rnDeriv π x).toReal *
      (eLpNorm D ⊤ π).toReal)
    (fun n ↦ ((measurable_rnDerivTrunc μ π n).mul hD_m).aestronglyMeasurable)
    (Measure.integrable_toReal_rnDeriv.mul_const _) (fun n ↦ ?_) ?_
  · filter_upwards [Measure.rnDeriv_lt_top μ π,
      ae_norm_le_eLpNorm_top_toReal hD_top] with x hlt hx
    dsimp only [rnDerivTrunc]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← Real.norm_eq_abs]
    exact mul_le_mul (ENNReal.toReal_mono hlt.ne (min_le_left _ _)) hx
      (norm_nonneg _) ENNReal.toReal_nonneg
  · filter_upwards [Measure.rnDeriv_lt_top μ π] with x hlt
    refine (tendsto_atTop_of_eventually_const
      (i₀ := Nat.ceil (μ.rnDeriv π x).toReal) fun n hn ↦ ?_).mul_const (D x)
    dsimp [rnDerivTrunc]
    rw [min_eq_left ((ENNReal.ofReal_toReal hlt.ne).symm.trans_le
      (ENNReal.ofReal_le_ofReal ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))))]

private lemma IsGeneratorAlgebra.lintegral_carreDuChamp_comp_eq_iSup
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμπ : μ ≪ π) {f : X → ℝ} (hf : f ∈ A) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫⁻ x, ENNReal.ofReal (carreDuChamp L (markovStepOp (P (t - s)) f) x) ∂((P s) ∘ₘ μ)) =
      ⨆ n : ℕ, ENNReal.ofReal (∫ x, rnDerivTrunc μ π n x *
        markovStepOp (P s) (carreDuChamp L (markovStepOp (P (t - s)) f)) x ∂π) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P s) := h.isMarkovSemigroup.isMarkovKernel hs
  let Γ_s : X → ℝ := carreDuChamp L (markovStepOp (P (t - s)) f)
  have hΓA := h.step_mem (sub_nonneg.mpr hst) hf
  have hΓ_m := h.measurable_carreDuChamp hΓA
  let F_s : X → ℝ≥0∞ := fun x ↦ ∫⁻ y, ENNReal.ofReal (Γ_s y) ∂(P s x)
  have hFs_m : Measurable F_s := (show Measurable fun p : X × X ↦ ENNReal.ofReal (Γ_s p.2) from
    hΓ_m.ennreal_ofReal.comp measurable_snd).lintegral_kernel_prod_right
  have hrn : ∫⁻ x, F_s x ∂μ = ∫⁻ x, μ.rnDeriv π x * F_s x ∂π := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ π hμπ]
    exact lintegral_withDensity_eq_lintegral_mul _ (μ.measurable_rnDeriv π) hFs_m
  have hterm_eq : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (rnDerivTrunc μ π n x) * F_s x ∂π =
      ENNReal.ofReal (∫ x, rnDerivTrunc μ π n x * markovStepOp (P s) Γ_s x ∂π) := fun n ↦ by
    let μ_n : Measure X := π.withDensity (fun x ↦ ENNReal.ofReal (rnDerivTrunc μ π n x))
    have hcomp_le : (P s) ∘ₘ μ_n ≤ (ENNReal.ofReal (n : ℝ)) • π :=
      h.withDensity_ofReal_comp_le_smul hs (rnDerivTrunc_le_nat μ π n)
    have hΓ_comp_nn : 0 ≤ᵐ[(P s) ∘ₘ μ_n] Γ_s :=
      (Measure.AbsolutelyContinuous.mk fun E _ hπE ↦
        nonpos_iff_eq_zero.mp ((hcomp_le E).trans (by simp [hπE]))).ae_le
        (h.carreDuChamp_ae_nonneg hΓA)
    have hΓ_comp_int : Integrable Γ_s ((P s) ∘ₘ μ_n) :=
      ((h.integrable_carreDuChamp hΓA).smul_measure ENNReal.ofReal_ne_top).mono_measure hcomp_le
    have hint_eq : ∫ x, rnDerivTrunc μ π n x * markovStepOp (P s) Γ_s x ∂π =
        ∫ x, Γ_s x ∂((P s) ∘ₘ μ_n) := by
      rw [integral_comp_eq_integral_markovStepOp (P s) _ hΓ_comp_int,
        integral_withDensity_eq_integral_toReal_smul
          (measurable_rnDerivTrunc μ π n).ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (markovStepOp (P s) Γ_s)]
      congr 1 with x
      simp only [smul_eq_mul,
        ENNReal.toReal_ofReal (r := rnDerivTrunc μ π n x) ENNReal.toReal_nonneg]
    rw [hint_eq, ofReal_integral_eq_lintegral_ofReal hΓ_comp_int hΓ_comp_nn,
      Measure.lintegral_bind (P s).aemeasurable hΓ_m.ennreal_ofReal.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _
        (measurable_rnDerivTrunc μ π n).ennreal_ofReal hFs_m]
    simp only [Pi.mul_apply]
  rw [Measure.lintegral_bind (P s).aemeasurable hΓ_m.ennreal_ofReal.aemeasurable, hrn,
    ← lintegral_congr fun x ↦ iSup_ofReal_rnDerivTrunc_mul μ π x (F_s x)]
  exact (lintegral_iSup'
    (fun n ↦ ((measurable_rnDerivTrunc μ π n).ennreal_ofReal.mul hFs_m).aemeasurable)
    (Eventually.of_forall fun x m n hmn ↦ mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (ENNReal.toReal_mono
        ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
        (min_le_min_left _ (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hmn))))) zero_le)).trans
    (by simp_rw [Pi.mul_apply, hterm_eq]; rfl)

private lemma IsGeneratorAlgebra.memLp_two_of_mem_of_ac
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμπ : μ ≪ π) {f : X → ℝ} (hf : f ∈ A) : MemLp f 2 μ :=
  memLp_two_of_ae_bound (h.measurable_of_mem hf) (eLpNorm f ⊤ π).toReal
    (hμπ (ae_norm_le_eLpNorm_top_toReal (h.memLp_top hf)))

private lemma IsGeneratorAlgebra.zero_comp_eq
    (h : IsGeneratorAlgebra P L π A) (μ : Measure X) : (P 0) ∘ₘ μ = μ :=
  Measure.ext fun E hE ↦ by
    rw [Measure.bind_apply hE (P 0).aemeasurable]
    simp [h.isMarkovSemigroup.zero_eq_id, Kernel.id_apply, Measure.dirac_apply' _ hE,
      lintegral_indicator_one hE]

private lemma IsGeneratorAlgebra.integral_identity_and_integrable
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμπ : μ ≪ π) {f : X → ℝ} (hf : f ∈ A) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
        (fun s ↦ ∫ x, carreDuChamp L (markovStepOp (P (t - s)) f) x ∂((P s) ∘ₘ μ))
        MeasureTheory.volume 0 t ∧
      (∫ x, (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂μ =
        2 * ∫ s in (0 : ℝ)..t,
          ∫ x, carreDuChamp L (markovStepOp (P (t - s)) f) x ∂((P s) ∘ₘ μ)) ∧
      (∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
        (∫⁻ x, ENNReal.ofReal (carreDuChamp L (markovStepOp (P (t - s)) f) x) ∂((P s) ∘ₘ μ)) =
          ENNReal.ofReal
            (∫ x, carreDuChamp L (markovStepOp (P (t - s)) f) x ∂((P s) ∘ₘ μ))) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht
  let D : X → ℝ := fun x ↦ markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2
  have hDA : D ∈ A := A.sub_mem (h.step_mem ht (A.pow_mem hf 2)) (A.pow_mem (h.step_mem ht hf) 2)
  have hD_nn : 0 ≤ᵐ[π] D := by
    filter_upwards [h.ae_integrable_kernel ht (h.measurable_of_mem hf) (h.integrable hf),
      h.ae_integrable_kernel ht (h.measurable_of_mem (A.pow_mem hf 2))
        (h.integrable (A.pow_mem hf 2))] with x hx1 hx2
    exact sub_nonneg.mpr (sq_markovStepOp_le (P t) hx1 hx2)
  let Γ_t : ℝ → X → ℝ := fun s ↦ carreDuChamp L (markovStepOp (P (t - s)) f)
  let g_n : ℕ → ℝ → ℝ := fun n s ↦ ∫ x, rnDerivTrunc μ π n x * markovStepOp (P s) (Γ_t s) x ∂π
  let g_inf : ℝ → ℝ := fun s ↦ ∫ x, Γ_t s x ∂((P s) ∘ₘ μ)
  let L_s : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ x, ENNReal.ofReal (Γ_t s x) ∂((P s) ∘ₘ μ)
  have hgn_nn : ∀ n, ∀ s ∈ Ioc 0 t, 0 ≤ g_n n s := fun n s hs ↦ integral_nonneg_of_ae (by
    filter_upwards [h.ae_kernel_of_ae hs.1.le
      (h.carreDuChamp_ae_nonneg (h.step_mem (sub_nonneg.mpr hs.2) hf))] with x hx
    exact mul_nonneg ENNReal.toReal_nonneg (integral_nonneg_of_ae hx))
  have hgn_int : ∀ n, IntervalIntegrable (g_n n) volume 0 t := fun n ↦ by
    have h2 : IntervalIntegrable (fun s ↦ 2 * g_n n s) volume 0 t :=
      ⟨intervalIntegral.integrableOn_deriv_right_of_nonneg
        (h.continuousOn_boundedDensityVarianceAux (t := t) hf (measurable_rnDerivTrunc μ π n)
          (fun _ ↦ ENNReal.toReal_nonneg) (rnDerivTrunc_le_nat μ π n))
        (fun s hs ↦ h.hasDerivWithinAt_boundedDensityVarianceAux hf
          (measurable_rnDerivTrunc μ π n)
          (fun _ ↦ ENNReal.toReal_nonneg) (rnDerivTrunc_le_nat μ π n) hs)
        (fun s hs ↦ mul_nonneg (by norm_num) (hgn_nn n s ⟨hs.1, hs.2.le⟩)),
        by rw [Ioc_eq_empty_of_le ht]; exact integrableOn_empty⟩
    simpa [one_div] using h2.const_mul (2 : ℝ)⁻¹
  have hgn_mono : ∀ {m n : ℕ}, m ≤ n → ∀ s ∈ Icc 0 t, g_n m s ≤ g_n n s := fun hmn s hs ↦ by
    have hhs := h.step_mem (sub_nonneg.mpr hs.2) hf
    have hPΓ_int : Integrable (markovStepOp (P s) (Γ_t s)) π :=
      (h.memLp_two_markovStepOp hs.1 (h.measurable_carreDuChamp hhs)
        (h.memLp_two_carreDuChamp hhs)).integrable one_le_two
    refine integral_mono_ae
      (integrable_mul_of_bounded_nonneg (measurable_rnDerivTrunc μ π _)
        (fun _ ↦ ENNReal.toReal_nonneg) (rnDerivTrunc_le_nat μ π _) hPΓ_int)
      (integrable_mul_of_bounded_nonneg (measurable_rnDerivTrunc μ π _)
        (fun _ ↦ ENNReal.toReal_nonneg) (rnDerivTrunc_le_nat μ π _) hPΓ_int) ?_
    filter_upwards [h.ae_kernel_of_ae hs.1 (h.carreDuChamp_ae_nonneg hhs)] with x hx
    exact mul_le_mul_of_nonneg_right
      (ENNReal.toReal_mono ((min_le_right _ _).trans_lt ENNReal.ofReal_lt_top).ne
        (min_le_min_left _ (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hmn))))
      (integral_nonneg_of_ae hx)
  have h_pt_sup : ∀ s ∈ Ioc 0 t,
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (g_n n s)) atTop (𝓝 (L_s s)) := fun s hs ↦ by
    dsimp only [L_s]; rw [h.lintegral_carreDuChamp_comp_eq_iSup hμπ hf hs.1.le hs.2]
    exact tendsto_atTop_iSup fun m n hmn ↦
      ENNReal.ofReal_le_ofReal (hgn_mono hmn s ⟨hs.1.le, hs.2⟩)
  have h_iSup_Ls : (∫⁻ s in Ioc 0 t, L_s s) = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x, D x ∂μ) := by
    rw [setLIntegral_congr_fun measurableSet_Ioc
        (fun s hs ↦ h.lintegral_carreDuChamp_comp_eq_iSup hμπ hf hs.1.le hs.2)]
    refine (lintegral_iSup'
      (fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable (hgn_int n).1.aemeasurable)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs m n hmn ↦
        ENNReal.ofReal_le_ofReal (hgn_mono hmn s ⟨hs.1.le, hs.2⟩)))).trans ?_
    have h_ofR : ∀ n, (∫⁻ r in Ioc 0 t, ENNReal.ofReal (g_n n r)) =
        ENNReal.ofReal (∫ r in (0 : ℝ)..t, g_n n r) := fun n ↦ by
      rw [intervalIntegral.integral_of_le ht, ofReal_integral_eq_lintegral_ofReal (hgn_int n).1
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (hgn_nn n)))]
    simp_rw [Function.comp_apply, h_ofR]
    have h_eq : ∀ n : ℕ, ∫ r in (0 : ℝ)..t, g_n n r =
        (1 / 2 : ℝ) * ∫ x, rnDerivTrunc μ π n x * D x ∂π := fun n ↦ by
      linarith [h.boundedDensity_integral_identity ht hf (measurable_rnDerivTrunc μ π n)
        (fun _ ↦ ENNReal.toReal_nonneg) (rnDerivTrunc_le_nat μ π n)]
    refine tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal
      (intervalIntegral.integral_mono_ae_restrict ht (hgn_int m) (hgn_int n)
        ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall (hgn_mono hmn))))) ?_
    simp_rw [h_eq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul
      (tendsto_integral_rnDerivTrunc_mul hμπ (h.measurable_of_mem hDA) (h.memLp_top hDA)))
  have hae_fin : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), L_s s < ⊤ :=
    ae_lt_top' (aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable (hgn_int n).1.aemeasurable)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall h_pt_sup)))
      (h_iSup_Ls.trans_lt ENNReal.ofReal_lt_top).ne
  have hae_eq_ginf : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)),
      ENNReal.ofReal (g_inf s) = L_s s ∧ Tendsto (fun n : ℕ ↦ g_n n s) atTop (𝓝 (g_inf s)) := by
    rw [ae_restrict_iff' measurableSet_Ioc] at hae_fin ⊢
    filter_upwards [hae_fin] with s hs_fin hs
    have hhs := h.step_mem (sub_nonneg.mpr hs.2) hf
    have hΓ_nn_comp : 0 ≤ᵐ[(P s) ∘ₘ μ] Γ_t s :=
      (h.absolutelyContinuous_comp hs.1.le hμπ).ae_le (h.carreDuChamp_ae_nonneg hhs)
    have hΓ_int_comp : Integrable (Γ_t s) ((P s) ∘ₘ μ) := by
      refine ⟨(h.measurable_carreDuChamp hhs).aestronglyMeasurable, ?_⟩
      have hae_enorm :
          (fun x ↦ ‖Γ_t s x‖ₑ) =ᵐ[(P s) ∘ₘ μ] fun x ↦ ENNReal.ofReal (Γ_t s x) :=
        hΓ_nn_comp.mono fun x hx ↦ by dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
      rw [HasFiniteIntegral, lintegral_congr_ae hae_enorm]
      exact hs_fin hs
    have h_ofR : ENNReal.ofReal (g_inf s) = L_s s :=
      ofReal_integral_eq_lintegral_ofReal hΓ_int_comp hΓ_nn_comp
    refine ⟨h_ofR, ?_⟩
    have htr : Tendsto (fun n : ℕ ↦ g_n n s) atTop (𝓝 ((L_s s).toReal)) := by
      simpa [Function.comp_def, ENNReal.toReal_ofReal (hgn_nn _ s hs)] using
        (ENNReal.tendsto_toReal (hs_fin hs).ne).comp (h_pt_sup s hs)
    rwa [show (L_s s).toReal = g_inf s by
      rw [← h_ofR, ENNReal.toReal_ofReal (integral_nonneg_of_ae hΓ_nn_comp)]] at htr
  have hginf_nn : ∀ s ∈ Icc 0 t, 0 ≤ g_inf s := fun s hs ↦
    integral_nonneg_of_ae ((h.absolutelyContinuous_comp hs.1 hμπ).ae_le
      (h.carreDuChamp_ae_nonneg (h.step_mem (sub_nonneg.mpr hs.2) hf)))
  have hginf_int_Ioc : IntegrableOn g_inf (Ioc 0 t) volume := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hgn_int n).1.aestronglyMeasurable)
      (hae_eq_ginf.mono fun _ hx ↦ hx.2), ?_⟩
    have hae_enorm : (fun s ↦ ‖g_inf s‖ₑ) =ᵐ[volume.restrict (Ioc 0 t)] L_s := by
      filter_upwards [hae_eq_ginf, (ae_restrict_iff' measurableSet_Ioc).mpr
        (Eventually.of_forall fun s hs ↦ hginf_nn s ⟨hs.1.le, hs.2⟩)] with s hx1 hx2
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx2, hx1.1]
    rw [HasFiniteIntegral, lintegral_congr_ae hae_enorm, h_iSup_Ls]; exact ENNReal.ofReal_lt_top
  refine ⟨⟨hginf_int_Ioc, by rw [Ioc_eq_empty_of_le ht]; exact integrableOn_empty⟩, ?_,
    hae_eq_ginf.mono fun _ hx ↦ hx.1.symm⟩
  have h_ofR_inf : ENNReal.ofReal (∫ s in (0 : ℝ)..t, g_inf s) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ x, D x ∂μ) := by
    rw [intervalIntegral.integral_of_le ht,
      ofReal_integral_eq_lintegral_ofReal hginf_int_Ioc
        ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Eventually.of_forall fun s hs ↦ hginf_nn s ⟨hs.1.le, hs.2⟩)),
      lintegral_congr_ae (hae_eq_ginf.mono fun _ hx ↦ hx.1), h_iSup_Ls]
  linarith [ENNReal.ofReal_eq_ofReal_iff (intervalIntegral.integral_nonneg ht hginf_nn)
    (mul_nonneg (by norm_num) (integral_nonneg_of_ae (hμπ hD_nn))) |>.mp h_ofR_inf]

/-- Interval integrability of the carre du champ dissipation rate
`s ↦ ∫ x, carreDuChamp L (markovStepOp (P (t - s)) f) x ∂((P s) ∘ₘ μ)` on `0..t` for `t ≥ 0`,
`μ ≪ π`, and `f ∈ A`. -/
theorem IsGeneratorAlgebra.intervalIntegrable_integral_carreDuChamp
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμπ : μ ≪ π) {f : X → ℝ} (hf : f ∈ A) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s ↦ ∫ x, carreDuChamp L (markovStepOp (P (t - s)) f) x ∂((P s) ∘ₘ μ))
      MeasureTheory.volume 0 t :=
  (h.integral_identity_and_integrable hμπ hf ht).1

/-- **Non-equilibrium semigroup variance-dissipation integral identity**: for `μ ≪ π`, `f ∈ A`,
and `t ≥ 0`,
`∫ x, (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂μ =
2 * ∫ s in (0 : ℝ)..t, ∫ x, carreDuChamp L (markovStepOp (P (t - s)) f) x ∂((P s) ∘ₘ μ)`. -/
theorem IsGeneratorAlgebra.integral_markovStepOp_sq_sub_sq_eq
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμπ : μ ≪ π) {f : X → ℝ} (hf : f ∈ A) {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, (markovStepOp (P t) (f ^ 2) x - (markovStepOp (P t) f x) ^ 2) ∂μ =
      2 * ∫ s in (0 : ℝ)..t,
        ∫ x, carreDuChamp L (markovStepOp (P (t - s)) f) x ∂((P s) ∘ₘ μ) :=
  (h.integral_identity_and_integrable hμπ hf ht).2.1

/-- **Semigroup variance increment along `[0, T]`**: for `0 ≤ t ≤ T`, `μ ≪ π`, and `f ∈ A`,
`variance (markovStepOp (P (T - t)) f) ((P t) ∘ₘ μ) - variance (markovStepOp (P T) f) μ =
2 * ∫ s in (0 : ℝ)..t, ∫ x, carreDuChamp L (markovStepOp (P (T - s)) f) x ∂((P s) ∘ₘ μ)`. -/
theorem IsGeneratorAlgebra.variance_comp_sub_variance_markovStepOp_eq
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμπ : μ ≪ π) {f : X → ℝ} (hf : f ∈ A) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    variance (markovStepOp (P (T - t)) f) ((P t) ∘ₘ μ) -
        variance (markovStepOp (P T) f) μ =
      2 * ∫ s in (0 : ℝ)..t,
        ∫ x, carreDuChamp L (markovStepOp (P (T - s)) f) x ∂((P s) ∘ₘ μ) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht
  let g : X → ℝ := markovStepOp (P (T - t)) f
  have hgA : g ∈ A := h.step_mem (sub_nonneg.mpr htT) hf
  have hadd := h.markovStepOp_add_ae ht (sub_nonneg.mpr htT)
    (h.measurable_of_mem hf) (h.integrable hf)
  rw [add_sub_cancel] at hadd
  have hmean_eq : ∫ x, g x ∂((P t) ∘ₘ μ) = ∫ x, markovStepOp (P T) f x ∂μ := by
    rw [h.integral_comp_eq_markovStepOp ht hμπ (h.measurable_of_mem hgA) (h.memLp_top hgA)]
    exact integral_congr_ae (hμπ hadd.symm)
  have hsq_eq : ∫ x, g x ^ 2 ∂((P t) ∘ₘ μ) = ∫ x, markovStepOp (P t) (g ^ 2) x ∂μ :=
    h.integral_comp_eq_markovStepOp ht hμπ
      (h.measurable_of_mem (A.pow_mem hgA 2)) (h.memLp_top (A.pow_mem hgA 2))
  have hsq2_eq : ∫ x, (markovStepOp (P T) f x) ^ 2 ∂μ = ∫ x, (markovStepOp (P t) g x) ^ 2 ∂μ :=
    integral_congr_ae (by filter_upwards [hμπ hadd] with x hx; rw [hx])
  rw [variance_eq_sub (h.memLp_two_of_mem_of_ac (h.absolutelyContinuous_comp ht hμπ) hgA),
    variance_eq_sub (h.memLp_two_of_mem_of_ac hμπ (h.step_mem (ht.trans htT) hf))]
  change (∫ x, g x ^ 2 ∂((P t) ∘ₘ μ)) - (∫ x, g x ∂((P t) ∘ₘ μ)) ^ 2 -
      ((∫ x, (markovStepOp (P T) f x) ^ 2 ∂μ) - (∫ x, markovStepOp (P T) f x ∂μ) ^ 2) =
    2 * ∫ s in (0 : ℝ)..t, ∫ x, carreDuChamp L (markovStepOp (P (T - s)) f) x ∂((P s) ∘ₘ μ)
  rw [hsq_eq, hmean_eq, hsq2_eq,
    show (∫ x, markovStepOp (P t) (g ^ 2) x ∂μ) - (∫ x, markovStepOp (P T) f x ∂μ) ^ 2 -
      ((∫ x, (markovStepOp (P t) g x) ^ 2 ∂μ) - (∫ x, markovStepOp (P T) f x ∂μ) ^ 2) =
        ∫ x, (markovStepOp (P t) (g ^ 2) x - (markovStepOp (P t) g x) ^ 2) ∂μ by
      have hsub := integral_sub
        ((h.memLp_two_of_mem_of_ac hμπ (h.step_mem ht (A.pow_mem hgA 2))).integrable one_le_two)
        ((h.memLp_two_of_mem_of_ac hμπ (A.pow_mem (h.step_mem ht hgA) 2)).integrable one_le_two)
      simp only [Pi.pow_apply] at hsub; linarith,
    h.integral_markovStepOp_sq_sub_sq_eq hμπ hgA ht]
  congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
  rw [uIoc_of_le ht] at hs
  have hcomp_s := h.markovStepOp_add_ae (sub_nonneg.mpr hs.2) (sub_nonneg.mpr htT)
    (h.measurable_of_mem hf) (h.integrable hf)
  rw [show (t - s) + (T - t) = T - s by ring] at hcomp_s
  exact integral_congr_ae ((h.absolutelyContinuous_comp hs.1.le hμπ).ae_le
    (h.carreDuChamp_congr_ae (h.step_mem (sub_nonneg.mpr hs.2) hgA)
      (h.step_mem (sub_nonneg.mpr (hs.2.trans htT)) hf) hcomp_s.symm))

/-! ### 3. Grönwall Exponential Variance Decay on $\mathcal{A}$ -/

private lemma IsGeneratorAlgebra.variance_markovStepOp_le_exp_simpleFunc
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμπ : μ ≪ π) {f : X → ℝ} (hf : f ∈ A) {T : ℝ} (hT : 0 ≤ T)
    (θ : SimpleFunc ℝ ℝ≥0)
    (hθ : ∀ s ∈ Ioc 0 T, (θ s : ℝ≥0∞) ≤ poincareConst L A ((P s) ∘ₘ μ)) :
    variance (markovStepOp (P T) f) μ ≤
      Real.exp (-2 * ∫ s in (0 : ℝ)..T, (θ s : ℝ)) * variance f ((P T) ∘ₘ μ) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  let v : ℝ → ℝ := fun t ↦ variance (markovStepOp (P (T - t)) f) ((P t) ∘ₘ μ)
  let ψ : ℝ → ℝ := fun s ↦ ∫ x, carreDuChamp L (markovStepOp (P (T - s)) f) x ∂((P s) ∘ₘ μ)
  obtain ⟨hψ_int, _, hae_lint⟩ := h.integral_identity_and_integrable hμπ hf hT
  have hv0 : v 0 = variance (markovStepOp (P T) f) μ := by
    dsimp [v]; rw [sub_zero, h.zero_comp_eq μ]
  have hv_id : ∀ t ∈ Icc 0 T, v t - v 0 = ∫ s in (0 : ℝ)..t, 2 * ψ s := fun t ht ↦ by
    rw [hv0, h.variance_comp_sub_variance_markovStepOp_eq hμπ hf ht.1 ht.2,
      intervalIntegral.integral_const_mul]
  have hψ_nn : ∀ s ∈ Icc 0 T, 0 ≤ ψ s := fun s hs ↦
    integral_nonneg_of_ae ((h.absolutelyContinuous_comp hs.1 hμπ).ae_le
      (h.carreDuChamp_ae_nonneg (h.step_mem (sub_nonneg.mpr hs.2) hf)))
  have hv_mono : MonotoneOn v (Icc 0 T) := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hψ_int.const_mul 2 |>.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩) (by rw [uIcc_of_le hT]; exact ht₁)))
      (hψ_int.const_mul 2 |>.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le hT]; exact ht₁) (by rw [uIcc_of_le hT]; exact ht₂)))
    have hnn : 0 ≤ ∫ s in t₁..t₂, 2 * ψ s := intervalIntegral.integral_nonneg ht₁₂ fun s hs ↦
      mul_nonneg (by norm_num) (hψ_nn s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩)
    linarith [hv_id t₁ ht₁, hv_id t₂ ht₂]
  rw [ae_restrict_iff' measurableSet_Ioc] at hae_lint
  have hv_ae_deriv : ∀ᵐ σ, σ ∈ Ioo 0 T → (2 * (θ σ : ℝ)) * v σ ≤ deriv v σ := by
    have hprim := (hψ_int.const_mul 2).ae_hasDerivAt_integral; rw [uIcc_of_le hT] at hprim
    filter_upwards [hprim, hae_lint] with σ hσ hlint_eq hσ_mem
    have hd_prim : HasDerivAt (fun t ↦ v 0 + ∫ s in (0 : ℝ)..t, 2 * ψ s) (2 * ψ σ) σ :=
      (hσ ⟨hσ_mem.1.le, hσ_mem.2.le⟩ 0 ⟨le_rfl, hT⟩).const_add (v 0)
    have hev_eq : (fun t ↦ v 0 + ∫ s in (0 : ℝ)..t, 2 * ψ s) =ᶠ[𝓝 σ] v :=
      Filter.Eventually.mono (Ioo_mem_nhds hσ_mem.1 hσ_mem.2) fun t ht ↦ by
        linarith [hv_id t ⟨ht.1.le, ht.2.le⟩]
    rw [(hd_prim.congr_of_eventuallyEq hev_eq.symm).deriv]
    have hσA := h.step_mem (sub_nonneg.mpr hσ_mem.2.le) hf
    have : IsMarkovKernel (P σ) := h.isMarkovSemigroup.isMarkovKernel hσ_mem.1.le
    have hpoinc : ENNReal.ofReal ((θ σ : ℝ) * v σ) ≤ ENNReal.ofReal (ψ σ) := by
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
        ofReal_variance (h.memLp_two_of_mem_of_ac
          (h.absolutelyContinuous_comp hσ_mem.1.le hμπ) hσA), ← hlint_eq ⟨hσ_mem.1, hσ_mem.2.le⟩]
      exact (mul_le_mul_of_nonneg_right (hθ σ ⟨hσ_mem.1, hσ_mem.2.le⟩) zero_le).trans
        (poincareConst_mul_evariance_le L A ((P σ) ∘ₘ μ) hσA)
    linarith [(ENNReal.ofReal_le_ofReal_iff (hψ_nn σ ⟨hσ_mem.1.le, hσ_mem.2.le⟩)).mp hpoinc]
  have hgron := TauCeti.mul_exp_integral_le_of_mul_le_deriv hT hv_mono
    (variance_nonneg _ _) hv_ae_deriv
  have hvT : v T = variance f ((P T) ∘ₘ μ) := by
    dsimp [v]; rw [sub_self, h.markovStepOp_zero_time (h.measurable_of_mem hf)]
  rw [hv0, hvT, intervalIntegral.integral_const_mul] at hgron
  calc variance (markovStepOp (P T) f) μ
      = variance (markovStepOp (P T) f) μ * Real.exp (2 * ∫ σ in (0 : ℝ)..T, (θ σ : ℝ)) *
          Real.exp (-2 * ∫ σ in (0 : ℝ)..T, (θ σ : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ variance f ((P T) ∘ₘ μ) * Real.exp (-2 * ∫ σ in (0 : ℝ)..T, (θ σ : ℝ)) :=
        mul_le_mul_of_nonneg_right hgron (Real.exp_pos _).le
    _ = Real.exp (-2 * ∫ s in (0 : ℝ)..T, (θ s : ℝ)) * variance f ((P T) ∘ₘ μ) := mul_comm _ _

private lemma simpleFunc_ofNNReal_lintegral_Ioc (θ : SimpleFunc ℝ ℝ≥0) (T : ℝ) :
    (θ.map ENNReal.ofNNReal).lintegral (volume.restrict (Ioc 0 T)) =
      ENNReal.ofReal (∫ s in Ioc 0 T, (θ s : ℝ)) := by
  have h_eq : (∫ s in Ioc 0 T, (θ s : ℝ)) =
      ∫ s in Ioc 0 T, (θ.map (NNReal.toRealHom : ℝ≥0 →+ ℝ)) s := rfl
  rw [← SimpleFunc.lintegral_eq_lintegral (θ.map ENNReal.ofNNReal) (volume.restrict (Ioc 0 T)),
    h_eq, ofReal_integral_eq_lintegral_ofReal
      ((θ.map (NNReal.toRealHom : ℝ≥0 →+ ℝ)).integrable_of_isFiniteMeasure)
      (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
  congr 1 with s; simp [ENNReal.ofReal_coe_nnreal]

private lemma exists_simpleFunc_lintegral_gt {γ : ℝ → ℝ≥0∞} {T r : ℝ} (hr : 0 ≤ r)
    (hlt : ENNReal.ofReal r < ∫⁻ s in Ioc 0 T, γ s) :
    ∃ θ : SimpleFunc ℝ ℝ≥0, (∀ s, (θ s : ℝ≥0∞) ≤ γ s) ∧
      r ≤ ((θ.map ENNReal.ofNNReal).lintegral (volume.restrict (Ioc 0 T))).toReal := by
  rw [lintegral_eq_nnreal] at hlt
  obtain ⟨θ, hlt1⟩ := lt_iSup_iff.mp hlt; obtain ⟨hθ, hR_lt_θ⟩ := lt_iSup_iff.mp hlt1
  refine ⟨θ, hθ, ?_⟩
  rw [simpleFunc_ofNNReal_lintegral_Ioc] at hR_lt_θ ⊢
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ NNReal.coe_nonneg _)]
  exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mp hR_lt_θ).le

/-- **Grönwall variance decay on the observable subalgebra $\mathcal{A}$**:
for `h : IsGeneratorAlgebra P L π A`, `[IsProbabilityMeasure μ]`, `hμπ : μ ≪ π`, `hf : f ∈ A`,
and `hT : 0 ≤ T`,
`evariance (markovStepOp (P T) f) μ ≤
(let I := ∫⁻ s in Set.Ioc (0 : ℝ) T, poincareConst L A ((P s) ∘ₘ μ);
 if I = ⊤ then 0 else ENNReal.ofReal (Real.exp (-2 * I.toReal))) * evariance f ((P T) ∘ₘ μ)`. -/
theorem IsGeneratorAlgebra.evariance_markovStepOp_le_of_mem
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμπ : μ ≪ π) {f : X → ℝ} (hf : f ∈ A) {T : ℝ} (hT : 0 ≤ T) :
    evariance (markovStepOp (P T) f) μ ≤
      (let I := ∫⁻ s in Set.Ioc (0 : ℝ) T, poincareConst L A ((P s) ∘ₘ μ);
       if I = ⊤ then 0 else ENNReal.ofReal (Real.exp (-2 * I.toReal))) *
        evariance f ((P T) ∘ₘ μ) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P T) := h.isMarkovSemigroup.isMarkovKernel hT
  have hf_lp_comp := h.memLp_two_of_mem_of_ac (h.absolutelyContinuous_comp hT hμπ) hf
  rw [← ofReal_variance (Papers.arxiv_2607_05345.memLp_two_markovStepOp (P T) hf_lp_comp),
    ← ofReal_variance hf_lp_comp]
  dsimp only
  let γ : ℝ → ℝ≥0∞ := fun s ↦ poincareConst L A ((P s) ∘ₘ μ)
  let I : ℝ≥0∞ := ∫⁻ s in Ioc 0 T, γ s
  have h_simple : ∀ (θ : SimpleFunc ℝ ℝ≥0), (∀ s, (θ s : ℝ≥0∞) ≤ γ s) →
      variance (markovStepOp (P T) f) μ ≤
        Real.exp (-2 * ((θ.map ENNReal.ofNNReal).lintegral (volume.restrict (Ioc 0 T))).toReal) *
          variance f ((P T) ∘ₘ μ) := fun θ hθ ↦ by
    rw [simpleFunc_ofNNReal_lintegral_Ioc,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ NNReal.coe_nonneg _),
      ← intervalIntegral.integral_of_le hT]
    exact h.variance_markovStepOp_le_exp_simpleFunc hμπ hf hT θ (fun s _ ↦ hθ s)
  have h_zero_le : variance (markovStepOp (P T) f) μ ≤ variance f ((P T) ∘ₘ μ) := by
    simpa using h.variance_markovStepOp_le_exp_simpleFunc hμπ hf hT 0 (fun _ _ ↦ zero_le)
  by_cases hvT : variance f ((P T) ∘ₘ μ) = 0
  · simp [hvT, le_antisymm (h_zero_le.trans_eq hvT) (variance_nonneg _ _)]
  split_ifs with hI
  · rw [zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
    have htend : Tendsto (fun R : ℝ ↦ Real.exp (-2 * R) * variance f ((P T) ∘ₘ μ))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).mul tendsto_const_nhds
    obtain ⟨R, hR0, hR_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (htend.eventually (Iio_mem_nhds hε))).exists
    obtain ⟨θ, hθ, hR_le⟩ := exists_simpleFunc_lintegral_gt hR0.le
      (by rw [(hI : (∫⁻ s in Ioc 0 T, γ s) = ⊤)]; exact ENNReal.ofReal_lt_top)
    exact (h_simple θ hθ).trans ((mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith)) (variance_nonneg _ _)).trans hR_lt.le)
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; refine ENNReal.ofReal_le_ofReal ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      (((Real.continuous_exp.comp ((continuous_const (y := (-2 : ℝ))).mul continuous_id)).mul
        (continuous_const (y := variance f ((P T) ∘ₘ μ)))).continuousAt (x := I.toReal)) ε hε
    rcases ENNReal.toReal_nonneg.eq_or_lt with hI0 | hI_pos
    · rw [← hI0, mul_zero, Real.exp_zero, one_mul]; exact h_zero_le.trans (by linarith)
    · obtain ⟨θ, hθ, h_theta_ge⟩ := exists_simpleFunc_lintegral_gt
        (by linarith [min_le_right (δ / 2) (I.toReal / 2)] :
          0 ≤ I.toReal - min (δ / 2) (I.toReal / 2))
        (by rw [← ENNReal.ofReal_toReal (hI : (∫⁻ s in Ioc 0 T, γ s) ≠ ⊤)]
            exact (ENNReal.ofReal_lt_ofReal_iff hI_pos).mpr
              (sub_lt_self _ (lt_min (half_pos hδ_pos) (half_pos hI_pos))))
      have h_theta_le :
          ((θ.map ENNReal.ofNNReal).lintegral (volume.restrict (Ioc 0 T))).toReal ≤ I.toReal := by
        refine ENNReal.toReal_mono hI ?_; rw [← SimpleFunc.lintegral_eq_lintegral]
        exact lintegral_mono fun s ↦ hθ s
      have habs := hδ (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h_theta_le)]
        linarith [min_le_left (δ / 2) (I.toReal / 2)])
      rw [Real.dist_eq] at habs; dsimp only [Function.comp_apply, Pi.mul_apply, id_eq] at habs
      linarith [h_simple θ hθ, (abs_lt.mp habs).2]

/-- Real-valued form of Grönwall variance decay on the observable subalgebra $\mathcal{A}$ when
the integrated generalized Poincaré constant on `(0, T]` is finite. -/
theorem IsGeneratorAlgebra.variance_markovStepOp_le_of_mem
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμπ : μ ≪ π) {f : X → ℝ} (hf : f ∈ A) {T : ℝ} (hT : 0 ≤ T)
    (hI : (∫⁻ s in Set.Ioc (0 : ℝ) T, poincareConst L A ((P s) ∘ₘ μ)) ≠ ⊤) :
    variance (markovStepOp (P T) f) μ ≤
      Real.exp (-2 *
        (∫⁻ s in Set.Ioc (0 : ℝ) T, poincareConst L A ((P s) ∘ₘ μ)).toReal) *
        variance f ((P T) ∘ₘ μ) := by
  have : IsMarkovKernel (P T) := h.isMarkovSemigroup.isMarkovKernel hT
  have hf_lp_comp := h.memLp_two_of_mem_of_ac (h.absolutelyContinuous_comp hT hμπ) hf
  have hev := h.evariance_markovStepOp_le_of_mem hμπ hf hT; dsimp only at hev
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hI,
    ← ofReal_variance (Papers.arxiv_2607_05345.memLp_two_markovStepOp (P T) hf_lp_comp),
    ← ofReal_variance hf_lp_comp, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hev
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le
    (variance_nonneg _ _))).mp hev

/-! ### 4. Density of $\mathcal{A}$ in $L^2(\nu)$ and Variance Decay on $L^2(\mu P_T)$ -/

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_norm_sq {ν : Measure X} {w : X → ℝ}
    (hw : MemLp w 2 ν) : eLpNorm w 2 ν = ENNReal.ofReal √(∫ x, ‖w x‖ ^ 2 ∂ν) := by
  have hint : Integrable (fun x ↦ ‖w x‖ ^ 2) ν := by
    simpa only [Real.norm_eq_abs, sq_abs] using hw.integrable_sq
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hw.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
    show ∫⁻ x, ‖w x‖ₑ ^ (2 : ℝ) ∂ν = ENNReal.ofReal (∫ x, ‖w x‖ ^ 2 ∂ν) by
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      congr 1 with x; rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), Real.norm_eq_abs],
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (inv_nonneg.mpr zero_le_two), ← one_div, ← Real.sqrt_eq_rpow]

private lemma eLpNorm_markovStepOp_two_le_comp {κ : Kernel X X} [IsMarkovKernel κ]
    {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : MemLp g 2 (κ ∘ₘ μ)) :
    eLpNorm (markovStepOp κ g) 2 μ ≤ eLpNorm g 2 (κ ∘ₘ μ) := by
  have hPg_lp := Papers.arxiv_2607_05345.memLp_two_markovStepOp κ hg
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_norm_sq hPg_lp,
    eLpNorm_two_eq_ofReal_sqrt_integral_norm_sq hg]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  have hcomp_sq : Integrable (fun y ↦ g y ^ 2) ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]; exact hg.integrable_sq
  have hcomp_1 : Integrable g ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]; exact hg.integrable one_le_two
  have hdom : Integrable (fun x ↦ ∫ y, g y ^ 2 ∂κ x) μ :=
    (Measure.integrable_integral_norm_of_integrable_comp hcomp_sq).congr
      (Eventually.of_forall fun _ ↦ integral_congr_ae
        (Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _)))
  refine (integral_mono_ae hPg_lp.integrable_sq hdom ?_).trans_eq ?_
  · filter_upwards [Measure.ae_integrable_of_integrable_comp hcomp_1,
      Measure.ae_integrable_of_integrable_comp hcomp_sq] with x hx1 hx2
    exact sq_markovStepOp_le κ hx1 hx2
  · rw [Measure.comp_eq_comp_const_apply]
    simpa only [Kernel.const_apply] using (Kernel.integral_comp hcomp_sq).symm

private lemma evariance_eq_eLpNorm_sq {ν : Measure X} [IsProbabilityMeasure ν]
    {g : X → ℝ} (hg : MemLp g 2 ν) :
    evariance g ν = (eLpNorm (fun x ↦ g x - ∫ y, g y ∂ν) 2 ν) ^ 2 := by
  have hc : MemLp (fun x ↦ g x - ∫ y, g y ∂ν) 2 ν := hg.sub (memLp_const _)
  rw [evariance, eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := 2) two_ne_zero ENNReal.ofNat_ne_top
    hc.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private lemma tendsto_evariance_of_tendsto_eLpNorm_two {ν : Measure X} [IsProbabilityMeasure ν]
    {u : X → ℝ} {w : ℕ → X → ℝ} (hu : MemLp u 2 ν) (hw : ∀ n, MemLp (w n) 2 ν)
    (hw_tend : Tendsto (fun n : ℕ ↦ eLpNorm (u - w n) 2 ν) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ evariance (w n) ν) atTop (𝓝 (evariance u ν)) := by
  let uc : X → ℝ := fun x ↦ u x - ∫ y, u y ∂ν
  let wc : ℕ → X → ℝ := fun n x ↦ w n x - ∫ y, w n y ∂ν
  have huc_lp : MemLp uc 2 ν := hu.sub (memLp_const _)
  have hwc_lp : ∀ n, MemLp (wc n) 2 ν := fun n ↦ (hw n).sub (memLp_const _)
  have hsub_mean : ∀ {g : X → ℝ}, MemLp g 2 ν →
      eLpNorm (fun x ↦ g x - ∫ y, g y ∂ν) 2 ν ≤ 2 * eLpNorm g 2 ν := fun {g} hg ↦ by
    have hmean : eLpNorm (fun _ : X ↦ ∫ y, g y ∂ν) 2 ν ≤ eLpNorm g 2 ν := by
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero ν), measure_univ]
      simp only [ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs]
      refine (?_ : ENNReal.ofReal |∫ y, g y ∂ν| ≤ eLpNorm g 1 ν).trans
        (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
      rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]; simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrable one_le_two).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal
        (by rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm g)
    exact (eLpNorm_sub_le (f := g) (g := fun _ ↦ ∫ y, g y ∂ν) one_le_two).trans
      ((add_le_add le_rfl hmean).trans_eq (two_mul _).symm)
  have hdiff_tend : Tendsto (fun n : ℕ ↦ (eLpNorm (uc - wc n) 2 ν).toReal) atTop (𝓝 0) := by
    have hm : Tendsto (fun n : ℕ ↦ 2 * eLpNorm (u - w n) 2 ν) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := 2) hw_tend (Or.inr ENNReal.ofNat_ne_top)
    have hc := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm; rw [ENNReal.toReal_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hrew : uc - wc n = fun x ↦ (u - w n) x - ∫ y, (u - w n) y ∂ν := by
      ext x; dsimp [uc, wc]
      rw [integral_sub (hu.integrable one_le_two) ((hw n).integrable one_le_two)]; ring
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (hu.sub (hw n)).eLpNorm_lt_top.ne)
      (hrew ▸ hsub_mean (hu.sub (hw n)))
  have h_norm_tend : Tendsto (fun n : ℕ ↦ (eLpNorm (wc n) 2 ν).toReal) atTop
      (𝓝 (eLpNorm uc 2 ν).toReal) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff_tend
      (Eventually.of_forall fun _ ↦ dist_nonneg) (Eventually.of_forall fun n ↦ ?_)
    rw [Real.dist_eq, abs_le]
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨huc_lp.eLpNorm_lt_top.ne, (huc_lp.sub (hwc_lp n)).eLpNorm_lt_top.ne⟩)
      (by simpa [sub_sub_cancel] using eLpNorm_sub_le (f := uc) (g := uc - wc n) one_le_two)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨(hwc_lp n).eLpNorm_lt_top.ne, (huc_lp.sub (hwc_lp n)).eLpNorm_lt_top.ne⟩)
      (by simpa [add_sub_cancel] using eLpNorm_add_le (f := wc n) (g := uc - wc n) one_le_two)
    rw [ENNReal.toReal_add huc_lp.eLpNorm_lt_top.ne
      (huc_lp.sub (hwc_lp n)).eLpNorm_lt_top.ne] at h1
    rw [ENNReal.toReal_add (hwc_lp n).eLpNorm_lt_top.ne
      (huc_lp.sub (hwc_lp n)).eLpNorm_lt_top.ne] at h2
    exact ⟨by linarith, by linarith⟩
  have h_ev : ∀ {g : X → ℝ}, MemLp g 2 ν →
      evariance g ν = ENNReal.ofReal ((eLpNorm (fun x ↦ g x - ∫ y, g y ∂ν) 2 ν).toReal ^ 2) :=
    fun {g} hg ↦ by
      have hc_lp : MemLp (fun x ↦ g x - ∫ y, g y ∂ν) 2 ν := hg.sub (memLp_const _)
      rw [evariance_eq_eLpNorm_sq hg, ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
        ENNReal.ofReal_toReal hc_lp.eLpNorm_lt_top.ne]
  simp_rw [h_ev (hw _), h_ev hu]
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (h_norm_tend.pow 2)

private lemma exists_trunc_near_in_L2 {ν : Measure X} [IsProbabilityMeasure ν] {g : X → ℝ}
    (hg_meas : Measurable g) (hg_lp : MemLp g 2 ν) {r : ℝ} (hr : 0 < r) :
    ∃ (M : ℝ) (u : X → ℝ), 0 ≤ M ∧ Measurable u ∧ (∀ x, |u x| ≤ M) ∧
      eLpNorm (g - u) 2 ν < ENNReal.ofReal r := by
  let trunc : ℕ → X → ℝ := fun n x ↦ max (-(n : ℝ)) (min (n : ℝ) (g x))
  have htrunc_m : ∀ n, Measurable (trunc n) := fun n ↦
    measurable_const.max (measurable_const.min hg_meas)
  have htrunc_bdd : ∀ n x, |trunc n x| ≤ (n : ℝ) := fun n x ↦ abs_le.mpr
    ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have htrunc_tend : Tendsto (fun n : ℕ ↦ ∫ x, ‖g x - trunc n x‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := ν)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖ ^ 2)
      (fun n ↦ ((hg_meas.sub (htrunc_m n)).norm.pow_const 2).aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs, sq_abs] using hg_lp.integrable_sq)
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs]
      refine sq_le_sq.mpr ?_; rw [abs_abs, abs_of_nonneg (abs_nonneg _)]; dsimp [trunc]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      by_cases h1 : (n : ℝ) ≤ g x
      · rw [min_eq_left h1, max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr h1),
          abs_of_nonneg (by linarith)]; linarith
      · push Not at h1; rw [min_eq_right h1.le]
        by_cases h2 : g x ≤ -(n : ℝ)
        · rw [max_eq_left h2, abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith)]
          linarith
        · push Not at h2; rw [max_eq_right h2.le, sub_self, abs_zero]; exact abs_nonneg _
    · obtain ⟨N, hN⟩ := exists_nat_gt |g x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      obtain ⟨hlo, hhi⟩ := abs_lt.mp (hN.trans_le (Nat.cast_le.mpr hn))
      dsimp [trunc]; simp [min_eq_right hhi.le, max_eq_right hlo.le]
  obtain ⟨N₁, hN₁⟩ := (htrunc_tend.eventually (Iio_mem_nhds (sq_pos_of_pos hr))).exists
  refine ⟨(N₁ : ℝ), trunc N₁, Nat.cast_nonneg N₁, htrunc_m N₁, htrunc_bdd N₁, ?_⟩
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_norm_sq (hg_lp.sub (memLp_two_of_ae_bound (htrunc_m N₁)
    (N₁ : ℝ) (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact htrunc_bdd N₁ x))),
    ENNReal.ofReal_lt_ofReal_iff hr, ← Real.sqrt_sq hr.le]
  exact Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    (by simpa only [Pi.sub_apply] using hN₁)

private lemma exists_rnDeriv_tail_lt (ν π : Measure X) [IsProbabilityMeasure ν]
    {C η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, C * ∫ x, {x | (K : ℝ) < (ν.rnDeriv π x).toReal}.indicator
      (fun x ↦ (ν.rnDeriv π x).toReal) x ∂π < η := by
  let rn : X → ℝ := fun x ↦ (ν.rnDeriv π x).toReal
  have hrn_m : Measurable rn := (ν.measurable_rnDeriv π).ennreal_toReal
  have htail_tend : Tendsto
      (fun K : ℕ ↦ ∫ x, {x | (K : ℝ) < rn x}.indicator rn x ∂π) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := π)]
    refine tendsto_integral_of_dominated_convergence rn
      (fun K ↦ (hrn_m.indicator (measurableSet_lt measurable_const hrn_m)).aestronglyMeasurable)
      (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := π))
      (fun K ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _)]
      by_cases hx : (K : ℝ) < rn x
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]; exact ENNReal.toReal_nonneg
    · obtain ⟨K₀, hK₀⟩ := exists_nat_gt (rn x)
      exact tendsto_atTop_of_eventually_const (i₀ := K₀) fun K hK ↦
        indicator_of_notMem (not_lt.mpr (hK₀.le.trans (Nat.cast_le.mpr hK))) rn
  have hlim : Tendsto (fun K : ℕ ↦ C * ∫ x, {x | (K : ℝ) < rn x}.indicator rn x ∂π)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul htail_tend
  exact (hlim.eventually (Iio_mem_nhds hη)).exists

omit [MeasurableSpace X] in
private lemma aeval_subalgebra_eval (A : Subalgebra ℝ (X → ℝ)) {f₀ : X → ℝ} (hf₀ : f₀ ∈ A)
    (p : Polynomial ℝ) (x : X) :
    ((Polynomial.aeval (⟨f₀, hf₀⟩ : A) p : A) : X → ℝ) x = p.eval (f₀ x) := by
  induction p using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, Subalgebra.coe_add, Pi.add_apply, Polynomial.eval_add, ih₁, ih₂]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Subalgebra.coe_mul, Subalgebra.coe_pow,
      Subalgebra.coe_algebraMap, Pi.mul_apply, Pi.pow_apply, Algebra.algebraMap_eq_smul_one,
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Polynomial.eval_monomial]

/-- **Density of the generator subalgebra $\mathcal{A}$ in $L^2(\nu)$ for $\nu \ll \pi$**
(`arXiv:2607.05345v2`, Section 3, lines 381--382): for any probability measure $\nu \ll \pi$, any
measurable $g \in L^2(\nu)$, and any $\varepsilon > 0$, there exists $f \in \mathcal{A}$ with
`eLpNorm (g - f) 2 ν < ENNReal.ofReal ε`. -/
theorem IsGeneratorAlgebra.dense_memLp_two_of_ac
    (h : IsGeneratorAlgebra P L π A) {ν : Measure X} [IsProbabilityMeasure ν]
    (hνπ : ν ≪ π) {g : X → ℝ} (hg_meas : Measurable g) (hg_lp : MemLp g 2 ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f ∈ A, eLpNorm (g - f) 2 ν < ENNReal.ofReal ε := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  obtain ⟨M, u, hM_nn, hu_m, hu_bdd, h_gu_lt⟩ :=
    exists_trunc_near_in_L2 hg_meas hg_lp (half_pos hε)
  have hu_lp_π : MemLp u 2 π := memLp_two_of_ae_bound hu_m M
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hu_bdd x)
  let rn : X → ℝ := fun x ↦ (ν.rnDeriv π x).toReal; let C_sq : ℝ := (2 * M + 1) ^ 2
  obtain ⟨K, hK⟩ := exists_rnDeriv_tail_lt ν π (C := C_sq) (by positivity : (0 : ℝ) < (ε / 4) ^ 2)
  let δ : ℝ := min (1 / 2 : ℝ) ((ε / 4) / (2 * √((K : ℝ) + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨f₀, hf₀, hf₀_near⟩ := h.dense_memLp_two hu_lp_π hδ_pos
  let R : ℝ := max (M + 1) ((eLpNorm f₀ ⊤ π).toReal + 1)
  let clamp : ℝ → ℝ := fun y ↦ max (-M) (min M y)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R clamp
    (continuous_const.max (continuous_const.min continuous_id)).continuousOn δ hδ_pos
  let f : X → ℝ := (Polynomial.aeval (⟨f₀, hf₀⟩ : A) p : A)
  have hfA : f ∈ A := (Polynomial.aeval (⟨f₀, hf₀⟩ : A) p).2
  have hf_m : Measurable f := h.measurable_of_mem hfA
  have hclamp_lip : ∀ a b : ℝ, |clamp a - clamp b| ≤ |a - b| := fun a b ↦ by
    have hmin : |min M a - min M b| ≤ |a - b| := by
      rcases le_total M a with h1 | h1 <;> rcases le_total M b with h2 | h2
      · simp [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_left h1, min_eq_right h2, abs_of_nonneg (sub_nonneg.mpr h2),
          abs_of_nonneg (sub_nonneg.mpr (h2.trans h1))]; linarith
      · rw [min_eq_right h1, min_eq_left h2, abs_of_nonpos (sub_nonpos.mpr h1),
          abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; linarith
      · simp [min_eq_right h1, min_eq_right h2]
    dsimp only [clamp]
    rcases le_total (-M) (min M a) with h1 | h1 <;> rcases le_total (-M) (min M b) with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]; exact hmin
    · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith [hmin, le_abs_self (min M a - min M b)]
    · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (sub_nonpos.mpr h2)]
      linarith [hmin, neg_abs_le (min M a - min M b)]
    · simp [max_eq_left h1, max_eq_left h2]
  have hae_uf : ∀ᵐ x ∂π, ‖u x - f x‖ ≤ 2 * M + 1 ∧ ‖u x - f x‖ ≤ ‖u x - f₀ x‖ + δ := by
    filter_upwards [ae_norm_le_eLpNorm_top_toReal (h.memLp_top hf₀)] with x hx
    rw [Real.norm_eq_abs, abs_le] at hx
    have h1 : (eLpNorm f₀ ⊤ π).toReal ≤ R :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have hpx := hp (f₀ x) ⟨by linarith, by linarith⟩
    have hclamp_bdd : |clamp (f₀ x)| ≤ M := abs_le.mpr
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hf_eval := aeval_subalgebra_eval A hf₀ p x
    have hf_bdd : |f x| ≤ M + 1 := by
      dsimp only [f]; rw [hf_eval]
      linarith [abs_sub_abs_le_abs_sub (p.eval (f₀ x)) (clamp (f₀ x))]
    have hclamp_u : clamp (u x) = u x := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hu_bdd x)
      dsimp [clamp]; rw [min_eq_right hhi, max_eq_right hlo]
    refine ⟨by rw [Real.norm_eq_abs]; linarith [hu_bdd x, abs_sub (u x) (f x)], ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [f]; rw [hf_eval]
    conv_lhs => rw [← hclamp_u]
    linarith [abs_sub_le (clamp (u x)) (clamp (f₀ x)) (p.eval (f₀ x)),
      abs_sub_comm (clamp (f₀ x)) (p.eval (f₀ x)), hclamp_lip (u x) (f₀ x)]
  have hae_uf_bdd : ∀ᵐ x ∂π, ‖u x - f x‖ ≤ 2 * M + 1 := hae_uf.mono fun _ h ↦ h.1
  have h_uf_lp_π := memLp_two_of_ae_bound (hu_m.sub hf_m) (2 * M + 1) hae_uf_bdd
  have h_uf_lp_ν := memLp_two_of_ae_bound (hu_m.sub hf_m) (2 * M + 1) (hνπ hae_uf_bdd)
  have h_uf_sq_int_π : Integrable (fun x ↦ ‖u x - f x‖ ^ 2) π := h_uf_lp_π.integrable_sq.congr
    (Eventually.of_forall fun x ↦ by simp [Pi.sub_apply, Real.norm_eq_abs, sq_abs])
  have h_uf_two_π : eLpNorm (u - f) 2 π ≤ ENNReal.ofReal (2 * δ) := by
    have hconst : eLpNorm (fun _ : X ↦ δ) 2 π = ENNReal.ofReal δ := by
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero π), measure_univ]
      simp [Real.eNorm_eq_ofReal_abs, abs_of_pos hδ_pos]
    have hmono : eLpNorm (u - f) 2 π ≤ eLpNorm (fun x ↦ ‖(u - f₀) x‖ + δ) 2 π :=
      eLpNorm_mono_ae (hu_m.sub hf_m).aestronglyMeasurable (hae_uf.mono fun x hx ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (add_nonneg (norm_nonneg _) hδ_pos.le)]; exact hx.2)
    exact (hmono.trans ((eLpNorm_add_le one_le_two).trans
      (by rw [eLpNorm_norm (u - f₀) (hu_m.sub (h.measurable_of_mem hf₀)).aestronglyMeasurable,
        hconst]))).trans ((add_le_add hf₀_near.le le_rfl).trans_eq
          (by rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le, ← two_mul]))
  have h_uf_sq_ν : ∫ x, ‖u x - f x‖ ^ 2 ∂ν < (ε / 2) ^ 2 := by
    rw [show ∫ x, ‖u x - f x‖ ^ 2 ∂ν = ∫ x, rn x * ‖u x - f x‖ ^ 2 ∂π by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν π hνπ]
      exact integral_withDensity_eq_integral_toReal_smul (ν.measurable_rnDeriv π)
        (Measure.rnDeriv_lt_top ν π) (fun x ↦ ‖u x - f x‖ ^ 2)]
    let S : Set X := {x | (K : ℝ) < rn x}
    have hS_m : MeasurableSet S :=
      measurableSet_lt measurable_const (ν.measurable_rnDeriv π).ennreal_toReal
    have hrn_int : Integrable rn π := Measure.integrable_toReal_rnDeriv
    have h_int_rn_uf : Integrable (fun x ↦ rn x * ‖u x - f x‖ ^ 2) π := by
      refine (hrn_int.const_mul C_sq).mono'
        ((ν.measurable_rnDeriv π).ennreal_toReal.aestronglyMeasurable.mul
          ((hu_m.sub hf_m).norm.pow_const 2).aestronglyMeasurable) (hae_uf_bdd.mono fun x hx ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))]
      have hsq : ‖u x - f x‖ ^ 2 ≤ C_sq := sq_le_sq.mpr
        (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]; exact hx)
      nlinarith [ENNReal.toReal_nonneg (a := ν.rnDeriv π x)]
    have hpt_bound : ∀ᵐ x ∂π, rn x * ‖u x - f x‖ ^ 2 ≤
        (K : ℝ) * ‖u x - f x‖ ^ 2 + C_sq * S.indicator rn x := by
      filter_upwards [hae_uf_bdd] with x hx
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS]
        have hsq : ‖u x - f x‖ ^ 2 ≤ C_sq := sq_le_sq.mpr
          (by rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)]; exact hx)
        nlinarith [(mul_le_mul_of_nonneg_left hsq
            (ENNReal.toReal_nonneg (a := ν.rnDeriv π x))).trans_eq (mul_comm _ _),
          Nat.cast_nonneg (α := ℝ) K, sq_nonneg ‖u x - f x‖]
      · rw [indicator_of_notMem hxS, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (not_lt.mp hxS) (sq_nonneg _)
    have h_K_term : (K : ℝ) * ∫ x, ‖u x - f x‖ ^ 2 ∂π ≤ (ε / 4) ^ 2 := by
      have hle2 := h_uf_two_π
      rw [eLpNorm_two_eq_ofReal_sqrt_integral_norm_sq h_uf_lp_π,
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle2
      have h_pi_uf_sq : ∫ x, ‖u x - f x‖ ^ 2 ∂π ≤ (2 * δ) ^ 2 := by
        simpa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] using
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hle2 2
      have hδ_le : 2 * δ ≤ (ε / 4) / √((K : ℝ) + 1) :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two).trans_eq
          (by field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (K : ℝ) + 1)).ne'])
      have hsq_le : (2 * δ) ^ 2 ≤ (ε / 4) ^ 2 / ((K : ℝ) + 1) :=
        (pow_le_pow_left₀ (by positivity) hδ_le 2).trans_eq
          (by rw [div_pow, Real.sq_sqrt (by positivity)])
      calc (K : ℝ) * ∫ x, ‖u x - f x‖ ^ 2 ∂π
          ≤ ((K : ℝ) + 1) * (2 * δ) ^ 2 := mul_le_mul (by linarith) h_pi_uf_sq
              (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
        _ ≤ ((K : ℝ) + 1) * ((ε / 4) ^ 2 / ((K : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = (ε / 4) ^ 2 := mul_div_cancel₀ _ (by positivity)
    calc ∫ x, rn x * ‖u x - f x‖ ^ 2 ∂π
        ≤ ∫ x, ((K : ℝ) * ‖u x - f x‖ ^ 2 + C_sq * S.indicator rn x) ∂π :=
          integral_mono_ae h_int_rn_uf ((h_uf_sq_int_π.const_mul (K : ℝ)).add
            ((hrn_int.indicator hS_m).const_mul C_sq)) hpt_bound
      _ = (K : ℝ) * ∫ x, ‖u x - f x‖ ^ 2 ∂π + C_sq * ∫ x, S.indicator rn x ∂π := by
          rw [integral_add (h_uf_sq_int_π.const_mul (K : ℝ))
            ((hrn_int.indicator hS_m).const_mul C_sq), integral_const_mul, integral_const_mul]
      _ < (ε / 4) ^ 2 + (ε / 4) ^ 2 := add_lt_add_of_le_of_lt h_K_term hK
      _ ≤ (ε / 2) ^ 2 := by nlinarith
  refine ⟨f, hfA, ?_⟩
  rw [show g - f = (g - u) + (u - f) by ext x; simp only [Pi.sub_apply, Pi.add_apply]; ring]
  refine (eLpNorm_add_le one_le_two).trans_lt ((ENNReal.add_lt_add h_gu_lt ?_).trans_eq
    (by rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]))
  rw [eLpNorm_two_eq_ofReal_sqrt_integral_norm_sq h_uf_lp_ν,
    ENNReal.ofReal_lt_ofReal_iff (half_pos hε), ← Real.sqrt_sq (half_pos hε).le]
  exact Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) h_uf_sq_ν

/-- **Grönwall variance decay on $L^2(\mu P_T)$** (`arXiv:2607.05345v2`, Section 3,
lines 381--382): for `h : IsGeneratorAlgebra P L π A`, `[IsProbabilityMeasure μ]`,
`hμπ : μ ≪ π`, `hT : 0 ≤ T`, and any measurable `g : X → ℝ` with `MemLp g 2 ((P T) ∘ₘ μ)`,
`evariance (markovStepOp (P T) g) μ ≤
(let I := ∫⁻ s in Set.Ioc (0 : ℝ) T, poincareConst L A ((P s) ∘ₘ μ);
 if I = ⊤ then 0 else ENNReal.ofReal (Real.exp (-2 * I.toReal))) * evariance g ((P T) ∘ₘ μ)`. -/
theorem IsGeneratorAlgebra.evariance_markovStepOp_le
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμπ : μ ≪ π) {T : ℝ} (hT : 0 ≤ T) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_lp : MemLp g 2 ((P T) ∘ₘ μ)) :
    evariance (markovStepOp (P T) g) μ ≤
      (let I := ∫⁻ s in Set.Ioc (0 : ℝ) T, poincareConst L A ((P s) ∘ₘ μ);
       if I = ⊤ then 0 else ENNReal.ofReal (Real.exp (-2 * I.toReal))) *
        evariance g ((P T) ∘ₘ μ) := by
  have : IsProbabilityMeasure π := h.isProbabilityMeasure
  have : IsMarkovKernel (P T) := h.isMarkovSemigroup.isMarkovKernel hT
  have hcomp_ac : (P T) ∘ₘ μ ≪ π := h.absolutelyContinuous_comp hT hμπ
  let c : ℝ≥0∞ :=
    let I := ∫⁻ s in Set.Ioc (0 : ℝ) T, poincareConst L A ((P s) ∘ₘ μ)
    if I = ⊤ then 0 else ENNReal.ofReal (Real.exp (-2 * I.toReal))
  have hc_ne : c ≠ ⊤ := by dsimp only [c]; split_ifs <;> simp
  choose f hfA hf_near using fun n : ℕ ↦
    h.dense_memLp_two_of_ac hcomp_ac hg_meas hg_lp (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
  have hf_lp_comp : ∀ n, MemLp (f n) 2 ((P T) ∘ₘ μ) := fun n ↦
    h.memLp_two_of_mem_of_ac hcomp_ac (hfA n)
  have hf_tend_zero : Tendsto (fun n : ℕ ↦ eLpNorm (g - f n) 2 ((P T) ∘ₘ μ)) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ (hf_near n).le)
  have hPg_tend_zero : Tendsto
      (fun n : ℕ ↦ eLpNorm (markovStepOp (P T) g - markovStepOp (P T) (f n)) 2 μ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hf_tend_zero
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun n ↦ ?_)
    have hcomp_eq : ∀ {u : X → ℝ}, MemLp u 2 ((P T) ∘ₘ μ) →
        Integrable u (((P T) ∘ₖ Kernel.const Unit μ) ()) := fun hu ↦ by
      rw [← Measure.comp_eq_comp_const_apply]; exact hu.integrable one_le_two
    have hae_sub : markovStepOp (P T) g - markovStepOp (P T) (f n) =ᵐ[μ]
        markovStepOp (P T) (g - f n) := by
      filter_upwards [Measure.ae_integrable_of_integrable_comp (hcomp_eq hg_lp),
        Measure.ae_integrable_of_integrable_comp (hcomp_eq (hf_lp_comp n))] with x hxg hxf
      rw [Pi.sub_apply, markovStepOp_sub (P T) hxg hxf]
    rw [eLpNorm_congr_ae hae_sub]
    exact eLpNorm_markovStepOp_two_le_comp (hg_lp.sub (hf_lp_comp n))
  exact le_of_tendsto_of_tendsto
    (tendsto_evariance_of_tendsto_eLpNorm_two
      (Papers.arxiv_2607_05345.memLp_two_markovStepOp (P T) hg_lp)
      (fun n ↦ Papers.arxiv_2607_05345.memLp_two_markovStepOp (P T) (hf_lp_comp n))
      hPg_tend_zero)
    (ENNReal.Tendsto.const_mul
      (tendsto_evariance_of_tendsto_eLpNorm_two hg_lp hf_lp_comp hf_tend_zero) (Or.inr hc_ne))
    (Eventually.of_forall fun n ↦ h.evariance_markovStepOp_le_of_mem hμπ (hfA n) hT)

/-- Real-valued Grönwall variance decay on $L^2(\mu P_T)$ when the integrated generalized
Poincaré constant on `(0, T]` is finite. -/
theorem IsGeneratorAlgebra.variance_markovStepOp_le
    (h : IsGeneratorAlgebra P L π A) {μ : Measure X} [IsProbabilityMeasure μ]
    (hμπ : μ ≪ π) {T : ℝ} (hT : 0 ≤ T) {g : X → ℝ}
    (hg_meas : Measurable g) (hg_lp : MemLp g 2 ((P T) ∘ₘ μ))
    (hI : (∫⁻ s in Set.Ioc (0 : ℝ) T, poincareConst L A ((P s) ∘ₘ μ)) ≠ ⊤) :
    variance (markovStepOp (P T) g) μ ≤
      Real.exp (-2 *
        (∫⁻ s in Set.Ioc (0 : ℝ) T, poincareConst L A ((P s) ∘ₘ μ)).toReal) *
        variance g ((P T) ∘ₘ μ) := by
  have : IsMarkovKernel (P T) := h.isMarkovSemigroup.isMarkovKernel hT
  have hev := h.evariance_markovStepOp_le hμπ hT hg_meas hg_lp; dsimp only at hev
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hI,
    ← ofReal_variance (Papers.arxiv_2607_05345.memLp_two_markovStepOp (P T) hg_lp),
    ← ofReal_variance hg_lp, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hev
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le
    (variance_nonneg _ _))).mp hev

/-! ### 5. Lemma 1: Exponential Decay of Pearson $\chi^2$-Divergence -/

/-- **Lemma 1 (Exponential decay)**: for a Markov semigroup $(P_t)_{t \ge 0}$
with generator-algebra regularity `h : IsGeneratorAlgebra P L π A` and probability measures
$\nu \ll \mu \ll \pi$, for every $t \ge 0$,
`InformationTheory.chiSqDiv ((P t) ∘ₘ ν) ((P t) ∘ₘ μ) ≤
InformationTheory.chiSqDiv ν μ *
(let I := ∫⁻ s in Set.Ioc (0 : ℝ) t, poincareConst L A ((P s) ∘ₘ μ);
 if I = ⊤ then 0 else ENNReal.ofReal (Real.exp (-2 * I.toReal)))`. -/
theorem IsGeneratorAlgebra.chiSqDiv_comp_le_mul_exp_lintegral_poincareConst
    (h : IsGeneratorAlgebra P L π A) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνμ : ν ≪ μ) (hμπ : μ ≪ π) {t : ℝ} (ht : 0 ≤ t) :
    InformationTheory.chiSqDiv ((P t) ∘ₘ ν) ((P t) ∘ₘ μ) ≤
      InformationTheory.chiSqDiv ν μ *
        (let I := ∫⁻ s in Set.Ioc (0 : ℝ) t, poincareConst L A ((P s) ∘ₘ μ);
         if I = ⊤ then 0 else ENNReal.ofReal (Real.exp (-2 * I.toReal))) := by
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht
  exact chiSqDiv_comp_le_mul_of_evariance_markovStepOp_le hνμ
    (fun g hg_meas hg_lp ↦ h.evariance_markovStepOp_le hμπ ht hg_meas hg_lp)

/-- Real-valued form of Lemma 1 when `InformationTheory.chiSqDiv ν μ < ∞` and
the integrated generalized Poincaré constant along `(0, t]` is finite. -/
theorem IsGeneratorAlgebra.toReal_chiSqDiv_comp_le_mul_exp
    (h : IsGeneratorAlgebra P L π A) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνμ : ν ≪ μ) (hμπ : μ ≪ π) {t : ℝ} (ht : 0 ≤ t)
    (hχ : InformationTheory.chiSqDiv ν μ ≠ ⊤)
    (hI : (∫⁻ s in Set.Ioc (0 : ℝ) t, poincareConst L A ((P s) ∘ₘ μ)) ≠ ⊤) :
    (InformationTheory.chiSqDiv ((P t) ∘ₘ ν) ((P t) ∘ₘ μ)).toReal ≤
      (InformationTheory.chiSqDiv ν μ).toReal *
        Real.exp (-2 *
          (∫⁻ s in Set.Ioc (0 : ℝ) t, poincareConst L A ((P s) ∘ₘ μ)).toReal) := by
  have : IsMarkovKernel (P t) := h.isMarkovSemigroup.isMarkovKernel ht
  have hle := h.chiSqDiv_comp_le_mul_exp_lintegral_poincareConst hνμ hμπ ht; dsimp only at hle
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hI] at hle
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hχ ENNReal.ofReal_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr

/-- Local Poincaré constant corollary of Lemma 1: for
$\gamma_\star = (\mathrm{localPoincareConst}\;P\;L\;A\;\mu).\mathrm{toReal}$ and all $t \ge 0$,
$\chi^2(\nu P_t \Vert \mu P_t) \le \chi^2(\nu \Vert \mu)\,\exp(-2 \gamma_\star t)$. -/
theorem IsGeneratorAlgebra.chiSqDiv_comp_le_mul_exp_localPoincareConst
    (h : IsGeneratorAlgebra P L π A) {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hνμ : ν ≪ μ) (hμπ : μ ≪ π) {t : ℝ} (ht : 0 ≤ t) :
    InformationTheory.chiSqDiv ((P t) ∘ₘ ν) ((P t) ∘ₘ μ) ≤
      InformationTheory.chiSqDiv ν μ *
        (if localPoincareConst P L A μ = ⊤ ∧ 0 < t then 0
         else ENNReal.ofReal (Real.exp (-2 * (localPoincareConst P L A μ).toReal * t))) := by
  set γ_star : ℝ≥0∞ := localPoincareConst P L A μ
  have h_lower : γ_star * ENNReal.ofReal t ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) t, poincareConst L A ((P s) ∘ₘ μ) := by
    have hconst : ∫⁻ _ in Set.Ioc (0 : ℝ) t, γ_star = γ_star * ENNReal.ofReal t := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    rw [← hconst]; exact setLIntegral_mono' measurableSet_Ioc fun s hs ↦
      localPoincareConst_le_poincareConst P L A μ hs.1
  have hle := h.chiSqDiv_comp_le_mul_exp_lintegral_poincareConst hνμ hμπ ht; dsimp only at hle
  refine hle.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
  split_ifs with hI htop htop
  · exact zero_le
  · exact zero_le
  · exfalso
    have hI_top : (∫⁻ s in Set.Ioc (0 : ℝ) t, poincareConst L A ((P s) ∘ₘ μ)) = ⊤ :=
      top_unique ((by rw [htop.1, ENNReal.top_mul (ENNReal.ofReal_pos.mpr htop.2).ne'] :
        (⊤ : ℝ≥0∞) ≤ γ_star * ENNReal.ofReal t).trans h_lower)
    exact hI hI_top
  · refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have htr := ENNReal.toReal_mono hI h_lower
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at htr; linarith

end Papers.arxiv_2607_05345

end
