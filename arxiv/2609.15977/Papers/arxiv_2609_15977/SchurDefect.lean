
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Su, Yang Xu, Guangyue Han, "A
   Hardy-Space Proof of the Filter-Only Gaussian Feedback-Capacity Formula", arXiv:2609.15977,
   https://arxiv.org/abs/2609.15977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15977.SzegoOuter

import PaperLib.Analysis.CoronaCauchyBeltrami.GleasonHardy
import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Section 2.1: Spectral Factorization and the Schur Defect (Lemma 2.2)

This module formalizes Section 2.1 (*Spectral Factorization and the Schur Defect*, Lemma 2.2)
of Jun Su, Yang Xu, and Guangyue Han,
*"A Hardy-Space Proof of the Filter-Only Gaussian Feedback-Capacity Formula"*
(`arXiv:2609.15977v2`).

## Main definitions and results

- `Papers.«arxiv-2609.15977».noiseOuterFactor`: the normalized Szegő outer spectral factor
  $H = \mathcal{O}_{S_Z} \in \mathcal{H}^2$ of the noise SDF $S_Z$ under the Paley–Wiener condition
  (Eq. (2)), together with its boundary modulus, origin value, outerness, and real
  Taylor coefficients (`hasRealTaylorCoeffs_noiseOuterFactor`).
- `Papers.«arxiv-2609.15977».ae_ne_zero_of_ne_zero` and
  `Papers.«arxiv-2609.15977».integrable_log_norm_of_ne_zero`: Rudin's Theorem 17.17
  (Eq. (21)), proving that every nonzero $F \in \mathcal{H}^2$ satisfies
  $\log |F(e^{i\theta})| \in L^1(\mathbb{T})$ and $F(e^{i\theta}) \ne 0$ a.e. on $\mathbb{T}$.
- `Papers.«arxiv-2609.15977».filterHardyProduct`: the Hardy product
  $F = (1 + B) H \in \mathcal{H}^2$ (Lemma 2.2) for a real strictly causal filter $B$
  with finite weighted noise power $\int_{\mathbb{T}} |B|^2 S_Z \, d\mu < \infty$, satisfying
  $F(z) = (1 + B(z)) H(z)$ on $\mathbb{D}$, $F(0) = H(0) > 0$, real Taylor coefficients, and
  $\|F - H\|_2^2 = \mathcal{P}(0, B)$.
- `Papers.«arxiv-2609.15977».integrable_outputSDF`,
  `Papers.«arxiv-2609.15977».ae_pos_outputSDF`,
  `Papers.«arxiv-2609.15977».integrable_log_outputSDF`,
  `Papers.«arxiv-2609.15977».satisfiesPaleyWiener_outputSDF`,
  `Papers.«arxiv-2609.15977».isNoiseSDF_outputSDF`, and
  `Papers.«arxiv-2609.15977».outputOuterFactor`: Paley–Wiener condition, evenness, and normalized
  outer spectral factor $G = \mathcal{O}_{S_Y} \in \mathcal{H}^2$ for the output SDF $S_Y$
  (Eqs. (20)–(24)).
- `Papers.«arxiv-2609.15977».schurRatio`: the Schur multiplier $\phi = F / G \in
  \mathcal{H}^\infty(\mathbb{T})$ (Lemma 2.2, Eq. (25)), with
  $\|\phi\|_\infty \le 1$, $T_\phi G = F$, real Taylor coefficients, and
  $\phi(0) = H(0) / G(0) \in (0, 1]$ (Eq. (33)).
- `Papers.«arxiv-2609.15977».lemma_SY_schur_defect` (Eq. (17)),
  `Papers.«arxiv-2609.15977».lemma_SY_rate_eq` (Eq. (18)),
  `Papers.«arxiv-2609.15977».lemma_SY_power_eq` (Eq. (19)), and
  `Papers.«arxiv-2609.15977».ae_eq_zero_iff_isInnerMultiplier` (Section 2.1).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate

namespace Papers.arxiv_2609_15977

/-! ### Private Circle, Radial, and Poisson Kernel Helpers -/

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma volume_eq_μT : (volume : Measure UnitAddCircle) = μT := by
  simp [μT_def, AddCircle.volume_eq_smul_haarAddCircle]

private lemma cont_toC : Continuous toC :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private lemma integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddCircle → E} (hf : Continuous f) : Integrable f μT :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma mul_toC_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * toC t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0]
  exact hr1

private lemma cont_pk {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Continuous (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s)) :=
  (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
    (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous cont_toC
    fun _ ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]

private lemma pk_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) (s : UnitAddCircle) :
    0 ≤ poissonKernel 0 w (toC s) :=
  TauCeti.poissonKernel_nonneg (by simpa [toC, Circle.norm_coe] using hw)

private lemma integral_pk {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) ∂μT = 1 := by
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 w) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  rw [μT_def, h]; exact TauCeti.circleAverage_poissonKernel (by simpa using hw)

private lemma integrable_pk_mul {g : UnitAddCircle → ℝ} (hg : Integrable g μT) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s) * g s) μT := by
  have hK := cont_pk hw
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact (hg.norm.const_mul MK).mono' (hK.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))

private lemma pk_symm {r : ℝ} (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * toC t) (toC s) =
      poissonKernel 0 ((r : ℂ) * toC s) (toC t) := by
  let z : Circle := AddCircle.toCircle s
  let ζ : Circle := AddCircle.toCircle t
  change poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (z : ℂ) =
    poissonKernel 0 ((r : ℂ) * (z : ℂ)) (ζ : ℂ)
  simp only [poissonKernel_def, sub_zero, norm_mul, Circle.norm_coe, mul_one]; congr 2
  have hfac (a b : Circle) :
      (a : ℂ) - (r : ℂ) * (b : ℂ) = (b : ℂ) * ((a : ℂ) * starRingEnd ℂ (b : ℂ) - (r : ℂ)) := by
    have hb : (b : ℂ) * starRingEnd ℂ (b : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]; norm_num
    linear_combination -(a : ℂ) * hb
  rw [hfac z ζ, hfac ζ z, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul,
    ← Complex.norm_conj ((z : ℂ) * starRingEnd ℂ (ζ : ℂ) - (r : ℂ)), map_sub, map_mul,
    Complex.conj_ofReal, starRingEnd_self_apply, mul_comm]

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith

private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)

private lemma ae_tendsto_diskFunction (x : TauCeti.HardySpace) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      Tendsto (fun n : ℕ ↦ x.diskFunction ((radialSeq n : ℂ) * toC t))
        atTop (𝓝 ((x : L2T) t)) := by
  have hInt : Integrable (fun s : UnitAddCircle ↦ ((x : L2T) s)) μT :=
    (Lp.memLp (x : L2T)).integrable one_le_two
  have hRe : Integrable (fun s : UnitAddCircle ↦ (((x : L2T) s)).re) μT :=
    Complex.reCLM.integrable_comp hInt
  have hIm : Integrable (fun s : UnitAddCircle ↦ (((x : L2T) s)).im) μT :=
    Complex.imCLM.integrable_comp hInt
  have hRe_ae : ∀ᵐ t : UnitAddCircle ∂μT,
      Tendsto (fun r : ℝ ↦ (herglotzIntegral (fun s ↦ (((x : L2T) s)).re)
        ((r : ℂ) * toC t)).re) (𝓝[<] (1 : ℝ)) (𝓝 ((((x : L2T) t)).re)) :=
    ae_tendsto_re_herglotzIntegral hRe
  have hIm_ae : ∀ᵐ t : UnitAddCircle ∂μT,
      Tendsto (fun r : ℝ ↦ (herglotzIntegral (fun s ↦ (((x : L2T) s)).im)
        ((r : ℂ) * toC t)).re) (𝓝[<] (1 : ℝ)) (𝓝 ((((x : L2T) t)).im)) :=
    ae_tendsto_re_herglotzIntegral hIm
  have hint_smul : ∀ {w : ℂ}, w ∈ Metric.ball (0 : ℂ) 1 →
      Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s) • ((x : L2T) s)) μT :=
    fun {w} hw ↦ by
      have hK := cont_pk hw
      obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
      exact (hInt.norm.const_mul MK).mono' (hK.aestronglyMeasurable.smul hInt.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))
  filter_upwards [hRe_ae, hIm_ae] with t htRe htIm
  have hRe_seq : Tendsto (fun n : ℕ ↦ (x.diskFunction ((radialSeq n : ℂ) * toC t)).re)
      atTop (𝓝 (((x : L2T) t)).re) :=
    (htRe.comp tendsto_radialSeq_nhdsLT).congr fun n ↦ by
      have hw := mul_toC_mem_ball (radialSeq_pos n).le (radialSeq_lt_one n) t
      dsimp only [Function.comp_apply]
      rw [re_herglotzIntegral hRe hw, x.diskFunction_eq_integral_poissonKernel hw,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint_smul hw)]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp)
  have hIm_seq : Tendsto (fun n : ℕ ↦ (x.diskFunction ((radialSeq n : ℂ) * toC t)).im)
      atTop (𝓝 (((x : L2T) t)).im) :=
    (htIm.comp tendsto_radialSeq_nhdsLT).congr fun n ↦ by
      have hw := mul_toC_mem_ball (radialSeq_pos n).le (radialSeq_lt_one n) t
      dsimp only [Function.comp_apply]
      rw [re_herglotzIntegral hIm hw, x.diskFunction_eq_integral_poissonKernel hw,
        ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm (hint_smul hw)]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp)
  simpa only [Complex.re_add_im] using
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hRe_seq).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hIm_seq).mul_const Complex.I)).congr
      fun n ↦ Complex.re_add_im (x.diskFunction ((radialSeq n : ℂ) * toC t))

private lemma exists_bounded_outer_multiplier {u : UnitAddCircle → ℝ} (hu : Integrable u μT)
    {M : ℝ} (hM : ∀ᵐ s ∂μT, u s ≤ M) :
    ∃ m : LinfT, m ∈ TauCeti.hardyMultiplierAlgebra ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (TauCeti.toeplitz m (TauCeti.hardyBasis 0)).diskFunction z =
          Complex.exp (herglotzIntegral u z)) ∧
      (∀ᵐ t ∂μT, ‖(m : UnitAddCircle → ℂ) t‖ = Real.exp (u t)) := by
  have hPW_u : SatisfiesPaleyWiener (fun s ↦ Real.exp (2 * u s)) := by
    refine ⟨?_, Eventually.of_forall fun _ ↦ Real.exp_pos _, ?_⟩
    · refine (integrable_const (Real.exp (2 * M))).mono'
        (Real.continuous_exp.comp_aestronglyMeasurable
          (hu.const_mul 2).aestronglyMeasurable)
        (hM.mono fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      linarith
    · simp_rw [Real.log_exp]
      exact hu.const_mul 2
  let H_u := szegoOuter (fun s ↦ Real.exp (2 * u s)) hPW_u
  have hH_disk : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      H_u.diskFunction z = Complex.exp (herglotzIntegral u z) := fun z hz ↦ by
    rw [diskFunction_szegoOuter hPW_u hz, szegoOuterDisk_def]
    simp_rw [Real.log_exp]
    rw [herglotzIntegral_const_mul, ← mul_assoc]
    norm_num
  have hH_bd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖H_u.diskFunction z‖ ≤ Real.exp M := fun z hz ↦ by
    rw [hH_disk z hz, Complex.norm_exp, Real.exp_le_exp]
    exact re_herglotzIntegral_le hu hM hz
  have hH_ae_norm : ∀ᵐ t ∂μT, ‖((H_u : L2T) t)‖ = Real.exp (u t) := by
    filter_upwards [ae_norm_sq_szegoOuter hPW_u] with t ht
    have hsq : ‖((H_u : L2T) t)‖ ^ 2 = Real.exp (u t) ^ 2 := by
      rw [ht, sq, ← Real.exp_add]; ring_nf
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq
  have hMemLp : MemLp (fun t : UnitAddCircle ↦ ((H_u : L2T) t)) ∞ μT :=
    memLp_top_of_bound (Lp.memLp (H_u : L2T)).aestronglyMeasurable (Real.exp M)
      (by filter_upwards [hH_ae_norm, hM] with t ht hMt
          rw [ht, Real.exp_le_exp]; exact hMt)
  obtain ⟨m, hm_ae⟩ : ∃ m : LinfT,
      ((m : UnitAddCircle → ℂ)) =ᵐ[μT] fun t : UnitAddCircle ↦ ((H_u : L2T) t) :=
    ⟨hMemLp.toLp _, hMemLp.coeFn_toLp⟩
  have hspec := TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (M := max (Real.exp M) 0) H_u.differentiableOn_diskFunction
    (fun z hz ↦ (hH_bd z hz).trans (le_max_left _ _))
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq (a := m)
    (by filter_upwards [ae_tendsto_diskFunction H_u, hm_ae] with t hseq hm_t
        rw [hm_t]; exact hseq)
  refine ⟨m, hspec.1, fun z hz ↦ (hspec.2 z hz).trans (hH_disk z hz), ?_⟩
  filter_upwards [hm_ae, hH_ae_norm] with t hm_t hnorm_t
  rw [hm_t, hnorm_t]

/-! ### 1. Noise Outer Spectral Factor $H = \mathcal{O}_{S_Z}$ -/

/-- **The Noise Outer Spectral Factor** $H = \mathcal{O}_{S_Z} \in \mathcal{H}^2$ (Lemma 2.2),
defined as the normalized Szegő outer factor of the noise spectral density $S_Z$ under
the Paley–Wiener condition (Eq. (2)). -/
def noiseOuterFactor (S_Z : UnitAddCircle → ℝ) (hPW : SatisfiesPaleyWiener S_Z) :
    TauCeti.HardySpace :=
  szegoOuter S_Z hPW

/-- Explicit unfolding of `noiseOuterFactor`. -/
theorem noiseOuterFactor_def (S_Z : UnitAddCircle → ℝ) (hPW : SatisfiesPaleyWiener S_Z) :
    noiseOuterFactor S_Z hPW = szegoOuter S_Z hPW := (rfl)

/-- If $S_Z$ is a valid noise SDF satisfying the Paley–Wiener condition, then
$H = \mathcal{O}_{S_Z}$ has real Taylor coefficients (Lemma 2.2, line 209 & line 318). -/
theorem hasRealTaylorCoeffs_noiseOuterFactor {S_Z : UnitAddCircle → ℝ}
    (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z) :
    HasRealTaylorCoeffs (noiseOuterFactor S_Z hPW) :=
  hasRealTaylorCoeffs_szegoOuter hPW hSD.2.2

/-- Boundary spectral factorization $|H(e^{i\theta})|^2 = S_Z(e^{i\theta})$ a.e. on $\mathbb{T}$. -/
theorem ae_norm_sq_noiseOuterFactor {S_Z : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S_Z) :
    ∀ᵐ t : UnitAddCircle ∂μT, ‖((noiseOuterFactor S_Z hPW : L2T) t)‖ ^ 2 = S_Z t :=
  ae_norm_sq_szegoOuter hPW

/-- The $\mathcal{H}^2$ norm squared of $H = \mathcal{O}_{S_Z}$ equals
$\int_{\mathbb{T}} S_Z \, d\mu$. -/
theorem norm_sq_noiseOuterFactor {S_Z : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S_Z) :
    ‖noiseOuterFactor S_Z hPW‖ ^ 2 = ∫ s : UnitAddCircle, S_Z s ∂μT :=
  norm_sq_szegoOuter hPW

/-- Value of $H(0) = \exp(\frac{1}{2}\int_{\mathbb{T}} \log S_Z \, d\mu) > 0$ (line 341). -/
theorem diskFunction_noiseOuterFactor_zero {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) :
    (noiseOuterFactor S_Z hPW).diskFunction 0 =
      ((Real.exp ((1 / 2 : ℝ) * ∫ s : UnitAddCircle, Real.log (S_Z s) ∂μT) : ℝ) : ℂ) :=
  diskFunction_szegoOuter_zero hPW

/-- The real part of $H(0)$ is $\exp(\frac{1}{2}\int_{\mathbb{T}} \log S_Z \, d\mu)$. -/
theorem re_diskFunction_noiseOuterFactor_zero {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) :
    ((noiseOuterFactor S_Z hPW).diskFunction 0).re =
      Real.exp ((1 / 2 : ℝ) * ∫ s : UnitAddCircle, Real.log (S_Z s) ∂μT) :=
  re_diskFunction_szegoOuter_zero hPW

/-- Positivity of $H(0)$: $\mathrm{Re} H(0) > 0$ (line 341). -/
theorem re_diskFunction_noiseOuterFactor_zero_pos {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) :
    0 < ((noiseOuterFactor S_Z hPW).diskFunction 0).re :=
  re_diskFunction_szegoOuter_zero_pos hPW

/-- The noise outer factor $H = \mathcal{O}_{S_Z}$ is an outer function in $\mathcal{H}^2$. -/
theorem isOuterHardy_noiseOuterFactor {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) :
    TauCeti.IsOuterHardy (noiseOuterFactor S_Z hPW) :=
  isOuterHardy_szegoOuter hPW

/-! ### 2. Rudin Theorem 17.17 (Eq. (21)) for Nonzero $F \in \mathcal{H}^2$ -/

private lemma exists_outer_factor_norm_eq_damped {F : TauCeti.HardySpace} (hF : F ≠ 0) :
    let u : UnitAddCircle → ℝ := fun t ↦ -Real.log (1 + ‖((F : L2T) t)‖)
    Integrable u μT ∧
      ∃ v : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1),
        Complex.IsOuterElement v ∧
        ∀ᵐ t : UnitAddCircle ∂μT,
          ‖Complex.radialBoundaryValue v t‖ = Real.exp (u t) * ‖((F : L2T) t)‖ := by
  intro u
  have hF_int : Integrable (fun t : UnitAddCircle ↦ ‖((F : L2T) t)‖) μT :=
    ((Lp.memLp (F : L2T)).integrable one_le_two).norm
  have hu_le0 : ∀ t : UnitAddCircle, u t ≤ 0 := fun t ↦ by
    dsimp only [u]
    linarith [Real.log_nonneg (by linarith [norm_nonneg ((F : L2T) t)] :
      (1 : ℝ) ≤ 1 + ‖((F : L2T) t)‖)]
  have hu_int : Integrable u μT := by
    refine hF_int.mono'
      (Real.measurable_log.comp_aemeasurable
        (aemeasurable_const.add hF_int.aemeasurable)).neg.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only [u]
    rw [Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Real.log_nonneg (by linarith [norm_nonneg ((F : L2T) t)]))]
    exact (Real.log_le_sub_one_of_pos (by linarith [norm_nonneg ((F : L2T) t)])).trans
      (by linarith)
  refine ⟨hu_int, ?_⟩
  obtain ⟨m, hm_alg, hm_disk, hm_norm⟩ := exists_bounded_outer_multiplier hu_int
    (M := 0) (Eventually.of_forall hu_le0)
  let G := TauCeti.toeplitz m F
  have hG_coe : (((G : TauCeti.HardySpace) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ (m : UnitAddCircle → ℂ) t * ((F : L2T) t) := by
    dsimp only [G]
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hm_alg F]
    exact (Lp.multiplicationOperator_ae m (F : L2T)).mono fun t ht ↦
      ht.trans (smul_eq_mul _ _)
  have hG_ae_norm : ∀ᵐ t ∂μT, ‖((G : L2T) t)‖ = Real.exp (u t) * ‖((F : L2T) t)‖ := by
    filter_upwards [hG_coe, hm_norm] with t hct hmt
    rw [hct, norm_mul, hmt]
  have hG_ae_le1 : ∀ᵐ t ∂μT, ‖((G : L2T) t)‖ ≤ 1 := by
    filter_upwards [hG_ae_norm] with t ht
    rw [ht]
    dsimp only [u]
    have hpos : 0 < 1 + ‖((F : L2T) t)‖ := by linarith [norm_nonneg ((F : L2T) t)]
    rw [Real.exp_neg, Real.exp_log hpos, inv_mul_le_iff₀ hpos]
    linarith
  have hG_disk_le1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G.diskFunction z‖ ≤ 1 := fun z hz ↦ by
    rw [G.diskFunction_eq_integral_poissonKernel hz]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_ae
      ((integrable_pk_mul ((Lp.memLp (G : L2T)).integrable one_le_two).norm hz).congr
        (Eventually.of_forall fun s ↦ by
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (pk_nonneg (mem_ball_zero_iff.mp hz).le s)]))
      (integrable_of_continuous (cont_pk hz))
      (hG_ae_le1.mono fun s hs ↦ ?_)).trans_eq (integral_pk hz)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (pk_nonneg (mem_ball_zero_iff.mp hz).le s)]
    exact mul_le_of_le_one_right (pk_nonneg (mem_ball_zero_iff.mp hz).le s) hs
  have hG_bh : Complex.IsBoundedHolomorphicOn (Metric.ball (0 : ℂ) 1) G.diskFunction :=
    ⟨G.differentiableOn_diskFunction, 1, zero_le_one, hG_disk_le1⟩
  let M : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) := Complex.toHInftyBanachAlg hG_bh
  have hM_ne : M ≠ 0 := fun hM0 ↦ hF <|
    (TauCeti.HardySpace.eqOn_diskFunction_zero_iff F).mp fun z hz ↦ by
      have hz0 : G.diskFunction z = 0 :=
        congrArg (fun H : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1) ↦ H.1 ⟨z, hz⟩) hM0
      dsimp only [G] at hz0
      rw [TauCeti.diskFunction_toeplitz_apply hm_alg F (mem_ball_zero_iff.mp hz),
        hm_disk z hz] at hz0
      exact (mul_eq_zero.mp hz0).resolve_left (Complex.exp_ne_zero _)
  obtain ⟨C, v, hC_in, hv_out, hM_fac⟩ := Complex.exists_inner_outer_mul_eq hM_ne
  refine ⟨v, hv_out, ?_⟩
  have hfatou_M : ∀ᵐ t : UnitAddCircle ∂μT,
      ∃ L : ℂ, Complex.HasRadialBoundaryLimitAt M t L := by
    rw [← volume_eq_μT]; exact Complex.fatouRadialLimitProperty M
  have hC_lim : ∀ᵐ t : UnitAddCircle ∂μT,
      ∃ L : ℂ, Complex.HasRadialBoundaryLimitAt C t L ∧ ‖L‖ = 1 := by
    rw [← volume_eq_μT]; exact hC_in.2
  have hv_lim : ∀ᵐ t : UnitAddCircle ∂μT,
      ∃ L : ℂ, Complex.HasRadialBoundaryLimitAt v t L := by
    rw [← volume_eq_μT]; exact hv_out.2.1
  filter_upwards [hfatou_M, hC_lim, hv_lim, ae_tendsto_diskFunction G, hG_ae_norm]
    with t ⟨LM, hLM⟩ ⟨LC, hLC, hLC_norm⟩ ⟨Lv, hLv⟩ hG_seq hG_norm_t
  have hLM_eq_G : LM = ((G : L2T) t) := by
    have hseqM : Tendsto (fun n : ℕ ↦ G.diskFunction ((radialSeq n : ℂ) * toC t))
        atTop (𝓝 LM) :=
      ((Complex.hasRadialBoundaryLimitAt_iff.mp hLM).comp tendsto_radialSeq_nhdsLT).congr
        fun n ↦ by
          have hw := mul_toC_mem_ball (radialSeq_pos n).le (radialSeq_lt_one n) t
          simp only [Function.comp_apply, Complex.bcfZeroExtend_of_mem _ hw]
          rfl
    exact tendsto_nhds_unique hseqM hG_seq
  have hM_mul_lim : Complex.HasRadialBoundaryLimitAt M t (LC * Lv) := by
    rw [hM_fac]; exact hLC.mul hLv
  have hLM_mul : LM = LC * Lv := by
    rw [← hLM.radialBoundaryValue_eq, ← hM_mul_lim.radialBoundaryValue_eq]
  calc ‖Complex.radialBoundaryValue v t‖
      = 1 * ‖Lv‖ := by rw [hLv.radialBoundaryValue_eq, one_mul]
    _ = ‖LC * Lv‖ := by rw [← hLC_norm, norm_mul]
    _ = ‖((G : L2T) t)‖ := by rw [← hLM_mul, hLM_eq_G]
    _ = Real.exp (u t) * ‖((F : L2T) t)‖ := hG_norm_t

/-- **Rudin's Theorem 17.17 (Boundary Nonvanishing)** (Eq. (21)):
every nonzero Hardy function $F \in \mathcal{H}^2$ has nonvanishing boundary values almost
everywhere on $\mathbb{T}$. -/
theorem ae_ne_zero_of_ne_zero {F : TauCeti.HardySpace} (hF : F ≠ 0) :
    ∀ᵐ t : UnitAddCircle ∂μT, ((F : L2T) t) ≠ 0 := by
  obtain ⟨_, v, hv_out, hv_norm⟩ := exists_outer_factor_norm_eq_damped hF
  have hv_ne : ∀ᵐ t : UnitAddCircle ∂μT, Complex.radialBoundaryValue v t ≠ 0 := by
    rw [← volume_eq_μT]; exact hv_out.2.2.1
  filter_upwards [hv_ne, hv_norm] with t hvt hnt hF0
  rw [hF0, norm_zero, mul_zero] at hnt
  exact hvt (norm_eq_zero.mp hnt)

/-- **Rudin's Theorem 17.17 (Logarithmic Integrability)** (Eq. (21)):
for every nonzero Hardy function $F \in \mathcal{H}^2$,
$\log |F(e^{i\theta})| \in L^1(\mathbb{T})$. -/
theorem integrable_log_norm_of_ne_zero {F : TauCeti.HardySpace} (hF : F ≠ 0) :
    Integrable (fun t : UnitAddCircle ↦ Real.log ‖((F : L2T) t)‖) μT := by
  obtain ⟨hu_int, v, hv_out, hv_norm⟩ := exists_outer_factor_norm_eq_damped hF
  have hv_log_int : Integrable (fun t : UnitAddCircle ↦
      Real.log ‖Complex.radialBoundaryValue v t‖) μT := by
    rw [← volume_eq_μT]; exact hv_out.2.2.2.1
  have hv_ne : ∀ᵐ t : UnitAddCircle ∂μT, Complex.radialBoundaryValue v t ≠ 0 := by
    rw [← volume_eq_μT]; exact hv_out.2.2.1
  refine (hv_log_int.sub hu_int).congr ?_
  filter_upwards [hv_ne, hv_norm] with t hvt hnt
  have hF_pos : 0 < ‖((F : L2T) t)‖ := by
    by_contra hnot
    have h0 : ‖((F : L2T) t)‖ = 0 := le_antisymm (not_lt.mp hnot) (norm_nonneg _)
    rw [h0, mul_zero] at hnt
    exact hvt (norm_eq_zero.mp hnt)
  change Real.log ‖Complex.radialBoundaryValue v t‖ - (-Real.log (1 + ‖((F : L2T) t)‖)) =
    Real.log ‖((F : L2T) t)‖
  rw [hnt, Real.log_mul (Real.exp_pos _).ne' hF_pos.ne', Real.log_exp]
  ring

/-! ### 3. The Filter Hardy Product $F = (1 + B) H \in \mathcal{H}^2$ (Lemma 2.2) -/

private lemma integrable_one_add_filter_norm_sq_mul {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hB : IsRealStrictlyCausalFilter S_Z B) :
    Integrable (fun t : UnitAddCircle ↦ ‖(1 : ℂ) + ((B : L2T) t)‖ ^ 2 * S_Z t) μT := by
  have hBound : Integrable (fun t : UnitAddCircle ↦
      2 * S_Z t + 2 * (‖((B : L2T) t)‖ ^ 2 * S_Z t)) μT :=
    (hPW.1.const_mul 2).add (hB.2.const_mul 2)
  have hmeas : AEStronglyMeasurable
      (fun t : UnitAddCircle ↦ ‖(1 : ℂ) + ((B : L2T) t)‖ ^ 2 * S_Z t) μT :=
    ((((aestronglyMeasurable_const.add
      (Lp.memLp (B : L2T)).aestronglyMeasurable).norm).pow 2).mul hPW.1.aestronglyMeasurable)
  refine hBound.mono' hmeas (hPW.2.1.mono fun t hSt ↦ ?_)
  have htri : ‖(1 : ℂ) + ((B : L2T) t)‖ ≤ 1 + ‖((B : L2T) t)‖ := by
    simpa using norm_add_le (1 : ℂ) ((B : L2T) t)
  have hsq : ‖(1 : ℂ) + ((B : L2T) t)‖ ^ 2 ≤ 2 * (1 + ‖((B : L2T) t)‖ ^ 2) := by
    have h1 : ‖(1 : ℂ) + ((B : L2T) t)‖ ^ 2 ≤ (1 + ‖((B : L2T) t)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖((B : L2T) t)‖ - 1)]
  change ‖‖(1 : ℂ) + ((B : L2T) t)‖ ^ 2 * S_Z t‖ ≤
    2 * S_Z t + 2 * (‖((B : L2T) t)‖ ^ 2 * S_Z t)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hSt.le)]
  nlinarith

private lemma norm_sq_poissonIntegral_le {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1)
    {φ : UnitAddCircle → ℝ} (hφ_int : Integrable φ μT)
    (hφ_sq_int : Integrable (fun s ↦ φ s ^ 2) μT) :
    (∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * φ s ∂μT) ^ 2 ≤
      ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * φ s ^ 2 ∂μT := by
  set I : ℝ := ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * φ s ∂μT
  have hK := integrable_of_continuous (cont_pk hw)
  have hKφ := integrable_pk_mul hφ_int hw
  have hKφ2 := integrable_pk_mul hφ_sq_int hw
  have h1 : Integrable (fun s : UnitAddCircle ↦
      poissonKernel 0 w (toC s) * φ s ^ 2 -
        (2 * I) * (poissonKernel 0 w (toC s) * φ s)) μT :=
    hKφ2.sub (hKφ.const_mul (2 * I))
  have h2 : Integrable (fun s : UnitAddCircle ↦
      I ^ 2 * poissonKernel 0 w (toC s)) μT :=
    hK.const_mul (I ^ 2)
  have hnn : 0 ≤ ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * (φ s - I) ^ 2 ∂μT :=
    integral_nonneg fun s ↦ mul_nonneg (pk_nonneg (mem_ball_zero_iff.mp hw).le s) (sq_nonneg _)
  have hIntEq : ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * (φ s - I) ^ 2 ∂μT =
      (∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * φ s ^ 2 ∂μT) - I ^ 2 := by
    calc ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * (φ s - I) ^ 2 ∂μT
        = ∫ s : UnitAddCircle,
            ((poissonKernel 0 w (toC s) * φ s ^ 2 -
              (2 * I) * (poissonKernel 0 w (toC s) * φ s)) +
              I ^ 2 * poissonKernel 0 w (toC s)) ∂μT :=
          integral_congr_ae (Eventually.of_forall fun s ↦ by ring)
      _ = (∫ s : UnitAddCircle,
            (poissonKernel 0 w (toC s) * φ s ^ 2 -
              (2 * I) * (poissonKernel 0 w (toC s) * φ s)) ∂μT) +
            ∫ s : UnitAddCircle, I ^ 2 * poissonKernel 0 w (toC s) ∂μT :=
          integral_add h1 h2
      _ = (∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * φ s ^ 2 ∂μT) -
            (2 * I) * (∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * φ s ∂μT) +
            I ^ 2 * (∫ s : UnitAddCircle, poissonKernel 0 w (toC s) ∂μT) := by
          rw [integral_sub hKφ2 (hKφ.const_mul (2 * I)), integral_const_mul, integral_const_mul]
      _ = (∫ s : UnitAddCircle, poissonKernel 0 w (toC s) * φ s ^ 2 ∂μT) - I ^ 2 := by
          rw [integral_pk hw]; dsimp only [I]; ring
  linarith

private lemma norm_sq_filterHardyProduct_disk_le_poissonIntegral
    {S_Z : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S_Z)
    {B : TauCeti.HardySpace} (hB : IsRealStrictlyCausalFilter S_Z B)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(1 + B.diskFunction z) * (noiseOuterFactor S_Z hPW).diskFunction z‖ ^ 2 ≤
      ∫ s : UnitAddCircle,
        poissonKernel 0 z (toC s) * (‖(1 : ℂ) + ((B : L2T) s)‖ ^ 2 * S_Z s) ∂μT := by
  let H := noiseOuterFactor S_Z hPW
  have hB_int : Integrable (fun s : UnitAddCircle ↦ ‖((B : L2T) s)‖) μT :=
    ((Lp.memLp (B : L2T)).integrable one_le_two).norm
  let wk : ℕ → UnitAddCircle → ℝ := fun k s ↦
    -Real.log (1 + ‖((B : L2T) s)‖ / ((k : ℝ) + 1))
  have hwk_le0 (k : ℕ) (s : UnitAddCircle) : wk k s ≤ 0 := by
    dsimp only [wk]
    have h1 : (1 : ℝ) ≤ 1 + ‖((B : L2T) s)‖ / ((k : ℝ) + 1) := by
      linarith [div_nonneg (norm_nonneg ((B : L2T) s)) (by positivity : (0 : ℝ) < (k : ℝ) + 1).le]
    linarith [Real.log_nonneg h1]
  have hwk_abs_le (k : ℕ) (s : UnitAddCircle) : |wk k s| ≤ ‖((B : L2T) s)‖ := by
    dsimp only [wk]
    have hq_nn : 0 ≤ ‖((B : L2T) s)‖ / ((k : ℝ) + 1) :=
      div_nonneg (norm_nonneg ((B : L2T) s)) (by positivity)
    rw [abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
    have h1 : Real.log (1 + ‖((B : L2T) s)‖ / ((k : ℝ) + 1)) ≤
        ‖((B : L2T) s)‖ / ((k : ℝ) + 1) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2 : ‖((B : L2T) s)‖ / ((k : ℝ) + 1) ≤ ‖((B : L2T) s)‖ :=
      div_le_self (norm_nonneg _) (by linarith)
    exact h1.trans h2
  have hwk_int (k : ℕ) : Integrable (wk k) μT := by
    refine hB_int.mono'
      (Real.measurable_log.comp_aemeasurable
        (aemeasurable_const.add
          (hB_int.aemeasurable.div_const ((k : ℝ) + 1)))).neg.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_eq_abs]; exact hwk_abs_le k s)
  have hstep : ∀ k : ℕ,
      Real.exp (2 * ∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * wk k s ∂μT) *
        ‖(1 + B.diskFunction z) * H.diskFunction z‖ ^ 2 ≤
      ∫ s : UnitAddCircle,
        poissonKernel 0 z (toC s) * (‖(1 : ℂ) + ((B : L2T) s)‖ ^ 2 * S_Z s) ∂μT := fun k ↦ by
    obtain ⟨m, hm_alg, hm_disk, hm_norm⟩ := exists_bounded_outer_multiplier (hwk_int k)
      (M := 0) (Eventually.of_forall (hwk_le0 k))
    let g := TauCeti.toeplitz m (TauCeti.hardyBasis 0 + B)
    have hg_disk : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        g.diskFunction w =
          Complex.exp (herglotzIntegral (wk k) w) * (1 + B.diskFunction w) := fun w hw ↦ by
      dsimp only [g]
      rw [TauCeti.diskFunction_toeplitz_apply hm_alg _ (mem_ball_zero_iff.mp hw), hm_disk w hw,
        TauCeti.HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hw),
        TauCeti.HardySpace.diskFunction_hardyBasis, pow_zero]
    have hg_coe : (((g : TauCeti.HardySpace) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
        fun t ↦ (m : UnitAddCircle → ℂ) t * (1 + ((B : L2T) t)) := by
      dsimp only [g]
      rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hm_alg]
      filter_upwards [Lp.multiplicationOperator_ae m
          (((TauCeti.hardyBasis 0 + B : TauCeti.HardySpace) : L2T)),
        Lp.coeFn_add ((TauCeti.hardyBasis 0 : TauCeti.HardySpace) : L2T) (B : L2T),
        coeFn_fourierLp (T := 1) 2 0] with t hmul hadd h0
      rw [hmul, Submodule.coe_add, hadd, Pi.add_apply, TauCeti.coe_hardyBasis,
        coe_fourierBasis, Nat.cast_zero, h0, fourier_zero, smul_eq_mul]
    have hg_ae_bd : ∀ᵐ t ∂μT, ‖((g : L2T) t)‖ ≤ (k : ℝ) + 1 := by
      filter_upwards [hg_coe, hm_norm] with t hct hmt
      rw [hct, norm_mul, hmt]
      dsimp only [wk]
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hden_pos : 0 < 1 + ‖((B : L2T) t)‖ / ((k : ℝ) + 1) := by
        linarith [div_nonneg (norm_nonneg ((B : L2T) t)) hk_pos.le]
      rw [Real.exp_neg, Real.exp_log hden_pos, inv_mul_le_iff₀ hden_pos]
      have htri : ‖(1 : ℂ) + ((B : L2T) t)‖ ≤ 1 + ‖((B : L2T) t)‖ := by
        simpa using norm_add_le (1 : ℂ) ((B : L2T) t)
      have hmul : ((k : ℝ) + 1) * (1 + ‖((B : L2T) t)‖ / ((k : ℝ) + 1)) =
          (k : ℝ) + 1 + ‖((B : L2T) t)‖ := by
        field_simp [hk_pos.ne']
      linarith
    have hg_disk_bd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g.diskFunction w‖ ≤ (k : ℝ) + 1 :=
      fun w hw ↦ by
        rw [g.diskFunction_eq_integral_poissonKernel hw]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono_ae
          ((integrable_pk_mul ((Lp.memLp (g : L2T)).integrable one_le_two).norm hw).congr
            (Eventually.of_forall fun s ↦ by
              dsimp only
              rw [norm_smul, Real.norm_of_nonneg (pk_nonneg (mem_ball_zero_iff.mp hw).le s)]))
          ((integrable_of_continuous (cont_pk hw)).mul_const ((k : ℝ) + 1))
          (hg_ae_bd.mono fun s hs ↦ ?_)).trans_eq ?_
        · dsimp only
          rw [norm_smul, Real.norm_of_nonneg (pk_nonneg (mem_ball_zero_iff.mp hw).le s)]
          exact mul_le_mul_of_nonneg_left hs (pk_nonneg (mem_ball_zero_iff.mp hw).le s)
        · rw [integral_mul_const, integral_pk hw, one_mul]
    have hMemLp_g : MemLp (fun t : UnitAddCircle ↦ ((g : L2T) t)) ∞ μT :=
      memLp_top_of_bound (Lp.memLp (g : L2T)).aestronglyMeasurable ((k : ℝ) + 1) hg_ae_bd
    let a : LinfT := hMemLp_g.toLp _
    have ha_ae : (a : UnitAddCircle → ℂ) =ᵐ[μT] fun t ↦ ((g : L2T) t) := hMemLp_g.coeFn_toLp
    have hspec_a := TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
      (M := (k : ℝ) + 1) g.differentiableOn_diskFunction hg_disk_bd
      radialSeq_pos radialSeq_lt_one tendsto_radialSeq (a := a)
      (by filter_upwards [ae_tendsto_diskFunction g, ha_ae] with t hseq hat
          rw [hat]; exact hseq)
    let Fk := TauCeti.toeplitz a H
    have hFk_disk : Fk.diskFunction z =
        Complex.exp (herglotzIntegral (wk k) z) * ((1 + B.diskFunction z) * H.diskFunction z) := by
      dsimp only [Fk]
      rw [TauCeti.diskFunction_toeplitz_apply hspec_a.1 H (mem_ball_zero_iff.mp hz),
        hspec_a.2 z hz, hg_disk z hz, mul_assoc]
    have hFk_coe : (((Fk : TauCeti.HardySpace) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
        fun t ↦ (m : UnitAddCircle → ℂ) t * (1 + ((B : L2T) t)) * ((H : L2T) t) := by
      dsimp only [Fk]
      rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hspec_a.1 H]
      filter_upwards [Lp.multiplicationOperator_ae a (H : L2T), ha_ae, hg_coe]
        with t hmul hat hgt
      rw [hmul, smul_eq_mul, hat, hgt]
    have hFk_norm_sq_le : ∀ᵐ s ∂μT,
        ‖((Fk : L2T) s)‖ ^ 2 ≤ ‖(1 : ℂ) + ((B : L2T) s)‖ ^ 2 * S_Z s := by
      filter_upwards [hFk_coe, hm_norm, ae_norm_sq_noiseOuterFactor hPW, hPW.2.1]
        with s hcs hms hHs hSs
      rw [hcs, norm_mul, norm_mul, hms, mul_pow, mul_pow, hHs]
      have hexp_le1 : Real.exp (wk k s) ^ 2 ≤ 1 := by
        have h1 : Real.exp (wk k s) ≤ 1 := Real.exp_le_one_iff.mpr (hwk_le0 k s)
        nlinarith [Real.exp_pos (wk k s)]
      have h1 : Real.exp (wk k s) ^ 2 * ‖1 + ((B : L2T) s)‖ ^ 2 ≤ ‖1 + ((B : L2T) s)‖ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hexp_le1
      exact mul_le_mul_of_nonneg_right h1 hSs.le
    have hFk_z_le : ‖Fk.diskFunction z‖ ^ 2 ≤
        ∫ s : UnitAddCircle,
          poissonKernel 0 z (toC s) * (‖(1 : ℂ) + ((B : L2T) s)‖ ^ 2 * S_Z s) ∂μT := by
      have h1 : ‖Fk.diskFunction z‖ ≤
          ∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * ‖((Fk : L2T) s)‖ ∂μT := by
        rw [Fk.diskFunction_eq_integral_poissonKernel hz]
        refine (norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (Eventually.of_forall fun s ↦ ?_))
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (pk_nonneg (mem_ball_zero_iff.mp hz).le s)]
      have h2 : ‖Fk.diskFunction z‖ ^ 2 ≤
          (∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * ‖((Fk : L2T) s)‖ ∂μT) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hFk_int : Integrable (fun s : UnitAddCircle ↦ ‖((Fk : L2T) s)‖) μT :=
        ((Lp.memLp (Fk : L2T)).integrable one_le_two).norm
      have hFk_sq_int : Integrable (fun s : UnitAddCircle ↦ ‖((Fk : L2T) s)‖ ^ 2) μT :=
        (Lp.memLp (Fk : L2T)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
          |>.congr (Eventually.of_forall fun s ↦ by simp)
      refine h2.trans ((norm_sq_poissonIntegral_le hz hFk_int hFk_sq_int).trans ?_)
      exact integral_mono_ae (integrable_pk_mul hFk_sq_int hz)
        (integrable_pk_mul (integrable_one_add_filter_norm_sq_mul hPW hB) hz)
        (hFk_norm_sq_le.mono fun s hs ↦
          mul_le_mul_of_nonneg_left hs (pk_nonneg (mem_ball_zero_iff.mp hz).le s))
    have hLHS : ‖Fk.diskFunction z‖ ^ 2 =
        Real.exp (2 * ∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * wk k s ∂μT) *
          ‖(1 + B.diskFunction z) * H.diskFunction z‖ ^ 2 := by
      rw [hFk_disk, norm_mul, mul_pow, Complex.norm_exp, sq (Real.exp _), ← Real.exp_add,
        re_herglotzIntegral (hwk_int k) hz, ← two_mul]
    rwa [← hLHS]
  have hK := cont_pk hz
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hdct : Tendsto (fun k : ℕ ↦
      ∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * wk k s ∂μT) atTop (𝓝 0) := by
    rw [← integral_zero UnitAddCircle ℝ (μ := μT)]
    exact tendsto_integral_of_dominated_convergence
        (F := fun k s ↦ poissonKernel 0 z (toC s) * wk k s)
        (f := fun _ ↦ 0)
        (fun s ↦ MK * ‖((B : L2T) s)‖)
        (fun k ↦ hK.aestronglyMeasurable.mul (hwk_int k).aestronglyMeasurable)
        (hB_int.const_mul MK)
        (fun k ↦ Eventually.of_forall fun s ↦ by
          change ‖poissonKernel 0 z (toC s) * wk k s‖ ≤ MK * ‖((B : L2T) s)‖
          rw [norm_mul, Real.norm_eq_abs (wk k s)]
          exact mul_le_mul (hMK s (mem_univ s)) (hwk_abs_le k s) (abs_nonneg _)
            ((norm_nonneg _).trans (hMK 0 (mem_univ 0))))
        (Eventually.of_forall fun s ↦ by
          have hdiv0 : Tendsto (fun k : ℕ ↦ ‖((B : L2T) s)‖ / ((k : ℝ) + 1))
              atTop (𝓝 (‖((B : L2T) s)‖ * 0)) :=
            (tendsto_const_nhds.mul
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).congr fun _ ↦
              (div_eq_mul_one_div _ _).symm
          rw [mul_zero] at hdiv0
          have hdiv : Tendsto (fun k : ℕ ↦ 1 + ‖((B : L2T) s)‖ / ((k : ℝ) + 1))
              atTop (𝓝 1) := by
            simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv0
          have hlog : Tendsto (fun k : ℕ ↦ wk k s) atTop (𝓝 0) := by
            simpa only [wk, Function.comp_apply, Real.log_one, neg_zero] using
              ((Real.continuousAt_log one_ne_zero).tendsto.comp hdiv).neg
          change Tendsto (fun k : ℕ ↦ poissonKernel 0 z (toC s) * wk k s) atTop (𝓝 0)
          simpa only [mul_zero] using
            (tendsto_const_nhds (x := poissonKernel 0 z (toC s))).mul hlog)
  have hlim : Tendsto (fun k : ℕ ↦
      Real.exp (2 * ∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * wk k s ∂μT) *
        ‖(1 + B.diskFunction z) * H.diskFunction z‖ ^ 2) atTop
      (𝓝 (‖(1 + B.diskFunction z) * H.diskFunction z‖ ^ 2)) := by
    simpa only [Function.comp_apply, mul_zero, Real.exp_zero, one_mul] using
      (Real.continuous_exp.continuousAt.tendsto.comp (hdct.const_mul 2)).mul_const
        (‖(1 + B.diskFunction z) * H.diskFunction z‖ ^ 2)
  exact le_of_tendsto hlim (Eventually.of_forall hstep)

private lemma integral_norm_sq_filterHardyProduct_disk_le
    {S_Z : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S_Z)
    {B : TauCeti.HardySpace} (hB : IsRealStrictlyCausalFilter S_Z B)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t : UnitAddCircle,
      ‖(1 + B.diskFunction ((r : ℂ) * toC t)) *
        (noiseOuterFactor S_Z hPW).diskFunction ((r : ℂ) * toC t)‖ ^ 2 ∂μT ≤
      ∫ s : UnitAddCircle, ‖(1 : ℂ) + ((B : L2T) s)‖ ^ 2 * S_Z s ∂μT := by
  let H := noiseOuterFactor S_Z hPW
  let W : UnitAddCircle → ℝ := fun s ↦ ‖(1 : ℂ) + ((B : L2T) s)‖ ^ 2 * S_Z s
  have hW_int : Integrable W μT := integrable_one_add_filter_norm_sq_mul hPW hB
  have hdiff_F : DifferentiableOn ℂ
      (fun z ↦ (1 + B.diskFunction z) * H.diskFunction z) (Metric.ball (0 : ℂ) 1) :=
    ((differentiableOn_const (1 : ℂ)).add B.differentiableOn_diskFunction).mul
      H.differentiableOn_diskFunction
  have hcont_lhs : Continuous (fun t : UnitAddCircle ↦
      ‖(1 + B.diskFunction ((r : ℂ) * toC t)) * H.diskFunction ((r : ℂ) * toC t)‖ ^ 2) :=
    ((hdiff_F.continuousOn.comp_continuous (continuous_const.mul cont_toC)
      fun t ↦ mul_toC_mem_ball hr0.le hr1 t).norm).pow 2
  let P : UnitAddCircle × UnitAddCircle → ℝ :=
    fun p ↦ poissonKernel 0 ((r : ℂ) * toC p.1) (toC p.2) * W p.2
  have hK_prod_cont : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 ((r : ℂ) * toC p.1) (toC p.2)) := by
    refine (((by fun_prop : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
        ‖toC p.2 - 0‖ ^ 2 - ‖(r : ℂ) * toC p.1 - 0‖ ^ 2).div (by fun_prop) fun p ↦ ?_).congr
      fun p ↦ (poissonKernel_def _ _ _).symm)
    have htri := norm_sub_norm_le (toC p.2) ((r : ℂ) * toC p.1)
    rw [Circle.norm_coe, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg hr0.le] at htri
    simp only [sub_zero]; exact pow_ne_zero 2 (by linarith)
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_prod_cont.continuousOn
  have hP_int : Integrable P (μT.prod μT) := by
    have hW_prod : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦ MK * ‖W p.2‖)
        (μT.prod μT) :=
      (integrable_const MK).mul_prod hW_int.norm
    refine hW_prod.mono' (hK_prod_cont.aestronglyMeasurable.mul
      (hW_int.aestronglyMeasurable.comp_snd)) (Eventually.of_forall fun p ↦ ?_)
    dsimp only [P]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMK p (mem_univ p)) (norm_nonneg _)
  calc ∫ t : UnitAddCircle,
        ‖(1 + B.diskFunction ((r : ℂ) * toC t)) * H.diskFunction ((r : ℂ) * toC t)‖ ^ 2 ∂μT
      ≤ ∫ t : UnitAddCircle, (∫ s : UnitAddCircle, P (t, s) ∂μT) ∂μT :=
        integral_mono (integrable_of_continuous hcont_lhs) hP_int.integral_prod_left fun t ↦
          norm_sq_filterHardyProduct_disk_le_poissonIntegral hPW hB
            (mul_toC_mem_ball hr0.le hr1 t)
    _ = ∫ s : UnitAddCircle, (∫ t : UnitAddCircle, P (t, s) ∂μT) ∂μT :=
        integral_integral_swap hP_int
    _ = ∫ s : UnitAddCircle, W s ∂μT := by
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only [P]
        simp_rw [pk_symm _ s]
        rw [integral_mul_const, integral_pk (mul_toC_mem_ball hr0.le hr1 s), one_mul]

/-- Existence of the filter Hardy product $F = (1 + B) H \in \mathcal{H}^2$
(Lemma 2.2). -/
theorem exists_filterHardyProduct {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hB : IsRealStrictlyCausalFilter S_Z B) :
    ∃ F : TauCeti.HardySpace,
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        F.diskFunction z =
          (1 + B.diskFunction z) * (noiseOuterFactor S_Z hPW).diskFunction z) ∧
      ‖F‖ ^ 2 ≤ ∫ s : UnitAddCircle, ‖(1 : ℂ) + ((B : L2T) s)‖ ^ 2 * S_Z s ∂μT :=
  exists_hardySpace_of_differentiableOn_of_integral_norm_sq_le
    (F := fun z ↦ (1 + B.diskFunction z) * (noiseOuterFactor S_Z hPW).diskFunction z)
    (((differentiableOn_const (1 : ℂ)).add B.differentiableOn_diskFunction).mul
      (noiseOuterFactor S_Z hPW).differentiableOn_diskFunction)
    (fun _ hr ↦ integral_norm_sq_filterHardyProduct_disk_le hPW hB hr.1 hr.2)

/-- **The Filter Hardy Product** $F = (1 + B) H \in \mathcal{H}^2$ (Lemma 2.2),
constructed for any real strictly causal filter $B \in z\mathcal{H}^2$ satisfying
$\int_{\mathbb{T}} |B|^2 S_Z \, d\mu < \infty$. -/
def filterHardyProduct (S_Z : UnitAddCircle → ℝ) (hPW : SatisfiesPaleyWiener S_Z)
    (B : TauCeti.HardySpace) (hB : IsRealStrictlyCausalFilter S_Z B) : TauCeti.HardySpace :=
  (exists_filterHardyProduct hPW hB).choose

/-- Explicit definition of `filterHardyProduct`. -/
theorem filterHardyProduct_def (S_Z : UnitAddCircle → ℝ) (hPW : SatisfiesPaleyWiener S_Z)
    (B : TauCeti.HardySpace) (hB : IsRealStrictlyCausalFilter S_Z B) :
    filterHardyProduct S_Z hPW B hB = (exists_filterHardyProduct hPW hB).choose := (rfl)

/-- On the open unit disk $\mathbb{D}$, the disk function of $F = \mathtt{filterHardyProduct}$
is $F(z) = (1 + B(z)) H(z)$ (Lemma 2.2). -/
theorem diskFunction_filterHardyProduct {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hB : IsRealStrictlyCausalFilter S_Z B) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (filterHardyProduct S_Z hPW B hB).diskFunction z =
        (1 + B.diskFunction z) * (noiseOuterFactor S_Z hPW).diskFunction z :=
  (exists_filterHardyProduct hPW hB).choose_spec.1

/-- Almost everywhere on $\mathbb{T}$, the boundary value of $F = \mathtt{filterHardyProduct}$
equals $(1 + B(e^{i\theta})) H(e^{i\theta})$ (Lemma 2.2). -/
theorem ae_coe_filterHardyProduct {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hB : IsRealStrictlyCausalFilter S_Z B) :
    (((filterHardyProduct S_Z hPW B hB : TauCeti.HardySpace) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
      fun t ↦ (1 + ((B : L2T) t)) *
        (((noiseOuterFactor S_Z hPW : TauCeti.HardySpace) : L2T) t) := by
  let F := filterHardyProduct S_Z hPW B hB
  let H := noiseOuterFactor S_Z hPW
  filter_upwards [ae_tendsto_diskFunction F, ae_tendsto_diskFunction B, ae_tendsto_diskFunction H]
    with t hF hB_lim hH
  have hRHS : Tendsto (fun n : ℕ ↦ F.diskFunction ((radialSeq n : ℂ) * toC t)) atTop
      (𝓝 ((1 + ((B : L2T) t)) * ((H : L2T) t))) :=
    ((tendsto_const_nhds.add hB_lim).mul hH).congr fun n ↦
      (diskFunction_filterHardyProduct hPW hB _
        (mul_toC_mem_ball (radialSeq_pos n).le (radialSeq_lt_one n) t)).symm
  exact tendsto_nhds_unique hF hRHS

/-- Since $B(0) = 0$, $F(0) = H(0)$ (Lemma 2.2, line 235). -/
theorem diskFunction_filterHardyProduct_zero {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hB : IsRealStrictlyCausalFilter S_Z B) :
    (filterHardyProduct S_Z hPW B hB).diskFunction 0 =
      (noiseOuterFactor S_Z hPW).diskFunction 0 := by
  rw [diskFunction_filterHardyProduct hPW hB 0 (mem_ball_self zero_lt_one),
    hB.1.1, add_zero, one_mul]

/-- Since $F(0) = H(0) > 0$, $F = (1 + B) H$ is nonzero in $\mathcal{H}^2$
(Lemma 2.2, line 235). -/
theorem filterHardyProduct_ne_zero {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hB : IsRealStrictlyCausalFilter S_Z B) :
    filterHardyProduct S_Z hPW B hB ≠ 0 := fun h0 ↦ by
  have hne := diskFunction_szegoOuter_ne_zero hPW (mem_ball_self zero_lt_one)
  rw [← noiseOuterFactor_def, ← diskFunction_filterHardyProduct_zero hPW hB, h0,
    TauCeti.HardySpace.diskFunction_zero] at hne
  exact hne rfl

/-- If $S_Z$ is a valid noise SDF, then $F = (1 + B) H$ has real Taylor coefficients
(Lemma 2.2, line 209 & line 318). -/
theorem hasRealTaylorCoeffs_filterHardyProduct {S_Z : UnitAddCircle → ℝ}
    (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {B : TauCeti.HardySpace} (hB : IsRealStrictlyCausalFilter S_Z B) :
    HasRealTaylorCoeffs (filterHardyProduct S_Z hPW B hB) := by
  have hH_real := hasRealTaylorCoeffs_noiseOuterFactor hSD hPW
  have hB_real := hB.1.2
  rw [hasRealTaylorCoeffs_iff_diskFunction_conj] at hH_real hB_real ⊢
  intro z hz
  have hzc : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz
  rw [diskFunction_filterHardyProduct hPW hB (starRingEnd ℂ z) hzc,
    diskFunction_filterHardyProduct hPW hB z hz, hB_real z hz, hH_real z hz,
    map_mul, map_add, map_one]

/-- Boundary modulus squared of $F = (1 + B) H$:
$|F(e^{i\theta})|^2 = |1 + B(e^{i\theta})|^2 S_Z(e^{i\theta})$ a.e. on $\mathbb{T}$
(Eq. (20)). -/
theorem ae_norm_sq_filterHardyProduct {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hB : IsRealStrictlyCausalFilter S_Z B) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      ‖((filterHardyProduct S_Z hPW B hB : L2T) t)‖ ^ 2 =
        ‖(1 : ℂ) + ((B : L2T) t)‖ ^ 2 * S_Z t := by
  filter_upwards [ae_coe_filterHardyProduct hPW hB, ae_norm_sq_noiseOuterFactor hPW]
    with t hFt hHt
  rw [hFt, norm_mul, mul_pow, hHt]

/-- Almost everywhere on $\mathbb{T}$, $(F - H)(e^{i\theta}) = B(e^{i\theta}) H(e^{i\theta})$
(Lemma 2.2, lines 235 & 361–363). -/
theorem ae_coe_filterHardyProduct_sub_noiseOuterFactor {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hB : IsRealStrictlyCausalFilter S_Z B) :
    ((((filterHardyProduct S_Z hPW B hB - noiseOuterFactor S_Z hPW : TauCeti.HardySpace) : L2T) :
      UnitAddCircle → ℂ)) =ᵐ[μT]
      fun t ↦ ((B : L2T) t) * (((noiseOuterFactor S_Z hPW : TauCeti.HardySpace) : L2T) t) := by
  let F := filterHardyProduct S_Z hPW B hB
  let H := noiseOuterFactor S_Z hPW
  filter_upwards [Lp.coeFn_sub (F : L2T) (H : L2T), ae_coe_filterHardyProduct hPW hB]
    with t hsub hFt
  rw [Submodule.coe_sub, hsub, Pi.sub_apply, hFt]
  ring

/-- The $\mathcal{H}^2$ norm squared of $F - H = B H$ equals the filter-only power
$\mathcal{P}(0, B) = \int_{\mathbb{T}} |B|^2 S_Z \, d\mu$ (Lemma 2.2, lines 233 & 361–363). -/
theorem norm_sq_filterHardyProduct_sub_noiseOuterFactor {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hB : IsRealStrictlyCausalFilter S_Z B) :
    ‖filterHardyProduct S_Z hPW B hB - noiseOuterFactor S_Z hPW‖ ^ 2 =
      filterOnlyPower S_Z B := by
  rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq, filterOnlyPower_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_coe_filterHardyProduct_sub_noiseOuterFactor hPW hB,
    ae_norm_sq_noiseOuterFactor hPW] with t hsub hHt
  change ‖(((filterHardyProduct S_Z hPW B hB -
    noiseOuterFactor S_Z hPW : TauCeti.HardySpace) : L2T) t)‖ ^ 2 =
    ‖((B : L2T) t)‖ ^ 2 * S_Z t
  rw [hsub, norm_mul, mul_pow, hHt]

/-! ### 4. Output SDF $S_Y$ Paley–Wiener Condition & Outer Factor $G = \mathcal{O}_{S_Y}$ -/

/-- Decomposition of the output SDF $S_Y$ (Eq. (20)):
$S_Y(e^{i\theta}) = S_V(e^{i\theta}) + |F(e^{i\theta})|^2$ a.e. on $\mathbb{T}$. -/
theorem ae_outputSDF_eq_add_norm_sq_filterHardyProduct {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      outputSDF S_Z S_V B t =
        S_V t + ‖((filterHardyProduct S_Z hPW B hAdm.2 : L2T) t)‖ ^ 2 := by
  filter_upwards [ae_norm_sq_filterHardyProduct hPW hAdm.2] with t hFt
  rw [outputSDF_def, hFt]

/-- Boundary domination $|F(e^{i\theta})|^2 \le S_Y(e^{i\theta})$ a.e. on $\mathbb{T}$
(Eq. (22)). -/
theorem ae_norm_sq_filterHardyProduct_le_outputSDF {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      ‖((filterHardyProduct S_Z hPW B hAdm.2 : L2T) t)‖ ^ 2 ≤ outputSDF S_Z S_V B t := by
  filter_upwards [ae_outputSDF_eq_add_norm_sq_filterHardyProduct hPW hAdm, hAdm.1.2.1]
    with t hSY hSV
  linarith

/-- Integrability of the output SDF $S_Y \in L^1(\mathbb{T})$ (Eq. (20)). -/
theorem integrable_outputSDF {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    Integrable (outputSDF S_Z S_V B) μT :=
  hAdm.1.1.add (integrable_one_add_filter_norm_sq_mul hPW hAdm.2)

/-- Strict positivity $S_Y(e^{i\theta}) > 0$ a.e. on $\mathbb{T}$ (Lemma 2.2, line 250). -/
theorem ae_pos_outputSDF {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ∀ᵐ t : UnitAddCircle ∂μT, 0 < outputSDF S_Z S_V B t := by
  filter_upwards [ae_ne_zero_of_ne_zero (filterHardyProduct_ne_zero hPW hAdm.2),
    ae_norm_sq_filterHardyProduct_le_outputSDF hPW hAdm] with t hF_ne hle
  exact (sq_pos_of_pos (norm_pos_iff.mpr hF_ne)).trans_le hle

/-- Logarithmic integrability $\log S_Y \in L^1(\mathbb{T})$ (Eq. (23)). -/
theorem integrable_log_outputSDF {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    Integrable (fun t : UnitAddCircle ↦ Real.log (outputSDF S_Z S_V B t)) μT := by
  let F := filterHardyProduct S_Z hPW B hAdm.2
  have hlogF : Integrable (fun t : UnitAddCircle ↦ Real.log ‖((F : L2T) t)‖) μT :=
    integrable_log_norm_of_ne_zero (filterHardyProduct_ne_zero hPW hAdm.2)
  have hSY : Integrable (outputSDF S_Z S_V B) μT := integrable_outputSDF hPW hAdm
  have hBound : Integrable (fun t : UnitAddCircle ↦
      2 * |Real.log ‖((F : L2T) t)‖| + |outputSDF S_Z S_V B t|) μT :=
    (hlogF.norm.const_mul 2).add hSY.norm
  refine hBound.mono'
    (Real.measurable_log.comp_aemeasurable hSY.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_of_ne_zero (filterHardyProduct_ne_zero hPW hAdm.2),
    ae_norm_sq_filterHardyProduct_le_outputSDF hPW hAdm, ae_pos_outputSDF hPW hAdm]
    with t hF_ne hle hSY_pos
  rw [Real.norm_eq_abs]
  have hF_pos : 0 < ‖((F : L2T) t)‖ := norm_pos_iff.mpr hF_ne
  have hlo : 2 * Real.log ‖((F : L2T) t)‖ ≤ Real.log (outputSDF S_Z S_V B t) := by
    have h1 : Real.log (‖((F : L2T) t)‖ ^ 2) ≤ Real.log (outputSDF S_Z S_V B t) :=
      Real.log_le_log (sq_pos_of_pos hF_pos) hle
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hhi : Real.log (outputSDF S_Z S_V B t) ≤ outputSDF S_Z S_V B t :=
    (Real.log_le_sub_one_of_pos hSY_pos).trans (by linarith)
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log ‖((F : L2T) t)‖), abs_nonneg (outputSDF S_Z S_V B t)],
    by linarith [le_abs_self (outputSDF S_Z S_V B t), abs_nonneg (Real.log ‖((F : L2T) t)‖)]⟩

/-- For every admissible pair $(S_V, B)$ under the Paley–Wiener condition on $S_Z$, the output SDF
$S_Y$ satisfies the Paley–Wiener condition (Eqs. (20)–(23)). -/
theorem satisfiesPaleyWiener_outputSDF {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    SatisfiesPaleyWiener (outputSDF S_Z S_V B) :=
  ⟨integrable_outputSDF hPW hAdm, ae_pos_outputSDF hPW hAdm, integrable_log_outputSDF hPW hAdm⟩

private lemma ae_neg_eq_conj_of_hasRealTaylorCoeffs {f : TauCeti.HardySpace}
    (hf : HasRealTaylorCoeffs f) :
    ∀ᵐ t : UnitAddCircle ∂μT, ((f : L2T) (-t)) = starRingEnd ℂ ((f : L2T) t) := by
  have hlim : ∀ᵐ t : UnitAddCircle ∂μT,
      Tendsto (fun n : ℕ ↦ f.diskFunction ((radialSeq n : ℂ) * toC t))
        atTop (𝓝 ((f : L2T) t)) :=
    ae_tendsto_diskFunction f
  have hlim_neg : ∀ᵐ t : UnitAddCircle ∂μT,
      Tendsto (fun n : ℕ ↦ f.diskFunction ((radialSeq n : ℂ) * toC (-t)))
        atTop (𝓝 ((f : L2T) (-t))) :=
    (Measure.measurePreserving_neg μT).quasiMeasurePreserving.tendsto_ae.eventually hlim
  have hsym := (hasRealTaylorCoeffs_iff_diskFunction_conj f).mp hf
  filter_upwards [hlim, hlim_neg] with t ht ht_neg
  have hconj : Tendsto (fun n : ℕ ↦ f.diskFunction ((radialSeq n : ℂ) * toC (-t)))
      atTop (𝓝 (starRingEnd ℂ ((f : L2T) t))) := by
    refine (Complex.continuous_conj.continuousAt.tendsto.comp ht).congr fun n ↦ ?_
    have hw := mul_toC_mem_ball (radialSeq_pos n).le (radialSeq_lt_one n) t
    dsimp only [Function.comp_def, toC]
    rw [← hsym _ hw, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, map_mul, Complex.conj_ofReal]
  exact tendsto_nhds_unique ht_neg hconj

/-- If $S_Z$ is a valid noise SDF satisfying the Paley–Wiener condition and $(S_V, B)$ is
admissible, then the output SDF $S_Y$ is also a valid (integrable, nonnegative, even) SDF
(Lemma 2.2, line 318). -/
theorem isNoiseSDF_outputSDF {S_Z S_V : UnitAddCircle → ℝ}
    (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {B : TauCeti.HardySpace} (hAdm : IsAdmissiblePair S_Z S_V B) :
    IsNoiseSDF (outputSDF S_Z S_V B) := by
  refine ⟨integrable_outputSDF hPW hAdm, (ae_pos_outputSDF hPW hAdm).mono fun _ h ↦ h.le, ?_⟩
  filter_upwards [hAdm.1.2.2, hSD.2.2, ae_neg_eq_conj_of_hasRealTaylorCoeffs hAdm.2.1.2]
    with t hSV hSZ hBt
  rw [outputSDF_def, outputSDF_def, hSV, hSZ, hBt,
    ← Complex.norm_conj ((1 : ℂ) + starRingEnd ℂ ((B : L2T) t)),
    map_add, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- **The Output Outer Spectral Factor** $G = \mathcal{O}_{S_Y} \in \mathcal{H}^2$
(Lemma 2.2, line 205 & lines 258–265), the unique normalized outer factor of the output SDF
$S_Y$. -/
def outputOuterFactor (S_Z : UnitAddCircle → ℝ) (hPW : SatisfiesPaleyWiener S_Z)
    (S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) (hAdm : IsAdmissiblePair S_Z S_V B) :
    TauCeti.HardySpace :=
  szegoOuter (outputSDF S_Z S_V B) (satisfiesPaleyWiener_outputSDF hPW hAdm)

/-- Explicit unfolding of `outputOuterFactor`. -/
theorem outputOuterFactor_def (S_Z : UnitAddCircle → ℝ) (hPW : SatisfiesPaleyWiener S_Z)
    (S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) (hAdm : IsAdmissiblePair S_Z S_V B) :
    outputOuterFactor S_Z hPW S_V B hAdm =
      szegoOuter (outputSDF S_Z S_V B) (satisfiesPaleyWiener_outputSDF hPW hAdm) := (rfl)

/-- Boundary spectral factorization $|G(e^{i\theta})|^2 = S_Y(e^{i\theta})$ a.e. on $\mathbb{T}$
(Lemma 2.2, line 205 & line 260). -/
theorem ae_norm_sq_outputOuterFactor {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      ‖((outputOuterFactor S_Z hPW S_V B hAdm : L2T) t)‖ ^ 2 = outputSDF S_Z S_V B t :=
  ae_norm_sq_szegoOuter (satisfiesPaleyWiener_outputSDF hPW hAdm)

/-- The $\mathcal{H}^2$ norm squared of $G = \mathcal{O}_{S_Y}$ equals
$\int_{\mathbb{T}} S_Y \, d\mu$. -/
theorem norm_sq_outputOuterFactor {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ‖outputOuterFactor S_Z hPW S_V B hAdm‖ ^ 2 =
      ∫ s : UnitAddCircle, outputSDF S_Z S_V B s ∂μT :=
  norm_sq_szegoOuter (satisfiesPaleyWiener_outputSDF hPW hAdm)

/-- Value of $G(0) = \exp(\frac{1}{2}\int_{\mathbb{T}} \log S_Y \, d\mu) > 0$ (Eq. (24)). -/
theorem diskFunction_outputOuterFactor_zero {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    (outputOuterFactor S_Z hPW S_V B hAdm).diskFunction 0 =
      ((Real.exp ((1 / 2 : ℝ) *
        ∫ s : UnitAddCircle, Real.log (outputSDF S_Z S_V B s) ∂μT) : ℝ) : ℂ) :=
  diskFunction_szegoOuter_zero (satisfiesPaleyWiener_outputSDF hPW hAdm)

/-- The real part of $G(0)$ is $\exp(\frac{1}{2}\int_{\mathbb{T}} \log S_Y \, d\mu)$
(Eq. (24)). -/
theorem re_diskFunction_outputOuterFactor_zero {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ((outputOuterFactor S_Z hPW S_V B hAdm).diskFunction 0).re =
      Real.exp ((1 / 2 : ℝ) * ∫ s : UnitAddCircle, Real.log (outputSDF S_Z S_V B s) ∂μT) :=
  re_diskFunction_szegoOuter_zero (satisfiesPaleyWiener_outputSDF hPW hAdm)

/-- Positivity of $G(0)$: $\mathrm{Re} G(0) > 0$ (Eq. (24)). -/
theorem re_diskFunction_outputOuterFactor_zero_pos {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    0 < ((outputOuterFactor S_Z hPW S_V B hAdm).diskFunction 0).re :=
  re_diskFunction_szegoOuter_zero_pos (satisfiesPaleyWiener_outputSDF hPW hAdm)

/-- The output spectral factor $G = \mathcal{O}_{S_Y}$ is an outer function in $\mathcal{H}^2$. -/
theorem isOuterHardy_outputOuterFactor {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    TauCeti.IsOuterHardy (outputOuterFactor S_Z hPW S_V B hAdm) :=
  isOuterHardy_szegoOuter (satisfiesPaleyWiener_outputSDF hPW hAdm)

/-- If $S_Z$ is a valid noise SDF, then $G = \mathcal{O}_{S_Y}$ has real Taylor coefficients
(Lemma 2.2, line 209 & line 318). -/
theorem hasRealTaylorCoeffs_outputOuterFactor {S_Z S_V : UnitAddCircle → ℝ}
    (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {B : TauCeti.HardySpace} (hAdm : IsAdmissiblePair S_Z S_V B) :
    HasRealTaylorCoeffs (outputOuterFactor S_Z hPW S_V B hAdm) :=
  hasRealTaylorCoeffs_szegoOuter (satisfiesPaleyWiener_outputSDF hPW hAdm)
    (isNoiseSDF_outputSDF hSD hPW hAdm).2.2

/-! ### 5. The Schur Multiplier Ratio $\phi = F / G$ and Lemma 2.2 Identities -/

/-- **The Schur Multiplier Ratio** $\phi = F / G \in \mathcal{H}^\infty(\mathbb{T})$
(Lemma 2.2, Eq. (25)). -/
def schurRatio (S_Z : UnitAddCircle → ℝ) (hPW : SatisfiesPaleyWiener S_Z)
    (S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) (hAdm : IsAdmissiblePair S_Z S_V B) :
    LinfT :=
  (exists_schur_multiplier_of_ae_norm_sq_le (satisfiesPaleyWiener_outputSDF hPW hAdm)
    (ae_norm_sq_filterHardyProduct_le_outputSDF hPW hAdm)).choose

/-- Explicit definition of `schurRatio`. -/
theorem schurRatio_def (S_Z : UnitAddCircle → ℝ) (hPW : SatisfiesPaleyWiener S_Z)
    (S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) (hAdm : IsAdmissiblePair S_Z S_V B) :
    schurRatio S_Z hPW S_V B hAdm =
      (exists_schur_multiplier_of_ae_norm_sq_le (satisfiesPaleyWiener_outputSDF hPW hAdm)
        (ae_norm_sq_filterHardyProduct_le_outputSDF hPW hAdm)).choose := (rfl)

/-- The ratio $\phi = F / G$ belongs to the Hardy multiplier algebra
$\mathcal{H}^\infty(\mathbb{T})$ (Lemma 2.2, line 316). -/
theorem schurRatio_mem_hardyMultiplierAlgebra {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    schurRatio S_Z hPW S_V B hAdm ∈ TauCeti.hardyMultiplierAlgebra :=
  (exists_schur_multiplier_of_ae_norm_sq_le (satisfiesPaleyWiener_outputSDF hPW hAdm)
    (ae_norm_sq_filterHardyProduct_le_outputSDF hPW hAdm)).choose_spec.1

/-- The ratio $\phi = F / G$ is a Schur function: $\|\phi\|_\infty \le 1$
(Lemma 2.2, line 209 & line 316). -/
theorem norm_schurRatio_le_one {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ‖schurRatio S_Z hPW S_V B hAdm‖ ≤ 1 :=
  (exists_schur_multiplier_of_ae_norm_sq_le (satisfiesPaleyWiener_outputSDF hPW hAdm)
    (ae_norm_sq_filterHardyProduct_le_outputSDF hPW hAdm)).choose_spec.2.1

/-- In $\mathcal{H}^2$, $T_\phi G = F$ (Lemma 2.2). -/
theorem toeplitz_schurRatio_outputOuterFactor {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    TauCeti.toeplitz (schurRatio S_Z hPW S_V B hAdm)
      (outputOuterFactor S_Z hPW S_V B hAdm) =
      filterHardyProduct S_Z hPW B hAdm.2 :=
  (exists_schur_multiplier_of_ae_norm_sq_le (satisfiesPaleyWiener_outputSDF hPW hAdm)
    (ae_norm_sq_filterHardyProduct_le_outputSDF hPW hAdm)).choose_spec.2.2.1

/-- Almost everywhere on $\mathbb{T}$, $\phi(e^{i\theta}) G(e^{i\theta}) = F(e^{i\theta})$
(Lemma 2.2). -/
theorem ae_mul_schurRatio_outputOuterFactor {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      (schurRatio S_Z hPW S_V B hAdm : UnitAddCircle → ℂ) t *
        ((outputOuterFactor S_Z hPW S_V B hAdm : L2T) t) =
        ((filterHardyProduct S_Z hPW B hAdm.2 : L2T) t) :=
  (exists_schur_multiplier_of_ae_norm_sq_le (satisfiesPaleyWiener_outputSDF hPW hAdm)
    (ae_norm_sq_filterHardyProduct_le_outputSDF hPW hAdm)).choose_spec.2.2.2.1

/-- On the open unit disk $\mathbb{D}$, $\phi(z) = F(z) / G(z)$ (Lemma 2.2). -/
theorem diskFunction_schurRatio {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (TauCeti.toeplitz (schurRatio S_Z hPW S_V B hAdm) (TauCeti.hardyBasis 0)).diskFunction z =
        (filterHardyProduct S_Z hPW B hAdm.2).diskFunction z /
          (outputOuterFactor S_Z hPW S_V B hAdm).diskFunction z :=
  (exists_schur_multiplier_of_ae_norm_sq_le (satisfiesPaleyWiener_outputSDF hPW hAdm)
    (ae_norm_sq_filterHardyProduct_le_outputSDF hPW hAdm)).choose_spec.2.2.2.2.1

/-- If $S_Z$ is a valid noise SDF, then $\phi = F / G$ has real Taylor coefficients
(Lemma 2.2, line 209 & line 318). -/
theorem hasRealTaylorCoeffs_schurRatio {S_Z S_V : UnitAddCircle → ℝ}
    (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {B : TauCeti.HardySpace} (hAdm : IsAdmissiblePair S_Z S_V B) :
    HasRealTaylorCoeffs
      (TauCeti.toeplitz (schurRatio S_Z hPW S_V B hAdm) (TauCeti.hardyBasis 0)) :=
  (exists_schur_multiplier_of_ae_norm_sq_le (satisfiesPaleyWiener_outputSDF hPW hAdm)
    (ae_norm_sq_filterHardyProduct_le_outputSDF hPW hAdm)).choose_spec.2.2.2.2.2
    (hasRealTaylorCoeffs_filterHardyProduct hSD hPW hAdm.2)
    (hasRealTaylorCoeffs_outputOuterFactor hSD hPW hAdm)

/-- At the origin $z = 0$, $\phi(0) = H(0) / G(0)$ (Eq. (33)). -/
theorem diskFunction_schurRatio_zero {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    (TauCeti.toeplitz (schurRatio S_Z hPW S_V B hAdm) (TauCeti.hardyBasis 0)).diskFunction 0 =
      (noiseOuterFactor S_Z hPW).diskFunction 0 /
        (outputOuterFactor S_Z hPW S_V B hAdm).diskFunction 0 := by
  rw [diskFunction_schurRatio hPW hAdm 0 (mem_ball_self zero_lt_one),
    diskFunction_filterHardyProduct_zero hPW hAdm.2]

/-- The real part of $\phi(0)$ is $\mathrm{Re} H(0) / \mathrm{Re} G(0)$
(Eq. (33)). -/
theorem re_diskFunction_schurRatio_zero {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ((TauCeti.toeplitz (schurRatio S_Z hPW S_V B hAdm)
      (TauCeti.hardyBasis 0)).diskFunction 0).re =
      ((noiseOuterFactor S_Z hPW).diskFunction 0).re /
        ((outputOuterFactor S_Z hPW S_V B hAdm).diskFunction 0).re := by
  rw [diskFunction_schurRatio_zero hPW hAdm, diskFunction_noiseOuterFactor_zero hPW,
    diskFunction_outputOuterFactor_zero hPW hAdm, ← Complex.ofReal_div, Complex.ofReal_re,
    Complex.ofReal_re, Complex.ofReal_re]

/-- The imaginary part of $\phi(0)$ is zero (Eq. (33)). -/
theorem im_diskFunction_schurRatio_zero {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ((TauCeti.toeplitz (schurRatio S_Z hPW S_V B hAdm)
      (TauCeti.hardyBasis 0)).diskFunction 0).im = 0 := by
  rw [diskFunction_schurRatio_zero hPW hAdm, diskFunction_noiseOuterFactor_zero hPW,
    diskFunction_outputOuterFactor_zero hPW hAdm, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Strict positivity $\phi(0) > 0$ (Eq. (33)). -/
theorem re_diskFunction_schurRatio_zero_pos {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    0 < ((TauCeti.toeplitz (schurRatio S_Z hPW S_V B hAdm)
      (TauCeti.hardyBasis 0)).diskFunction 0).re := by
  rw [re_diskFunction_schurRatio_zero hPW hAdm]
  exact div_pos (re_diskFunction_noiseOuterFactor_zero_pos hPW)
    (re_diskFunction_outputOuterFactor_zero_pos hPW hAdm)

/-- Upper bound $\phi(0) \le 1$ (Eq. (33)). -/
theorem re_diskFunction_schurRatio_zero_le_one {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ((TauCeti.toeplitz (schurRatio S_Z hPW S_V B hAdm)
      (TauCeti.hardyBasis 0)).diskFunction 0).re ≤ 1 := by
  refine (Complex.re_le_norm _).trans ?_
  exact (TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le
    (schurRatio_mem_hardyMultiplierAlgebra hPW hAdm) (mem_ball_self zero_lt_one)).trans
    (norm_schurRatio_le_one hPW hAdm)

/-- **Lemma 2.2 (Schur Defect Identity)** (Eq. (17)):
for any admissible pair $(S_V, B)$ under the Paley–Wiener condition (Eq. (2)),
$$S_V(e^{i\theta}) = |G(e^{i\theta})|^2 (1 - |\phi(e^{i\theta})|^2)$$
for almost every $e^{i\theta} \in \mathbb{T}$. -/
theorem lemma_SY_schur_defect {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      S_V t =
        ‖((outputOuterFactor S_Z hPW S_V B hAdm : L2T) t)‖ ^ 2 *
          (1 - ‖(schurRatio S_Z hPW S_V B hAdm : UnitAddCircle → ℂ) t‖ ^ 2) := by
  filter_upwards [ae_outputSDF_eq_add_norm_sq_filterHardyProduct hPW hAdm,
    ae_norm_sq_outputOuterFactor hPW hAdm, ae_mul_schurRatio_outputOuterFactor hPW hAdm]
    with t hSY hGt hmul
  have hF_sq : ‖((filterHardyProduct S_Z hPW B hAdm.2 : L2T) t)‖ ^ 2 =
      ‖(schurRatio S_Z hPW S_V B hAdm : UnitAddCircle → ℂ) t‖ ^ 2 *
        ‖((outputOuterFactor S_Z hPW S_V B hAdm : L2T) t)‖ ^ 2 := by
    rw [← hmul, norm_mul, mul_pow]
  linarith

/-- **Lemma 2.2 (Rate Identity in Terms of $G(0) / H(0)$)** (Eqs. (18), (32)):
$$\mathcal{R}(S_V, B) = \log \frac{G(0)}{H(0)}.$$ -/
theorem rateFunctional_eq_log_div_outer_zero {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    rateFunctional S_Z S_V B =
      Real.log (((outputOuterFactor S_Z hPW S_V B hAdm).diskFunction 0).re /
        ((noiseOuterFactor S_Z hPW).diskFunction 0).re) := by
  rw [rateFunctional_def, re_diskFunction_outputOuterFactor_zero hPW hAdm,
    re_diskFunction_noiseOuterFactor_zero hPW, ← Real.exp_sub, Real.log_exp]
  have hae : (fun t : UnitAddCircle ↦ Real.log (outputSDF S_Z S_V B t / S_Z t)) =ᵐ[μT]
      fun t ↦ Real.log (outputSDF S_Z S_V B t) - Real.log (S_Z t) := by
    filter_upwards [ae_pos_outputSDF hPW hAdm, hPW.2.1] with t hSY hSZ
    exact Real.log_div hSY.ne' hSZ.ne'
  rw [integral_congr_ae hae, integral_sub (integrable_log_outputSDF hPW hAdm) hPW.2.2]
  ring

/-- **Lemma 2.2 (Rate Identity in Terms of $-\log \phi(0)$)** (Eq. (18)):
$$\mathcal{R}(S_V, B) = -\log \phi(0).$$ -/
theorem rateFunctional_eq_neg_log_schurRatio_zero {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    rateFunctional S_Z S_V B =
      -Real.log (((TauCeti.toeplitz (schurRatio S_Z hPW S_V B hAdm)
        (TauCeti.hardyBasis 0)).diskFunction 0).re) := by
  rw [rateFunctional_eq_log_div_outer_zero hPW hAdm, re_diskFunction_schurRatio_zero hPW hAdm,
    Real.log_div (re_diskFunction_outputOuterFactor_zero_pos hPW hAdm).ne'
      (re_diskFunction_noiseOuterFactor_zero_pos hPW).ne',
    Real.log_div (re_diskFunction_noiseOuterFactor_zero_pos hPW).ne'
      (re_diskFunction_outputOuterFactor_zero_pos hPW hAdm).ne']
  ring

/-- **Lemma 2.2 (Nonnegativity of the Rate Functional)** (Eq. (18)):
$\mathcal{R}(S_V, B) \ge 0$. -/
theorem rateFunctional_nonneg {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    0 ≤ rateFunctional S_Z S_V B := by
  rw [rateFunctional_eq_neg_log_schurRatio_zero hPW hAdm, neg_nonneg]
  exact Real.log_nonpos (re_diskFunction_schurRatio_zero_pos hPW hAdm).le
    (re_diskFunction_schurRatio_zero_le_one hPW hAdm)

/-- **Lemma 2.2 (Combined Rate Constant Identities)** (Eq. (18)):
$$\mathcal{R}(S_V, B) = \log \frac{G(0)}{H(0)} = -\log \phi(0) \in [0, \infty).$$ -/
theorem lemma_SY_rate_eq {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    rateFunctional S_Z S_V B =
      Real.log (((outputOuterFactor S_Z hPW S_V B hAdm).diskFunction 0).re /
        ((noiseOuterFactor S_Z hPW).diskFunction 0).re) ∧
    rateFunctional S_Z S_V B =
      -Real.log (((TauCeti.toeplitz (schurRatio S_Z hPW S_V B hAdm)
        (TauCeti.hardyBasis 0)).diskFunction 0).re) ∧
    0 ≤ rateFunctional S_Z S_V B :=
  ⟨rateFunctional_eq_log_div_outer_zero hPW hAdm,
    rateFunctional_eq_neg_log_schurRatio_zero hPW hAdm,
    rateFunctional_nonneg hPW hAdm⟩

/-- **Lemma 2.2 (Affine Power Identity)** (Eq. (19)):
$$\mathcal{P}(S_V, B) = \|G\|_2^2 + \|H\|_2^2 -
2 \mathrm{Re} \langle \phi G, H \rangle_{\mathcal{H}^2}.$$ -/
theorem lemma_SY_power_eq {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    powerFunctional S_Z S_V B =
      ‖outputOuterFactor S_Z hPW S_V B hAdm‖ ^ 2 +
        ‖noiseOuterFactor S_Z hPW‖ ^ 2 -
        2 * (⟪TauCeti.toeplitz (schurRatio S_Z hPW S_V B hAdm)
          (outputOuterFactor S_Z hPW S_V B hAdm),
          noiseOuterFactor S_Z hPW⟫_ℂ).re := by
  let G := outputOuterFactor S_Z hPW S_V B hAdm
  let F := filterHardyProduct S_Z hPW B hAdm.2
  let H := noiseOuterFactor S_Z hPW
  have hP_split : powerFunctional S_Z S_V B =
      (∫ t : UnitAddCircle, S_V t ∂μT) + filterOnlyPower S_Z B := by
    rw [powerFunctional_def, filterOnlyPower_def, ← integral_add hAdm.1.1 hAdm.2.2]
    rfl
  have hF_sq_int : Integrable (fun t : UnitAddCircle ↦ ‖((F : L2T) t)‖ ^ 2) μT :=
    (integrable_one_add_filter_norm_sq_mul hPW hAdm.2).congr
      ((ae_norm_sq_filterHardyProduct hPW hAdm.2).mono fun _ h ↦ h.symm)
  have hG_sq : ‖G‖ ^ 2 = (∫ t : UnitAddCircle, S_V t ∂μT) + ‖F‖ ^ 2 := by
    rw [norm_sq_outputOuterFactor hPW hAdm, ← Submodule.norm_coe F,
      ← Lp.integral_norm_sq_eq_norm_sq (F : L2T), ← integral_add hAdm.1.1 hF_sq_int]
    exact integral_congr_ae (ae_outputSDF_eq_add_norm_sq_filterHardyProduct hPW hAdm)
  have hFH_sq : ‖F - H‖ ^ 2 = ‖F‖ ^ 2 - 2 * (⟪F, H⟫_ℂ).re + ‖H‖ ^ 2 := by
    simpa [sq] using norm_sub_sq (𝕜 := ℂ) F H
  rw [hP_split, ← norm_sq_filterHardyProduct_sub_noiseOuterFactor hPW hAdm.2,
    toeplitz_schurRatio_outputOuterFactor hPW hAdm]
  change (∫ t : UnitAddCircle, S_V t ∂μT) + ‖F - H‖ ^ 2 =
    ‖G‖ ^ 2 + ‖H‖ ^ 2 - 2 * (⟪F, H⟫_ℂ).re
  linarith

/-- **Boundary Innerness Characterization of Filter-Only Strategies** (Section 2.1, line 370):
under the hypotheses of Lemma 2.2, $S_V = 0$ almost everywhere on $\mathbb{T}$ if and only if
the Schur ratio $\phi = F / G$ is an inner multiplier (`TauCeti.IsInnerMultiplier`). -/
theorem ae_eq_zero_iff_isInnerMultiplier {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    (∀ᵐ t : UnitAddCircle ∂μT, S_V t = 0) ↔
      TauCeti.IsInnerMultiplier (schurRatio S_Z hPW S_V B hAdm) := by
  rw [TauCeti.isInnerMultiplier_iff]
  have hmem := schurRatio_mem_hardyMultiplierAlgebra hPW hAdm
  have hdef := lemma_SY_schur_defect hPW hAdm
  have hG_pos : ∀ᵐ t : UnitAddCircle ∂μT,
      0 < ‖((outputOuterFactor S_Z hPW S_V B hAdm : L2T) t)‖ ^ 2 := by
    filter_upwards [ae_norm_sq_outputOuterFactor hPW hAdm, ae_pos_outputSDF hPW hAdm]
      with t hGt hSY
    rwa [hGt]
  constructor
  · intro hSV0
    refine ⟨hmem, ?_⟩
    filter_upwards [hSV0, hdef, hG_pos] with t h0 hdt hGt
    rw [h0] at hdt
    have h1 : 1 - ‖(schurRatio S_Z hPW S_V B hAdm : UnitAddCircle → ℂ) t‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hdt.symm).resolve_left hGt.ne'
    have hsq : ‖(schurRatio S_Z hPW S_V B hAdm : UnitAddCircle → ℂ) t‖ ^ 2 = 1 ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · rintro ⟨_, hnorm1⟩
    filter_upwards [hdef, hnorm1] with t hdt h1t
    rw [hdt, h1t, one_pow, sub_self, mul_zero]

end Papers.arxiv_2609_15977

end
