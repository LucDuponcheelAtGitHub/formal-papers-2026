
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

public import Papers.arxiv_2609_15977.ComponentRemoval

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Sections 4 & 5: Power-Backoff Proof of the Main Theorem and Interleaved AR(1) Channel

This module formalizes Section 2 Theorem 2.1 (Eq. (16)), Section 4 (*Proof of
the Main Theorem*), and Section 5 (*Interleaved AR(1) Noise and SK(2) Coding*)
of Jun Su, Yang Xu, and Guangyue Han, *"A Hardy-Space Proof of the Filter-Only
Gaussian Feedback-Capacity Formula"* (`arXiv:2609.15977v2`).

## Main definitions and results

- `Papers.«arxiv-2609.15977».backoffFilter` and `Papers.«arxiv-2609.15977».backoffSDF`:
  the power-backoff construction $(S_{V,\tau}, B_\tau)$ (Section 4),
  $B_\tau = \tau B$ and $S_{V,\tau} = \tau S_V + \tau (1 - \tau) |B|^2 S_Z$.
- `Papers.«arxiv-2609.15977».isRealStrictlyCausalFilter_backoff` and
  `Papers.«arxiv-2609.15977».isAdmissiblePair_backoff`: admissibility of $(S_{V,\tau}, B_\tau)$
  for $\tau \in [0, 1]$.
- `Papers.«arxiv-2609.15977».powerFunctional_backoff` and
  `Papers.«arxiv-2609.15977».outputSDF_backoff`: the power-backoff identities
  $\mathcal{P}(S_{V,\tau}, B_\tau) = \tau \mathcal{P}(S_V, B)$ and
  $S_{Y,\tau} = \tau S_Y + (1 - \tau) S_Z$ a.e. (Section 4).
- `Papers.«arxiv-2609.15977».rateFunctional_backoff_ge`: logarithmic concavity lower bound
  $\mathcal{R}(S_{V,\tau}, B_\tau) \ge \tau \mathcal{R}(S_V, B)$ for $\tau \in [0, 1]$.
- `Papers.«arxiv-2609.15977».rateFunctional_le_of_isAdmissiblePair`,
  `Papers.«arxiv-2609.15977».bddAbove_achievableFeedbackRates`,
  `Papers.«arxiv-2609.15977».bddAbove_achievableFilterOnlyRates`, and
  `Papers.«arxiv-2609.15977».bddAbove_achievablePolyFilterOnlyRates`: finite upper bounds on
  achievable feedback, filter-only, and polynomial filter-only rates under power constraint $P$.
- `Papers.«arxiv-2609.15977».feedbackCapacity_le_polyFilterOnlyCapacity`: the Section 4
  power-backoff inequality $C_{\mathrm{FB}}(P) \le C_{0,\mathrm{poly}}(P)$ for $P > 0$.
- **Theorem 2.1 (Eq. (16))**:
  - `Papers.«arxiv-2609.15977».feedbackCapacity_eq_filterOnlyCapacity`:
    $C_{\mathrm{FB}}(P) = C_0(P)$ for every $P > 0$ under the Paley–Wiener condition.
  - `Papers.«arxiv-2609.15977».filterOnlyCapacity_eq_polyFilterOnlyCapacity`:
    $C_0(P) = C_{0,\mathrm{poly}}(P)$ for every $P > 0$.
  - `Papers.«arxiv-2609.15977».feedbackCapacity_eq_polyFilterOnlyCapacity`:
    $C_{\mathrm{FB}}(P) = C_{0,\mathrm{poly}}(P)$ for every $P > 0$.
  - `Papers.«arxiv-2609.15977».thm_main`: combined Theorem 2.1 statement.
- `Papers.«arxiv-2609.15977».interleavedAR1NoiseSDF`,
  `Papers.«arxiv-2609.15977».interleavedAR1NoiseSDF_ge`,
  `Papers.«arxiv-2609.15977».interleavedAR1NoiseSDF_le`,
  `Papers.«arxiv-2609.15977».continuous_interleavedAR1NoiseSDF`,
  `Papers.«arxiv-2609.15977».isNoiseSDF_interleavedAR1NoiseSDF`,
  `Papers.«arxiv-2609.15977».hasPositiveEssInf_interleavedAR1NoiseSDF`,
  `Papers.«arxiv-2609.15977».satisfiesPaleyWiener_interleavedAR1NoiseSDF`,
  `Papers.«arxiv-2609.15977».interleavedAR1_feedbackCapacity_eq`,
  `Papers.«arxiv-2609.15977».interleavedAR1_approx_component_removal`, and
  `Papers.«arxiv-2609.15977».unitRootNoiseSDF_feedbackCapacity_eq`: the Section 5 stationary
  AR(2) / interleaved AR(1) noise spectral density
  $S_Z(e^{i\theta}) = |1 + \beta e^{2i\theta}|^{-2}$ for $|\beta| < 1$ and the unit-root moving
  average channel $S_Z(e^{i\theta}) = |1 - e^{i\theta}|^2$ (lines 609–619).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology Polynomial
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate

namespace Papers.arxiv_2609_15977

/-! ### Private Circle and Radial Helpers -/

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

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

/-! ### Section 4: Power-Backoff Construction and Identities -/

/-- The *power-backoff feedback filter* $B_\tau = \tau B \in \mathcal{H}^2$
(Section 4). -/
def backoffFilter (τ : ℝ) (B : TauCeti.HardySpace) : TauCeti.HardySpace :=
  (τ : ℂ) • B

/-- Explicit formula for `backoffFilter`. -/
theorem backoffFilter_def (τ : ℝ) (B : TauCeti.HardySpace) :
    backoffFilter τ B = (τ : ℂ) • B := (rfl)

/-- The *power-backoff independent component SDF*
$S_{V,\tau}(e^{i\theta}) =
\tau S_V(e^{i\theta}) + \tau (1 - \tau) |B(e^{i\theta})|^2 S_Z(e^{i\theta})$
(Section 4). -/
def backoffSDF (S_Z S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) (τ : ℝ) :
    UnitAddCircle → ℝ :=
  fun t ↦ τ * S_V t + τ * (1 - τ) * ‖((B : L2T) t)‖ ^ 2 * S_Z t

/-- Explicit formula for `backoffSDF`. -/
theorem backoffSDF_def (S_Z S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace) (τ : ℝ)
    (t : UnitAddCircle) :
    backoffSDF S_Z S_V B τ t =
      τ * S_V t + τ * (1 - τ) * ‖((B : L2T) t)‖ ^ 2 * S_Z t := (rfl)

private lemma ae_coe_backoffFilter (τ : ℝ) (B : TauCeti.HardySpace) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      ((backoffFilter τ B : L2T) t) = (τ : ℂ) * ((B : L2T) t) := by
  rw [backoffFilter, Submodule.coe_smul_of_tower]
  filter_upwards [Lp.coeFn_smul (τ : ℂ) (B : L2T)] with t ht
  rw [ht, Pi.smul_apply, smul_eq_mul]

private lemma ae_norm_sq_backoffFilter (τ : ℝ) (B : TauCeti.HardySpace) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      ‖((backoffFilter τ B : L2T) t)‖ ^ 2 = τ ^ 2 * ‖((B : L2T) t)‖ ^ 2 := by
  filter_upwards [ae_coe_backoffFilter τ B] with t ht
  rw [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Scaling a real strictly causal filter $B$ by any real parameter $\tau \in \mathbb{R}$ preserves
the real strictly causal filter property `IsRealStrictlyCausalFilter` (Section 4, line 548). -/
theorem isRealStrictlyCausalFilter_backoff {S_Z : UnitAddCircle → ℝ} {B : TauCeti.HardySpace}
    (hB : IsRealStrictlyCausalFilter S_Z B) (τ : ℝ) :
    IsRealStrictlyCausalFilter S_Z (backoffFilter τ B) := by
  refine ⟨⟨?_, hB.1.2.real_smul τ⟩, ?_⟩
  · rw [backoffFilter, TauCeti.HardySpace.diskFunction_smul, hB.1.1, mul_zero]
  · refine (hB.2.const_mul (τ ^ 2)).congr ?_
    filter_upwards [ae_norm_sq_backoffFilter τ B] with t ht
    rw [ht, mul_assoc]

/-- For any noise SDF $S_Z$, any admissible pair $(S_V, B)$, and any $\tau \in [0, 1]$, the
power-backoff pair $(S_{V,\tau}, B_\tau)$ is an admissible pair (Section 4, line 548). -/
theorem isAdmissiblePair_backoff {S_Z S_V : UnitAddCircle → ℝ} {B : TauCeti.HardySpace}
    (hSD : IsNoiseSDF S_Z) (hAdm : IsAdmissiblePair S_Z S_V B)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    IsAdmissiblePair S_Z (backoffSDF S_Z S_V B τ) (backoffFilter τ B) := by
  refine ⟨⟨?_, ?_, ?_⟩, isRealStrictlyCausalFilter_backoff hAdm.2 τ⟩
  · have h2 : Integrable
        (fun t : UnitAddCircle ↦ τ * (1 - τ) * ‖((B : L2T) t)‖ ^ 2 * S_Z t) μT :=
      (hAdm.2.2.const_mul (τ * (1 - τ))).congr (Eventually.of_forall fun t ↦ by ring)
    exact (hAdm.1.1.const_mul τ).add h2
  · filter_upwards [hAdm.1.2.1, hSD.2.1] with t hSV hSZ
    rw [backoffSDF_def]
    have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
    positivity
  · filter_upwards [hAdm.1.2.2, hSD.2.2, ae_neg_eq_conj_of_hasRealTaylorCoeffs hAdm.2.1.2]
      with t hSV hSZ hBt
    rw [backoffSDF_def, backoffSDF_def, hSV, hSZ, hBt, Complex.norm_conj]

/-- **Power-Backoff Transmit Power Identity** (Section 4):
$$\mathcal{P}(S_{V,\tau}, B_\tau) = \tau \mathcal{P}(S_V, B).$$ -/
theorem powerFunctional_backoff {S_Z S_V : UnitAddCircle → ℝ} {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) (τ : ℝ) :
    powerFunctional S_Z (backoffSDF S_Z S_V B τ) (backoffFilter τ B) =
      τ * powerFunctional S_Z S_V B := by
  have hae :
      (fun t : UnitAddCircle ↦
        inputSDF S_Z (backoffSDF S_Z S_V B τ) (backoffFilter τ B) t) =ᵐ[μT]
      fun t : UnitAddCircle ↦
        τ * S_V t + τ * (‖((B : L2T) t)‖ ^ 2 * S_Z t) := by
    filter_upwards [ae_norm_sq_backoffFilter τ B] with t ht
    rw [inputSDF_def]
    dsimp only [backoffSDF]
    rw [ht]
    ring
  rw [powerFunctional_def, powerFunctional_def, integral_congr_ae hae,
    integral_add (hAdm.1.1.const_mul τ) (hAdm.2.2.const_mul τ),
    integral_const_mul, integral_const_mul, ← mul_add,
    ← integral_add hAdm.1.1 hAdm.2.2]
  rfl

private lemma norm_sq_one_add_real_mul (τ : ℝ) (z : ℂ) :
    τ * (1 - τ) * ‖z‖ ^ 2 + ‖(1 : ℂ) + (τ : ℂ) * z‖ ^ 2 =
      τ * ‖(1 : ℂ) + z‖ ^ 2 + (1 - τ) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **Power-Backoff Output SDF Identity** (Section 4):
for almost every $e^{i\theta} \in \mathbb{T}$,
$$S_{Y,\tau}(e^{i\theta}) = \tau S_Y(e^{i\theta}) + (1 - \tau) S_Z(e^{i\theta}).$$ -/
theorem outputSDF_backoff {S_Z S_V : UnitAddCircle → ℝ} {B : TauCeti.HardySpace} (τ : ℝ) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      outputSDF S_Z (backoffSDF S_Z S_V B τ) (backoffFilter τ B) t =
        τ * outputSDF S_Z S_V B t + (1 - τ) * S_Z t := by
  filter_upwards [ae_coe_backoffFilter τ B] with t ht
  rw [outputSDF_def, outputSDF_def]
  dsimp only [backoffSDF]
  rw [ht]
  linear_combination (norm_sq_one_add_real_mul τ ((B : L2T) t)) * S_Z t

private lemma mul_log_le_log_convex_comb {x τ : ℝ} (hx : 0 < x) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    τ * Real.log x ≤ Real.log (τ * x + (1 - τ)) := by
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr hx)
    (mem_Ioi.mpr zero_lt_one) hτ0 (sub_nonneg.mpr hτ1) (add_sub_cancel τ 1)
  simpa only [Real.log_one, mul_zero, add_zero, smul_eq_mul, mul_one] using hconc

private lemma abs_log_convex_comb_le_abs_log {x τ : ℝ} (hx : 0 < x)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    |Real.log (τ * x + (1 - τ))| ≤ |Real.log x| := by
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ1
  have hpos : 0 < τ * x + (1 - τ) := by
    rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos <;> nlinarith
  rcases le_total x 1 with hx1 | hx1
  · have h_ge : x ≤ τ * x + (1 - τ) := by nlinarith
    have h_le : τ * x + (1 - τ) ≤ 1 := by nlinarith
    have hlog_x : Real.log x ≤ 0 := Real.log_nonpos hx.le hx1
    have hlog_c : Real.log (τ * x + (1 - τ)) ≤ 0 := Real.log_nonpos hpos.le h_le
    rw [abs_of_nonpos hlog_c, abs_of_nonpos hlog_x, neg_le_neg_iff]
    exact Real.log_le_log hx h_ge
  · have h_ge : 1 ≤ τ * x + (1 - τ) := by nlinarith
    have h_le : τ * x + (1 - τ) ≤ x := by nlinarith
    have hlog_x : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hlog_c : 0 ≤ Real.log (τ * x + (1 - τ)) := Real.log_nonneg h_ge
    rw [abs_of_nonneg hlog_c, abs_of_nonneg hlog_x]
    exact Real.log_le_log hpos h_le

private lemma integrable_log_outputSDF_div {S_Z S_V : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    Integrable (fun t : UnitAddCircle ↦ Real.log (outputSDF S_Z S_V B t / S_Z t)) μT := by
  refine ((integrable_log_outputSDF hPW hAdm).sub hPW.2.2).congr ?_
  filter_upwards [ae_pos_outputSDF hPW hAdm, hPW.2.1] with t hSY hSZ
  exact (Real.log_div hSY.ne' hSZ.ne').symm

/-- **Power-Backoff Rate Concavity Bound** (Section 4):
under the Paley–Wiener condition (Eq. (2)), for any admissible pair $(S_V, B)$ and
$\tau \in [0, 1]$,
$$\mathcal{R}(S_{V,\tau}, B_\tau) =
\frac{1}{2} \int_{\mathbb{T}} \log\left(\tau \frac{S_Y}{S_Z} + 1 - \tau\right) d\mu \ge
\tau \mathcal{R}(S_V, B).$$ -/
theorem rateFunctional_backoff_ge {S_Z S_V : UnitAddCircle → ℝ} {B : TauCeti.HardySpace}
    (hPW : SatisfiesPaleyWiener S_Z) (hAdm : IsAdmissiblePair S_Z S_V B)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    τ * rateFunctional S_Z S_V B ≤
      rateFunctional S_Z (backoffSDF S_Z S_V B τ) (backoffFilter τ B) := by
  rw [rateFunctional_def, rateFunctional_def, ← mul_left_comm (1 / 2 : ℝ) τ,
    ← integral_const_mul τ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hInt_ratio : Integrable
      (fun t : UnitAddCircle ↦ Real.log (outputSDF S_Z S_V B t / S_Z t)) μT :=
    integrable_log_outputSDF_div hPW hAdm
  have hae_eq :
      (fun t : UnitAddCircle ↦
        Real.log (outputSDF S_Z (backoffSDF S_Z S_V B τ) (backoffFilter τ B) t / S_Z t)) =ᵐ[μT]
      fun t : UnitAddCircle ↦
        Real.log (τ * (outputSDF S_Z S_V B t / S_Z t) + (1 - τ)) := by
    filter_upwards [outputSDF_backoff (S_Z := S_Z) (S_V := S_V) (B := B) τ, hPW.2.1]
      with t hYt hZt
    rw [hYt, add_div, mul_div_assoc, mul_div_cancel_right₀ _ hZt.ne']
  have hInt_comb : Integrable
      (fun t : UnitAddCircle ↦
        Real.log (τ * (outputSDF S_Z S_V B t / S_Z t) + (1 - τ))) μT := by
    have hmeas : AEStronglyMeasurable
        (fun t : UnitAddCircle ↦
          Real.log (τ * (outputSDF S_Z S_V B t / S_Z t) + (1 - τ))) μT :=
      (Real.measurable_log.comp_aemeasurable
        (((integrable_outputSDF hPW hAdm).aemeasurable.div hPW.1.aemeasurable).const_mul τ
          |>.add_const (1 - τ))).aestronglyMeasurable
    refine hInt_ratio.norm.mono' hmeas ?_
    filter_upwards [ae_pos_outputSDF hPW hAdm, hPW.2.1] with t hSY hSZ
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_log_convex_comb_le_abs_log (div_pos hSY hSZ) hτ0 hτ1
  have hInt_backoff : Integrable
      (fun t : UnitAddCircle ↦
        Real.log (outputSDF S_Z (backoffSDF S_Z S_V B τ) (backoffFilter τ B) t / S_Z t)) μT :=
    hInt_comb.congr hae_eq.symm
  refine integral_mono_ae (hInt_ratio.const_mul τ) hInt_backoff ?_
  filter_upwards [hae_eq, ae_pos_outputSDF hPW hAdm, hPW.2.1] with t hEq hSY hSZ
  rw [hEq]
  exact mul_log_le_log_convex_comb (div_pos hSY hSZ) hτ0 hτ1

/-! ### Upper Boundedness of Achievable Feedback and Filter-Only Rates -/

/-- Under the Paley–Wiener condition (Eq. (2)), the rate functional
$\mathcal{R}(S_V, B)$ of any admissible pair $(S_V, B)$ is bounded above affinely by the transmit
power $\mathcal{P}(S_V, B)$:
$$\mathcal{R}(S_V, B) \le \frac{1}{2}\left(2 \mathcal{P}(S_V, B) +
2 \int_{\mathbb{T}} S_Z \, d\mu - \int_{\mathbb{T}} \log S_Z \, d\mu\right).$$ -/
theorem rateFunctional_le_of_isAdmissiblePair {S_Z S_V : UnitAddCircle → ℝ}
    {B : TauCeti.HardySpace} (hPW : SatisfiesPaleyWiener S_Z)
    (hAdm : IsAdmissiblePair S_Z S_V B) :
    rateFunctional S_Z S_V B ≤
      (1 / 2 : ℝ) *
        (2 * powerFunctional S_Z S_V B + 2 * (∫ t, S_Z t ∂μT) -
          ∫ t, Real.log (S_Z t) ∂μT) := by
  rw [rateFunctional_def]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hae_div :
      (fun t : UnitAddCircle ↦ Real.log (outputSDF S_Z S_V B t / S_Z t)) =ᵐ[μT]
      fun t : UnitAddCircle ↦ Real.log (outputSDF S_Z S_V B t) - Real.log (S_Z t) := by
    filter_upwards [ae_pos_outputSDF hPW hAdm, hPW.2.1] with t hSY hSZ
    exact Real.log_div hSY.ne' hSZ.ne'
  rw [integral_congr_ae hae_div, integral_sub (integrable_log_outputSDF hPW hAdm) hPW.2.2]
  refine sub_le_sub_right ?_ _
  have hInput_int : Integrable (inputSDF S_Z S_V B) μT := hAdm.1.1.add hAdm.2.2
  have hRHS_eq :
      2 * powerFunctional S_Z S_V B + 2 * (∫ t, S_Z t ∂μT) =
        ∫ t : UnitAddCircle, (2 * inputSDF S_Z S_V B t + 2 * S_Z t) ∂μT := by
    rw [powerFunctional_def, ← integral_const_mul 2 (inputSDF S_Z S_V B),
      ← integral_const_mul 2 S_Z, ← integral_add (hInput_int.const_mul 2) (hPW.1.const_mul 2)]
  rw [hRHS_eq]
  refine integral_mono_ae (integrable_log_outputSDF hPW hAdm)
    ((hInput_int.const_mul 2).add (hPW.1.const_mul 2)) ?_
  filter_upwards [ae_pos_outputSDF hPW hAdm, hAdm.1.2.1, hPW.2.1] with t hSY hSV hSZ
  have hlog : Real.log (outputSDF S_Z S_V B t) ≤ outputSDF S_Z S_V B t :=
    (Real.log_le_sub_one_of_pos hSY).trans (by linarith)
  have htri : ‖(1 : ℂ) + ((B : L2T) t)‖ ≤ 1 + ‖((B : L2T) t)‖ := by
    simpa using norm_add_le (1 : ℂ) ((B : L2T) t)
  have hsq : ‖(1 : ℂ) + ((B : L2T) t)‖ ^ 2 ≤ 2 * (1 + ‖((B : L2T) t)‖ ^ 2) := by
    have h1 : ‖(1 : ℂ) + ((B : L2T) t)‖ ^ 2 ≤ (1 + ‖((B : L2T) t)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖((B : L2T) t)‖ - 1)]
  have hout : outputSDF S_Z S_V B t ≤ 2 * inputSDF S_Z S_V B t + 2 * S_Z t := by
    rw [outputSDF_def, inputSDF_def]
    nlinarith [mul_le_mul_of_nonneg_right hsq hSZ.le]
  exact hlog.trans hout

/-- Under the Paley–Wiener condition (Eq. (2)), the set of achievable feedback rates
`achievableFeedbackRates S_Z P` is bounded above for any power budget $P \in \mathbb{R}$. -/
theorem bddAbove_achievableFeedbackRates {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) (P : ℝ) :
    BddAbove (achievableFeedbackRates S_Z P) := by
  refine ⟨(1 / 2 : ℝ) *
    (2 * P + 2 * (∫ t, S_Z t ∂μT) - ∫ t, Real.log (S_Z t) ∂μT), ?_⟩
  rintro R ⟨S_V, B, hAdm, hPow, rfl⟩
  have hle := rateFunctional_le_of_isAdmissiblePair hPW hAdm
  linarith

/-- Under the Paley–Wiener condition (Eq. (2)), the set of achievable filter-only
rates `achievableFilterOnlyRates S_Z P` is bounded above for any power budget $P \in \mathbb{R}$. -/
theorem bddAbove_achievableFilterOnlyRates {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) (P : ℝ) :
    BddAbove (achievableFilterOnlyRates S_Z P) :=
  (bddAbove_achievableFeedbackRates hPW P).mono
    (achievableFilterOnlyRates_subset_achievableFeedbackRates hPW.2.1 P)

/-- Under the Paley–Wiener condition (Eq. (2)), the set of achievable polynomial
filter-only rates `achievablePolyFilterOnlyRates S_Z P` is bounded above for any power budget
$P \in \mathbb{R}$. -/
theorem bddAbove_achievablePolyFilterOnlyRates {S_Z : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S_Z) (P : ℝ) :
    BddAbove (achievablePolyFilterOnlyRates S_Z P) :=
  (bddAbove_achievableFilterOnlyRates hPW P).mono
    (achievablePolyFilterOnlyRates_subset_achievableFilterOnlyRates hPW.1 P)

/-! ### Section 4: Power-Backoff Capacity Reduction (Proof of Theorem 2.1, lines 543–578) -/

/-- **Section 4 Power-Backoff Capacity Reduction** (Proof of Theorem 2.1):
given any noise SDF $S_Z$ satisfying the Paley–Wiener condition (Eq. (2)), any strict
power constraint $P > 0$, and the Theorem 3.2 polynomial component-removal approximation property
`hApprox` (Eq. (47)), the general feedback capacity $C_{\mathrm{FB}}(P)$ is
bounded above by the polynomial filter-only capacity $C_{0,\mathrm{poly}}(P)$. -/
theorem feedbackCapacity_le_polyFilterOnlyCapacity_of_approx
    {S_Z : UnitAddCircle → ℝ} (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {P : ℝ} (hP : 0 < P)
    (hApprox : ∀ (S_V : UnitAddCircle → ℝ) (B : TauCeti.HardySpace),
      IsAdmissiblePair S_Z S_V B →
      ∀ {ε η : ℝ}, 0 < ε → 0 < η →
        ∃ p : ℝ[X], p.eval 0 = 0 ∧
          IsRealStrictlyCausalFilter S_Z (realPolyToHardy p) ∧
          filterOnlyPower S_Z (realPolyToHardy p) ≤ powerFunctional S_Z S_V B + ε ∧
          rateFunctional S_Z S_V B - η ≤ filterOnlyRate (realPolyToHardy p)) :
    feedbackCapacity S_Z P ≤ polyFilterOnlyCapacity S_Z P := by
  have h0_mem : (0 : ℝ) ∈ achievableFeedbackRates S_Z P :=
    achievableFilterOnlyRates_subset_achievableFeedbackRates hPW.2.1 P
      (achievablePolyFilterOnlyRates_subset_achievableFilterOnlyRates hPW.1 P
        (zero_mem_achievablePolyFilterOnlyRates S_Z hP.le))
  refine csSup_le ⟨0, h0_mem⟩ ?_
  rintro R ⟨S_V, B, hAdm, hPow, rfl⟩
  set q : ℝ := powerFunctional S_Z S_V B
  set R : ℝ := rateFunctional S_Z S_V B
  set C : ℝ := polyFilterOnlyCapacity S_Z P
  have hR_nn : 0 ≤ R := rateFunctional_nonneg hPW hAdm
  have hR1_pos : 0 < R + 1 := by linarith
  by_contra! hlt
  set δ : ℝ := R - C
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  set η : ℝ := δ / 3
  have hη_pos : 0 < η := by positivity
  set τ : ℝ := max (1 / 2) (1 - δ / (3 * (R + 1)))
  have hτ_pos : 0 < τ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hτ_lt1 : τ < 1 := by
    refine max_lt (by norm_num) ?_
    have hdiv_pos : 0 < δ / (3 * (R + 1)) := by positivity
    linarith
  have h1_sub_τ_le : 1 - τ ≤ δ / (3 * (R + 1)) := by
    have hge : 1 - δ / (3 * (R + 1)) ≤ τ := le_max_right _ _
    linarith
  set ε : ℝ := (1 - τ) * P / 2
  have hε_pos : 0 < ε := by
    have : 0 < 1 - τ := sub_pos.mpr hτ_lt1
    positivity
  have hAdm_τ : IsAdmissiblePair S_Z (backoffSDF S_Z S_V B τ) (backoffFilter τ B) :=
    isAdmissiblePair_backoff hSD hAdm hτ_pos.le hτ_lt1.le
  obtain ⟨p, hp0, _, hp_pow, hp_rate⟩ := hApprox _ _ hAdm_τ hε_pos hη_pos
  have hp_pow_le_P : filterOnlyPower S_Z (realPolyToHardy p) ≤ P := by
    rw [powerFunctional_backoff hAdm τ] at hp_pow
    have h1 : τ * q ≤ τ * P := mul_le_mul_of_nonneg_left hPow hτ_pos.le
    have h2 : τ * P + (1 - τ) * P / 2 = ((1 + τ) / 2) * P := by ring
    have h3 : ((1 + τ) / 2) * P ≤ 1 * P :=
      mul_le_mul_of_nonneg_right (by linarith) hP.le
    dsimp only [ε] at hp_pow
    linarith
  have hp_mem : filterOnlyRate (realPolyToHardy p) ∈ achievablePolyFilterOnlyRates S_Z P :=
    ⟨p, hp0, hp_pow_le_P, rfl⟩
  have hp_le_C : filterOnlyRate (realPolyToHardy p) ≤ C :=
    le_csSup (bddAbove_achievablePolyFilterOnlyRates hPW P) hp_mem
  have hbackoff_rate :
      τ * R ≤ rateFunctional S_Z (backoffSDF S_Z S_V B τ) (backoffFilter τ B) :=
    rateFunctional_backoff_ge hPW hAdm hτ_pos.le hτ_lt1.le
  have hτR_le : τ * R - η ≤ C := by linarith
  have h1_sub_τ_mul_R : (1 - τ) * R ≤ δ / 3 := by
    calc (1 - τ) * R
        ≤ (1 - τ) * (R + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hτ_lt1.le)
      _ ≤ (δ / (3 * (R + 1))) * (R + 1) :=
          mul_le_mul_of_nonneg_right h1_sub_τ_le hR1_pos.le
      _ = δ / 3 := by field_simp [hR1_pos.ne']
  have hδ_le : δ ≤ 2 * δ / 3 := by
    calc δ = (1 - τ) * R + (τ * R - C) := by dsimp [δ]; ring
      _ ≤ δ / 3 + η := add_le_add h1_sub_τ_mul_R (by linarith)
      _ = 2 * δ / 3 := by dsimp [η]; ring
  linarith

/-- **Section 4 Power-Backoff Upper Bound** (Proof of Theorem 2.1):
under the Paley–Wiener assumption (Eq. (2)), for every $P > 0$,
$$C_{\mathrm{FB}}(P) \le C_{0,\mathrm{poly}}(P).$$ -/
theorem feedbackCapacity_le_polyFilterOnlyCapacity
    {S_Z : UnitAddCircle → ℝ} (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {P : ℝ} (hP : 0 < P) :
    feedbackCapacity S_Z P ≤ polyFilterOnlyCapacity S_Z P :=
  feedbackCapacity_le_polyFilterOnlyCapacity_of_approx hSD hPW hP
    (fun _ _ hAdm {_ _} hε hη ↦ pw_counterpart hSD hPW hAdm hε hη)

/-- **Theorem 2.1 (Filter-Only Gaussian Feedback-Capacity Formula, Eq. (16))**:
Under the Paley–Wiener assumption (Eq. (2)), for every $P > 0$,
$$C_{\mathrm{FB}}(P) = C_0(P).$$ -/
theorem feedbackCapacity_eq_filterOnlyCapacity
    {S_Z : UnitAddCircle → ℝ} (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {P : ℝ} (hP : 0 < P) :
    feedbackCapacity S_Z P = filterOnlyCapacity S_Z P :=
  le_antisymm
    ((feedbackCapacity_le_polyFilterOnlyCapacity hSD hPW hP).trans
      (polyFilterOnlyCapacity_le_filterOnlyCapacity hPW.1 hP.le
        (bddAbove_achievableFilterOnlyRates hPW P)))
    (filterOnlyCapacity_le_feedbackCapacity hPW.2.1 hP.le
      (bddAbove_achievableFeedbackRates hPW P))

/-- **Theorem 2.1 (Polynomial Filter Sufficiency for $C_0(P)$)**:
Under the Paley–Wiener assumption (Eq. (2)), for every $P > 0$, the supremum defining
$C_0(P)$ is unchanged when $B$ is restricted to real strictly causal polynomials:
$$C_0(P) = C_{0,\mathrm{poly}}(P).$$ -/
theorem filterOnlyCapacity_eq_polyFilterOnlyCapacity
    {S_Z : UnitAddCircle → ℝ} (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {P : ℝ} (hP : 0 < P) :
    filterOnlyCapacity S_Z P = polyFilterOnlyCapacity S_Z P :=
  le_antisymm
    ((filterOnlyCapacity_le_feedbackCapacity hPW.2.1 hP.le
      (bddAbove_achievableFeedbackRates hPW P)).trans
      (feedbackCapacity_le_polyFilterOnlyCapacity hSD hPW hP))
    (polyFilterOnlyCapacity_le_filterOnlyCapacity hPW.1 hP.le
      (bddAbove_achievableFilterOnlyRates hPW P))

/-- **Theorem 2.1 (Polynomial Filter Sufficiency for $C_{\mathrm{FB}}(P)$)**:
Under the Paley–Wiener assumption (Eq. (2)), for every $P > 0$,
$$C_{\mathrm{FB}}(P) = C_{0,\mathrm{poly}}(P).$$ -/
theorem feedbackCapacity_eq_polyFilterOnlyCapacity
    {S_Z : UnitAddCircle → ℝ} (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {P : ℝ} (hP : 0 < P) :
    feedbackCapacity S_Z P = polyFilterOnlyCapacity S_Z P :=
  (feedbackCapacity_eq_filterOnlyCapacity hSD hPW hP).trans
    (filterOnlyCapacity_eq_polyFilterOnlyCapacity hSD hPW hP)

/-- **Theorem 2.1 (Combined Main Theorem Statement, Eq. (16))**:
Under the Paley–Wiener assumption (Eq. (2)), for every $P > 0$:
1. $C_{\mathrm{FB}}(P) = C_0(P)$ (Eq. (16)), so the independent stationary component $S_V$
   may be set to zero in the feedback-capacity supremum, and
2. $C_0(P) = C_{0,\mathrm{poly}}(P)$, so the filter-only capacity supremum is unchanged when $B$ is
   restricted to real strictly causal polynomials. -/
theorem thm_main
    {S_Z : UnitAddCircle → ℝ} (hSD : IsNoiseSDF S_Z) (hPW : SatisfiesPaleyWiener S_Z)
    {P : ℝ} (hP : 0 < P) :
    feedbackCapacity S_Z P = filterOnlyCapacity S_Z P ∧
    filterOnlyCapacity S_Z P = polyFilterOnlyCapacity S_Z P :=
  ⟨feedbackCapacity_eq_filterOnlyCapacity hSD hPW hP,
    filterOnlyCapacity_eq_polyFilterOnlyCapacity hSD hPW hP⟩

/-! ### Section 5: Interleaved AR(1) Noise and SK(2) Stationary AR(2) Channel (lines 609–619) -/

/-- The noise spectral density function of the stationary AR(2) / interleaved AR(1) Gaussian
channel $Z_i + \beta Z_{i-2} = W_i$ ($|\beta| < 1$) from Section 5 (line 616):
$$S_Z(e^{i\theta}) = \frac{1}{|1 + \beta e^{2i\theta}|^2}.$$ -/
def interleavedAR1NoiseSDF (β : ℝ) (t : UnitAddCircle) : ℝ :=
  (‖(1 : ℂ) + (β : ℂ) * (AddCircle.toCircle t : ℂ) ^ 2‖ ^ 2)⁻¹

/-- Explicit formula for `interleavedAR1NoiseSDF`. -/
theorem interleavedAR1NoiseSDF_def (β : ℝ) (t : UnitAddCircle) :
    interleavedAR1NoiseSDF β t =
      (‖(1 : ℂ) + (β : ℂ) * (AddCircle.toCircle t : ℂ) ^ 2‖ ^ 2)⁻¹ := (rfl)

private lemma norm_one_add_beta_sq_le (β : ℝ) (t : UnitAddCircle) :
    ‖(1 : ℂ) + (β : ℂ) * (AddCircle.toCircle t : ℂ) ^ 2‖ ≤ 1 + |β| := by
  refine (norm_add_le (1 : ℂ) ((β : ℂ) * (AddCircle.toCircle t : ℂ) ^ 2)).trans_eq ?_
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, Circle.norm_coe,
    one_pow, mul_one]

private lemma sub_abs_le_norm_one_add_beta_sq (β : ℝ) (t : UnitAddCircle) :
    1 - |β| ≤ ‖(1 : ℂ) + (β : ℂ) * (AddCircle.toCircle t : ℂ) ^ 2‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (-((β : ℂ) * (AddCircle.toCircle t : ℂ) ^ 2))
  rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_pow, Circle.norm_coe, one_pow, mul_one] at h
  exact h

/-- **Uniform Lower Bound on the Interleaved AR(1) Noise SDF** (Section 5, line 616):
for $|\beta| < 1$ and every $e^{i\theta} \in \mathbb{T}$,
$$S_Z(e^{i\theta}) = \frac{1}{|1 + \beta e^{2i\theta}|^2} \ge \frac{1}{(1 + |\beta|)^2} > 0.$$ -/
theorem interleavedAR1NoiseSDF_ge {β : ℝ} (hβ : |β| < 1) (t : UnitAddCircle) :
    ((1 + |β|) ^ 2)⁻¹ ≤ interleavedAR1NoiseSDF β t := by
  rw [interleavedAR1NoiseSDF_def]
  have hpos : 0 < 1 - |β| := sub_pos.mpr hβ
  have hnorm_pos : 0 < ‖(1 : ℂ) + (β : ℂ) * (AddCircle.toCircle t : ℂ) ^ 2‖ :=
    hpos.trans_le (sub_abs_le_norm_one_add_beta_sq β t)
  exact inv_anti₀ (sq_pos_of_pos hnorm_pos)
    (pow_le_pow_left₀ hnorm_pos.le (norm_one_add_beta_sq_le β t) 2)

/-- **Uniform Upper Bound on the Interleaved AR(1) Noise SDF** (Section 5, line 616):
for $|\beta| < 1$ and every $e^{i\theta} \in \mathbb{T}$,
$$S_Z(e^{i\theta}) = \frac{1}{|1 + \beta e^{2i\theta}|^2} \le \frac{1}{(1 - |\beta|)^2}.$$ -/
theorem interleavedAR1NoiseSDF_le {β : ℝ} (hβ : |β| < 1) (t : UnitAddCircle) :
    interleavedAR1NoiseSDF β t ≤ ((1 - |β|) ^ 2)⁻¹ := by
  rw [interleavedAR1NoiseSDF_def]
  have hpos : 0 < 1 - |β| := sub_pos.mpr hβ
  exact inv_anti₀ (sq_pos_of_pos hpos)
    (pow_le_pow_left₀ hpos.le (sub_abs_le_norm_one_add_beta_sq β t) 2)

/-- For $|\beta| < 1$, the interleaved AR(1) noise SDF `interleavedAR1NoiseSDF β` is continuous on
$\mathbb{T}$. -/
theorem continuous_interleavedAR1NoiseSDF {β : ℝ} (hβ : |β| < 1) :
    Continuous (interleavedAR1NoiseSDF β) := by
  have hden : Continuous
      (fun t : UnitAddCircle ↦ ‖(1 : ℂ) + (β : ℂ) * (AddCircle.toCircle t : ℂ) ^ 2‖ ^ 2) :=
    ((continuous_const.add (continuous_const.mul (cont_toC.pow 2))).norm).pow 2
  refine hden.inv₀ fun t ↦ ?_
  have hpos : 0 < 1 - |β| := sub_pos.mpr hβ
  exact (sq_pos_of_pos (hpos.trans_le (sub_abs_le_norm_one_add_beta_sq β t))).ne'

/-- For $|\beta| < 1$, `interleavedAR1NoiseSDF β` is a valid (integrable, nonnegative, even) noise
SDF on $\mathbb{T}$ (Section 5, lines 612–617). -/
theorem isNoiseSDF_interleavedAR1NoiseSDF {β : ℝ} (hβ : |β| < 1) :
    IsNoiseSDF (interleavedAR1NoiseSDF β) := by
  refine ⟨integrable_of_continuous (continuous_interleavedAR1NoiseSDF hβ),
    Eventually.of_forall fun _ ↦ inv_nonneg.mpr (sq_nonneg _),
    Eventually.of_forall fun t ↦ ?_⟩
  simp only [interleavedAR1NoiseSDF_def, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj,
    ← Complex.norm_conj
      ((1 : ℂ) + (β : ℂ) * (starRingEnd ℂ (AddCircle.toCircle t : ℂ)) ^ 2),
    map_add, map_one, map_mul, map_pow, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
    RingHom.id_apply]

/-- For $|\beta| < 1$, `interleavedAR1NoiseSDF β` satisfies the positive essential infimum condition
(Eq. (3)) with lower bound $\delta = (1 + |\beta|)^{-2} > 0$
(Section 5). -/
theorem hasPositiveEssInf_interleavedAR1NoiseSDF {β : ℝ} (hβ : |β| < 1) :
    HasPositiveEssInf (interleavedAR1NoiseSDF β) := by
  refine ⟨((1 + |β|) ^ 2)⁻¹, ?_, Eventually.of_forall (interleavedAR1NoiseSDF_ge hβ)⟩
  have : 0 < 1 + |β| := by linarith [abs_nonneg β]
  positivity

/-- For $|\beta| < 1$, `interleavedAR1NoiseSDF β` satisfies the Paley–Wiener condition
(Eq. (2), Section 5). -/
theorem satisfiesPaleyWiener_interleavedAR1NoiseSDF {β : ℝ} (hβ : |β| < 1) :
    SatisfiesPaleyWiener (interleavedAR1NoiseSDF β) :=
  satisfiesPaleyWiener_of_hasPositiveEssInf
    (isNoiseSDF_interleavedAR1NoiseSDF hβ).1
    (hasPositiveEssInf_interleavedAR1NoiseSDF hβ)

/-- **Section 5 Application of Theorem 2.1 to the Interleaved AR(1) / Stationary AR(2) Channel**
(line 618): for any $|\beta| < 1$ and $P > 0$,
$$C_{\mathrm{FB}}(P) = C_0(P) = C_{0,\mathrm{poly}}(P)$$
for $S_Z(e^{i\theta}) = |1 + \beta e^{2i\theta}|^{-2}$. -/
theorem interleavedAR1_feedbackCapacity_eq {β : ℝ} (hβ : |β| < 1) {P : ℝ} (hP : 0 < P) :
    feedbackCapacity (interleavedAR1NoiseSDF β) P =
      filterOnlyCapacity (interleavedAR1NoiseSDF β) P ∧
    filterOnlyCapacity (interleavedAR1NoiseSDF β) P =
      polyFilterOnlyCapacity (interleavedAR1NoiseSDF β) P :=
  thm_main (isNoiseSDF_interleavedAR1NoiseSDF hβ) (satisfiesPaleyWiener_interleavedAR1NoiseSDF hβ)
    hP

/-- **Section 5 Application of Corollary 3.1 to the Interleaved AR(1) / Stationary AR(2) Channel**
(line 618): for any $|\beta| < 1$ and any admissible pair $(S_V, B)$ on the interleaved AR(1)
channel, there exists a sequence of real strictly causal filters $B_n \in z\mathcal{H}^2$
preserving the output spectrum and rate exactly while converging to the transmit power
$\mathcal{P}(S_V, B)$. -/
theorem interleavedAR1_approx_component_removal {β : ℝ} (hβ : |β| < 1)
    {S_V : UnitAddCircle → ℝ} {B : TauCeti.HardySpace}
    (hAdm : IsAdmissiblePair (interleavedAR1NoiseSDF β) S_V B) :
    ∃ B_seq : ℕ → TauCeti.HardySpace,
      (∀ n : ℕ, IsRealStrictlyCausalFilter (interleavedAR1NoiseSDF β) (B_seq n)) ∧
      (∀ n : ℕ, ∀ᵐ t : UnitAddCircle ∂μT,
        ‖(1 : ℂ) + ((B_seq n : L2T) t)‖ ^ 2 * interleavedAR1NoiseSDF β t =
          outputSDF (interleavedAR1NoiseSDF β) S_V B t) ∧
      Tendsto (fun n : ℕ ↦ filterOnlyPower (interleavedAR1NoiseSDF β) (B_seq n))
        atTop (𝓝 (powerFunctional (interleavedAR1NoiseSDF β) S_V B)) ∧
      (∀ n : ℕ,
        filterOnlyRate (B_seq n) = rateFunctional (interleavedAR1NoiseSDF β) S_V B) :=
  approx_component_removal_of_hasPositiveEssInf
    (isNoiseSDF_interleavedAR1NoiseSDF hβ) (hasPositiveEssInf_interleavedAR1NoiseSDF hβ) hAdm

/-- **Strict Generality of Theorem 2.1 on the Unit-Root Moving-Average Channel**
(Section 1.1 line 133 & Section 5 line 619):
for the unit-root moving-average noise spectrum $S_Z(e^{i\theta}) = |1 - e^{i\theta}|^2$
(`unitRootNoiseSDF`), the positive essential infimum condition (Eq. (3)) fails, yet
the Paley–Wiener condition (Eq. (2)) holds and Theorem 2.1 gives
$C_{\mathrm{FB}}(P) = C_0(P) = C_{0,\mathrm{poly}}(P)$ for every $P > 0$. -/
theorem unitRootNoiseSDF_feedbackCapacity_eq {P : ℝ} (hP : 0 < P) :
    ¬ HasPositiveEssInf unitRootNoiseSDF ∧
    SatisfiesPaleyWiener unitRootNoiseSDF ∧
    feedbackCapacity unitRootNoiseSDF P = filterOnlyCapacity unitRootNoiseSDF P ∧
    filterOnlyCapacity unitRootNoiseSDF P = polyFilterOnlyCapacity unitRootNoiseSDF P :=
  ⟨not_hasPositiveEssInf_unitRootNoiseSDF, satisfiesPaleyWiener_unitRootNoiseSDF,
    thm_main isNoiseSDF_unitRootNoiseSDF satisfiesPaleyWiener_unitRootNoiseSDF hP⟩

end Papers.arxiv_2609_15977

end
