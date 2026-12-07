module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Sur Richard Park, Auroni Huque Hashim,
   Siu Wun Cheung, Youngsoo Choi, Yeonjong Shin, "WGFINNs: Weak formulation-based GENERIC
   formalism informed neural networks", arXiv:2604.02601 (v2), https://arxiv.org/abs/2604.02601.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2604_02601.StrongFormBasic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Order.IntermediateValue

/-!
# Asymptotic Analysis & Conditional Zero-Crossing for 1D Strong-Form Loss

This module completes the formalization of Section 4.1 (`Analysis.tex`, lines 1–80) and
Appendix A.1 (`Appendix.tex`, lines 6–125) of *WGFINNs: Weak formulation-based GENERIC formalism
informed neural networks* (`arXiv:2604.02601v2`) under standard Lean axioms, building on
`Papers.arxiv_2604_02601.StrongFormBasic`.

## Main declarations

* `Papers.arxiv_2604_02601.thm_strong_form_as_limit` and
  `Papers.arxiv_2604_02601.thm_strong_form_as_diverges`: Almost-sure asymptotic bias limit
  $\Delta t (\theta_{\mathrm{strong}}^*(\Delta t) - \lambda) \to
  -\frac{\sigma^2}{x_0^2 \frac{e^{2\lambda T} - 1}{2\lambda T} + \sigma^2}$ and divergence
  $|\theta_{\mathrm{strong}}^*(\Delta t) - \lambda| \to \infty$ as $K \to \infty$ with
  $\Delta t = T / K$.
* `Papers.arxiv_2604_02601.piecewiseLinearSeqInterp`,
  `Papers.arxiv_2604_02601.continuousOn_piecewiseLinearSeqInterp`, and
  `Papers.arxiv_2604_02601.tendsto_mul_piecewiseLinearSeqInterp`: Piecewise-linear continuous
  interpolation of discrete sequences on $(0, T]$, its continuity on $(0, T]$, and its $t \to 0^+$
  asymptotic scaling limit.
* `Papers.arxiv_2604_02601.strongObsNormSq_pos_of_ne_zero`,
  `Papers.arxiv_2604_02601.strongInterpObsNormSq_pos`,
  `Papers.arxiv_2604_02601.continuousOn_eulerTruncationError`,
  `Papers.arxiv_2604_02601.continuousOn_strongErrorCont`,
  `Papers.arxiv_2604_02601.ae_continuousOn_strongErrorCont`, and
  `Papers.arxiv_2604_02601.ae_add_ne_zero_of_gaussianReal`: Strict positivity of the interpolated
  denominator and almost-sure continuity of $e(\cdot, \omega)$ on $(0, T]$.
* `Papers.arxiv_2604_02601.strongErrorCont`,
  `Papers.arxiv_2604_02601.thetaStrongStarCont`,
  `Papers.arxiv_2604_02601.thm_strong_form_cont_as_limit`,
  `Papers.arxiv_2604_02601.thm_strong_form_cont_as_diverges`,
  `Papers.arxiv_2604_02601.thm_strong_form_zero_crossing_cond`,
  `Papers.arxiv_2604_02601.thm_strong_form_zero_crossing_cond_of_gaussian`, and
  `Papers.arxiv_2604_02601.thm_strong_form_nonvacuity`: Continuous extension of the strong-form
  estimation error on $(0, T]$, its almost-sure $t \to 0^+$ limit and divergence, conditional
  probability $1$ of an exact zero-crossing $\theta_{\mathrm{strong}}^*(\Delta t^*) = \lambda$
  given $E_{\mathrm{po}} = \{\exists h \in (0, T], \theta_{\mathrm{strong}}^*(h) > \lambda\}$,
  its Gaussian specialization, and joint non-vacuity on an i.i.d. standard Gaussian product space.

## Source correspondence

* Section 4.1, Theorem 4.1 (`Analysis.tex:28-48`) and Appendix A.1 (`Appendix.tex:80-125`)
  $\leftrightarrow$ `thm_strong_form_as_limit`, `thm_strong_form_as_diverges`,
  `thm_strong_form_printed_counterexample`, `strongErrorCont`, `thm_strong_form_cont_as_limit`,
  `thm_strong_form_cont_as_diverges`, `thm_strong_form_zero_crossing_cond`,
  `thm_strong_form_zero_crossing_cond_of_gaussian`,
  `strongErrorCont_not_ae_continuousOn_of_rademacher`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology MeasureTheory ProbabilityTheory ENNReal NNReal Function

namespace Papers.arxiv_2604_02601

/-! ### 1. Discrete Almost-Sure Asymptotic Bias & Divergence -/

/-- Almost-sure scaled asymptotic bias limit for the 1D strong-form optimal estimator:
as $K \to \infty$ with $\Delta t_K = T / K$,
$\Delta t_K (\theta_{\mathrm{strong}}^*(\Delta t_K) - \lambda) \to
-\frac{\sigma^2}{x_0^2 \frac{e^{2\lambda T} - 1}{2\lambda T} + \sigma^2}$ almost surely. -/
theorem thm_strong_form_as_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (x₀ : ℝ) {lam T σ : ℝ} {ε : ℕ → Ω → ℝ}
    (hlam : lam ≠ 0) (hT : 0 < T) (hσ : 0 < σ)
    (hindep : iIndepFun ε μ) (hident : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (hLp : MemLp (ε 0) 2 μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0) (hvar : ∫ ω, (ε 0 ω) ^ 2 ∂μ = σ ^ 2) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun K : ℕ ↦ (T / (K : ℝ)) *
          (thetaStrongStar K (T / (K : ℝ))
            (noisyLinearSample x₀ lam (T / (K : ℝ)) (ε · ω)) - lam))
        atTop (𝓝 (strongLimitTrue x₀ lam T σ)) := by
  have hdt : Tendsto (fun K : ℕ ↦ T / (K : ℝ)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul T
    · filter_upwards [eventually_gt_atTop 0] with K hK
      exact div_pos hT (Nat.cast_pos.mpr hK)
  have htrunc :
      Tendsto (fun K : ℕ ↦ (T / (K : ℝ)) * eulerTruncationError lam (T / (K : ℝ)))
        atTop (𝓝 0) := by
    have hdt0 : Tendsto (fun K : ℕ ↦ T / (K : ℝ)) atTop (𝓝 0) :=
      tendsto_nhds_of_tendsto_nhdsWithin hdt
    simpa using hdt0.mul ((eulerTruncationError_tendsto_zero lam).comp hdt)
  have hD_pos : 0 < x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2 :=
    strongLimitTrue_denom_pos x₀ hlam hT hσ
  filter_upwards [ae_stdNoise_strong_laws hσ hindep hident hLp hmean hvar] with ω
    ⟨hE_mean, hE_sq, hE_lag⟩
  have hY := tendsto_inv_mul_strongObsNormSq x₀ σ hlam hT.ne' hE_mean hE_sq
  have hG := tendsto_inv_mul_strongNoiseCrossTerm x₀ lam T σ hE_mean hE_sq hE_lag
  have hquot :
      Tendsto
        (fun K : ℕ ↦
          ((K : ℝ)⁻¹ * strongNoiseCrossTerm x₀ lam (T / (K : ℝ)) σ (stdNoise σ (ε · ω)) K) /
            ((K : ℝ)⁻¹ * strongObsNormSq x₀ lam (T / (K : ℝ)) σ (stdNoise σ (ε · ω)) K))
        atTop (𝓝 (- σ / (x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2))) :=
    hG.div hY hD_pos.ne'
  have hcomb := htrunc.add (hquot.const_mul σ)
  have hlim :
      0 + σ * (- σ / (x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2)) =
        strongLimitTrue x₀ lam T σ := by rw [strongLimitTrue_def]; ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  have hY_ev_pos :
      ∀ᶠ K : ℕ in atTop,
        0 < (K : ℝ)⁻¹ * strongObsNormSq x₀ lam (T / (K : ℝ)) σ (stdNoise σ (ε · ω)) K :=
    (tendsto_order.1 hY).1 0 hD_pos
  filter_upwards [eventually_gt_atTop 0, hY_ev_pos] with K hK hYK_pos
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hh : T / (K : ℝ) ≠ 0 := div_ne_zero hT.ne' hK'
  have hYK_ne : strongObsNormSq x₀ lam (T / (K : ℝ)) σ (stdNoise σ (ε · ω)) K ≠ 0 :=
    fun hzero ↦ by simp [hzero] at hYK_pos
  rw [thetaStrongStar_sub_eq hh hσ.ne' hYK_ne]
  set Y := strongObsNormSq x₀ lam (T / (K : ℝ)) σ (stdNoise σ (ε · ω)) K
  set G := strongNoiseCrossTerm x₀ lam (T / (K : ℝ)) σ (stdNoise σ (ε · ω)) K
  field_simp [hK', hh, hYK_ne]

/-- Almost-sure divergence of the 1D strong-form optimal estimator error:
as $K \to \infty$ with $\Delta t_K = T / K$,
$|\theta_{\mathrm{strong}}^*(\Delta t_K) - \lambda| \to \infty$ almost surely. -/
theorem thm_strong_form_as_diverges
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (x₀ : ℝ) {lam T σ : ℝ} {ε : ℕ → Ω → ℝ}
    (hlam : lam ≠ 0) (hT : 0 < T) (hσ : 0 < σ)
    (hindep : iIndepFun ε μ) (hident : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (hLp : MemLp (ε 0) 2 μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0) (hvar : ∫ ω, (ε 0 ω) ^ 2 ∂μ = σ ^ 2) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun K : ℕ ↦ |thetaStrongStar K (T / (K : ℝ))
          (noisyLinearSample x₀ lam (T / (K : ℝ)) (ε · ω)) - lam|)
        atTop atTop := by
  have hL_pos : 0 < |strongLimitTrue x₀ lam T σ| :=
    abs_pos.mpr (strongLimitTrue_neg x₀ hlam hT hσ).ne
  have hdt_inv : Tendsto (fun K : ℕ ↦ (K : ℝ) / T) atTop atTop := by
    simpa [div_eq_inv_mul] using
      Tendsto.const_mul_atTop (inv_pos.mpr hT) tendsto_natCast_atTop_atTop
  filter_upwards [thm_strong_form_as_limit x₀ hlam hT hσ hindep hident hLp hmean hvar] with ω hω
  have hprod :
      Tendsto
        (fun K : ℕ ↦ |(T / (K : ℝ)) *
          (thetaStrongStar K (T / (K : ℝ))
            (noisyLinearSample x₀ lam (T / (K : ℝ)) (ε · ω)) - lam)| * ((K : ℝ) / T))
        atTop atTop :=
    Tendsto.pos_mul_atTop hL_pos hω.abs hdt_inv
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with K hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hdt_pos : 0 < T / (K : ℝ) := div_pos hT hK_pos
  rw [abs_mul, abs_of_pos hdt_pos]
  field_simp [hT.ne', hK_pos.ne']

/-! ### 2. Piecewise-Linear Continuous Sequence Interpolation on $(0, T]$ -/

/-- Piecewise-linear interpolation of a sequence $a : \mathbb{N} \to \mathbb{R}$ on the intervals
$(T / (N + 1), T / N]$ where $N = \lfloor T / t \rfloor$:
$$a_N + \frac{\frac{T}{N} - t}{\frac{T}{N} - \frac{T}{N+1}} (a_{N+1} - a_N).$$ -/
def piecewiseLinearSeqInterp (T : ℝ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  let N := ⌊T / t⌋₊
  a N + ((T / (N : ℝ) - t) / (T / (N : ℝ) - T / ((N + 1 : ℕ) : ℝ))) * (a (N + 1) - a N)

theorem piecewiseLinearSeqInterp_def (T : ℝ) (a : ℕ → ℝ) (t : ℝ) :
    piecewiseLinearSeqInterp T a t =
      a ⌊T / t⌋₊ +
        ((T / (⌊T / t⌋₊ : ℝ) - t) /
          (T / (⌊T / t⌋₊ : ℝ) - T / ((⌊T / t⌋₊ + 1 : ℕ) : ℝ))) *
        (a (⌊T / t⌋₊ + 1) - a ⌊T / t⌋₊) := by rfl

@[simp, grind =]
theorem piecewiseLinearSeqInterp_div_natCast {T : ℝ} (hT : 0 < T) (a : ℕ → ℝ) (K : ℕ) :
    piecewiseLinearSeqInterp T a (T / (K : ℝ)) = a K := by
  have hquot : T / (T / (K : ℝ)) = (K : ℝ) := div_div_cancel₀ hT.ne'
  unfold piecewiseLinearSeqInterp
  simp [hquot]

/-- Affine piece of `piecewiseLinearSeqInterp T a` on the cell $(T / (N + 1), T / N]$. -/
private def seqInterpAffine (T : ℝ) (a : ℕ → ℝ) (N : ℕ) (s : ℝ) : ℝ :=
  a N + ((T / (N : ℝ) - s) / (T / (N : ℝ) - T / ((N + 1 : ℕ) : ℝ))) * (a (N + 1) - a N)

private theorem continuous_seqInterpAffine (T : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    Continuous (seqInterpAffine T a N) := by
  unfold seqInterpAffine
  fun_prop

private theorem floor_div_eq_of_mem_Ioc {T s : ℝ} {N : ℕ}
    (hT : 0 < T) (hN : 0 < N)
    (hs : s ∈ Set.Ioc (T / ((N + 1 : ℕ) : ℝ)) (T / (N : ℝ))) :
    ⌊T / s⌋₊ = N := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hs_pos : 0 < s := lt_trans (div_pos hT hN1_pos) hs.1
  rw [Nat.floor_eq_iff (div_nonneg hT.le hs_pos.le)]
  refine ⟨(le_div_iff₀ hs_pos).mpr (by linarith [(le_div_iff₀ hN_pos).mp hs.2]), ?_⟩
  have hlt : T < s * ((N + 1 : ℕ) : ℝ) := by linarith [(div_lt_iff₀ hN1_pos).mp hs.1]
  exact (div_lt_iff₀ hs_pos).mpr (by push_cast at hlt ⊢; linarith)

private theorem piecewiseLinearSeqInterp_eq_affine_of_mem_Ioc {T s : ℝ} (a : ℕ → ℝ) {N : ℕ}
    (hT : 0 < T) (hN : 0 < N)
    (hs : s ∈ Set.Ioc (T / ((N + 1 : ℕ) : ℝ)) (T / (N : ℝ))) :
    piecewiseLinearSeqInterp T a s = seqInterpAffine T a N s := by
  rw [piecewiseLinearSeqInterp_def, floor_div_eq_of_mem_Ioc hT hN hs]
  rfl

private theorem seqInterpAffine_left_end {T : ℝ} (a : ℕ → ℝ) {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    seqInterpAffine T a N (T / ((N + 1 : ℕ) : ℝ)) = a (N + 1) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlt : T / ((N + 1 : ℕ) : ℝ) < T / (N : ℝ) :=
    div_lt_div_of_pos_left hT hN_pos (by exact_mod_cast Nat.lt_succ_self N)
  unfold seqInterpAffine
  rw [div_self (sub_pos.mpr hlt).ne']
  ring

/-- For any $T > 0$ and any real sequence $a : \mathbb{N} \to \mathbb{R}$, the piecewise-linear
interpolation `piecewiseLinearSeqInterp T a` is continuous on $(0, T]$. -/
theorem continuousOn_piecewiseLinearSeqInterp {T : ℝ} (hT : 0 < T) (a : ℕ → ℝ) :
    ContinuousOn (piecewiseLinearSeqInterp T a) (Set.Ioc 0 T) := by
  intro t ht
  set N := ⌊T / t⌋₊
  have hN_pos : 0 < N := Nat.floor_pos.mpr ((one_le_div ht.1).mpr ht.2)
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN1_real : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have h_le_div : (N : ℝ) ≤ T / t := Nat.floor_le (div_nonneg hT.le ht.1.le)
  have h_lt_div : T / t < ((N + 1 : ℕ) : ℝ) := by simpa [N] using Nat.lt_floor_add_one (T / t)
  have ht_le : t ≤ T / (N : ℝ) :=
    (le_div_iff₀ hN_real).mpr (by linarith [(le_div_iff₀ ht.1).mp h_le_div])
  have ht_gt : T / ((N + 1 : ℕ) : ℝ) < t :=
    (div_lt_iff₀ hN1_real).mpr (by linarith [(div_lt_iff₀ ht.1).mp h_lt_div])
  rcases lt_or_eq_of_le ht_le with ht_lt | ht_eq
  · have hev : piecewiseLinearSeqInterp T a =ᶠ[𝓝 t] seqInterpAffine T a N :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht_gt ht_lt) fun s hs ↦
        piecewiseLinearSeqInterp_eq_affine_of_mem_Ioc a hT hN_pos ⟨hs.1, hs.2.le⟩
    exact ((continuous_seqInterpAffine T a N).continuousAt.congr hev.symm).continuousWithinAt
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN_pos) with hN1 | hN2
    · have htT : t = T := by rw [ht_eq, ← hN1]; simp
      have hsub_lt : T / ((1 + 1 : ℕ) : ℝ) < T :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < ((1 + 1 : ℕ) : ℝ))).mpr (by norm_num; linarith)
      have hmem : Set.Ioc (T / ((1 + 1 : ℕ) : ℝ)) T ∈ 𝓝[Set.Ioc 0 T] T :=
        mem_nhdsWithin.mpr ⟨Set.Ioi (T / ((1 + 1 : ℕ) : ℝ)), isOpen_Ioi, hsub_lt,
          fun _ ⟨hs1, hs2⟩ ↦ ⟨hs1, hs2.2⟩⟩
      have hev : piecewiseLinearSeqInterp T a =ᶠ[𝓝[Set.Ioc 0 T] T] seqInterpAffine T a 1 :=
        Filter.eventuallyEq_of_mem hmem fun s hs ↦
          piecewiseLinearSeqInterp_eq_affine_of_mem_Ioc a hT one_pos (by simpa using hs)
      have hval : piecewiseLinearSeqInterp T a T = seqInterpAffine T a 1 T :=
        piecewiseLinearSeqInterp_eq_affine_of_mem_Ioc a hT one_pos (by simp [hT])
      rw [htT]
      exact (continuous_seqInterpAffine T a 1).continuousWithinAt.congr_of_eventuallyEq hev hval
    · set M := N - 1
      have hM_pos : 0 < M := Nat.sub_pos_of_lt hN2
      have hM1 : M + 1 = N := Nat.sub_add_cancel hN_pos
      have ht_lt_M : t < T / (M : ℝ) := by
        rw [ht_eq]
        exact div_lt_div_of_pos_left hT (Nat.cast_pos.mpr hM_pos)
          (by exact_mod_cast (show M < N by omega))
      have hleft : ContinuousWithinAt (piecewiseLinearSeqInterp T a) (Set.Iic t) t := by
        have hmem : Set.Ioc (T / ((N + 1 : ℕ) : ℝ)) t ∈ 𝓝[Set.Iic t] t :=
          mem_nhdsWithin.mpr ⟨Set.Ioi (T / ((N + 1 : ℕ) : ℝ)), isOpen_Ioi, ht_gt,
            fun _ ⟨hs1, hs2⟩ ↦ ⟨hs1, hs2⟩⟩
        have hev : piecewiseLinearSeqInterp T a =ᶠ[𝓝[Set.Iic t] t] seqInterpAffine T a N :=
          Filter.eventuallyEq_of_mem hmem fun s hs ↦ by
            rw [ht_eq] at hs
            exact piecewiseLinearSeqInterp_eq_affine_of_mem_Ioc a hT hN_pos hs
        have hval : piecewiseLinearSeqInterp T a t = seqInterpAffine T a N t :=
          piecewiseLinearSeqInterp_eq_affine_of_mem_Ioc a hT hN_pos ⟨ht_gt, ht_le⟩
        exact (continuous_seqInterpAffine T a N).continuousWithinAt.congr_of_eventuallyEq hev hval
      have hright : ContinuousWithinAt (piecewiseLinearSeqInterp T a) (Set.Ioi t) t := by
        have hmem : Set.Ioo t (T / (M : ℝ)) ∈ 𝓝[Set.Ioi t] t :=
          mem_nhdsWithin.mpr ⟨Set.Iio (T / (M : ℝ)), isOpen_Iio, ht_lt_M,
            fun _ ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1⟩⟩
        have hev : piecewiseLinearSeqInterp T a =ᶠ[𝓝[Set.Ioi t] t] seqInterpAffine T a M :=
          Filter.eventuallyEq_of_mem hmem fun s hs ↦ by
            refine piecewiseLinearSeqInterp_eq_affine_of_mem_Ioc a hT hM_pos ?_
            rw [hM1, ← ht_eq]
            exact ⟨hs.1, hs.2.le⟩
        have hval : piecewiseLinearSeqInterp T a t = seqInterpAffine T a M t := by
          rw [ht_eq, piecewiseLinearSeqInterp_div_natCast hT a N, ← hM1,
            seqInterpAffine_left_end a hT hM_pos]
        exact (continuous_seqInterpAffine T a M).continuousWithinAt.congr_of_eventuallyEq hev hval
      have hcontAt : ContinuousAt (piecewiseLinearSeqInterp T a) t := by
        rw [← continuousWithinAt_univ, ← Set.Iic_union_Ioi (a := t)]
        exact hleft.union hright
      exact hcontAt.continuousWithinAt

/-- If $\frac{1}{N} a_N \to L$ as $N \to \infty$, then for $T > 0$,
$t \cdot \mathrm{piecewiseLinearSeqInterp}(T, a, t) \to T L$ as $t \to 0^+$. -/
theorem tendsto_mul_piecewiseLinearSeqInterp {T L : ℝ} {a : ℕ → ℝ}
    (hT : 0 < T) (ha : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * a N) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ ↦ t * piecewiseLinearSeqInterp T a t) (𝓝[>] 0) (𝓝 (T * L)) := by
  have hfloor_atTop : Tendsto (fun t : ℝ ↦ ⌊T / t⌋₊) (𝓝[>] 0) atTop := by
    have hdiv : Tendsto (fun t : ℝ ↦ T / t) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hT tendsto_inv_nhdsGT_zero
    exact tendsto_nat_floor_atTop.comp hdiv
  have hfloor_succ_atTop : Tendsto (fun t : ℝ ↦ ⌊T / t⌋₊ + 1) (𝓝[>] 0) atTop :=
    (tendsto_add_atTop_nat 1).comp hfloor_atTop
  have h_tN : Tendsto (fun t : ℝ ↦ t * (⌊T / t⌋₊ : ℝ)) (𝓝[>] 0) (𝓝 T) := by
    have hlow : Tendsto (fun t : ℝ ↦ T - t) (𝓝[>] 0) (𝓝 T) := by
      simpa using (tendsto_const_nhds (x := T)).sub
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h1 : T / t - 1 ≤ (⌊T / t⌋₊ : ℝ) := (Nat.sub_one_lt_floor (T / t)).le
      have h2 := mul_le_mul_of_nonneg_left h1 ht.le
      have h3 : t * (T / t - 1) = T - t := by rw [mul_sub, mul_div_cancel₀ _ ht.ne', mul_one]
      linarith
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h1 : (⌊T / t⌋₊ : ℝ) ≤ T / t := Nat.floor_le (div_nonneg hT.le ht.le)
      have h2 := mul_le_mul_of_nonneg_left h1 ht.le
      rwa [mul_div_cancel₀ _ ht.ne'] at h2
  have h_tN1 : Tendsto (fun t : ℝ ↦ t * ((⌊T / t⌋₊ + 1 : ℕ) : ℝ)) (𝓝[>] 0) (𝓝 T) := by
    have hadd :
        (fun t : ℝ ↦ t * ((⌊T / t⌋₊ + 1 : ℕ) : ℝ)) =
          fun t : ℝ ↦ t * (⌊T / t⌋₊ : ℝ) + t := by ext t; push_cast; ring
    rw [hadd]
    simpa using h_tN.add (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ)))
  have h_aN : Tendsto (fun t : ℝ ↦ t * a ⌊T / t⌋₊) (𝓝[>] 0) (𝓝 (T * L)) := by
    have hprod := h_tN.mul (ha.comp hfloor_atTop)
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ⟨ht_pos, ht_lt⟩
    have hN_pos : 0 < ⌊T / t⌋₊ := Nat.floor_pos.mpr ((one_le_div ht_pos).mpr ht_lt.le)
    have hN' : (⌊T / t⌋₊ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    simp only [Function.comp_apply]
    field_simp [hN']
  have h_aN1 : Tendsto (fun t : ℝ ↦ t * a (⌊T / t⌋₊ + 1)) (𝓝[>] 0) (𝓝 (T * L)) := by
    have hprod := h_tN1.mul (ha.comp hfloor_succ_atTop)
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    have hN1' : ((⌊T / t⌋₊ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    field_simp [hN1']
  have hdiff0 :
      Tendsto
        (fun t : ℝ ↦ |t * a ⌊T / t⌋₊ - T * L| + |t * a (⌊T / t⌋₊ + 1) - T * L|)
        (𝓝[>] 0) (𝓝 0) := by
    have h0a : Tendsto (fun t : ℝ ↦ |t * a ⌊T / t⌋₊ - T * L|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_sub_nhds_zero_iff.mpr h_aN).abs
    have h0b : Tendsto (fun t : ℝ ↦ |t * a (⌊T / t⌋₊ + 1) - T * L|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_sub_nhds_zero_iff.mpr h_aN1).abs
    simpa using h0a.add h0b
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdiff0
  filter_upwards [Ioo_mem_nhdsGT hT] with t ⟨ht_pos, ht_lt⟩
  rw [Real.norm_eq_abs]
  set N := ⌊T / t⌋₊
  have hN_pos : 0 < N := Nat.floor_pos.mpr ((one_le_div ht_pos).mpr ht_lt.le)
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN1_real : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have h_le_div : (N : ℝ) ≤ T / t := Nat.floor_le (div_nonneg hT.le ht_pos.le)
  have h_lt_div : T / t < ((N + 1 : ℕ) : ℝ) := by simpa [N] using Nat.lt_floor_add_one (T / t)
  have ht_le : t ≤ T / (N : ℝ) :=
    (le_div_iff₀ hN_real).mpr (by linarith [(le_div_iff₀ ht_pos).mp h_le_div])
  have ht_gt : T / ((N + 1 : ℕ) : ℝ) < t :=
    (div_lt_iff₀ hN1_real).mpr (by linarith [(div_lt_iff₀ ht_pos).mp h_lt_div])
  set w := (T / (N : ℝ) - t) / (T / (N : ℝ) - T / ((N + 1 : ℕ) : ℝ))
  have hden_pos : 0 < T / (N : ℝ) - T / ((N + 1 : ℕ) : ℝ) := by linarith
  have hw_nonneg : 0 ≤ w := div_nonneg (sub_nonneg.mpr ht_le) hden_pos.le
  have hw_le_one : w ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
  have h1w_nonneg : 0 ≤ 1 - w := sub_nonneg.mpr hw_le_one
  have h1w_le_one : 1 - w ≤ 1 := by linarith
  have hdecomp :
      t * piecewiseLinearSeqInterp T a t - T * L =
        (1 - w) * (t * a N - T * L) + w * (t * a (N + 1) - T * L) := by
    change t * (a N + w * (a (N + 1) - a N)) - T * L = _
    ring
  rw [hdecomp]
  calc
    |(1 - w) * (t * a N - T * L) + w * (t * a (N + 1) - T * L)|
      ≤ |(1 - w) * (t * a N - T * L)| + |w * (t * a (N + 1) - T * L)| := abs_add_le _ _
    _ = (1 - w) * |t * a N - T * L| + w * |t * a (N + 1) - T * L| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1w_nonneg, abs_of_nonneg hw_nonneg]
    _ ≤ 1 * |t * a N - T * L| + 1 * |t * a (N + 1) - T * L| := by gcongr
    _ = |t * a N - T * L| + |t * a (N + 1) - T * L| := by ring

/-! ### 3. Continuous Strong-Form Extension, Positivity & Almost-Sure Continuity -/

/-- Continuous piecewise-linear extension $y(t)$ of the denominator norm squared
$\|\bm{Y}_N(\lambda T / N)\|_2^2$ on $(0, T]$. -/
def strongInterpObsNormSq
    {Ω : Type*} (x₀ lam T σ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  piecewiseLinearSeqInterp T
    (fun N ↦ strongObsNormSq x₀ lam (T / (N : ℝ)) σ (stdNoise σ (ε · ω)) N) t

theorem strongInterpObsNormSq_def
    {Ω : Type*} (x₀ lam T σ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    strongInterpObsNormSq x₀ lam T σ ε t ω =
      piecewiseLinearSeqInterp T
        (fun N ↦ strongObsNormSq x₀ lam (T / (N : ℝ)) σ (stdNoise σ (ε · ω)) N) t := by rfl

/-- Continuous piecewise-linear extension $g(t)$ of the numerator cross term
$G_N(\lambda T / N)$ on $(0, T]$. -/
def strongInterpNoiseCross
    {Ω : Type*} (x₀ lam T σ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  piecewiseLinearSeqInterp T
    (fun N ↦ strongNoiseCrossTerm x₀ lam (T / (N : ℝ)) σ (stdNoise σ (ε · ω)) N) t

theorem strongInterpNoiseCross_def
    {Ω : Type*} (x₀ lam T σ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    strongInterpNoiseCross x₀ lam T σ ε t ω =
      piecewiseLinearSeqInterp T
        (fun N ↦ strongNoiseCrossTerm x₀ lam (T / (N : ℝ)) σ (stdNoise σ (ε · ω)) N) t := by rfl

/-- Continuous piecewise-linear extension
$e(t) = \mathcal{E}_{\lambda,t} + \sigma \frac{g(t)}{t y(t)}$
of the strong-form parameter estimation error on $(0, T]$. -/
def strongErrorCont
    {Ω : Type*} (x₀ lam T σ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  eulerTruncationError lam t +
    σ * (strongInterpNoiseCross x₀ lam T σ ε t ω /
      (t * strongInterpObsNormSq x₀ lam T σ ε t ω))

theorem strongErrorCont_def
    {Ω : Type*} (x₀ lam T σ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    strongErrorCont x₀ lam T σ ε t ω =
      eulerTruncationError lam t +
        σ * (strongInterpNoiseCross x₀ lam T σ ε t ω /
          (t * strongInterpObsNormSq x₀ lam T σ ε t ω)) := by rfl

/-- Continuous extension $\theta_{\mathrm{strong}}^*(t) = \lambda + e(t)$ of the strong-form
optimal estimator on $(0, T]$. -/
def thetaStrongStarCont
    {Ω : Type*} (x₀ lam T σ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  lam + strongErrorCont x₀ lam T σ ε t ω

theorem thetaStrongStarCont_def
    {Ω : Type*} (x₀ lam T σ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    thetaStrongStarCont x₀ lam T σ ε t ω =
      lam + strongErrorCont x₀ lam T σ ε t ω := by rfl

@[simp, grind =]
theorem thetaStrongStarCont_sub_lam
    {Ω : Type*} (x₀ lam T σ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    thetaStrongStarCont x₀ lam T σ ε t ω - lam = strongErrorCont x₀ lam T σ ε t ω := by
  unfold thetaStrongStarCont; ring

@[simp]
theorem thetaStrongStarCont_eq_lam_iff
    {Ω : Type*} (x₀ lam T σ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    thetaStrongStarCont x₀ lam T σ ε t ω = lam ↔ strongErrorCont x₀ lam T σ ε t ω = 0 := by
  unfold thetaStrongStarCont; constructor <;> intro h <;> linarith

@[simp]
theorem lam_lt_thetaStrongStarCont_iff
    {Ω : Type*} (x₀ lam T σ : ℝ) (ε : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    lam < thetaStrongStarCont x₀ lam T σ ε t ω ↔ 0 < strongErrorCont x₀ lam T σ ε t ω := by
  unfold thetaStrongStarCont; constructor <;> intro h <;> linarith

/-- Whenever $N \ge 1$, $\sigma \ne 0$, and the initial noisy observation
$y_0 = x_0 + \varepsilon_0$ is nonzero, the denominator squared norm $\|\bm{Y}_N(\lambda h)\|_2^2$
is strictly positive. -/
theorem strongObsNormSq_pos_of_ne_zero {x₀ lam h σ : ℝ} {ε : ℕ → ℝ} {N : ℕ}
    (hN : 0 < N) (hσ : σ ≠ 0) (hy0 : x₀ + ε 0 ≠ 0) :
    0 < strongObsNormSq x₀ lam h σ (stdNoise σ ε) N := by
  rw [strongObsNormSq_def]
  have hterm :
      (linearTraj x₀ lam (((0 : ℕ) : ℝ) * h) + σ * stdNoise σ ε 0) ^ 2 ≤
        ∑ j ∈ Finset.range N, (linearTraj x₀ lam ((j : ℝ) * h) + σ * stdNoise σ ε j) ^ 2 :=
    Finset.single_le_sum
      (f := fun j : ℕ ↦ (linearTraj x₀ lam ((j : ℝ) * h) + σ * stdNoise σ ε j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr hN)
  have h0 : (linearTraj x₀ lam (((0 : ℕ) : ℝ) * h) + σ * stdNoise σ ε 0) ^ 2 = (x₀ + ε 0) ^ 2 := by
    simp [mul_stdNoise hσ]
  rw [h0] at hterm
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hy0) hterm

/-- Whenever $T > 0$, $\sigma \ne 0$, $t \in (0, T]$, and $x_0 + \varepsilon_0(\omega) \ne 0$,
the piecewise-linear denominator $y(t, \omega)$ is strictly positive. -/
theorem strongInterpObsNormSq_pos {Ω : Type*} {x₀ lam T σ : ℝ} {ε : ℕ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hT : 0 < T) (hσ : σ ≠ 0) (ht : t ∈ Set.Ioc 0 T) (hy0 : x₀ + ε 0 ω ≠ 0) :
    0 < strongInterpObsNormSq x₀ lam T σ ε t ω := by
  set a : ℕ → ℝ := fun N ↦ strongObsNormSq x₀ lam (T / (N : ℝ)) σ (stdNoise σ (ε · ω)) N
  set N := ⌊T / t⌋₊
  have hN_pos : 0 < N := Nat.floor_pos.mpr ((one_le_div ht.1).mpr ht.2)
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN1_real : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have h_le_div : (N : ℝ) ≤ T / t := Nat.floor_le (div_nonneg hT.le ht.1.le)
  have h_lt_div : T / t < ((N + 1 : ℕ) : ℝ) := by simpa [N] using Nat.lt_floor_add_one (T / t)
  have ht_le : t ≤ T / (N : ℝ) :=
    (le_div_iff₀ hN_real).mpr (by linarith [(le_div_iff₀ ht.1).mp h_le_div])
  have ht_gt : T / ((N + 1 : ℕ) : ℝ) < t :=
    (div_lt_iff₀ hN1_real).mpr (by linarith [(div_lt_iff₀ ht.1).mp h_lt_div])
  set w := (T / (N : ℝ) - t) / (T / (N : ℝ) - T / ((N + 1 : ℕ) : ℝ))
  have hden_pos : 0 < T / (N : ℝ) - T / ((N + 1 : ℕ) : ℝ) := by linarith
  have hw_nonneg : 0 ≤ w := div_nonneg (sub_nonneg.mpr ht_le) hden_pos.le
  have hw_lt_one : w < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have haN : 0 < a N := strongObsNormSq_pos_of_ne_zero hN_pos hσ hy0
  have haN1 : 0 < a (N + 1) := strongObsNormSq_pos_of_ne_zero (Nat.succ_pos N) hσ hy0
  have heq : strongInterpObsNormSq x₀ lam T σ ε t ω = (1 - w) * a N + w * a (N + 1) := by
    rw [strongInterpObsNormSq_def, piecewiseLinearSeqInterp_def]
    change a N + w * (a (N + 1) - a N) = (1 - w) * a N + w * a (N + 1)
    ring
  rw [heq]
  nlinarith

/-- The forward Euler local truncation error $\mathcal{E}_{\lambda,t}$ is continuous on $(0, T]$. -/
theorem continuousOn_eulerTruncationError (lam T : ℝ) :
    ContinuousOn (eulerTruncationError lam) (Set.Ioc 0 T) := by
  have heq : eulerTruncationError lam = fun h ↦ (Real.exp (lam * h) - 1) / h - lam :=
    funext (eulerTruncationError_def lam)
  rw [heq]
  have hnum : ContinuousOn (fun h : ℝ ↦ Real.exp (lam * h) - 1) (Set.Ioc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).continuousOn
  exact (hnum.div continuousOn_id (fun _ hs ↦ hs.1.ne')).sub continuousOn_const

/-- Whenever $T > 0$, $\sigma \ne 0$, and $x_0 + \varepsilon_0(\omega) \ne 0$, the continuous
strong-form estimation error extension $s \mapsto e(s, \omega)$ is continuous on $(0, T]$. -/
theorem continuousOn_strongErrorCont {Ω : Type*} {x₀ lam T σ : ℝ} {ε : ℕ → Ω → ℝ} {ω : Ω}
    (hT : 0 < T) (hσ : σ ≠ 0) (hy0 : x₀ + ε 0 ω ≠ 0) :
    ContinuousOn (fun s ↦ strongErrorCont x₀ lam T σ ε s ω) (Set.Ioc 0 T) := by
  have heq :
      (fun s ↦ strongErrorCont x₀ lam T σ ε s ω) =
        fun s ↦ eulerTruncationError lam s +
          σ * (strongInterpNoiseCross x₀ lam T σ ε s ω /
            (s * strongInterpObsNormSq x₀ lam T σ ε s ω)) := by
    ext s; exact strongErrorCont_def x₀ lam T σ ε s ω
  rw [heq]
  have hg : ContinuousOn (fun s ↦ strongInterpNoiseCross x₀ lam T σ ε s ω) (Set.Ioc 0 T) :=
    continuousOn_piecewiseLinearSeqInterp hT _
  have hy : ContinuousOn (fun s ↦ strongInterpObsNormSq x₀ lam T σ ε s ω) (Set.Ioc 0 T) :=
    continuousOn_piecewiseLinearSeqInterp hT _
  have hden_ne : ∀ s ∈ Set.Ioc 0 T, s * strongInterpObsNormSq x₀ lam T σ ε s ω ≠ 0 :=
    fun s hs ↦ (mul_pos hs.1 (strongInterpObsNormSq_pos hT hσ hs hy0)).ne'
  exact (continuousOn_eulerTruncationError lam T).add
    (continuousOn_const.mul (hg.div (continuousOn_id.mul hy) hden_ne))

/-- If $x_0 + \varepsilon_0(\omega) \ne 0$ almost surely, then $s \mapsto e(s, \omega)$ is almost
surely continuous on $(0, T]$. -/
theorem ae_continuousOn_strongErrorCont
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x₀ lam T σ : ℝ} {ε : ℕ → Ω → ℝ}
    (hT : 0 < T) (hσ : σ ≠ 0) (hy0 : ∀ᵐ ω ∂μ, x₀ + ε 0 ω ≠ 0) :
    ∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ strongErrorCont x₀ lam T σ ε s ω) (Set.Ioc 0 T) :=
  hy0.mono fun _ hω ↦ continuousOn_strongErrorCont hT hσ hω

/-- If $\varepsilon_0$ has a non-degenerate centered Gaussian law $\mathcal{N}(0, v)$ with
$v \ne 0$, then $x_0 + \varepsilon_0 \ne 0$ almost surely for any $x_0 \in \mathbb{R}$. -/
theorem ae_add_ne_zero_of_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (x₀ : ℝ) {ε : ℕ → Ω → ℝ} {v : ℝ≥0}
    (hmeas : AEMeasurable (ε 0) μ) (hlaw : Measure.map (ε 0) μ = gaussianReal 0 v)
    (hv : v ≠ 0) :
    ∀ᵐ ω ∂μ, x₀ + ε 0 ω ≠ 0 := by
  rw [ae_iff]
  have hset : {ω | ¬x₀ + ε 0 ω ≠ 0} = ε 0 ⁻¹' {-x₀} := by
    ext ω; simp [add_eq_zero_iff_eq_neg']
  rw [hset, ← Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton (-x₀)), hlaw]
  exact gaussianReal_absolutelyContinuous 0 hv Real.volume_singleton

/-- At every grid step size $t = T / K$ ($K \ge 1$), the continuous extension `strongErrorCont`
coincides with the discrete strong-form estimation error
$\theta_{\mathrm{strong}}^*(T / K) - \lambda$. -/
theorem strongErrorCont_div_natCast
    {Ω : Type*} {x₀ lam T σ : ℝ} {ε : ℕ → Ω → ℝ} {K : ℕ} {ω : Ω}
    (hT : 0 < T) (hσ : σ ≠ 0) (hK : 0 < K)
    (hY : strongObsNormSq x₀ lam (T / (K : ℝ)) σ (stdNoise σ (ε · ω)) K ≠ 0) :
    strongErrorCont x₀ lam T σ ε (T / (K : ℝ)) ω =
      thetaStrongStar K (T / (K : ℝ))
        (noisyLinearSample x₀ lam (T / (K : ℝ)) (ε · ω)) - lam := by
  have hh : T / (K : ℝ) ≠ 0 := div_ne_zero hT.ne' (Nat.cast_ne_zero.mpr hK.ne')
  rw [thetaStrongStar_sub_eq hh hσ hY]
  unfold strongErrorCont strongInterpNoiseCross strongInterpObsNormSq
  rw [piecewiseLinearSeqInterp_div_natCast hT _ K, piecewiseLinearSeqInterp_div_natCast hT _ K]
  ring

/-! ### 4. Continuous Asymptotic Limit, Divergence & Conditional Zero-Crossing -/

/-- Almost-sure continuous-parameter limit for the interpolated error:
$\lim_{t \to 0^+} t e(t) =
-\frac{\sigma^2}{x_0^2 \frac{e^{2\lambda T} - 1}{2\lambda T} + \sigma^2}$. -/
theorem thm_strong_form_cont_as_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (x₀ : ℝ) {lam T σ : ℝ} {ε : ℕ → Ω → ℝ}
    (hlam : lam ≠ 0) (hT : 0 < T) (hσ : 0 < σ)
    (hindep : iIndepFun ε μ) (hident : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (hLp : MemLp (ε 0) 2 μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0) (hvar : ∫ ω, (ε 0 ω) ^ 2 ∂μ = σ ^ 2) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t : ℝ ↦ t * strongErrorCont x₀ lam T σ ε t ω)
        (𝓝[>] 0) (𝓝 (strongLimitTrue x₀ lam T σ)) := by
  have htrunc : Tendsto (fun t : ℝ ↦ t * eulerTruncationError lam t) (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))
    simpa using ht0.mul (eulerTruncationError_tendsto_zero lam)
  have hD_pos : 0 < x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2 :=
    strongLimitTrue_denom_pos x₀ hlam hT hσ
  have hTD_ne : T * (x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2) ≠ 0 :=
    mul_ne_zero hT.ne' hD_pos.ne'
  filter_upwards [ae_stdNoise_strong_laws hσ hindep hident hLp hmean hvar] with ω
    ⟨hE_mean, hE_sq, hE_lag⟩
  have hY :
      Tendsto (fun t : ℝ ↦ t * strongInterpObsNormSq x₀ lam T σ ε t ω)
        (𝓝[>] 0) (𝓝 (T * (x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2))) :=
    tendsto_mul_piecewiseLinearSeqInterp hT
      (tendsto_inv_mul_strongObsNormSq x₀ σ hlam hT.ne' hE_mean hE_sq)
  have hG :
      Tendsto (fun t : ℝ ↦ t * strongInterpNoiseCross x₀ lam T σ ε t ω)
        (𝓝[>] 0) (𝓝 (T * -σ)) :=
    tendsto_mul_piecewiseLinearSeqInterp hT
      (tendsto_inv_mul_strongNoiseCrossTerm x₀ lam T σ hE_mean hE_sq hE_lag)
  have hquot :
      Tendsto (fun t : ℝ ↦ (t * strongInterpNoiseCross x₀ lam T σ ε t ω) /
          (t * strongInterpObsNormSq x₀ lam T σ ε t ω)) (𝓝[>] 0)
        (𝓝 ((T * -σ) / (T * (x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2)))) :=
    hG.div hY hTD_ne
  have hcomb := htrunc.add (hquot.const_mul σ)
  have hlim :
      0 + σ * ((T * -σ) / (T * (x₀ ^ 2 * (Real.exp (2 * lam * T) - 1) / (2 * lam * T) + σ ^ 2))) =
        strongLimitTrue x₀ lam T σ := by
    rw [strongLimitTrue_def, zero_add, mul_div_mul_left (-σ) _ hT.ne']
    ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  unfold strongErrorCont
  ring

/-- Almost-sure divergence $\lim_{t \to 0^+} |e(t)| = \infty$ of the continuous extension
of the strong-form estimation error. -/
theorem thm_strong_form_cont_as_diverges
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (x₀ : ℝ) {lam T σ : ℝ} {ε : ℕ → Ω → ℝ}
    (hlam : lam ≠ 0) (hT : 0 < T) (hσ : 0 < σ)
    (hindep : iIndepFun ε μ) (hident : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (hLp : MemLp (ε 0) 2 μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0) (hvar : ∫ ω, (ε 0 ω) ^ 2 ∂μ = σ ^ 2) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t : ℝ ↦ |strongErrorCont x₀ lam T σ ε t ω|) (𝓝[>] 0) atTop := by
  have hL_pos : 0 < |strongLimitTrue x₀ lam T σ| :=
    abs_pos.mpr (strongLimitTrue_neg x₀ hlam hT hσ).ne
  filter_upwards [thm_strong_form_cont_as_limit x₀ hlam hT hσ hindep hident hLp hmean hvar]
    with ω hω
  refine (Tendsto.pos_mul_atTop hL_pos hω.abs tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [abs_mul, abs_of_pos ht, mul_comm t, mul_inv_cancel_right₀ ht.ne']

/-- Conditional zero-crossing theorem for the 1D strong-form optimal estimator:
assuming $x_0 + \varepsilon_0 \ne 0$ almost surely and conditioned on the positive-probability
event $E_{\mathrm{po}} = \{\omega \mid \exists h \in (0, T],\,
\theta_{\mathrm{strong}}^*(h) > \lambda\}$, the conditional probability that there exists a step
size $\Delta t^* \in (0, T]$ achieving exact parameter recovery
$\theta_{\mathrm{strong}}^*(\Delta t^*) = \lambda$ is equal to $1$. -/
theorem thm_strong_form_zero_crossing_cond
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (x₀ : ℝ) {lam T σ : ℝ} {ε : ℕ → Ω → ℝ}
    (hlam : lam ≠ 0) (hT : 0 < T) (hσ : 0 < σ)
    (hindep : iIndepFun ε μ) (hident : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (hLp : MemLp (ε 0) 2 μ) (hmean : ∫ ω, ε 0 ω ∂μ = 0) (hvar : ∫ ω, (ε 0 ω) ^ 2 ∂μ = σ ^ 2)
    (hy0 : ∀ᵐ ω ∂μ, x₀ + ε 0 ω ≠ 0)
    (hμE : μ {ω | ∃ h ∈ Set.Ioc 0 T, lam < thetaStrongStarCont x₀ lam T σ ε h ω} ≠ 0) :
    (μ[|{ω | ∃ h ∈ Set.Ioc 0 T, lam < thetaStrongStarCont x₀ lam T σ ε h ω}])
      {ω | ∃ dt_star ∈ Set.Ioc 0 T, thetaStrongStarCont x₀ lam T σ ε dt_star ω = lam} = 1 := by
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  set E_po : Set Ω := {ω | ∃ h ∈ Set.Ioc 0 T, lam < thetaStrongStarCont x₀ lam T σ ε h ω}
  set Z : Set Ω := {ω | ∃ dt_star ∈ Set.Ioc 0 T, thetaStrongStarCont x₀ lam T σ ε dt_star ω = lam}
  have h_ae_imp : ∀ᵐ ω ∂μ, ω ∈ E_po → ω ∈ Z := by
    filter_upwards [thm_strong_form_cont_as_limit x₀ hlam hT hσ hindep hident hLp hmean hvar,
      ae_continuousOn_strongErrorCont hT hσ.ne' hy0] with ω hω_lim hω_cont ⟨h, hh_mem, hh_gt⟩
    rw [lam_lt_thetaStrongStarCont_iff] at hh_gt
    have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] 0, t * strongErrorCont x₀ lam T σ ε t ω < 0 :=
      (tendsto_order.1 hω_lim).2 0 (strongLimitTrue_neg x₀ hlam hT hσ)
    obtain ⟨t₁, ht₁_neg, ht₁_Ioo⟩ := (hev_neg.and (Ioo_mem_nhdsGT hh_mem.1)).exists
    have ht₁_err_neg : strongErrorCont x₀ lam T σ ε t₁ ω < 0 := by
      by_contra hnonneg
      push Not at hnonneg
      linarith [mul_nonneg ht₁_Ioo.1.le hnonneg]
    have hsub : Set.Icc t₁ h ⊆ Set.Ioc 0 T :=
      fun _ hs ↦ ⟨lt_of_lt_of_le ht₁_Ioo.1 hs.1, hs.2.trans hh_mem.2⟩
    obtain ⟨dt_star, hdt_Icc, hdt_eq⟩ :=
      intermediate_value_Icc ht₁_Ioo.2.le (hω_cont.mono hsub) ⟨ht₁_err_neg.le, hh_gt.le⟩
    exact ⟨dt_star, hsub hdt_Icc, (thetaStrongStarCont_eq_lam_iff ..).mpr hdt_eq⟩
  have hset : (E_po ∩ Z : Set Ω) =ᵐ[μ] E_po :=
    h_ae_imp.mono fun ω hω ↦ ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, hω h1⟩⟩
  have hrest : (μ.restrict E_po) Z = μ E_po := by
    rw [← Measure.restrict_congr_set hset,
      Measure.restrict_apply_superset Set.inter_subset_right, measure_congr hset]
  rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, hrest,
    ENNReal.inv_mul_cancel hμE (measure_ne_top μ E_po)]

/-- Gaussian-law moment extraction helper: if $\varepsilon_0$ has law $\mathcal{N}(0, \sigma^2)$,
then $\varepsilon_0 \in L^2(\mu)$, $\mathbb{E}[\varepsilon_0] = 0$, and
$\mathbb{E}[\varepsilon_0^2] = \sigma^2$. -/
private theorem gaussianReal_moments
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε₀ : Ω → ℝ} {σ : ℝ}
    (hmeas : AEMeasurable ε₀ μ)
    (hlaw : Measure.map ε₀ μ = gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) :
    MemLp ε₀ 2 μ ∧ (∫ ω, ε₀ ω ∂μ = 0) ∧ (∫ ω, (ε₀ ω) ^ 2 ∂μ = σ ^ 2) := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hLp_id : MemLp (id : ℝ → ℝ) 2 (Measure.map ε₀ μ) := by
    rw [hlaw]; exact memLp_id_gaussianReal 2
  have hLp : MemLp ε₀ 2 μ :=
    (memLp_map_measure_iff hLp_id.aestronglyMeasurable hmeas).mp hLp_id
  have hmean : ∫ ω, ε₀ ω ∂μ = 0 := by
    have h := integral_map hmeas aestronglyMeasurable_id
    rw [hlaw] at h
    simp only [id_eq, integral_id_gaussianReal] at h
    exact h.symm
  have hvar : ∫ ω, (ε₀ ω) ^ 2 ∂μ = σ ^ 2 := by
    have hmap : ∫ x, x ^ 2 ∂(Measure.map ε₀ μ) = ∫ ω, (ε₀ ω) ^ 2 ∂μ :=
      integral_map hmeas (continuous_pow 2).aestronglyMeasurable
    have hvar_int : Var[id; gaussianReal 0 v] = ∫ x, x ^ 2 ∂gaussianReal 0 v := by
      rw [variance_eq_integral aemeasurable_id]
      simp only [id_eq, integral_id_gaussianReal, sub_zero]
    rw [← hmap, hlaw, ← hvar_int, variance_id_gaussianReal]
    rfl
  exact ⟨hLp, hmean, hvar⟩

/-- Gaussian specialization of `thm_strong_form_zero_crossing_cond`: for i.i.d. centered
Gaussian measurement noise $\varepsilon_k \sim \mathcal{N}(0, \sigma^2)$ ($\sigma > 0$),
all moment and non-degeneracy hypotheses are automatically satisfied, and the conditional
probability of an exact zero-crossing given $E_{\mathrm{po}}$ is equal to $1$. -/
theorem thm_strong_form_zero_crossing_cond_of_gaussian
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (x₀ : ℝ) {lam T σ : ℝ} {ε : ℕ → Ω → ℝ}
    (hlam : lam ≠ 0) (hT : 0 < T) (hσ : 0 < σ)
    (hindep : iIndepFun ε μ) (hident : ∀ i, IdentDistrib (ε i) (ε 0) μ μ)
    (hlaw : Measure.map (ε 0) μ = gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)
    (hμE : μ {ω | ∃ h ∈ Set.Ioc 0 T, lam < thetaStrongStarCont x₀ lam T σ ε h ω} ≠ 0) :
    (μ[|{ω | ∃ h ∈ Set.Ioc 0 T, lam < thetaStrongStarCont x₀ lam T σ ε h ω}])
      {ω | ∃ dt_star ∈ Set.Ioc 0 T, thetaStrongStarCont x₀ lam T σ ε dt_star ω = lam} = 1 := by
  have hmeas : AEMeasurable (ε 0) μ := (hident 0).aemeasurable_fst
  obtain ⟨hLp, hmean, hvar⟩ := gaussianReal_moments hmeas hlaw
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 :=
    fun h ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  exact thm_strong_form_zero_crossing_cond x₀ hlam hT hσ hindep hident hLp hmean hvar
    (ae_add_ne_zero_of_gaussianReal x₀ hmeas hlaw hv) hμE

/-- Joint non-vacuity witness for `thm_strong_form_zero_crossing_cond` on the infinite product
space $\Omega = \mathbb{N} \to \mathbb{R}$ equipped with i.i.d. standard Gaussian measure
$\mu = \bigotimes_{k=0}^\infty \mathcal{N}(0, 1)$, with $x_0 = \lambda = T = \sigma = 1$:
all hypotheses of `thm_strong_form_zero_crossing_cond` hold jointly, including
$\mu(E_{\mathrm{po}}) > 0$. -/
theorem thm_strong_form_nonvacuity :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    let ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    iIndepFun ε μ ∧ (∀ i, IdentDistrib (ε i) (ε 0) μ μ) ∧ MemLp (ε 0) 2 μ ∧
    (∫ ω, ε 0 ω ∂μ = 0) ∧ (∫ ω, (ε 0 ω) ^ 2 ∂μ = (1 : ℝ) ^ 2) ∧
    (∀ᵐ ω ∂μ, (1 : ℝ) + ε 0 ω ≠ 0) ∧
    μ {ω | ∃ h ∈ Set.Ioc (0 : ℝ) 1, 1 < thetaStrongStarCont 1 1 1 1 ε h ω} ≠ 0 ∧
    (μ[|{ω | ∃ h ∈ Set.Ioc (0 : ℝ) 1, 1 < thetaStrongStarCont 1 1 1 1 ε h ω}])
      {ω | ∃ dt_star ∈ Set.Ioc (0 : ℝ) 1,
        thetaStrongStarCont 1 1 1 1 ε dt_star ω = 1} = 1 := by
  dsimp only
  set μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  set ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun ε μ :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)
  have hlaw_i : ∀ i : ℕ, Measure.map (ε i) μ = gaussianReal 0 1 := fun i ↦
    (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ gaussianReal 0 1) i).map_eq
  have hident : ∀ i, IdentDistrib (ε i) (ε 0) μ μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hlaw_i i, hlaw_i 0]⟩
  have hlaw0 : Measure.map (ε 0) μ = gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := by
    have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; simp
    rw [hv1]; exact hlaw_i 0
  obtain ⟨hLp, hmean, hvar⟩ := gaussianReal_moments (measurable_pi_apply 0).aemeasurable hlaw0
  have hy0 : ∀ᵐ ω ∂μ, (1 : ℝ) + ε 0 ω ≠ 0 :=
    ae_add_ne_zero_of_gaussianReal 1 (measurable_pi_apply 0).aemeasurable (hlaw_i 0) one_ne_zero
  have hμE : μ {ω | ∃ h ∈ Set.Ioc (0 : ℝ) 1, 1 < thetaStrongStarCont 1 1 1 1 ε h ω} ≠ 0 := by
    let S : Finset ℕ := {0, 1}
    let B : ℕ → Set ℝ := fun i ↦ if i = 0 then Set.Ioo 0 1 else Set.Ioi 4
    let cyl : Set (ℕ → ℝ) := Set.pi (S : Set ℕ) B
    have hsub : cyl ⊆ {ω | ∃ h ∈ Set.Ioc (0 : ℝ) 1, 1 < thetaStrongStarCont 1 1 1 1 ε h ω} := by
      intro ω hω
      have h0 : ω 0 ∈ Set.Ioo (0 : ℝ) 1 := by simpa [cyl, S, B] using hω 0 (by simp [S])
      have h1 : (4 : ℝ) < ω 1 := by simpa [cyl, S, B] using hω 1 (by simp [S])
      refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
      have hy0_ω : (1 : ℝ) + ε 0 ω ≠ 0 := by dsimp [ε]; linarith [h0.1]
      have hY_ne : strongObsNormSq 1 1 ((1 : ℝ) / ((1 : ℕ) : ℝ)) 1 (stdNoise 1 (ε · ω)) 1 ≠ 0 :=
        (strongObsNormSq_pos_of_ne_zero one_pos one_ne_zero hy0_ω).ne'
      have herr := strongErrorCont_div_natCast (x₀ := 1) (lam := 1) (T := 1) (σ := 1)
        (ε := ε) (K := 1) (ω := ω) zero_lt_one one_ne_zero one_pos hY_ne
      simp only [Nat.cast_one, div_one] at herr
      rw [thetaStrongStarCont_def, herr, add_sub_cancel, thetaStrongStar_def]
      simp only [Finset.range_one, Finset.sum_singleton, one_mul, noisyLinearSample_def,
        linearTraj_def, Nat.cast_zero, Real.exp_zero, mul_one, zero_add, Nat.cast_one, ε]
      have hpos0 : 0 < 1 + ω 0 := by linarith [h0.1]
      have hdiff : 1 + ω 0 < Real.exp 1 + ω 1 - (1 + ω 0) := by
        linarith [h0.2, h1, Real.exp_pos 1]
      rw [one_lt_div (sq_pos_of_pos hpos0), sq]
      exact mul_lt_mul_of_pos_left hdiff hpos0
    have hmeas_B : ∀ i ∈ S, MeasurableSet (B i) := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · simp [B]
      · rw [Finset.mem_singleton.mp hi']; simp [B]
    have hcyl_meas : μ cyl = gaussianReal 0 1 (Set.Ioo 0 1) * gaussianReal 0 1 (Set.Ioi 4) := by
      dsimp only [μ, cyl]; rw [Measure.infinitePi_pi _ hmeas_B]; simp [S, B]
    have hpos1 : gaussianReal 0 1 (Set.Ioo 0 1) ≠ 0 := fun hzero ↦ by
      have hvol := gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
      rw [Real.volume_Ioo] at hvol; norm_num at hvol
    have hpos2 : gaussianReal 0 1 (Set.Ioi 4) ≠ 0 := fun hzero ↦ by
      have hvol := gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
      rw [Real.volume_Ioi] at hvol; exact ENNReal.top_ne_zero hvol
    have hcyl_ne : μ cyl ≠ 0 := by rw [hcyl_meas]; exact mul_ne_zero hpos1 hpos2
    exact fun hzero ↦ hcyl_ne (measure_mono_null hsub hzero)
  exact ⟨hindep, hident, hLp, hmean, hvar, hy0, hμE,
    thm_strong_form_zero_crossing_cond 1 one_ne_zero zero_lt_one zero_lt_one
      hindep hident hLp hmean hvar hy0 hμE⟩

/-- Counterexample showing that the literal printed main-text limit expression `strongLimitPrinted`
in Section 4.1 (`Analysis.tex:33`, Equation (4.2)) fails on the i.i.d. standard Gaussian space
$(\Omega = \mathbb{N} \to \mathbb{R}, \mu = \bigotimes_{k=0}^\infty \mathcal{N}(0, 1))$ with
$x_0 = \lambda = T = \sigma = 1$, even though all hypotheses of Theorem 4.1 hold. -/
theorem thm_strong_form_printed_counterexample :
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    let ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    iIndepFun ε μ ∧ (∀ i, IdentDistrib (ε i) (ε 0) μ μ) ∧ MemLp (ε 0) 2 μ ∧
    (∫ ω, ε 0 ω ∂μ = 0) ∧ (∫ ω, (ε 0 ω) ^ 2 ∂μ = (1 : ℝ) ^ 2) ∧
    ¬ (∀ᵐ ω ∂μ, Tendsto
      (fun K : ℕ ↦ ((1 : ℝ) / (K : ℝ)) *
        (thetaStrongStar K ((1 : ℝ) / (K : ℝ))
          (noisyLinearSample 1 1 ((1 : ℝ) / (K : ℝ)) (ε · ω)) - 1))
      atTop (𝓝 (strongLimitPrinted 1 1 1 1))) := by
  dsimp only
  set μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  set ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun ε μ :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)
  have hlaw_i : ∀ i : ℕ, Measure.map (ε i) μ = gaussianReal 0 1 := fun i ↦
    (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ gaussianReal 0 1) i).map_eq
  have hident : ∀ i, IdentDistrib (ε i) (ε 0) μ μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hlaw_i i, hlaw_i 0]⟩
  have hlaw0 : Measure.map (ε 0) μ = gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := by
    have hv1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; simp
    rw [hv1]; exact hlaw_i 0
  obtain ⟨hLp, hmean, hvar⟩ := gaussianReal_moments (measurable_pi_apply 0).aemeasurable hlaw0
  refine ⟨hindep, hident, hLp, hmean, hvar, fun hprinted ↦ ?_⟩
  have htrue := thm_strong_form_as_limit 1 one_ne_zero zero_lt_one zero_lt_one
    hindep hident hLp hmean hvar
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  obtain ⟨ω, hω_true, hω_printed⟩ := (htrue.and hprinted).exists
  exact strongLimitTrue_ne_strongLimitPrinted_counterexample
    (tendsto_nhds_unique hω_true hω_printed)

/-- Counterexample showing that without the almost-sure non-degeneracy hypothesis
`∀ᵐ ω ∂μ, x₀ + ε 0 ω ≠ 0`, the continuous extension `strongErrorCont` need not be almost surely
continuous on $(0, T]$ even when all standing i.i.d. zero-mean unit-variance hypotheses of
Theorem 4.1 hold: for i.i.d. symmetric Rademacher noise $\varepsilon_k \in \{-1, 1\}$ with
$x_0 = \lambda = T = \sigma = 1$, `strongErrorCont` has a jump discontinuity at $t = 1$ on the
event $\{\varepsilon_0 = \varepsilon_1 = \varepsilon_2 = -1\}$ of probability $1/8$. -/
theorem strongErrorCont_not_ae_continuousOn_of_rademacher :
    let ν : Measure ℝ :=
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure μ ∧ iIndepFun ε μ ∧ (∀ i, IdentDistrib (ε i) (ε 0) μ μ) ∧
    MemLp (ε 0) 2 μ ∧ (∫ ω, ε 0 ω ∂μ = 0) ∧ (∫ ω, (ε 0 ω) ^ 2 ∂μ = (1 : ℝ) ^ 2) ∧
    ¬ (∀ᵐ ω ∂μ, ContinuousOn (fun s ↦ strongErrorCont 1 1 1 1 ε s ω) (Set.Ioc 0 1)) := by
  dsimp only
  let ν : Measure ℝ :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.inv_two_add_inv_two
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let ε : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  have hindep : iIndepFun ε μ :=
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)
  have hlaw_i : ∀ i : ℕ, Measure.map (ε i) μ = ν := fun i ↦
    (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ ν) i).map_eq
  have hident : ∀ i, IdentDistrib (ε i) (ε 0) μ μ := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      by rw [hlaw_i i, hlaw_i 0]⟩
  have hint_sq_ν : Integrable (fun x : ℝ ↦ x ^ 2) ν := by
    refine Integrable.add_measure ?_ ?_ <;>
      exact (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have hLp_ν : MemLp (id : ℝ → ℝ) 2 ν :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hint_sq_ν
  have hLp : MemLp (ε 0) 2 μ := by
    have hmap : MemLp (id : ℝ → ℝ) 2 (Measure.map (ε 0) μ) := by rw [hlaw_i 0]; exact hLp_ν
    exact (memLp_map_measure_iff hmap.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp hmap
  have hmean : ∫ ω, ε 0 ω ∂μ = 0 := by
    have h1 : ∫ ω, ε 0 ω ∂μ = ∫ x : ℝ, id x ∂ν := by
      rw [← hlaw_i 0]
      exact (integral_map (μ := μ) (φ := ε 0)
        (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) 0).aemeasurable
        aestronglyMeasurable_id).symm
    rw [h1]
    dsimp only [ν]
    rw [integral_add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
        ((integrable_dirac eNorm_lt_top).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  have hvar : ∫ ω, (ε 0 ω) ^ 2 ∂μ = (1 : ℝ) ^ 2 := by
    have h1 : ∫ ω, (ε 0 ω) ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂ν := by
      rw [← hlaw_i 0]
      exact (integral_map (μ := μ) (φ := ε 0)
        (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) 0).aemeasurable
        (continuous_pow 2).aestronglyMeasurable).symm
    rw [h1]
    dsimp only [ν]
    rw [integral_add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
        ((integrable_dirac eNorm_lt_top).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  refine ⟨hμ_prob, hindep, hident, hLp, hmean, hvar, fun hcont_ae ↦ ?_⟩
  let S : Finset ℕ := {0, 1, 2}
  let B : ℕ → Set ℝ := fun _ ↦ ({-1} : Set ℝ)
  let cyl : Set (ℕ → ℝ) := Set.pi (S : Set ℕ) B
  have hmeas_B : ∀ i ∈ S, MeasurableSet (B i) := fun _ _ ↦ measurableSet_singleton (-1)
  have hν_neg1 : ν ({-1} : Set ℝ) = (2⁻¹ : ℝ≥0∞) := by
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [ν, hne]
  have hcyl_meas : μ cyl = (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) := by
    dsimp only [μ, cyl]
    rw [Measure.infinitePi_pi _ hmeas_B]
    simp [S, B, hν_neg1]; ring
  have hcyl_ne : μ cyl ≠ 0 := by rw [hcyl_meas]; simp
  have hcont_on_cyl : ∃ ω ∈ cyl,
      ContinuousOn (fun s ↦ strongErrorCont 1 1 1 1 ε s ω) (Set.Ioc 0 1) := by
    by_contra hnone
    push Not at hnone
    have hsub : cyl ⊆ {ω | ¬ ContinuousOn (fun s ↦ strongErrorCont 1 1 1 1 ε s ω) (Set.Ioc 0 1)} :=
      fun ω hω ↦ hnone ω hω
    exact hcyl_ne (measure_mono_null hsub (ae_iff.mp hcont_ae))
  obtain ⟨ω, hω_cyl, hω_cont⟩ := hcont_on_cyl
  have h0 : ω 0 = -1 := by simpa [cyl, S, B] using hω_cyl 0 (by simp [S])
  have h1 : ω 1 = -1 := by simpa [cyl, S, B] using hω_cyl 1 (by simp [S])
  have h2 : ω 2 = -1 := by simpa [cyl, S, B] using hω_cyl 2 (by simp [S])
  set a : ℕ → ℝ := fun N ↦ strongObsNormSq 1 1 (1 / (N : ℝ)) 1 (stdNoise 1 (ε · ω)) N
  set g : ℕ → ℝ := fun N ↦ strongNoiseCrossTerm 1 1 (1 / (N : ℝ)) 1 (stdNoise 1 (ε · ω)) N
  have ha1 : a 1 = 0 := by
    simp [a, strongObsNormSq_def, stdNoise_def, linearTraj_def, ε, h0]
  have hg1 : g 1 = 0 := by
    simp [g, strongNoiseCrossTerm_def, stdNoise_def, linearTraj_def, ε, h0]
  have ha2 : a 2 = (Real.exp (1 / 2) - 1) ^ 2 := by
    simp [a, strongObsNormSq_def, Finset.sum_range_succ, stdNoise_def, linearTraj_def, ε, h0, h1]
    ring
  have hg2 : g 2 = (Real.exp (1 / 2) - 1) ^ 2 := by
    simp [g, strongNoiseCrossTerm_def, Finset.sum_range_succ, stdNoise_def, linearTraj_def, ε,
      h0, h1, h2]
    ring
  have ha2_pos : 0 < a 2 := by
    rw [ha2]
    exact sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num)))
  have hval1 : strongErrorCont 1 1 1 1 ε 1 ω = Real.exp 1 - 2 := by
    have hy1 : strongInterpObsNormSq 1 1 1 1 ε 1 ω = 0 := by
      unfold strongInterpObsNormSq
      have hdiv1 : (1 : ℝ) = 1 / ((1 : ℕ) : ℝ) := by norm_num
      conv_lhs => arg 3; rw [hdiv1]
      exact (piecewiseLinearSeqInterp_div_natCast zero_lt_one a 1).trans ha1
    rw [strongErrorCont_def, hy1, mul_zero, div_zero, mul_zero, add_zero, eulerTruncationError_def]
    simp; ring
  have heq_Ioo : ∀ s ∈ Set.Ioo (1 / 2 : ℝ) 1,
      strongErrorCont 1 1 1 1 ε s ω = eulerTruncationError 1 s + 1 / s := by
    intro s hs
    have hs_mem : s ∈ Set.Ioc ((1 : ℝ) / ((1 + 1 : ℕ) : ℝ)) ((1 : ℝ) / ((1 : ℕ) : ℝ)) := by
      norm_num; exact ⟨hs.1, hs.2.le⟩
    have hy_eq : strongInterpObsNormSq 1 1 1 1 ε s ω =
        ((1 - s) / (1 - 1 / 2)) * a 2 := by
      unfold strongInterpObsNormSq
      rw [piecewiseLinearSeqInterp_eq_affine_of_mem_Ioc _ zero_lt_one one_pos hs_mem]
      change seqInterpAffine 1 a 1 s = _
      unfold seqInterpAffine
      rw [ha1]; norm_num
    have hg_eq : strongInterpNoiseCross 1 1 1 1 ε s ω =
        ((1 - s) / (1 - 1 / 2)) * g 2 := by
      unfold strongInterpNoiseCross
      rw [piecewiseLinearSeqInterp_eq_affine_of_mem_Ioc _ zero_lt_one one_pos hs_mem]
      change seqInterpAffine 1 g 1 s = _
      unfold seqInterpAffine
      rw [hg1]; norm_num
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hs_ne : s ≠ 0 := (lt_trans (by norm_num) hs.1).ne'
    have hexp_ne : Real.exp (1 / 2 : ℝ) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))).ne'
    rw [strongErrorCont_def, hy_eq, hg_eq, one_mul, hg2, ha2]
    field_simp [h1s, hs_ne, hexp_ne]
  have hlim_rhs : Tendsto (fun s : ℝ ↦ eulerTruncationError 1 s + 1 / s)
      (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1) (𝓝 ((Real.exp 1 - 2) + 1)) := by
    have hcontE : ContinuousWithinAt (eulerTruncationError 1) (Set.Ioc 0 1) 1 :=
      (continuousOn_eulerTruncationError 1 1) 1 ⟨zero_lt_one, le_rfl⟩
    have hcontI : ContinuousAt (fun s : ℝ ↦ 1 / s) 1 :=
      continuousAt_const.div continuousAt_id one_ne_zero
    have hE1 : eulerTruncationError 1 1 = Real.exp 1 - 2 := by
      rw [eulerTruncationError_def]; simp; ring
    have h1 : Tendsto (eulerTruncationError 1) (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1)
        (𝓝 (Real.exp 1 - 2)) := by
      rw [← hE1]
      exact hcontE.tendsto.mono_left
        (nhdsWithin_mono 1 fun s hs ↦ ⟨lt_trans (by norm_num) hs.1, hs.2.le⟩)
    have h2 : Tendsto (fun s : ℝ ↦ 1 / s) (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1) (𝓝 1) := by
      simpa using hcontI.continuousWithinAt.tendsto
    exact h1.add h2
  have hlim_lhs : Tendsto (fun s ↦ strongErrorCont 1 1 1 1 ε s ω)
      (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1) (𝓝 (Real.exp 1 - 2)) := by
    rw [← hval1]
    exact (hω_cont 1 ⟨zero_lt_one, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_mono 1 fun s hs ↦ ⟨lt_trans (by norm_num) hs.1, hs.2.le⟩)
  have hlim_lhs' : Tendsto (fun s : ℝ ↦ eulerTruncationError 1 s + 1 / s)
      (𝓝[Set.Ioo (1 / 2 : ℝ) 1] 1) (𝓝 (Real.exp 1 - 2)) :=
    hlim_lhs.congr' (eventually_mem_nhdsWithin.mono fun s hs ↦ heq_Ioo s hs)
  have : (𝓝[Set.Ioo (1 / 2 : ℝ) 1] (1 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
    norm_num
  have heq_lim := tendsto_nhds_unique hlim_lhs' hlim_rhs
  linarith

end Papers.arxiv_2604_02601
