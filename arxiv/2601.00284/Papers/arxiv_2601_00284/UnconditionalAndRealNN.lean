module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neda Mohammadi, Soham Sarkar, Piotr
   Kokoszka, "Deep learning estimation of the spectral density of functional time series on
   large domains", arXiv:2601.00284 (v1), https://arxiv.org/abs/2601.00284. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00284.SpectralClasses

import Papers.arxiv_2601_00284.MeasurableSpectral

/-!
# Unconditional Theorem 1 and Real-Valued Neural Network Approximation

This module establishes the unconditional form of Theorem 1 over every
measurable finite-measure (and every compact) spatial domain $\mathcal{Q} \subseteq \mathbb{R}^d$,
handling zero-measure, zero-dimensional ($d = 0$), and infinite-dimensional domains uniformly, and
proves real-readout universal approximation for self-conjugate targets
`star φ = φ`.

## Main declarations

* `subsingleton_L2Q_of_measure_zero`, `exists_dimZero_unit_basis`: domain-dimension infrastructure
  for measure-zero and $d = 0$ positive-measure spatial domains.
* `exists_inNNSpectralClass_integral_norm_lt`,
  `exists_inNNSpectralClass_integral_norm_lt_of_isCompact`: Unconditional Theorem 1.
* `InNNClass.symmRealPart`, `exists_inRealNNClass_norm_sub_lt`: real-readout universal
  approximation.

## Source correspondence

* `spectral_NN.tex` (Theorem 3.1, lines 562–568; Remark 3.1, lines 616–628).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

private theorem neg_pi_le_pi_ua : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private theorem two_pi_pos_ua : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos

/-- Zero spatial measure renders `L2Q Q` a subsingleton. -/
theorem subsingleton_L2Q_of_measure_zero {d : ℕ} {Q : Set (EuclideanDomain d)}
    (hq0 : qMeasure Q Set.univ = 0) : Subsingleton (L2Q Q) := by
  have h0 : qMeasure Q = 0 := Measure.measure_univ_eq_zero.mp hq0
  exact ⟨fun f g ↦ Lp.ext_iff.mpr (ae_iff.mpr (measure_mono_null (Set.subset_univ _)
    (by rw [h0]; rfl)))⟩

/-- On a positive finite-measure $0$-dimensional domain, the constant real-valued unit vector
forms a singleton orthonormal basis of $L^2(\mathcal{Q})$. -/
theorem exists_dimZero_unit_basis {Q : Set (EuclideanDomain 0)}
    (hQ_pos : 0 < qMeasure Q Set.univ) (hQ_fin : qMeasure Q Set.univ < ∞) :
    ∃ e₀ : L2Q Q, ‖e₀‖ = 1 ∧ star e₀ = e₀ ∧ ∀ f : L2Q Q, f = l2Inner f e₀ • e₀ := by
  have : IsFiniteMeasure (qMeasure Q) := ⟨hQ_fin⟩
  let ν := qMeasure Q
  have hmem_one : MemLp (fun _ : EuclideanDomain 0 ↦ (1 : ℂ)) 2 ν := memLp_const (1 : ℂ)
  have hν_pos : 0 < (ν Set.univ).toReal := ENNReal.toReal_pos hQ_pos.ne' hQ_fin.ne
  let c₀ : ℂ := ((Real.sqrt (ν Set.univ).toReal)⁻¹ : ℝ)
  let e₀ : L2Q Q := c₀ • hmem_one.toLp (fun _ ↦ (1 : ℂ))
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Lp.norm_toLp _ hmem_one,
      eLpNorm_const' (1 : ℂ) two_ne_zero ENNReal.ofNat_ne_top, eNorm_one, one_mul]
    simp only [ENNReal.toReal_ofNat]
    rw [← ENNReal.toReal_rpow]
    simp only [c₀, Complex.norm_real, Real.sqrt_eq_rpow, one_div]
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hν_pos _).ne'
  have he₀_star : star e₀ = e₀ := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_star e₀, Lp.coeFn_smul c₀ (hmem_one.toLp (fun _ ↦ (1 : ℂ))),
      hmem_one.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.star_apply, h2, Pi.smul_apply, h3, smul_eq_mul, mul_one]
    simp [c₀]
  refine ⟨e₀, he₀_norm, he₀_star, fun f ↦ ?_⟩
  have hperp : l2Inner (f - l2Inner f e₀ • e₀) e₀ = 0 := by
    rw [l2Inner_sub_left, l2Inner_smul_left, l2Inner_self, he₀_norm]; simp
  let g := f - l2Inner f e₀ • e₀
  have he0_ne : e₀ 0 ≠ 0 := by
    intro h0
    have hz : e₀ = 0 := Lp.ext_iff.mpr ((Lp.coeFn_zero ℂ 2 ν).mono fun x hx ↦ by
      rw [Subsingleton.elim x (0 : EuclideanDomain 0)] at hx ⊢
      simpa [h0] using hx.symm)
    rw [hz, norm_zero] at he₀_norm; exact zero_ne_one he₀_norm
  have hg0 : g 0 = 0 := by
    have hin : l2Inner g e₀ = ∫ x, g x * star (e₀ x) ∂ν := by
      rw [l2Inner_def, L2.inner_def]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [hperp] at hin
    have hfeq : (fun x ↦ g x * star (e₀ x)) = fun _ ↦ g 0 * star (e₀ 0) :=
      funext fun x ↦ by rw [Subsingleton.elim x (0 : EuclideanDomain 0)]
    have hcon : (∫ x, g x * star (e₀ x) ∂ν) =
        (g 0 * star (e₀ 0)) * ((ν Set.univ).toReal : ℂ) := by
      rw [hfeq, integral_const, Measure.real_def, Complex.real_smul, mul_comm]
    rw [hcon] at hin
    rcases mul_eq_zero.mp hin.symm with h | h
    · rcases mul_eq_zero.mp h with h1 | h2
      · exact h1
      · exact absurd (star_eq_zero.mp h2) he0_ne
    · exact absurd (Complex.ofReal_eq_zero.mp h) hν_pos.ne'
  exact sub_eq_zero.mp (Lp.ext_iff.mpr ((Lp.coeFn_zero ℂ 2 ν).mono fun x hx ↦ by
    rw [Subsingleton.elim x (0 : EuclideanDomain 0)] at hx ⊢
    exact hg0.trans (hx.trans (Pi.zero_apply _)).symm))

/-! ### Section 1: Unconditional Theorem 1 -/

section UnconditionalTheoremOne

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem exists_rankOne_thmOne_of_dim_zero (hd : d = 0)
    (hQ_pos : 0 < qMeasure Q Set.univ) (hQ_fin : qMeasure Q Set.univ < ∞)
    (P : L2QProcess Q Ω μ) (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → L2QQ Q, InNNSpectralClass kind σ f ∧
      IntervalIntegrable (fun θ ↦ ‖spectralDensityKernel P θ - f θ‖) volume
        (-Real.pi) Real.pi ∧
      (∫ θ in (-Real.pi)..Real.pi, ‖spectralDensityKernel P θ - f θ‖) < ε := by
  subst hd
  obtain ⟨e₀, he₀_norm, -, hL2_eq⟩ := exists_dimZero_unit_basis hQ_pos hQ_fin
  have : IsFiniteMeasure (qMeasure Q) := ⟨hQ_fin⟩
  let ν := qMeasure Q
  have hν_pos : 0 < (ν Set.univ).toReal := ENNReal.toReal_pos hQ_pos.ne' hQ_fin.ne
  let T₀ : L2QQ Q := tensorKernel e₀ e₀
  have hT₀_norm : ‖T₀‖ = 1 := by rw [norm_tensorKernel, he₀_norm, mul_one]
  have hL2Q_eq (K : L2QQ Q) : K = hsInner K T₀ • T₀ := by
    have hK_perp : hsInner (K - hsInner K T₀ • T₀) T₀ = 0 := by
      rw [hsInner_sub_left, hsInner_smul_left, hsInner_self, hT₀_norm]; simp
    let R := K - hsInner K T₀ • T₀
    have hT0_ne : T₀ (0, 0) ≠ 0 := by
      intro h0
      have hz : T₀ = 0 := Lp.ext_iff.mpr
        ((Lp.coeFn_zero ℂ 2 (ν.prod ν)).mono fun p hp ↦ by
          rw [Subsingleton.elim p ((0, 0) : EuclideanDomain 0 × EuclideanDomain 0)] at hp ⊢
          simpa [h0] using hp.symm)
      rw [hz, norm_zero] at hT₀_norm; exact zero_ne_one hT₀_norm
    have hR0 : R (0, 0) = 0 := by
      have hin : hsInner R T₀ = ∫ p, R p * star (T₀ p) ∂(ν.prod ν) := by
        rw [hsInner_def, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
        dsimp only; rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
      rw [hK_perp] at hin
      have hfeq : (fun p ↦ R p * star (T₀ p)) = fun _ ↦ R (0, 0) * star (T₀ (0, 0)) :=
        funext fun p ↦ by rw [Subsingleton.elim p ((0, 0) : EuclideanDomain 0 × EuclideanDomain 0)]
      have hcon : (∫ p, R p * star (T₀ p) ∂(ν.prod ν)) =
          (R (0, 0) * star (T₀ (0, 0))) * (((ν.prod ν) Set.univ).toReal : ℂ) := by
        rw [hfeq, integral_const, Measure.real_def, Complex.real_smul, mul_comm]
      have hν2_pos : 0 < ((ν.prod ν) Set.univ).toReal := by
        rw [Measure.prod_apply MeasurableSet.univ]
        simp only [Set.preimage_univ, MeasureTheory.lintegral_const, ENNReal.toReal_mul]
        exact mul_pos hν_pos hν_pos
      rw [hcon] at hin
      rcases mul_eq_zero.mp hin.symm with h | h
      · rcases mul_eq_zero.mp h with h1 | h2
        · exact h1
        · exact absurd (star_eq_zero.mp h2) hT0_ne
      · exact absurd (Complex.ofReal_eq_zero.mp h) hν2_pos.ne'
    exact sub_eq_zero.mp (Lp.ext_iff.mpr
      ((Lp.coeFn_zero ℂ 2 (ν.prod ν)).mono fun p hp ↦ by
        rw [Subsingleton.elim p ((0, 0) : EuclideanDomain 0 × EuclideanDomain 0)] at hp ⊢
        exact hR0.trans (hp.trans (Pi.zero_apply _)).symm))
  let η₀ : ℝ → ℝ := fun θ ↦ (l2Inner (spectralDensityOp P θ e₀) e₀).re
  have hη₀_eq (θ : ℝ) : spectralDensityKernel P θ = (η₀ θ : ℂ) • T₀ := by
    have hs : hsInner (spectralDensityKernel P θ) T₀ = l2Inner (spectralDensityOp P θ e₀) e₀ := by
      dsimp only [T₀]; rw [← l2Inner_kernelCLM, spectralDensityOp_def]
    have him : (l2Inner (spectralDensityOp P θ e₀) e₀).im = 0 :=
      (isSelfAdjointKernel_spectralDensityKernel hP θ).l2Inner_self_im_eq_zero e₀
    have hc : l2Inner (spectralDensityOp P θ e₀) e₀ = (η₀ θ : ℂ) :=
      Complex.ext rfl (by rw [him, Complex.ofReal_im])
    conv_lhs => rw [hL2Q_eq (spectralDensityKernel P θ), hs, hc]
  have hη₀_nn (θ : ℝ) : 0 ≤ η₀ θ := (isNonnegDefiniteKernel_spectralDensityKernel hP θ).2 e₀
  let B : ℝ := (2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖ + 1
  have hη₀_le (θ : ℝ) : η₀ θ ≤ B := by
    calc η₀ θ ≤ ‖l2Inner (spectralDensityOp P θ e₀) e₀‖ := Complex.re_le_norm _
      _ ≤ ‖spectralDensityOp P θ e₀‖ * ‖e₀‖ := norm_l2Inner_le _ _
      _ ≤ ‖spectralDensityOp P θ‖ * ‖e₀‖ * ‖e₀‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ B := by
        rw [he₀_norm, mul_one, mul_one, spectralDensityOp_def]
        exact (norm_kernelCLM_le _).trans
          ((norm_spectralDensityKernel_le hP θ).trans (by linarith))
  have hB_pos : 0 < B := by positivity
  let δ : ℝ := min 1 (ε / (8 * Real.pi * B + 1))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨g₀, hg₀_nn, hg₀_err⟩ := (hasUniversalApprox_iff.mp hUA) e₀ δ hδ_pos
  let g_seq : ℤ → L2Q Q := fun h ↦ if h = 0 then g₀ else 0
  let g_ft : Fin 1 → ℝ → L2Q Q := fun _ ↦ nnFourierTransform 0 g_seq
  have hg_eq (θ : ℝ) : g_ft 0 θ = g₀ := by simp [g_ft, nnFourierTransform_def, g_seq]
  let η : ℕ → ℝ → ℝ := fun m θ ↦ if m = 0 then η₀ θ else 0
  let f : ℝ → L2QQ Q := nnSpectralKernel 1 η g_ft
  have hf_in : InNNSpectralClass kind σ f := by
    refine (inNNSpectralClass_iff kind σ f).mpr
      ⟨1, η, g_ft, (boundedNonnegMultiplierOn_iff _ _).mpr ⟨?_, ?_, ⟨B, ?_⟩⟩, ?_,
        fun _ _ ↦ rfl⟩
    · intro m hm θ _; rw [Finset.mem_coe, Finset.mem_range] at hm
      obtain rfl : m = 0 := by omega
      simp [η, hη₀_nn θ]
    · intro m hm θ _; rw [Finset.mem_coe, Finset.mem_range] at hm
      simp [η, show m ≠ 0 by omega]
    · rintro x ⟨m, hm, θ, -, rfl⟩; rw [Finset.mem_coe, Finset.mem_range] at hm
      obtain rfl : m = 0 := by omega
      simp [η, hη₀_le θ]
    · intro m; refine InNNFourierClass.nnFourierTransform (L := 0) (fun h hh ↦ ?_) (fun h hh ↦ ?_)
      · obtain rfl : h = 0 := by rcases abs_le.mp hh with ⟨_, _⟩; omega
        simpa [g_seq] using hg₀_nn
      · simp [g_seq, show h ≠ 0 by rintro rfl; simp at hh]
  have hη₀_cont : Continuous η₀ := by
    have hin : Continuous fun θ : ℝ ↦ ⟪e₀, spectralDensityOp P θ e₀⟫_ℂ :=
      continuous_const.inner ((continuous_spectralDensityOp hP).clm_apply continuous_const)
    exact Complex.continuous_re.comp (hin.congr fun θ ↦ (l2Inner_def _ _).symm)
  have hf_cont : Continuous f := by
    rw [show f = fun θ ↦ (η₀ θ : ℂ) • tensorKernel g₀ g₀ from funext fun θ ↦ by
      simp [f, nnSpectralKernel_def, η, hg_eq θ]]
    exact (Complex.continuous_ofReal.comp hη₀_cont).smul continuous_const
  have hint : IntervalIntegrable (fun θ ↦ ‖spectralDensityKernel P θ - f θ‖) volume
      (-Real.pi) Real.pi :=
    ((continuous_spectralDensityKernel hP).sub hf_cont).norm.intervalIntegrable (-Real.pi) Real.pi
  refine ⟨f, hf_in, hint, ?_⟩
  have hpt (θ : ℝ) : ‖spectralDensityKernel P θ - f θ‖ ≤ 3 * B * δ := by
    rw [hη₀_eq θ, show f θ = (η₀ θ : ℂ) • tensorKernel g₀ g₀ by
      simp [f, nnSpectralKernel_def, η, hg_eq θ], ← smul_sub, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (hη₀_nn θ)]
    have htk := norm_tensorKernel_self_sub_le e₀ g₀
    rw [he₀_norm, mul_one] at htk
    have hlt1 : ‖e₀ - g₀‖ ^ 2 ≤ ‖e₀ - g₀‖ := by
      have : ‖e₀ - g₀‖ ≤ 1 := hg₀_err.le.trans (min_le_left _ _)
      nlinarith [norm_nonneg (e₀ - g₀)]
    calc η₀ θ * ‖T₀ - tensorKernel g₀ g₀‖ ≤ B * (2 * ‖e₀ - g₀‖ + ‖e₀ - g₀‖ ^ 2) :=
          mul_le_mul (hη₀_le θ) htk (norm_nonneg _) hB_pos.le
      _ ≤ B * (3 * δ) := mul_le_mul_of_nonneg_left (by linarith [hg₀_err]) hB_pos.le
      _ = 3 * B * δ := by ring
  refine (intervalIntegral.integral_mono_on neg_pi_le_pi_ua hint
    (intervalIntegrable_const (μ := volume)) fun θ _ ↦ hpt θ).trans_lt ?_
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show Real.pi - -Real.pi = 2 * Real.pi by ring]
  have hbd : δ ≤ ε / (8 * Real.pi * B + 1) := min_le_right _ _
  calc (2 * Real.pi) * (3 * B * δ) ≤ (2 * Real.pi) * (3 * B * (ε / (8 * Real.pi * B + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbd (by positivity))
          two_pi_pos_ua.le
    _ = (6 * Real.pi * B / (8 * Real.pi * B + 1)) * ε := by ring
    _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr
        (by nlinarith [Real.pi_pos, hB_pos])) hε
    _ = ε := one_mul ε

/-- **Unconditional Theorem 1 (Theorem 3.1, finite-measure domain)**: under Assumptions 1
(`SummableAutocovKernel P`) and 2 (`HasUniversalApprox kind σ Q`), on every measurable
finite-measure domain $\mathcal{Q} \subseteq \mathbb{R}^d$ every spectral density kernel $f^X$
is approximated arbitrarily closely in $\int_{-\pi}^{\pi} \|f^X(\theta) -
\mathfrak{f}(\theta)\|_{\mathcal{S}} \, d\theta$ by an element $\mathfrak{f} \in \mathcal{E}$. -/
theorem exists_inNNSpectralClass_integral_norm_lt
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    (P : L2QProcess Q Ω μ) (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → L2QQ Q, InNNSpectralClass kind σ f ∧
      IntervalIntegrable (fun θ ↦ ‖spectralDensityKernel P θ - f θ‖) volume
        (-Real.pi) Real.pi ∧
      (∫ θ in (-Real.pi)..Real.pi, ‖spectralDensityKernel P θ - f θ‖) < ε := by
  by_cases hQ_zero : qMeasure Q Set.univ = 0
  · have : Subsingleton (L2Q Q) := subsingleton_L2Q_of_measure_zero hQ_zero
    exact exists_inNNSpectralClass_integral_norm_lt_of_subsingleton P kind σ hε
  · have hQ_pos : 0 < qMeasure Q Set.univ := pos_iff_ne_zero.mpr hQ_zero
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact exists_rankOne_thmOne_of_dim_zero rfl hQ_pos hQ_fin P hP hUA hε
    · have hdim := infiniteDimensional_L2Q_of_measure_pos hd hQ_meas hQ_pos hQ_fin
      obtain ⟨D⟩ := exists_spectralDecomposition hdim hP
      exact exists_inNNSpectralClass_integral_norm_lt_of_decomp D hP hUA hε

/-- **Unconditional Theorem 1 (Theorem 3.1, compact domain)**: compact spatial subsets
$\mathcal{Q} \subseteq \mathbb{R}^d$ automatically have measurable finite-measure
`qMeasure Q`. -/
theorem exists_inNNSpectralClass_integral_norm_lt_of_isCompact (hQ : IsCompact Q)
    (P : L2QProcess Q Ω μ) (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → L2QQ Q, InNNSpectralClass kind σ f ∧
      IntervalIntegrable (fun θ ↦ ‖spectralDensityKernel P θ - f θ‖) volume
        (-Real.pi) Real.pi ∧
      (∫ θ in (-Real.pi)..Real.pi, ‖spectralDensityKernel P θ - f θ‖) < ε :=
  exists_inNNSpectralClass_integral_norm_lt hQ.isClosed.measurableSet
    (by rw [qMeasure_def, Measure.restrict_apply_univ]; exact hQ.measure_lt_top) P hP hUA hε

end UnconditionalTheoremOne

/-! ### Section 2: Real-Valued Neural Network Approximation -/

section RealNNApproximation

private theorem symmRealPart_memLp_and_toLp {d : ℕ} {Q : Set (EuclideanDomain d)}
    {ev ev_re : EuclideanDomain d → ℂ} (hev : MemLp ev 2 (qMeasure Q))
    (heq : ∀ u, ev_re u = ((2 : ℝ)⁻¹ : ℂ) * (ev u + star (ev u))) :
    ∃ hev_re : MemLp ev_re 2 (qMeasure Q),
      hev_re.toLp ev_re = ((2 : ℝ)⁻¹ : ℂ) • (hev.toLp ev + star (hev.toLp ev)) := by
  let f : EuclideanDomain d → ℂ :=
    ((2 : ℝ)⁻¹ : ℂ) • (ev + Complex.conjCLE.toContinuousLinearMap ∘ ev)
  have hf_mem : MemLp f 2 (qMeasure Q) :=
    (hev.add (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hev)).const_smul ((2 : ℝ)⁻¹ : ℂ)
  have hfeq : ev_re = f :=
    funext fun u ↦ by simp [f, heq u, RCLike.star_def]; ring
  have hev_re : MemLp ev_re 2 (qMeasure Q) := hfeq ▸ hf_mem
  refine ⟨hev_re, ?_⟩
  rw [Lp.ext_iff]
  filter_upwards [hev_re.coeFn_toLp,
    Lp.coeFn_smul ((2 : ℝ)⁻¹ : ℂ) (hev.toLp ev + star (hev.toLp ev)),
    Lp.coeFn_add (hev.toLp ev) (star (hev.toLp ev)), hev.coeFn_toLp,
    Lp.coeFn_star (hev.toLp ev)] with u h1 h2 h3 h4 h5
  rw [h1, h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5, Pi.star_apply, h4, heq u, smul_eq_mul]

private theorem complex_ofReal_re_eq_symm (z : ℂ) :
    ((z.re : ℝ) : ℂ) = ((2 : ℝ)⁻¹ : ℂ) * (z + star z) := by
  apply Complex.ext
  · simp; ring
  · simp

/-- Symmetrizing readout coefficients of any `g ∈ \mathcal{C}^{\mathrm{nn}}` produces
`((2 : ℝ)⁻¹ : ℂ) • (g + star g) ∈ \mathcal{C}^{\mathrm{nn}}` with `star g_re = g_re`. -/
theorem InNNClass.symmRealPart {d : ℕ} {Q : Set (EuclideanDomain d)}
    {kind : ArchKind} {σ : ℝ → ℝ} {g : L2Q Q} (hg : InNNClass kind σ g) :
    InRealNNClass kind σ (((2 : ℝ)⁻¹ : ℂ) • (g + star g)) := by
  refine inRealNNClass_iff.mpr ⟨?_, ?_⟩
  · cases kind with
    | sh =>
      rcases inShallowClass_iff.mp ((inNNClass_sh_iff σ g).mp hg) with ⟨R, P, hP, rfl⟩
      let P_re : ShallowNetwork d R := ⟨P.w, P.b, fun r ↦ ((P.c r).re : ℂ)⟩
      have heq (u : EuclideanDomain d) :
          P_re.eval σ u = ((2 : ℝ)⁻¹ : ℂ) * (P.eval σ u + star (P.eval σ u)) := by
        simp only [P_re, ShallowNetwork.eval_apply, star_sum, star_mul', RCLike.star_def,
          Complex.conj_ofReal, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [complex_ofReal_re_eq_symm (P.c r), RCLike.star_def]; ring
      obtain ⟨hPre, hlp⟩ := symmRealPart_memLp_and_toLp hP heq
      exact (inNNClass_sh_iff σ _).mpr (inShallowClass_iff.mpr ⟨R, P_re, hPre, hlp.symm⟩)
    | ds =>
      rcases inDeepSharedClass_iff.mp ((inNNClass_ds_iff σ g).mp hg) with ⟨J, hJ⟩
      rcases inDeepSharedClassAt_iff.mp hJ with ⟨hJ1, R, P, hP, rfl⟩
      let P_re : DeepSharedNetwork d J R :=
        ⟨P.lastDim, P.hidden, P.depth_eq, P.pos_widths, P.w, P.b, fun r ↦ ((P.c r).re : ℂ)⟩
      have heq (u : EuclideanDomain d) :
          P_re.eval σ u = ((2 : ℝ)⁻¹ : ℂ) * (P.eval σ u + star (P.eval σ u)) := by
        simp only [P_re, DeepSharedNetwork.eval_apply, star_sum, star_mul', RCLike.star_def,
          Complex.conj_ofReal, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [complex_ofReal_re_eq_symm (P.c r), RCLike.star_def]; ring
      obtain ⟨hPre, hlp⟩ := symmRealPart_memLp_and_toLp hP heq
      exact (inNNClass_ds_iff σ _).mpr
        (inDeepSharedClass_iff.mpr
          ⟨J, inDeepSharedClassAt_iff.mpr ⟨hJ1, R, P_re, hPre, hlp.symm⟩⟩)
    | d =>
      rcases inDeepClass_iff.mp ((inNNClass_d_iff σ g).mp hg) with ⟨J, hJ⟩
      rcases inDeepClassAt_iff.mp hJ with ⟨hJ1, R, P, hP, rfl⟩
      let P_re : DeepNetwork d J R :=
        ⟨P.lastDim, P.hidden, P.depth_eq, P.pos_widths, P.w, P.b, fun r ↦ ((P.c r).re : ℂ)⟩
      have heq (u : EuclideanDomain d) :
          P_re.eval σ u = ((2 : ℝ)⁻¹ : ℂ) * (P.eval σ u + star (P.eval σ u)) := by
        simp only [P_re, DeepNetwork.eval_apply, star_sum, star_mul', RCLike.star_def,
          Complex.conj_ofReal, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [complex_ofReal_re_eq_symm (P.c r), RCLike.star_def]; ring
      obtain ⟨hPre, hlp⟩ := symmRealPart_memLp_and_toLp hP heq
      exact (inNNClass_d_iff σ _).mpr
        (inDeepClass_iff.mpr ⟨J, inDeepClassAt_iff.mpr ⟨hJ1, R, P_re, hPre, hlp.symm⟩⟩)
  · simp only [star_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal, star_add, star_star,
      add_comm]

/-- **Real-valued universal approximation**: whenever `HasUniversalApprox`
holds and $\varphi \in L^2(\mathcal{Q})$ is real-valued (`star φ = φ`), $\varphi$ is
approximated arbitrarily closely by a real-readout network in `InRealNNClass kind σ`. -/
theorem exists_inRealNNClass_norm_sub_lt {d : ℕ} {Q : Set (EuclideanDomain d)}
    {kind : ArchKind} {σ : ℝ → ℝ} (hUA : HasUniversalApprox kind σ Q)
    {φ : L2Q Q} (hreal : star φ = φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : L2Q Q, InRealNNClass kind σ g ∧ ‖φ - g‖ < ε := by
  obtain ⟨g₀, hg₀, hnorm⟩ := (hasUniversalApprox_iff.mp hUA) φ ε hε
  let g_re : L2Q Q := ((2 : ℝ)⁻¹ : ℂ) • (g₀ + star g₀)
  refine ⟨g_re, hg₀.symmRealPart, ?_⟩
  have hφ_symm : φ = ((2 : ℝ)⁻¹ : ℂ) • (φ + star φ) := by
    rw [hreal, ← two_smul ℂ φ, smul_smul]; norm_num
  have hdiff : φ - g_re = ((2 : ℝ)⁻¹ : ℂ) • ((φ - g₀) + star (φ - g₀)) := by
    conv_lhs => rw [hφ_symm]
    simp only [g_re, ← smul_sub, star_sub]; congr 1; abel
  calc ‖φ - g_re‖ = (2 : ℝ)⁻¹ * ‖(φ - g₀) + star (φ - g₀)‖ := by
        rw [hdiff, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ (2 : ℝ)⁻¹ * (‖φ - g₀‖ + ‖star (φ - g₀)‖) := by gcongr; exact norm_add_le _ _
    _ = ‖φ - g₀‖ := by rw [norm_star]; ring
    _ < ε := hnorm

end RealNNApproximation

end Papers.arxiv_2601_00284
