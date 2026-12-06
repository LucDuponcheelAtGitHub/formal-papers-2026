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

public import Papers.arxiv_2601_00284.FrequencyFPC

import Papers.arxiv_2601_00284.MeasurableSpectral

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Dynamic FPC Inversion, Score Covariances, and Lemma C.1

Formalizes mean-square convergence and uniqueness of dynamic FPC scores $Y_{m, t}$, exact score
autocovariances and cross-covariances with $X_t$, $\sqrt{F^X(\theta)}$, $\Gamma_M(\theta)$,
filtered FPC processes $\gamma_{M,t}^{(Y)}$, Lemma C.1, and general existence of
`DynamicFPCRepresentation` (Eq. (2.6) and Eq. (C.4)) from Sections 2, 3, and Appendix C of
`arXiv:2601.00284v1`.

## Source correspondence

* `spectral_NN.tex` (lines 372–376, 1304–1313, 1552–1586):
  Eq. (2.6), Eq. (C.4), Lemma C.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### Section 1: Fourier Orthogonality, Score Limit, and Score Covariances -/
section ScoreLimitAndCovariances
variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private noncomputable abbrev fμ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
private noncomputable abbrev lS (L : ℕ) : Finset ℤ := Finset.Icc (-(L : ℤ)) (L : ℤ)
private theorem fm : IsFiniteMeasure fμ :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
private theorem iI {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ θ in (-Real.pi)..Real.pi, f θ) = ∫ θ, f θ ∂fμ :=
  intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
private theorem ip {α : Type*} {p : Prop} [i : Decidable p] {a b : α} (h : p) :
    @ite α p i a b = a := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim
private theorem ing {α : Type*} {p : Prop} [i : Decidable p] {a b : α} (h : ¬p) :
    @ite α p i a b = b := ite_eq_right_iff.mpr fun hp ↦ (h hp).elim
private theorem oI {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : Integrable f ν) : ((∫ x, f x ∂ν : ℝ) : ℂ) = ∫ x, (f x : ℂ) ∂ν := by
  simpa only [Complex.ofRealCLM_apply] using (Complex.ofRealCLM.integral_comp_comm hf).symm
private theorem rI {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℂ}
    (hf : Integrable f ν) : (∫ x, f x ∂ν).re = ∫ x, (f x).re ∂ν := by
  simpa only [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hf).symm
private noncomputable def eB (P : L2QProcess Q Ω μ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖
private theorem eB0 (P : L2QProcess Q Ω μ) : 0 ≤ eB P :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ norm_nonneg _)
private theorem tsIL {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : ι → E} (hf : Summable f) (y : E) :
    ⟪∑' i, f i, y⟫_ℂ = ∑' i, ⟪f i, y⟫_ℂ := by
  let Φ := Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ y).restrictScalars ℝ)
  have hΦ (z : E) : Φ z = ⟪z, y⟫_ℂ := inner_conj_symm z y
  rw [← hΦ, ← (hf.hasSum.mapL Φ).tsum_eq]; exact tsum_congr fun i ↦ hΦ (f i)
private theorem iLp {α E : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E]
    {f : α → E} (hf : MemLp f 2 ν) (Y : Lp E 2 ν) :
    ∫ x, ‖f x - Y x‖ ^ 2 ∂ν = ‖hf.toLp f - Y‖ ^ 2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hf.toLp f) Y, hf.coeFn_toLp] with x h1 h2
  rw [h1, Pi.sub_apply, h2]
private theorem tLp {α E : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup E]
    {T : ℕ → α → E} {F : α → E} (hT : ∀ L, MemLp (T L) 2 ν) (hF : MemLp F 2 ν)
    (hlim : Tendsto (fun L ↦ ∫ x, ‖T L x - F x‖ ^ 2 ∂ν) atTop (nhds 0)) :
    Tendsto (fun L ↦ (hT L).toLp (T L)) atTop (nhds (hF.toLp F)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp
    (hlim.congr fun L ↦ by
      rw [← iLp (hT L) (hF.toLp F)]
      exact integral_congr_ae (hF.coeFn_toLp.mono fun _ h ↦ by dsimp only; rw [h]))).congr
        fun _ ↦ Real.sqrt_sq (norm_nonneg _)
private theorem inLp {f g : Ω → ℂ} {F G : Lp ℂ 2 μ} (hf : ∀ᵐ ω ∂μ, F ω = f ω)
    (hg : ∀ᵐ ω ∂μ, G ω = g ω) : ⟪F, G⟫_ℂ = ∫ ω, g ω * star (f ω) ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ω h1 h2; rw [h1, h2, RCLike.inner_apply, ← RCLike.star_def]
private noncomputable def eM (h : ℤ) (θ : ℝ) : ℂ := Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I)
private theorem eMA (a b : ℤ) (θ : ℝ) : eM a θ * eM b θ = eM (a + b) θ := by
  simp only [eM, ← Complex.exp_add]; congr 1; push_cast; ring
private theorem seM (h : ℤ) (θ : ℝ) : star (eM h θ) = eM (-h) θ := by
  rw [eM, eM, RCLike.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.ofReal_intCast]
  push_cast; ring
@[simp] private theorem neM (h : ℤ) (θ : ℝ) : ‖eM h θ‖ = 1 := by
  rw [eM, Complex.norm_exp, show ((h : ℂ) * (θ : ℂ) * Complex.I).re = 0 by
    simp [Complex.mul_re, Complex.I_re, Complex.I_im], Real.exp_zero]
private theorem nEM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (h : ℤ) (θ : ℝ)
    (v : E) : ‖eM h θ • v‖ = ‖v‖ := by rw [norm_smul, neM, one_mul]
private theorem ceM (h : ℤ) : Continuous (eM h) := by unfold eM; fun_prop
private noncomputable def tP (g : ℤ → L2Q Q) (L : ℕ) (θ : ℝ) : L2Q Q :=
  ∑ h ∈ lS L, eM h θ • g h
private theorem mTP (g : ℤ → L2Q Q) (L : ℕ) : MemLp (tP g L) 2 fμ :=
  have := fm; MemLp.of_bound (by unfold tP eM; fun_prop : Continuous (tP g L)).aestronglyMeasurable
    (∑ h ∈ lS L, ‖g h‖) (Eventually.of_forall fun θ ↦ (norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun _ _ ↦ nEM _ _ _))
private theorem mEf {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P) (m : ℕ) :
    MemLp (D.eigfun m) 2 fμ :=
  have := fm; MemLp.of_bound ((D.aestronglyMeasurable_eigfun m).mono_set Set.Ioc_subset_Icc_self) 1
    (Eventually.of_forall fun θ ↦ (D.norm_eigfun m θ).le)
private theorem tTE {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P) (m : ℕ) :
    Tendsto (fun L ↦ ∫ θ, ‖tP (freqEigenCoeffs D m) L θ - D.eigfun m θ‖ ^ 2 ∂fμ)
      atTop (nhds 0) := by
  simpa only [iI, tP, eM] using (isFourierTransformable_freqEigenCoeffs D m).tendsto
private theorem sES (g : ℤ → L2Q Q) (L : ℕ) (t : ℤ) (θ : ℝ) :
    (∑ h ∈ lS L, eM (-(t - h)) θ • g h) = eM (-t) θ • tP g L θ := by
  rw [tP, Finset.smul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by
    rw [smul_smul, eMA, show -t + h = -(t - h) by ring]

/-- Squared $L^2([-\pi, \pi]; L^2(\mathcal{Q}))$ norm of a symmetric trigonometric polynomial
`∑ h ∈ Icc (-L) L, exp (i h θ) • g h`. -/
theorem integral_norm_sq_trigSum (g : ℤ → L2Q Q) (L : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, ‖∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) • g h‖ ^ 2 =
      2 * Real.pi * ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ‖g h‖ ^ 2 := by
  have := fm; let I := lS L
  have hmode (h k : ℤ) : ∫ θ, star (eM h θ) * eM k θ ∂fμ =
      if h = k then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
    rw [← iI]; simp_rw [seM, eMA, show -h + k = k - h by ring]
    split_ifs with hhk
    · subst hhk; simp [eM, Complex.real_smul]; ring
    · set n : ℤ := k - h; set c : ℂ := (n : ℂ) * Complex.I
      have hc0 : c ≠ 0 :=
        mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hhk))) Complex.I_ne_zero
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ ↦ c⁻¹ * eM n θ)
        (fun θ _ ↦ ((((Complex.hasDerivAt_exp _).comp θ (by simpa [c, mul_assoc] using
          (((hasDerivAt_id θ).ofReal_comp).const_mul _).mul_const _)).const_mul _).congr_deriv
            (by change c⁻¹ * (eM n θ * c) = _
                rw [mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul])))
        ((ceM n).intervalIntegrable _ _), sub_eq_zero]
      congr 1; rw [eM, eM, show (n : ℂ) * (Real.pi : ℂ) * Complex.I = (n : ℂ) *
        ((-Real.pi : ℝ) : ℂ) * Complex.I + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hint (h k : ℤ) : Integrable (fun θ ↦ (star (eM h θ) * eM k θ) * l2Inner (g k) (g h)) fμ :=
    (((ceM h).star.mul (ceM k)).mul continuous_const).integrableOn_Ioc
  rw [iI]; apply Complex.ofReal_inj.mp
  change ((∫ θ, ‖tP g L θ‖ ^ 2 ∂fμ : ℝ) : ℂ) = ↑(2 * Real.pi * ∑ h ∈ I, ‖g h‖ ^ 2)
  rw [oI ((mTP g L).integrable_norm_pow two_ne_zero)]
  simp_rw [show ∀ θ, ((‖tP g L θ‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ I, ∑ k ∈ I, (star (eM h θ) * eM k θ) * l2Inner (g k) (g h) from fun θ ↦ by
    rw [Complex.ofReal_pow, ← l2Inner_self (tP g L θ), tP, l2Inner_def, sum_inner]
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [inner_smul_left, inner_smul_right, ← RCLike.star_def, ← l2Inner_def]; ring]
  rw [integral_finsetSum I fun h _ ↦ integrable_finsetSum I fun k _ ↦ hint h k,
    Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh ↦ ?_; rw [integral_finsetSum I fun k _ ↦ hint h k]
  simp_rw [integral_mul_const, hmode, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq I h, ip hh, l2Inner_self, Complex.ofReal_pow, mul_comm]

/-- Parseval identity for any Fourier-transformable sequence `g : ℤ → L2Q Q` with $L^2$ limit
`gDagger`: $\sum_{h \in \mathbb{Z}} 2\pi \|g_h\|^2 = \int_{-\pi}^{\pi} \|g^{\dagger}(\theta)\|^2
\, d\theta$. -/
theorem hasSum_norm_sq_of_isFourierTransformable {g : ℤ → L2Q Q} {gDagger : ℝ → L2Q Q}
    (hg : IsFourierTransformable g gDagger) :
    HasSum (fun h : ℤ ↦ 2 * Real.pi * ‖g h‖ ^ 2)
      (∫ θ in (-Real.pi)..Real.pi, ‖gDagger θ‖ ^ 2) := by
  have hgD := hg.memLp
  have ht : Tendsto (fun L ↦ ∑ h ∈ lS L, 2 * Real.pi * ‖g h‖ ^ 2) atTop
      (nhds (∫ θ in (-Real.pi)..Real.pi, ‖gDagger θ‖ ^ 2)) := by
    have h0 := ((continuous_norm.pow 2).continuousAt.tendsto).comp (tLp (mTP g) hgD (by
      simpa only [iI, tP, eM] using hg.tendsto))
    dsimp only [Function.comp_def, Pi.pow_apply] at h0; rw [MemLp.norm_toLp_sq hgD, ← iI] at h0
    exact h0.congr fun L ↦ by
      rw [MemLp.norm_toLp_sq (mTP g L), ← iI, ← Finset.mul_sum]
      exact integral_norm_sq_trigSum g L
  obtain ⟨M, hM⟩ := ht.bddAbove_range
  have hsub (s : Finset ℤ) {L : ℕ} (hL : s.sup Int.natAbs ≤ L) : s ⊆ lS L := fun h hh ↦
    Finset.mem_Icc.mpr (by have := (Finset.le_sup (f := Int.natAbs) hh).trans hL; omega)
  have hsum : Summable (fun h : ℤ ↦ 2 * Real.pi * ‖g h‖ ^ 2) :=
    summable_of_sum_le (c := M) (fun _ ↦ by positivity) fun s ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (hsub s le_rfl) fun _ _ _ ↦ by positivity).trans
        (hM ⟨s.sup Int.natAbs, rfl⟩)
  rw [← tendsto_nhds_unique (hsum.hasSum.comp (tendsto_atTop_atTop.mpr
    fun s ↦ ⟨s.sup Int.natAbs, fun _ hL ↦ hsub s hL⟩)) ht]; exact hsum.hasSum

/-- Parseval identity for eigenfunction filter coefficients (Eq. (C.3), Eq. (2.5)):
$\sum_{h \in \mathbb{Z}} \|\varphi_{m, h}\|_{L^2(\mathcal{Q})}^2 = 1$. -/
theorem hasSum_norm_sq_freqEigenCoeffs {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (m : ℕ) :
    HasSum (fun h : ℤ ↦ ‖freqEigenCoeffs D m h‖ ^ 2) 1 := by
  have hsum := hasSum_norm_sq_of_isFourierTransformable
    (isFourierTransformable_freqEigenCoeffs D m)
  rw [integral_norm_sq_eigfun] at hsum; simpa only [← mul_assoc,
    inv_mul_cancel₀ (mul_pos two_pos Real.pi_pos).ne', one_mul] using
      hsum.mul_left (2 * Real.pi)⁻¹

private theorem mIX (P : L2QProcess Q Ω μ) (k : ℤ) (v : L2Q Q) :
    MemLp (fun ω ↦ l2Inner (P.X k ω) v) 2 μ := (innerSL ℂ v).comp_memLp' (P.memLp_X k)
private theorem iSMS {P : L2QProcess Q Ω μ} (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (idx₁ : ι₁ → ℤ)
    (u : ι₁ → L2Q Q) (s₂ : Finset ι₂) (idx₂ : ι₂ → ℤ) (v : ι₂ → L2Q Q) :
    ∫ ω, (∑ i ∈ s₁, l2Inner (P.X (idx₁ i) ω) (u i)) *
        star (∑ j ∈ s₂, l2Inner (P.X (idx₂ j) ω) (v j)) ∂μ =
      ∫ θ in (-Real.pi)..Real.pi, l2Inner (spectralDensityOp P θ
        (∑ j ∈ s₂, eM (-idx₂ j) θ • v j)) (∑ i ∈ s₁, eM (-idx₁ i) θ • u i) := by
  have hp (i) (j) : Integrable (fun ω ↦ l2Inner (P.X (idx₁ i) ω) (u i) *
      star (l2Inner (P.X (idx₂ j) ω) (v j))) μ :=
    (mIX P _ _).integrable_mul (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (mIX P _ _))
  have hθ (i) (j) : Integrable (fun θ : ℝ ↦ l2Inner (spectralDensityOp P θ
      (eM (-idx₂ j) θ • v j)) (eM (-idx₁ i) θ • u i)) fμ :=
    (((ceM (-idx₁ i)).smul continuous_const).inner ((continuous_spectralDensityOp hP).clm_apply
      ((ceM (-idx₂ j)).smul continuous_const))).integrableOn_Ioc
  simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum, iI, map_sum, l2Inner_def, inner_sum,
    sum_inner, ← l2Inner_def]; conv_rhs => arg 2; ext θ; rw [Finset.sum_comm]
  rw [integral_finsetSum s₁ fun i _ ↦ integrable_finsetSum s₂ fun j _ ↦ hp i j,
    integral_finsetSum s₁ fun i _ ↦ integrable_finsetSum s₂ fun j _ ↦ hθ i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum s₂ fun j _ ↦ hp i j, integral_finsetSum s₂ fun j _ ↦ hθ i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcov := l2Inner_autocovOp_eq_integral_of_mean_zero h0 (idx₂ j) (idx₁ i - idx₂ j) (u i) (v j)
  rw [add_sub_cancel] at hcov; simp only [star_l2Inner]
  rw [← hcov, autocovOp_def, ← integral_exp_smul_spectralDensityKernel hP]
  let Φ := (innerSL ℂ (u i)).comp ((ContinuousLinearMap.apply ℂ (L2Q Q) (v j)).comp kernelCLMMap)
  have hf : IntervalIntegrable (fun θ ↦ eM (idx₁ i - idx₂ j) θ •
      spectralDensityKernel P θ) volume (-Real.pi) Real.pi :=
    ((ceM _).smul (continuous_spectralDensityKernel hP)).intervalIntegrable _ _
  change Φ (∫ θ in (-Real.pi)..Real.pi, eM _ θ • spectralDensityKernel P θ) = _
  rw [← Φ.intervalIntegral_comp_comm hf, iI]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  simp only [Φ, ContinuousLinearMap.comp_apply, map_smul, kernelCLMMap_apply,
    ContinuousLinearMap.apply_apply, innerSL_apply_apply, smul_eq_mul]
  change eM _ θ * l2Inner (spectralDensityOp P θ (v j)) (u i) = _
  rw [l2Inner_smul_left, l2Inner_smul_right, seM, neg_neg, ← mul_assoc, eMA,
    sub_eq_add_neg, add_comm]

theorem memLp_partialFPCScore (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (L m : ℕ) (t : ℤ) : MemLp (partialFPCScore P D L m t) 2 μ := by
  rw [show partialFPCScore P D L m t = fun ω ↦ ∑ h ∈ lS L,
    l2Inner (P.X (t - h) ω) (freqEigenCoeffs D m h) from funext (partialFPCScore_def P D L m t)]
  exact MeasureTheory.memLp_finsetSum _ fun h _ ↦ mIX P (t - h) _

/-- Truncated lag-$L$ dynamic FPC score $Y_{m+1, t}^{(L)}$ in $L^2(\mu; \mathbb{C})$. -/
noncomputable def partialFPCScoreLp (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (L m : ℕ) (t : ℤ) : Lp ℂ 2 μ :=
  (memLp_partialFPCScore P D L m t).toLp (partialFPCScore P D L m t)
theorem partialFPCScoreLp_def (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P) (L m : ℕ)
    (t : ℤ) : partialFPCScoreLp P D L m t =
      (memLp_partialFPCScore P D L m t).toLp (partialFPCScore P D L m t) := by rfl
theorem coeFn_partialFPCScoreLp (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P) (L m : ℕ)
    (t : ℤ) : ∀ᵐ ω ∂μ, partialFPCScoreLp P D L m t ω = partialFPCScore P D L m t ω :=
  (memLp_partialFPCScore P D L m t).coeFn_toLp

private theorem nIL {f : ℝ → ℂ} {g : ℝ → ℝ} (hg : Integrable g fμ) (hfg : ∀ θ, ‖f θ‖ ≤ g θ) :
    ‖∫ θ, f θ ∂fμ‖ ≤ ∫ θ, g θ ∂fμ :=
  (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hg (Eventually.of_forall hfg))

private theorem cPS {P : L2QProcess Q Ω μ} (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P) (m : ℕ) (t : ℤ) :
    CauchySeq (fun L : ℕ ↦ partialFPCScoreLp P D L m t) := by
  have := fm; let φ := freqEigenCoeffs D m; let C₁ : ℝ := max (eB P) 1
  let S (L : ℕ) := partialFPCScoreLp P D L m t
  let T (L : ℕ) : Lp (L2Q Q) 2 fμ := (mTP φ L).toLp (tP φ L)
  have hK : 0 < Real.sqrt C₁ := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hle {L₁ L₂ : ℕ} (h12 : L₁ ≤ L₂) :
      dist (S L₂) (S L₁) ≤ Real.sqrt C₁ * dist (T L₂) (T L₁) := by
    let J := lS L₂ \ lS L₁
    have hI : lS L₁ ⊆ lS L₂ :=
      fun h hh ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hh; omega)
    have hω : ‖S L₂ - S L₁‖ ^ 2 = ∫ ω, ‖∑ h ∈ J, l2Inner (P.X (t - h) ω) (φ h)‖ ^ 2 ∂μ := by
      rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (S L₂) (S L₁), coeFn_partialFPCScoreLp P D L₂ m t,
        coeFn_partialFPCScoreLp P D L₁ m t] with ω hs h2 h1
      rw [hs, Pi.sub_apply, h2, h1, partialFPCScore_def, partialFPCScore_def,
        ← Finset.sum_sdiff hI (f := fun h ↦ l2Inner (P.X (t - h) ω) (φ h)), add_sub_cancel_right]
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hK.le dist_nonneg) ?_
    rw [dist_eq_norm, dist_eq_norm, mul_pow, Real.sq_sqrt (by positivity), ← iLp (mTP φ L₂) (T L₁),
      ← integral_const_mul]
    refine ((by
      rw [← Real.norm_of_nonneg (sq_nonneg _), ← Complex.norm_real]
      have hc : ((‖S L₂ - S L₁‖ ^ 2 : ℝ) : ℂ) = ∫ θ, l2Inner (spectralDensityOp P θ
          (tP φ L₂ θ - tP φ L₁ θ)) (tP φ L₂ θ - tP φ L₁ θ) ∂fμ := by
        rw [hω, oI ((MeasureTheory.memLp_finsetSum J fun h _ ↦
          mIX P (t - h) (φ h)).integrable_norm_pow two_ne_zero), ← iI]
        simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def]
        rw [iSMS h0 hP J (fun h ↦ t - h) φ J _ φ]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [show (∑ h ∈ J, eM (-(t - h)) θ • φ h) = eM (-t) θ • (tP φ L₂ θ - tP φ L₁ θ) by
          rw [tP, tP, ← Finset.sum_sdiff hI, add_sub_cancel_right, Finset.smul_sum]
          exact Finset.sum_congr rfl fun h _ ↦ by
            rw [smul_smul, eMA, show -t + h = -(t - h) by ring],
          map_smul, l2Inner_smul_left, l2Inner_smul_right, ← mul_assoc, RCLike.star_def,
          Complex.mul_conj', ← Complex.ofReal_pow, neM, one_pow, Complex.ofReal_one, one_mul]
      rw [hc]; refine nIL (((mTP φ L₂).sub (mTP φ L₁)).integrable_norm_pow
        two_ne_zero |>.const_mul C₁) fun θ ↦ (norm_l2Inner_le _ _).trans ?_
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (((spectralDensityOp P θ).le_opNorm
        _).trans (mul_le_mul_of_nonneg_right (((norm_kernelCLM_le _).trans
          (norm_spectralDensityKernel_le hP θ)).trans (le_max_left _ 1)) (norm_nonneg _)))
        (norm_nonneg _) :
      ‖S L₂ - S L₁‖ ^ 2 ≤ ∫ θ, C₁ * ‖tP φ L₂ θ - tP φ L₁ θ‖ ^ 2 ∂fμ)).trans_eq
      (integral_congr_ae ((mTP φ L₁).coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx]))
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (tLp (mTP φ) (mEf D m) (tTE D m)).cauchySeq
    (ε / Real.sqrt C₁) (div_pos hε hK)
  refine ⟨N, fun L₂ hL₂ L₁ hL₁ ↦ ?_⟩; rcases le_total L₁ L₂ with h12 | h21
  · exact (hle h12).trans_lt ((mul_lt_mul_of_pos_left (hN L₂ hL₂ L₁ hL₁) hK).trans_eq
      (mul_div_cancel₀ _ hK.ne'))
  · rw [dist_comm]; exact (hle h21).trans_lt ((mul_lt_mul_of_pos_left (hN L₁ hL₁ L₂ hL₂)
      hK).trans_eq (mul_div_cancel₀ _ hK.ne'))

/-- Canonical $L^2(\mu; \mathbb{C})$ limit of `partialFPCScoreLp P D L m t`. -/
noncomputable def dynamicScoreLp (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (m : ℕ) (t : ℤ) : Lp ℂ 2 μ :=
  Filter.limUnder Filter.atTop (fun L : ℕ ↦ partialFPCScoreLp P D L m t)
theorem dynamicScoreLp_def (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P) (m : ℕ) (t : ℤ) :
    dynamicScoreLp P D m t =
      Filter.limUnder Filter.atTop (fun L : ℕ ↦ partialFPCScoreLp P D L m t) := by rfl

/-- Pointwise dynamic FPC score representative $Y_{m+1, t}(\omega)$ as the $L^2(\mu)$ limit of
`partialFPCScore P D L m t`. -/
noncomputable def dynamicScore (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (m : ℕ) (t : ℤ) : Ω → ℂ := ⇑(dynamicScoreLp P D m t)
theorem dynamicScore_def (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P) (m : ℕ) (t : ℤ) :
    dynamicScore P D m t = ⇑(dynamicScoreLp P D m t) := by rfl
theorem memLp_dynamicScore (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (m : ℕ) (t : ℤ) : MemLp (dynamicScore P D m t) 2 μ := by
  rw [dynamicScore_def P D]; exact Lp.memLp (dynamicScoreLp P D m t)
theorem tendsto_partialFPCScoreLp {P : L2QProcess Q Ω μ} (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P) (m : ℕ) (t : ℤ) :
    Tendsto (fun L : ℕ ↦ partialFPCScoreLp P D L m t) atTop (nhds (dynamicScoreLp P D m t)) := by
  rw [dynamicScoreLp_def]
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cPS h0 hP D m t))
theorem tendsto_integral_norm_sq_partialFPCScore_sub_dynamicScore {P : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary P) (hP : SummableAutocovKernel P)
    (D : SpectralDecomposition P) (m : ℕ) (t : ℤ) :
    Tendsto (fun L : ℕ ↦ ∫ ω, ‖partialFPCScore P D L m t ω - dynamicScore P D m t ω‖ ^ 2 ∂μ)
      atTop (nhds 0) := by
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_partialFPCScoreLp h0 hP D m t)).pow 2
  rw [zero_pow two_ne_zero] at ht; refine ht.congr fun L ↦ ?_
  rw [partialFPCScoreLp_def, ← iLp (memLp_partialFPCScore P D L m t) (dynamicScoreLp P D m t)]; rfl

private theorem sLpEq {P : L2QProcess Q Ω μ} {D : SpectralDecomposition P}
    (FPC : DynamicFPCRepresentation P D) (m : ℕ) (t : ℤ) :
    (FPC.memLp_score m t).toLp (FPC.score m t) = dynamicScoreLp P D m t :=
  (tLp (fun L ↦ memLp_partialFPCScore P D L m t) (FPC.memLp_score m t)
    (FPC.tendsto_score m t)).limUnder_eq.symm

/-- For ANY `DynamicFPCRepresentation P D`, its scores `FPC.score m t` agree $\mu$-almost
everywhere with `dynamicScore P D m t`. -/
theorem DynamicFPCRepresentation.ae_score_eq_dynamicScore {P : L2QProcess Q Ω μ}
    {D : SpectralDecomposition P} (FPC : DynamicFPCRepresentation P D) (m : ℕ) (t : ℤ) :
    FPC.score m t =ᵐ[μ] dynamicScore P D m t := by
  filter_upwards [(FPC.memLp_score m t).coeFn_toLp, Lp.ext_iff.mp (sLpEq FPC m t)] with ω h1 h2
  rw [← h1, h2, dynamicScore_def]

private theorem tIMI {C : ℝ} (hC : 0 ≤ C) {w : ℝ → ℂ} (hwm : AEStronglyMeasurable w fμ)
    (hwbd : ∀ θ, ‖w θ‖ ≤ C) {B : ℝ → L2Q Q} (hB : MemLp B 2 fμ) {T : ℕ → ℝ → L2Q Q}
    {E : ℝ → L2Q Q} (hT : ∀ L, MemLp (T L) 2 fμ) (hE : MemLp E 2 fμ)
    (hlim : Tendsto (fun L ↦ ∫ θ, ‖T L θ - E θ‖ ^ 2 ∂fμ) atTop (nhds 0)) :
    Tendsto (fun L ↦ ∫ θ, w θ * l2Inner (B θ) (T L θ) ∂fμ) atTop
      (nhds (∫ θ, w θ * l2Inner (B θ) (E θ) ∂fμ)) := by
  have := fm
  have hbd (X : ℝ → L2Q Q) (θ : ℝ) : ‖w θ * l2Inner (B θ) (X θ)‖ ≤ C * (‖B θ‖ * ‖X θ‖) :=
    (norm_mul _ _).trans_le ((mul_le_mul (hwbd θ) (norm_l2Inner_le _ _) (norm_nonneg _)
      hC).trans_eq (by ring))
  have hint {F : ℝ → L2Q Q} (hF : MemLp F 2 fμ) :
      Integrable (fun θ ↦ w θ * l2Inner (B θ) (F θ)) fμ :=
    ((hB.norm.integrable_mul hF.norm).const_mul C).mono' (hwm.mul
      (hF.aestronglyMeasurable.inner hB.aestronglyMeasurable)) (Eventually.of_forall (hbd F))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun L ↦ C * Real.sqrt ((∫ θ, ‖T L θ - E θ‖ ^ 2 ∂fμ) *
    ∫ θ, ‖B θ‖ ^ 2 ∂fμ)) (fun _ ↦ norm_nonneg _) (fun L ↦ ?_) (by
      simpa only [Function.comp_def, zero_mul, Real.sqrt_zero, mul_zero] using
        tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp (hlim.mul_const _)))
  rw [← integral_sub (hint (hT L)) (hint hE)]
  refine (nIL ((((hT L).sub hE).norm.integrable_mul hB.norm).const_mul C) fun θ ↦ ?_).trans
    ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
      (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq ((hT L).sub hE).norm hB.norm)) hC))
  dsimp only [Pi.mul_apply]; rw [← mul_sub, ← l2Inner_sub_right, Pi.sub_apply, mul_comm ‖_‖]
  exact hbd (fun θ ↦ T L θ - E θ) θ

private theorem iSMSS {P : L2QProcess Q Ω μ} (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P) {ι : Type*} (s : Finset ι)
    (idx : ι → ℤ) (u : ι → L2Q Q) (m : ℕ) (r : ℤ) :
    ∫ ω, (∑ i ∈ s, l2Inner (P.X (idx i) ω) (u i)) * star (dynamicScore P D m r ω) ∂μ =
      ∫ θ in (-Real.pi)..Real.pi, (D.eigval m θ : ℂ) * eM (-r) θ *
        l2Inner (D.eigfun m θ) (∑ i ∈ s, eM (-idx i) θ • u i) := by
  have := fm; let Z : Ω → ℂ := fun ω ↦ ∑ i ∈ s, l2Inner (P.X (idx i) ω) (u i)
  have hZ : MemLp Z 2 μ := MeasureTheory.memLp_finsetSum s fun i _ ↦ mIX P (idx i) _
  let B : ℝ → L2Q Q := fun θ ↦ spectralDensityOp P θ (∑ i ∈ s, eM (-idx i) θ • u i)
  have hB : MemLp B 2 fμ := MemLp.of_bound ((continuous_spectralDensityOp hP).clm_apply
      (by unfold eM; fun_prop)).aestronglyMeasurable (eB P * ∑ i ∈ s, ‖u i‖)
    (Eventually.of_forall fun θ ↦ ((spectralDensityOp P θ).le_opNorm _).trans (mul_le_mul
      ((norm_kernelCLM_le _).trans (norm_spectralDensityKernel_le hP θ))
      ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ nEM _ _ _))
      (norm_nonneg _) (eB0 P)))
  have hsymm (x y : L2Q Q) (θ : ℝ) :
      l2Inner (spectralDensityOp P θ x) y = l2Inner x (spectralDensityOp P θ y) := by
    rw [spectralDensityOp_def, l2Inner_def, l2Inner_def]
    exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjointKernel_spectralDensityKernel hP θ)) y x).symm
  have hL (L : ℕ) : ⟪partialFPCScoreLp P D L m r, hZ.toLp Z⟫_ℂ = star (∫ θ,
      star (eM (-r) θ) * l2Inner (B θ) (tP (freqEigenCoeffs D m) L θ) ∂fμ) := by
    rw [inLp (coeFn_partialFPCScoreLp P D L m r) hZ.coeFn_toLp]; simp only [partialFPCScore_def]
    rw [iSMS h0 hP s idx u _ (fun h ↦ r - h) (freqEigenCoeffs D m), iI, RCLike.star_def,
      ← integral_conj]
    congr 2; ext θ
    rw [sES _ L r θ, map_smul, l2Inner_smul_left, map_mul, ← RCLike.star_def,
      star_involutive, star_l2Inner, hsymm]
  have hLHS := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_partialFPCScoreLp h0 hP D m r)
    (tendsto_const_nhds (x := hZ.toLp Z))
  rw [inLp (Eventually.of_forall (p := fun ω ↦
    dynamicScoreLp P D m r ω = dynamicScore P D m r ω) fun _ ↦ rfl) hZ.coeFn_toLp] at hLHS
  have hRHS := (continuous_star.tendsto _).comp (tIMI zero_le_one
    (ceM (-r)).star.aestronglyMeasurable
    (fun θ ↦ by dsimp only [Pi.star_apply]; rw [norm_star, neM]) hB (mTP _) (mEf D m) (tTE D m))
  rw [tendsto_nhds_unique hLHS (hRHS.congr fun L ↦ (hL L).symm), RCLike.star_def, ← integral_conj,
    ← iI]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_; dsimp only [B, Pi.star_apply]
  rw [map_mul, ← RCLike.star_def, star_involutive, star_l2Inner, ← hsymm,
    D.spectralDensityOp_eigfun, l2Inner_smul_left]; ring

private theorem iSc {P : L2QProcess Q Ω μ} (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P) (m m' : ℕ) (t s : ℤ) :
    ∫ ω, dynamicScore P D m t ω * star (dynamicScore P D m' s ω) ∂μ =
      if m = m' then ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (D.eigval m θ : ℂ)
      else 0 := by
  have := fm
  have hL (L : ℕ) : ⟪dynamicScoreLp P D m' s, partialFPCScoreLp P D L m t⟫_ℂ =
      ∫ θ, ((D.eigval m' θ : ℂ) * eM (t - s) θ) *
        l2Inner (D.eigfun m' θ) (tP (freqEigenCoeffs D m) L θ) ∂fμ := by
    rw [inLp (Eventually.of_forall fun _ ↦ rfl) (coeFn_partialFPCScoreLp P D L m t)]
    simp only [partialFPCScore_def, ← dynamicScore_def]
    rw [iSMSS h0 hP D _ (fun h ↦ t - h) (freqEigenCoeffs D m) m' s, iI]
    congr 1; ext θ; rw [sES _ L t θ, l2Inner_smul_right, seM, neg_neg,
      mul_assoc (D.eigval m' θ : ℂ), mul_assoc (D.eigval m' θ : ℂ), ← mul_assoc (eM (-s) θ),
      eMA, show -s + t = t - s by ring]
  have hLHS := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := dynamicScoreLp P D m' s))
    (tendsto_partialFPCScoreLp h0 hP D m t)
  rw [inLp (Eventually.of_forall (p := fun ω ↦
      dynamicScoreLp P D m' s ω = dynamicScore P D m' s ω) fun _ ↦ rfl)
    (Eventually.of_forall (p := fun ω ↦
      dynamicScoreLp P D m t ω = dynamicScore P D m t ω) fun _ ↦ rfl)] at hLHS
  have hRHS := tIMI (eB0 P) ((Complex.continuous_ofReal.comp (continuous_eigval D hP m')).mul
    (ceM (t - s))).aestronglyMeasurable (fun θ ↦ by
      dsimp only [Function.comp_def, Pi.mul_apply]; rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (D.eigval_nonneg m' θ), neM, mul_one]
      exact eigval_le_tsum_autocovKernel D hP m' θ)
    (mEf D m') (mTP _) (mEf D m) (tTE D m)
  rw [tendsto_nhds_unique hLHS (hRHS.congr fun L ↦ (hL L).symm), ← iI]
  split_ifs with hmm
  · subst hmm; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [l2Inner_self, D.norm_eigfun]; simp [eM, mul_comm]
  · refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans intervalIntegral.integral_zero
    rw [D.l2Inner_eigfun_eq_zero (Ne.symm hmm), mul_zero]

/-- **Exact score autocovariance and cross-component uncorrelatedness**: for any
`DynamicFPCRepresentation P D`,
$\mathbb{E}[Y_{m+1, t} \overline{Y_{m'+1, s}}] = \delta_{m, m'} \int_{-\pi}^{\pi}
e^{\mi (t - s) \theta} \lambda_{m+1}(\theta) \, d\theta$. -/
theorem integral_score_mul_star_score {P : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary P) (hP : SummableAutocovKernel P)
    {D : SpectralDecomposition P} (FPC : DynamicFPCRepresentation P D)
    (m m' : ℕ) (t s : ℤ) :
    ∫ ω, FPC.score m t ω * star (FPC.score m' s ω) ∂μ =
      if m = m' then ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) * (D.eigval m θ : ℂ)
      else 0 := by
  rw [integral_congr_ae (by
    filter_upwards [FPC.ae_score_eq_dynamicScore m t, FPC.ae_score_eq_dynamicScore m' s]
      with ω h1 h2; rw [h1, h2])]; exact iSc h0 hP D m m' t s

/-- **Cross-covariance between $X_t$ and dynamic FPC scores**: for any
`DynamicFPCRepresentation P D` and $v \in L^2(\mathcal{Q})$,
$\mathbb{E}[\langle X_t, v \rangle \overline{Y_{m+1, s}}] = \int_{-\pi}^{\pi}
\lambda_{m+1}(\theta) e^{\mi (t - s) \theta} \langle \varphi^{\dagger}_{m+1}(\theta),
v \rangle \, d\theta$. -/
theorem integral_l2Inner_X_mul_star_score {P : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary P) (hP : SummableAutocovKernel P)
    {D : SpectralDecomposition P} (FPC : DynamicFPCRepresentation P D)
    (m : ℕ) (t s : ℤ) (v : L2Q Q) :
    ∫ ω, l2Inner (P.X t ω) v * star (FPC.score m s ω) ∂μ =
      ∫ θ in (-Real.pi)..Real.pi,
        (D.eigval m θ : ℂ) * Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
          l2Inner (D.eigfun m θ) v := by
  rw [integral_congr_ae ((FPC.ae_score_eq_dynamicScore m s).mono fun ω hω ↦
    congrArg (l2Inner (P.X t ω) v * star ·) hω)]
  have h := iSMSS h0 hP D ({()} : Finset Unit) (fun _ ↦ t) (fun _ ↦ v) m s
  simp only [Finset.sum_singleton] at h; rw [h]; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [l2Inner_smul_right, seM, neg_neg, mul_assoc (D.eigval m θ : ℂ), ← mul_assoc (eM (-s) θ),
    eMA, show -s + t = t - s by ring, eM]; ring

end ScoreLimitAndCovariances

/-! ### Section 2: Filtered FPC Process, $\sqrt{F^X(\theta)}$, $\Gamma_M(\theta)$, and Lemma 4 -/
section SpectralSqrtAndLemma4
variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Fourier transform $\sum_{l \in \mathbb{Z}} e^{\mi l \theta} \gamma_{m, l}$ of a linear
filter sequence $\gamma_m : \mathbb{Z} \to L^2(\mathcal{Q})$. -/
noncomputable def gammaFilterFT (γ : ℕ → ℤ → L2Q Q) (m : ℕ) (θ : ℝ) : L2Q Q :=
  ∑' l : ℤ, Complex.exp ((l : ℂ) * (θ : ℂ) * Complex.I) • γ m l
theorem gammaFilterFT_def (γ : ℕ → ℤ → L2Q Q) (m : ℕ) (θ : ℝ) : gammaFilterFT γ m θ =
    ∑' l : ℤ, Complex.exp ((l : ℂ) * (θ : ℂ) * Complex.I) • γ m l := by rfl
theorem summable_gammaFilterFT_term {γ : ℕ → ℤ → L2Q Q} {m : ℕ}
    (hγ : Summable fun l : ℤ ↦ ‖γ m l‖) (θ : ℝ) :
    Summable fun l : ℤ ↦ Complex.exp ((l : ℂ) * (θ : ℂ) * Complex.I) • γ m l :=
  Summable.of_norm_bounded hγ fun l ↦ by rw [← eM, nEM]
private theorem nGFT {γ : ℕ → ℤ → L2Q Q} {m : ℕ} (hγ : Summable fun l : ℤ ↦ ‖γ m l‖) (θ : ℝ) :
    ‖gammaFilterFT γ m θ‖ ≤ ∑' l : ℤ, ‖γ m l‖ :=
  (norm_tsum_le_tsum_norm (hγ.congr fun _ ↦ (nEM _ _ _).symm)).trans_eq
    (tsum_congr fun _ ↦ nEM _ _ _)
theorem continuous_gammaFilterFT {γ : ℕ → ℤ → L2Q Q} {m : ℕ}
    (hγ : Summable fun l : ℤ ↦ ‖γ m l‖) : Continuous (gammaFilterFT γ m) :=
  continuous_tsum (u := fun l : ℤ ↦ ‖γ m l‖) (fun l ↦ (ceM l).smul continuous_const) hγ
    fun _ _ ↦ (nEM _ _ _).le
theorem gammaFilterFT_of_finiteSupport {γ : ℕ → ℤ → L2Q Q} {m L : ℕ}
    (hsupp : ∀ l : ℤ, l ∉ Finset.Icc (-(L : ℤ)) (L : ℤ) → γ m l = 0) (θ : ℝ) :
    gammaFilterFT γ m θ = ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
      Complex.exp ((l : ℂ) * (θ : ℂ) * Complex.I) • γ m l := by
  rw [gammaFilterFT_def]; exact tsum_eq_sum fun l hl ↦ by rw [hsupp l hl, smul_zero]

/-- Hilbert–Schmidt kernel of the filter operator $\Gamma_M(\theta)$. -/
noncomputable def gammaFilterKernel {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (γ : ℕ → ℤ → L2Q Q) (M : ℕ) (θ : ℝ) : L2QQ Q :=
  ∑ m ∈ Finset.range M, tensorKernel (gammaFilterFT γ m θ) (D.eigfun m θ)
theorem gammaFilterKernel_def {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P)
    (γ : ℕ → ℤ → L2Q Q) (M : ℕ) (θ : ℝ) : gammaFilterKernel D γ M θ =
      ∑ m ∈ Finset.range M, tensorKernel (gammaFilterFT γ m θ) (D.eigfun m θ) := by rfl

/-- Filter operator $\Gamma_M(\theta) = \sum_{m=1}^{M} [\sum_l \gamma_{m,l} e^{\mi l \theta}]
\otimes \varphi^{\dagger}_m(\theta)$. -/
noncomputable def gammaFilterOp {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (γ : ℕ → ℤ → L2Q Q) (M : ℕ) (θ : ℝ) : L2Q Q →L[ℂ] L2Q Q :=
  kernelCLM (gammaFilterKernel D γ M θ)
theorem gammaFilterOp_def {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P) (γ : ℕ → ℤ → L2Q Q)
    (M : ℕ) (θ : ℝ) : gammaFilterOp D γ M θ = kernelCLM (gammaFilterKernel D γ M θ) := by rfl
@[simp] theorem gammaFilterOp_apply {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P)
    (γ : ℕ → ℤ → L2Q Q) (M : ℕ) (θ : ℝ) (x : L2Q Q) : gammaFilterOp D γ M θ x =
      ∑ m ∈ Finset.range M, l2Inner x (D.eigfun m θ) • gammaFilterFT γ m θ := by
  rw [gammaFilterOp_def D, gammaFilterKernel_def D, ← kernelCLMMap_apply, map_sum, sum_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [kernelCLMMap_apply, kernelCLM_tensorKernel]

private theorem pwO {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P) (θ : ℝ) (c : ℕ → ℂ) :
    Pairwise fun m n : ℕ ↦ ⟪c m • D.eigfun m θ, c n • D.eigfun n θ⟫_ℂ = 0 := fun m n hmn ↦ by
  dsimp only; rw [inner_smul_left, inner_smul_right, D.inner_eigfun_eq_zero hmn θ]; simp
private theorem nSq {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P) (m : ℕ) (θ : ℝ)
    (z : ℂ) : ‖((Real.sqrt (D.eigval m θ) : ℂ) * z) • D.eigfun m θ‖ ^ 2 =
      D.eigval m θ * ‖z‖ ^ 2 := by
  rw [norm_smul, D.norm_eigfun, mul_one, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (D.eigval_nonneg m θ)]
private theorem sOrth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ι : Type*} {v : ι → E} (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0)
    (hsum : Summable fun i ↦ ‖v i‖ ^ 2) : Summable v := by
  rw [summable_iff_vanishing_norm]; intro ε hε
  obtain ⟨s, hs⟩ := (summable_iff_vanishing_norm.mp hsum) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s, fun t hts ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  rw [TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hv.set_pairwise _)]
  exact (le_abs_self _).trans_lt (by simpa [Real.norm_eq_abs] using hs t hts)
private theorem sSq {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P) (θ : ℝ) (x : L2Q Q) :
    Summable fun m : ℕ ↦
      ((Real.sqrt (D.eigval m θ) : ℝ) : ℂ) • (l2Inner x (D.eigfun m θ) • D.eigfun m θ) := by
  simp_rw [smul_smul]; refine sOrth (pwO D θ _) ?_; simp_rw [nSq, l2Inner_def]
  exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (D.eigval_nonneg _ θ) (sq_nonneg _))
    (fun m ↦ mul_le_mul_of_nonneg_right (eigval_le_norm_spectralDensityOp D m θ) (sq_nonneg _))
    (((D.orthonormal_eigfun θ).inner_products_summable x).mul_left _)

private theorem spectralSqrtOp_bound (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (θ : ℝ) (x : L2Q Q) :
    ‖∑' m : ℕ, ((Real.sqrt (D.eigval m θ) : ℝ) : ℂ) •
        (l2Inner x (D.eigfun m θ) • D.eigfun m θ)‖ ≤
      Real.sqrt ‖spectralDensityOp P θ‖ * ‖x‖ := by
  have ht := sSq D θ x; simp_rw [smul_smul] at ht
  have hp := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero (pwO D θ _) ht.hasSum
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  change ‖∑' m : ℕ, _‖ ^ 2 ≤ _; simp_rw [smul_smul]
  rw [← hp.tsum_eq, mul_pow, Real.sq_sqrt (norm_nonneg _)]
  refine (Summable.tsum_le_tsum (fun m ↦ (nSq D m θ _).trans_le (by
    rw [l2Inner_def]; exact mul_le_mul_of_nonneg_right (eigval_le_norm_spectralDensityOp D m θ)
      (sq_nonneg _))) hp.summable
    (((D.orthonormal_eigfun θ).inner_products_summable x).mul_left _)).trans (by
      rw [tsum_mul_left]; gcongr; exact (D.orthonormal_eigfun θ).tsum_inner_products_le x)

/-- Positive self-adjoint square root $\sqrt{F^X(\theta)} : L^2(\mathcal{Q}) \to
L^2(\mathcal{Q})$ of the spectral density operator $F^X(\theta)$. -/
noncomputable def spectralSqrtOp (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (θ : ℝ) : L2Q Q →L[ℂ] L2Q Q :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∑' m : ℕ,
        ((Real.sqrt (D.eigval m θ) : ℝ) : ℂ) • (l2Inner x (D.eigfun m θ) • D.eigfun m θ)
      map_add' := fun x y ↦ by
        rw [← (sSq D θ x).tsum_add (sSq D θ y)]
        exact tsum_congr fun m ↦ by rw [l2Inner_add_left, add_smul, smul_add]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← (sSq D θ x).tsum_const_smul c]
        exact tsum_congr fun m ↦ by
          rw [l2Inner_smul_left, smul_smul, smul_smul, smul_smul]; congr 1; ring }
    (Real.sqrt ‖spectralDensityOp P θ‖) (spectralSqrtOp_bound P D θ)

theorem spectralSqrtOp_apply (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P) (θ : ℝ)
    (x : L2Q Q) : spectralSqrtOp P D θ x = ∑' m : ℕ,
      ((Real.sqrt (D.eigval m θ) : ℝ) : ℂ) •
        (l2Inner x (D.eigfun m θ) • D.eigfun m θ) := by rfl
theorem norm_spectralSqrtOp_le (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P) (θ : ℝ) :
    ‖spectralSqrtOp P D θ‖ ≤ Real.sqrt ‖spectralDensityOp P θ‖ :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) (spectralSqrtOp_bound P D θ)
@[simp] theorem spectralSqrtOp_eigfun (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (m : ℕ) (θ : ℝ) :
    spectralSqrtOp P D θ (D.eigfun m θ) =
      ((Real.sqrt (D.eigval m θ) : ℝ) : ℂ) • D.eigfun m θ := by
  rw [spectralSqrtOp_apply P D θ]; refine ((hasSum_ite_eq m _).congr_fun fun k ↦ ?_).tsum_eq
  rcases eq_or_ne k m with rfl | hkm <;> simp [l2Inner_self, D.norm_eigfun,
    D.l2Inner_eigfun_eq_zero, Ne.symm, *]

theorem isSelfAdjoint_spectralSqrtOp (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (θ : ℝ) : IsSelfAdjoint (spectralSqrtOp P D θ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  change ⟪spectralSqrtOp P D θ x, y⟫_ℂ = ⟪x, spectralSqrtOp P D θ y⟫_ℂ
  have hr := ((sSq D θ y).hasSum.mapL (innerSL ℂ x)).tsum_eq; simp only [innerSL_apply_apply] at hr
  rw [spectralSqrtOp_apply, spectralSqrtOp_apply, tsIL (sSq D θ x), ← hr]
  refine tsum_congr fun m ↦ ?_; simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    ← RCLike.star_def, ← l2Inner_def]; rw [← star_l2Inner x (D.eigfun m θ), star_l2Inner]; ring

theorem spectralSqrtOp_comp_self (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P) (θ : ℝ) :
    (spectralSqrtOp P D θ).comp (spectralSqrtOp P D θ) = spectralDensityOp P θ := by
  ext1 x
  have h1 : HasSum (fun m : ℕ ↦ (D.eigval m θ : ℂ) • (l2Inner x (D.eigfun m θ) • D.eigfun m θ))
      ((spectralSqrtOp P D θ).comp (spectralSqrtOp P D θ) x) :=
    ((sSq D θ x).hasSum.mapL (spectralSqrtOp P D θ)).congr_fun fun m ↦ by
      rw [map_smul, map_smul, spectralSqrtOp_eigfun, smul_smul, smul_smul, smul_smul]
      congr 1; rw [mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (D.eigval_nonneg m θ)]
  exact h1.unique (((D.hasSum_op θ).mapL (ContinuousLinearMap.apply ℂ (L2Q Q) x)).congr_fun
    fun m ↦ by rw [ContinuousLinearMap.apply_apply, smul_apply, kernelCLM_tensorKernel])
theorem spectralSqrtOp_sq (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P) (θ : ℝ) :
    spectralSqrtOp P D θ * spectralSqrtOp P D θ = spectralDensityOp P θ :=
  spectralSqrtOp_comp_self P D θ

/-- Exact Hilbert–Schmidt energy identity for $\sqrt{F^X(\theta)} - \Gamma_M(\theta)
\sqrt{F^X(\theta)}$ in any Hilbert basis of $L^2(\mathcal{Q})$ and at every frequency $\theta$. -/
theorem hilbertSchmidtEnergy_spectralSqrtOp_sub_gammaFilterOp {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (γ : ℕ → ℤ → L2Q Q) (M : ℕ) (θ : ℝ)
    {ι : Type*} (b : HilbertBasis ι ℂ (L2Q Q)) :
    (spectralSqrtOp P D θ -
        (gammaFilterOp D γ M θ).comp (spectralSqrtOp P D θ)).hilbertSchmidtEnergy b =
      ∑' m : ℕ, ENNReal.ofReal (if m < M then
        D.eigval m θ * ‖D.eigfun m θ - gammaFilterFT γ m θ‖ ^ 2 else D.eigval m θ) := by
  let R := spectralSqrtOp P D θ - (gammaFilterOp D γ M θ).comp (spectralSqrtOp P D θ)
  let w : ℕ → L2Q Q := fun m ↦ if m < M then D.eigfun m θ - gammaFilterFT γ m θ else D.eigfun m θ
  have hRx (x : L2Q Q) : HasSum (fun m : ℕ ↦
      ((Real.sqrt (D.eigval m θ) : ℂ) * l2Inner x (D.eigfun m θ)) • w m) (R x) := by
    have h2 : ((gammaFilterOp D γ M θ).comp (spectralSqrtOp P D θ)) x = ∑ m ∈ Finset.range M,
        ((Real.sqrt (D.eigval m θ) : ℂ) * l2Inner x (D.eigfun m θ)) • gammaFilterFT γ m θ := by
      rw [ContinuousLinearMap.comp_apply, gammaFilterOp_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hs : ⟪spectralSqrtOp P D θ (D.eigfun m θ), x⟫_ℂ =
          ⟪D.eigfun m θ, spectralSqrtOp P D θ x⟫_ℂ :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          (isSelfAdjoint_spectralSqrtOp P D θ)) _ _
      rw [l2Inner_def, ← hs, spectralSqrtOp_eigfun, inner_smul_left, Complex.conj_ofReal,
        l2Inner_def]
    exact (((sSq D θ x).hasSum.congr_fun fun _ ↦ by rw [smul_smul]).sub ((h2 ▸
      Finset.sum_congr rfl fun m hm ↦ ip (Finset.mem_range.mp hm)) ▸
        hasSum_sum_of_ne_finset_zero fun m hm ↦
          ing fun hlt ↦ hm (Finset.mem_range.mpr hlt))).congr_fun
      fun m ↦ by dsimp only [w]; split_ifs <;> simp [smul_sub]
  have hS (y : L2Q Q) : Summable fun m : ℕ ↦
      ((Real.sqrt (D.eigval m θ) : ℂ) * l2Inner y (w m)) • D.eigfun m θ := by
    refine sOrth (pwO D θ _) ((summable_nat_add_iff M).mp ?_)
    simp_rw [nSq, show ∀ k, w (k + M) = D.eigfun (k + M) θ from fun k ↦ ing (by omega), l2Inner_def]
    exact Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (D.eigval_nonneg _ θ) (sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_right (eigval_le_norm_spectralDensityOp D _ θ) (sq_nonneg _))
      ((summable_nat_add_iff M).mpr (((D.orthonormal_eigfun θ).inner_products_summable y).mul_left
        _))
  have hen (y : L2Q Q) : ‖ContinuousLinearMap.adjoint R y‖ₑ ^ 2 =
      ∑' m : ℕ, ENNReal.ofReal (D.eigval m θ) * ‖⟪y, w m⟫_ℂ‖ₑ ^ 2 := by
    have hadj : ContinuousLinearMap.adjoint R y =
        ∑' m : ℕ, ((Real.sqrt (D.eigval m θ) : ℂ) * l2Inner y (w m)) • D.eigfun m θ := by
      refine ext_inner_right ℂ fun x ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left, tsIL (hS y)]
      change innerSL ℂ y (R x) = _; rw [← ((hRx x).mapL (innerSL ℂ y)).tsum_eq]
      refine tsum_congr fun m ↦ ?_; simp only [innerSL_apply_apply, inner_smul_right,
        inner_smul_left, ← l2Inner_def, map_mul, Complex.conj_ofReal, ← RCLike.star_def,
        star_l2Inner]; ring
    have hp := (TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero (pwO D θ _)
      (hS y).hasSum).congr_fun fun m ↦ (by
        rw [nSq, l2Inner_def, norm_inner_symm] : _ = D.eigval m θ * ‖⟪y, w m⟫_ℂ‖ ^ 2).symm
    rw [hadj, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← hp.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (D.eigval_nonneg m θ) (sq_nonneg _))
        hp.summable]
    exact tsum_congr fun m ↦ by
      rw [ENNReal.ofReal_mul (D.eigval_nonneg m θ), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [← ContinuousLinearMap.hilbertSchmidtEnergy_adjoint R b b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  simp_rw [hen, tsum_comm (f := fun i m ↦ ENNReal.ofReal (D.eigval m θ) * ‖⟪b i, w m⟫_ℂ‖ₑ ^ 2),
    ENNReal.tsum_mul_left, b.tsum_enorm_sq_inner]
  refine tsum_congr fun m ↦ ?_; dsimp only [w]; split_ifs with hm
  · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (D.eigval_nonneg m θ), norm_sub_rev]
  · rw [← ofReal_norm, D.norm_eigfun, ENNReal.ofReal_one, one_pow, mul_one]

/-- Almost everywhere on $[-\pi, \pi]$, $\lambda_{m+1}(\theta)$ are summable in $m \in \mathbb{N}$
(Lemma 2 + Tonelli). -/
theorem ae_summable_eigval {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)), Summable fun m : ℕ ↦ D.eigval m θ := by
  have hm (m : ℕ) : Measurable (fun θ ↦ ENNReal.ofReal (D.eigval m θ)) :=
    ENNReal.measurable_ofReal.comp (continuous_eigval D hP m).measurable
  filter_upwards [ae_lt_top (Measurable.tsum hm) (by
    rw [lintegral_tsum (f := fun m θ ↦ ENNReal.ofReal (D.eigval m θ)) fun m ↦ (hm m).aemeasurable,
      tsum_congr fun m ↦ (ofReal_integral_eq_lintegral_ofReal (continuous_eigval D hP
        m).integrableOn_Ioc (Eventually.of_forall (D.eigval_nonneg m))).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ integral_nonneg (D.eigval_nonneg m))
        ((summable_integral_eigval D hP).congr fun m ↦ iI _)]
    exact ENNReal.ofReal_ne_top)] with θ hθ
  exact (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hθ.ne)).congr
    fun m ↦ Real.coe_toNNReal _ (D.eigval_nonneg m θ)

/-- Pointwise squared Hilbert–Schmidt norm identity whenever `Summable (D.eigval · θ)`. -/
theorem sq_hilbertSchmidtNorm_spectralSqrtOp_sub_gammaFilterOp_of_summable
    {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P) (γ : ℕ → ℤ → L2Q Q) (M : ℕ)
    {θ : ℝ} (hsum : Summable fun m : ℕ ↦ D.eigval m θ) :
    (spectralSqrtOp P D θ -
        (gammaFilterOp D γ M θ).comp (spectralSqrtOp P D θ)).hilbertSchmidtNorm ^ 2 =
      ∑' m : ℕ, if m < M then D.eigval m θ * ‖D.eigfun m θ - gammaFilterFT γ m θ‖ ^ 2 else
        D.eigval m θ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (L2Q Q)
  let f (m : ℕ) := if m < M then D.eigval m θ * ‖D.eigfun m θ - gammaFilterFT γ m θ‖ ^ 2 else
    D.eigval m θ
  have hf0 (m : ℕ) : 0 ≤ f m := by
    have := D.eigval_nonneg m θ; dsimp only [f]; split_ifs <;> positivity
  rw [ContinuousLinearMap.sq_hilbertSchmidtNorm _ b,
    hilbertSchmidtEnergy_spectralSqrtOp_sub_gammaFilterOp D γ M θ b,
    ← ENNReal.ofReal_tsum_of_nonneg hf0 ((summable_nat_add_iff M).mp (by
      simp_rw [show ∀ k, f (k + M) = D.eigval (k + M) θ from fun k ↦ ing (by omega)]
      exact (summable_nat_add_iff M).mpr hsum)), ENNReal.toReal_ofReal (tsum_nonneg hf0)]

/-- Almost-everywhere squared Hilbert–Schmidt norm identity on $[-\pi, \pi]$ for
$\|\sqrt{F^X(\theta)} - \Gamma_M(\theta)\sqrt{F^X(\theta)}\|_{\mathcal{S}}^2$. -/
theorem ae_sq_hilbertSchmidtNorm_spectralSqrtOp_sub_gammaFilterOp {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) (γ : ℕ → ℤ → L2Q Q) (M : ℕ) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)),
      (spectralSqrtOp P D θ -
          (gammaFilterOp D γ M θ).comp (spectralSqrtOp P D θ)).hilbertSchmidtNorm ^ 2 =
        ∑' m : ℕ, if m < M then D.eigval m θ * ‖D.eigfun m θ - gammaFilterFT γ m θ‖ ^ 2 else
          D.eigval m θ :=
  (ae_summable_eigval D hP).mono fun _ hsum ↦
    sq_hilbertSchmidtNorm_spectralSqrtOp_sub_gammaFilterOp_of_summable D γ M hsum

private noncomputable def dT (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (γ : ℕ → ℤ → L2Q Q) (m : ℕ) (t l : ℤ) : Lp (L2Q Q) 2 μ :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (γ m l)).compLp (dynamicScoreLp P D m (t + l))
private theorem cdT (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P) (γ : ℕ → ℤ → L2Q Q)
    (m : ℕ) (t l : ℤ) : ∀ᵐ ω ∂μ, dT P D γ m t l ω = dynamicScore P D m (t + l) ω • γ m l :=
  (((ContinuousLinearMap.id ℂ ℂ).smulRight (γ m l)).coeFn_compLp _).mono fun _ h ↦ by
    rw [dT, h, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, dynamicScore_def]
private noncomputable def dM (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (γ : ℕ → ℤ → L2Q Q) (m : ℕ) (t : ℤ) : Lp (L2Q Q) 2 μ := ∑' l : ℤ, dT P D γ m t l
private noncomputable def dP (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (γ : ℕ → ℤ → L2Q Q) (M : ℕ) (t : ℤ) : Lp (L2Q Q) 2 μ := ∑ m ∈ Finset.range M, dM P D γ m t

/-- Filtered dynamic FPC process $\gamma_{M, t}^{(Y)} = \sum_{m=1}^M \sum_{l \in \mathbb{Z}}
Y_{m, t+l} \gamma_{m, l}$ in $L^2(\mu; L^2(\mathcal{Q}))$. -/
noncomputable def filteredFPCProcessLp (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (FPC : DynamicFPCRepresentation P D) (γ : ℕ → ℤ → L2Q Q) (M : ℕ) (t : ℤ) :
    Lp (L2Q Q) 2 μ :=
  ∑ m ∈ Finset.range M, ∑' l : ℤ, ((ContinuousLinearMap.id ℂ ℂ).smulRight (γ m l)).compLp
    ((FPC.memLp_score m (t + l)).toLp (FPC.score m (t + l)))
theorem filteredFPCProcessLp_def (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (FPC : DynamicFPCRepresentation P D) (γ : ℕ → ℤ → L2Q Q) (M : ℕ) (t : ℤ) :
    filteredFPCProcessLp P D FPC γ M t = ∑ m ∈ Finset.range M, ∑' l : ℤ,
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (γ m l)).compLp
        ((FPC.memLp_score m (t + l)).toLp (FPC.score m (t + l))) := by rfl
private theorem fEqD (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (FPC : DynamicFPCRepresentation P D) (γ : ℕ → ℤ → L2Q Q) (M : ℕ) (t : ℤ) :
    filteredFPCProcessLp P D FPC γ M t = dP P D γ M t := by
  simp only [filteredFPCProcessLp_def, dP, dM, dT, sLpEq]

/-- Filtered dynamic FPC process $\gamma_{M, t}^{(Y)} : \Omega \to L^2(\mathcal{Q})$. -/
noncomputable def filteredFPCProcess (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (FPC : DynamicFPCRepresentation P D) (γ : ℕ → ℤ → L2Q Q) (M : ℕ) (t : ℤ) : Ω → L2Q Q :=
  ⇑(filteredFPCProcessLp P D FPC γ M t)
theorem filteredFPCProcess_def (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (FPC : DynamicFPCRepresentation P D) (γ : ℕ → ℤ → L2Q Q) (M : ℕ) (t : ℤ) :
    filteredFPCProcess P D FPC γ M t = ⇑(filteredFPCProcessLp P D FPC γ M t) := by rfl
theorem memLp_filteredFPCProcess (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (FPC : DynamicFPCRepresentation P D) (γ : ℕ → ℤ → L2Q Q) (M : ℕ) (t : ℤ) :
    MemLp (filteredFPCProcess P D FPC γ M t) 2 μ := by
  rw [filteredFPCProcess_def P D FPC]; exact Lp.memLp (filteredFPCProcessLp P D FPC γ M t)

private theorem aeF {α : Type*} (s : Finset α) {p : α → Ω → Prop}
    (hp : ∀ x ∈ s, ∀ᵐ ω ∂μ, p x ω) : ∀ᵐ ω ∂μ, ∀ x ∈ s, p x ω :=
  (ae_ball_iff (Finset.countable_toSet s)).mpr hp

private theorem sdT {P : L2QProcess Q Ω μ} (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P) {γ : ℕ → ℤ → L2Q Q}
    (hγ : ∀ m, Summable fun l : ℤ ↦ ‖γ m l‖) (m : ℕ) (t : ℤ) :
    Summable fun l : ℤ ↦ dT P D γ m t l := by
  refine Summable.of_norm_bounded ((hγ m).mul_left (Real.sqrt (∫ θ in (-Real.pi)..Real.pi,
    D.eigval m θ))) fun l ↦ le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have hcov := iSc h0 hP D m m (t + l) (t + l)
  simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul] at hcov
  have hre : ∫ ω, ‖dynamicScore P D m (t + l) ω‖ ^ 2 ∂μ =
      ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ := Complex.ofReal_inj.mp <| by
    rw [oI ((memLp_dynamicScore P D m (t + l)).integrable_norm_pow two_ne_zero), iI,
      oI (continuous_eigval D hP m).integrableOn_Ioc, ← iI, ← hcov]
    congr 1; ext ω; rw [Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def]
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq, mul_pow, Real.sq_sqrt
    (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ D.eigval_nonneg m θ),
    ← hre, mul_comm _ (‖γ m l‖ ^ 2), ← integral_const_mul]
  exact le_of_eq (integral_congr_ae ((cdT P D γ m t l).mono fun _ h ↦ by
    dsimp only; rw [h, norm_smul, mul_pow, mul_comm]))

/-- Mean-square series convergence of $\gamma_{M, t}^{(Y)}$ in $L^2(\mu; L^2(\mathcal{Q}))$. -/
theorem hasSum_filteredFPCProcessLp {P : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary P) (hP : SummableAutocovKernel P)
    {D : SpectralDecomposition P} (FPC : DynamicFPCRepresentation P D)
    {γ : ℕ → ℤ → L2Q Q} (hγ : ∀ m, Summable fun l : ℤ ↦ ‖γ m l‖) (M : ℕ) (t : ℤ) :
    HasSum (fun l : ℤ ↦ ∑ m ∈ Finset.range M,
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (γ m l)).compLp
          ((FPC.memLp_score m (t + l)).toLp (FPC.score m (t + l))))
      (filteredFPCProcessLp P D FPC γ M t) := by
  simp_rw [sLpEq FPC, fEqD P D FPC]; exact hasSum_sum fun m _ ↦ (sdT h0 hP D hγ m t).hasSum

private theorem dPAe {P : L2QProcess Q Ω μ} {D : SpectralDecomposition P} {γ : ℕ → ℤ → L2Q Q}
    {M L : ℕ} (hsupp : ∀ m < M, ∀ l : ℤ, l ∉ lS L → γ m l = 0) (t : ℤ) :
    (⇑(dP P D γ M t)) =ᵐ[μ] fun ω ↦
      ∑ m ∈ Finset.range M, ∑ l ∈ lS L, dynamicScore P D m (t + l) ω • γ m l := by
  have hfin (m : ℕ) (hm : m ∈ Finset.range M) :
      dM P D γ m t = ∑ l ∈ lS L, dT P D γ m t l := tsum_eq_sum fun l hl ↦ by
    rw [dT, hsupp m (Finset.mem_range.mp hm) l hl]; ext1
    filter_upwards [((ContinuousLinearMap.id ℂ ℂ).smulRight (0 : L2Q Q)).coeFn_compLp
      (dynamicScoreLp P D m (t + l)), Lp.coeFn_zero (L2Q Q) 2 μ] with ω h1 h2
    rw [h1, h2, ContinuousLinearMap.smulRight_apply, smul_zero, Pi.zero_apply]
  have hae (m : ℕ) : (⇑(∑ l ∈ lS L, dT P D γ m t l)) =ᵐ[μ] fun ω ↦
      ∑ l ∈ lS L, dynamicScore P D m (t + l) ω • γ m l := by
    filter_upwards [Lp.coeFn_finsetSum (lS L) (fun l ↦ dT P D γ m t l),
      aeF (lS L) fun l _ ↦ cdT P D γ m t l] with ω h1 h2
    rw [h1, Finset.sum_apply]; exact Finset.sum_congr rfl h2
  filter_upwards [Lp.coeFn_finsetSum (Finset.range M) fun m ↦ ∑ l ∈ lS L, dT P D γ m t l,
    aeF (Finset.range M) fun m _ ↦ hae m] with ω hM hAll
  rw [show dP P D γ M t = ∑ m ∈ Finset.range M, ∑ l ∈ lS L, dT P D γ m t l from
    Finset.sum_congr rfl hfin, hM, Finset.sum_apply]; exact Finset.sum_congr rfl hAll

theorem filteredFPCProcess_eq_sum_of_finiteSupport {P : L2QProcess Q Ω μ}
    {D : SpectralDecomposition P} (FPC : DynamicFPCRepresentation P D)
    {γ : ℕ → ℤ → L2Q Q} {M L : ℕ}
    (hsupp : ∀ m < M, ∀ l : ℤ, l ∉ Finset.Icc (-(L : ℤ)) (L : ℤ) → γ m l = 0) (t : ℤ) :
    filteredFPCProcess P D FPC γ M t =ᵐ[μ] fun ω ↦
      ∑ m ∈ Finset.range M, ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        FPC.score m (t + l) ω • γ m l := by
  filter_upwards [dPAe (P := P) (D := D) (M := M) hsupp t,
    aeF (Finset.range M) fun m _ ↦ aeF (lS L) fun l _ ↦
      FPC.ae_score_eq_dynamicScore m (t + l)] with ω h1 h2
  rw [filteredFPCProcess_def, fEqD, h1]
  exact Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ by rw [h2 m hm l hl]

/-- Finite-lag filtered FPC process $\sum_{m=1}^M \sum_{l=-L}^L Y_{m, t+l} g_{m, l}$. -/
noncomputable def finiteFilteredFPCProcess (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (FPC : DynamicFPCRepresentation P D) (g : ℕ → ℤ → L2Q Q) (M L : ℕ) (t : ℤ) (ω : Ω) : L2Q Q :=
  ∑ m ∈ Finset.range M, ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), FPC.score m (t + l) ω • g m l
theorem finiteFilteredFPCProcess_def (P : L2QProcess Q Ω μ) (D : SpectralDecomposition P)
    (FPC : DynamicFPCRepresentation P D) (g : ℕ → ℤ → L2Q Q) (M L : ℕ) (t : ℤ) :
    finiteFilteredFPCProcess P D FPC g M L t = fun ω ↦ ∑ m ∈ Finset.range M,
      ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), FPC.score m (t + l) ω • g m l := by rfl
@[simp] theorem finiteFilteredFPCProcess_apply (P : L2QProcess Q Ω μ)
    (D : SpectralDecomposition P) (FPC : DynamicFPCRepresentation P D) (g : ℕ → ℤ → L2Q Q)
    (M L : ℕ) (t : ℤ) (ω : Ω) : finiteFilteredFPCProcess P D FPC g M L t ω =
      ∑ m ∈ Finset.range M, ∑ l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        FPC.score m (t + l) ω • g m l := by rfl

private theorem tsEI {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P)
    (hP : SummableAutocovKernel P) {γ : ℕ → ℤ → L2Q Q} (hγ : ∀ m, Summable fun l : ℤ ↦ ‖γ m l‖)
    (m : ℕ) {u : ℝ → L2Q Q} {Cu : ℝ} (hCu : 0 ≤ Cu) (hm : AEStronglyMeasurable u fμ)
    (hbd : ∀ θ, ‖u θ‖ ≤ Cu) :
    (∑' l : ℤ, ∫ θ, (D.eigval m θ : ℂ) * l2Inner (u θ) (eM l θ • γ m l) ∂fμ) =
      ∫ θ, (D.eigval m θ : ℂ) * l2Inner (u θ) (gammaFilterFT γ m θ) ∂fμ := by
  have := fm; let C : ℝ := 2 * Real.pi * (eB P * Cu)
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (mul_nonneg (eB0 P) hCu)
  rw [← integral_tsum (fun l ↦ by
    simp only [l2Inner_def]
    exact (Complex.continuous_ofReal.comp (continuous_eigval D hP m)).aestronglyMeasurable.mul
      (((ceM l).smul continuous_const).aestronglyMeasurable.inner hm)) (by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' l : ℤ, C * ‖γ m l‖))
      ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg hC0 (norm_nonneg _)) ((hγ m).mul_left C)]
    refine tsum_le_tsum fun l ↦ (lintegral_mono (g := fun _ ↦
        ENNReal.ofReal (eB P * (Cu * ‖γ m l‖))) fun θ ↦ ?_).trans_eq (by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
        show Real.pi - -Real.pi = 2 * Real.pi by ring,
        ← ENNReal.ofReal_mul (mul_nonneg (eB0 P) (mul_nonneg hCu (norm_nonneg _)))]
      congr 1; dsimp only [C]; ring)
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.eigval_nonneg m θ)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (eigval_le_tsum_autocovKernel D hP m θ)
      ((norm_l2Inner_le _ _).trans (by
        rw [nEM]; exact mul_le_mul_of_nonneg_right (hbd θ) (by simp)))
      (norm_nonneg _) (eB0 P)))]
  congr 1; ext θ; rw [gammaFilterFT_def]; simp_rw [l2Inner_def]
  change (∑' l : ℤ, (D.eigval m θ : ℂ) * ⟪eM l θ • γ m l, u θ⟫_ℂ) =
    (D.eigval m θ : ℂ) * ⟪∑' l : ℤ, eM l θ • γ m l, u θ⟫_ℂ
  have hsu (θ : ℝ) : Summable fun l : ℤ ↦ eM l θ • γ m l := summable_gammaFilterFT_term (hγ m) θ
  rw [tsIL (hsu θ) (u θ), tsum_mul_left]

private theorem iEFT {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P)
    (hP : SummableAutocovKernel P) {γ : ℕ → ℤ → L2Q Q} (hγ : ∀ m, Summable fun l : ℤ ↦ ‖γ m l‖)
    (m : ℕ) : Integrable (fun θ ↦
      (D.eigval m θ : ℂ) * l2Inner (D.eigfun m θ) (gammaFilterFT γ m θ)) fμ :=
  have := fm
  (integrable_const (eB P * ∑' l : ℤ, ‖γ m l‖)).mono' ((Complex.continuous_ofReal.comp
      (continuous_eigval D hP m)).aestronglyMeasurable.mul ((continuous_gammaFilterFT
      (hγ m)).aestronglyMeasurable.inner (mEf D m).aestronglyMeasurable))
    (Eventually.of_forall fun θ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.eigval_nonneg m θ)]
      exact mul_le_mul (eigval_le_tsum_autocovKernel D hP m θ) ((norm_l2Inner_le _ _).trans
        (by rw [D.norm_eigfun, one_mul]; exact nGFT (hγ m) θ)) (norm_nonneg _) (eB0 P))

private theorem iDM {P : L2QProcess Q Ω μ} (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P) {γ : ℕ → ℤ → L2Q Q}
    (hγ : ∀ m, Summable fun l : ℤ ↦ ‖γ m l‖) (m m' : ℕ) (t : ℤ) :
    ⟪dM P D γ m' t, dM P D γ m t⟫_ℂ = if m = m' then
      ∫ θ, (D.eigval m θ : ℂ) * l2Inner (gammaFilterFT γ m θ) (gammaFilterFT γ m θ) ∂fμ else 0 := by
  have him (l : ℤ) : ⟪dM P D γ m' t, dT P D γ m t l⟫_ℂ = if m = m' then
      ∫ θ, (D.eigval m θ : ℂ) * l2Inner (eM l θ • γ m l) (gammaFilterFT γ m θ) ∂fμ else 0 := by
    have hpair (l' : ℤ) : ⟪dT P D γ m' t l', dT P D γ m t l⟫_ℂ = if m = m' then
        ∫ θ, (D.eigval m θ : ℂ) * l2Inner (eM l θ • γ m l) (eM l' θ • γ m' l') ∂fμ else 0 := by
      have hω : ∫ ω, ⟪dT P D γ m' t l' ω, dT P D γ m t l ω⟫_ℂ ∂μ =
          (∫ ω, dynamicScore P D m (t + l) ω * star (dynamicScore P D m' (t + l') ω) ∂μ) *
            l2Inner (γ m l) (γ m' l') := by
        rw [← integral_mul_const]; refine integral_congr_ae ?_
        filter_upwards [cdT P D γ m t l, cdT P D γ m' t l'] with ω h1 h2
        rw [h1, h2, inner_smul_left, inner_smul_right, ← l2Inner_def, RCLike.star_def]; ring
      rw [L2.inner_def, hω, iSc h0 hP D m m' (t + l) (t + l')]; split_ifs with hmm
      · subst hmm; rw [iI, ← integral_mul_const]; congr 1; ext θ
        rw [l2Inner_smul_left, l2Inner_smul_right, seM, ← mul_assoc (eM l θ), eMA,
          show l + -l' = t + l - (t + l') by ring]; simp only [eM]; ring
      · rw [zero_mul]
    rw [dM, tsIL (sdT h0 hP D hγ m' t)]; split_ifs with hmm
    · subst hmm; rw [tsum_congr fun l' ↦ (hpair l').trans (ip rfl)]
      exact tsEI D hP hγ m (norm_nonneg _)
        ((ceM l).smul continuous_const).aestronglyMeasurable fun θ ↦ by rw [nEM]
    · rw [tsum_congr fun l' ↦ (hpair l').trans (ing hmm), tsum_zero]
  split_ifs with hmm
  · subst hmm; nth_rw 1 [dM]; rw [tsIL (sdT h0 hP D hγ m t)]
    rw [tsum_congr fun l ↦ (by
      rw [← inner_conj_symm, him l, ip rfl, ← integral_conj]; congr 1; ext θ
      rw [map_mul, Complex.conj_ofReal, ← RCLike.star_def, star_l2Inner] :
      ⟪dT P D γ m t l, dM P D γ m t⟫_ℂ =
        ∫ θ, (D.eigval m θ : ℂ) * l2Inner (gammaFilterFT γ m θ) (eM l θ • γ m l) ∂fμ)]
    exact tsEI D hP hγ m (tsum_nonneg fun _ ↦ norm_nonneg _)
      (continuous_gammaFilterFT (hγ m)).aestronglyMeasurable (nGFT (hγ m))
  · nth_rw 2 [dM]
    have hr := ((sdT h0 hP D hγ m t).hasSum.mapL (innerSL ℂ (dM P D γ m' t))).tsum_eq
    simp only [innerSL_apply_apply] at hr
    rw [← hr]; exact (tsum_congr fun l ↦ (him l).trans (ing hmm)).trans tsum_zero

private theorem iNSDT {P : L2QProcess Q Ω μ} (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P) {γ : ℕ → ℤ → L2Q Q}
    (hγ : ∀ m, Summable fun l : ℤ ↦ ‖γ m l‖) (M : ℕ) (t : ℤ) :
    ∫ ω, ‖P.X t ω - dP P D γ M t ω‖ ^ 2 ∂μ =
      (∑ m ∈ Finset.range M, ∫ θ in (-Real.pi)..Real.pi,
          D.eigval m θ * ‖D.eigfun m θ - gammaFilterFT γ m θ‖ ^ 2) +
        ∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi, D.eigval (k + M) θ := by
  have := fm; let XLp := (P.memLp_X t).toLp (P.X t); let YLp := dP P D γ M t
  have hX : ‖XLp‖ ^ 2 = (∑ m ∈ Finset.range M, ∫ θ, D.eigval m θ ∂fμ) +
      ∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi, D.eigval (k + M) θ := by
    have hs := hasSum_integral_eigval_sub_mean D hP t
    simp only [show P.mean = 0 from h0, sub_zero] at hs
    rw [MemLp.norm_toLp_sq (P.memLp_X t), ← hs.tsum_eq,
      ← (summable_integral_eigval D hP).sum_add_tsum_nat_add M]; simp_rw [iI]
  have hm (m : ℕ) : ⟪dM P D γ m t, XLp⟫_ℂ =
      ∫ θ, (D.eigval m θ : ℂ) * l2Inner (D.eigfun m θ) (gammaFilterFT γ m θ) ∂fμ := by
    rw [dM, tsIL (sdT h0 hP D hγ m t)]
    simp_rw [fun l ↦ (by
      have hω : ∫ ω, ⟪dT P D γ m t l ω, XLp ω⟫_ℂ ∂μ =
          ∫ ω, (∑ _i ∈ ({()} : Finset Unit), l2Inner (P.X t ω) (γ m l)) *
            star (dynamicScore P D m (t + l) ω) ∂μ := integral_congr_ae (by
          filter_upwards [cdT P D γ m t l, (P.memLp_X t).coeFn_toLp] with ω hs hx
          rw [hs, hx, inner_smul_left, RCLike.star_def, ← l2Inner_def, Finset.sum_singleton]; ring)
      rw [L2.inner_def, hω, iSMSS h0 hP D ({()} : Finset Unit) (fun _ ↦ t) (fun _ ↦ γ m l)
        m (t + l), iI]
      congr 1; ext θ; simp only [Finset.sum_singleton, l2Inner_smul_right, seM, neg_neg]
      rw [mul_assoc (D.eigval m θ : ℂ), ← mul_assoc (eM (-(t + l)) θ), eMA,
        show -(t + l) + t = -l by ring] :
      ⟪dT P D γ m t l, XLp⟫_ℂ =
        ∫ θ, (D.eigval m θ : ℂ) * l2Inner (D.eigfun m θ) (eM l θ • γ m l) ∂fμ)]
    exact tsEI D hP hγ m zero_le_one (mEf D m).aestronglyMeasurable fun θ ↦ (D.norm_eigfun m θ).le
  have hint_m (m : ℕ) :
      ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ * ‖D.eigfun m θ - gammaFilterFT γ m θ‖ ^ 2 =
        (∫ θ, D.eigval m θ ∂fμ) - 2 * (∫ θ, D.eigval m θ *
          (l2Inner (D.eigfun m θ) (gammaFilterFT γ m θ)).re ∂fμ) +
          (∫ θ, D.eigval m θ * ‖gammaFilterFT γ m θ‖ ^ 2 ∂fμ) := by
    have hi1 : Integrable (fun θ ↦ D.eigval m θ) fμ := (continuous_eigval D hP m).integrableOn_Ioc
    have hi2 := (Complex.reCLM.integrable_comp (iEFT D hP hγ m)).const_mul 2
    simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at hi2
    have hi12 : Integrable (fun θ ↦ D.eigval m θ -
        2 * (D.eigval m θ * (l2Inner (D.eigfun m θ) (gammaFilterFT γ m θ)).re)) fμ := hi1.sub hi2
    have hi3 : Integrable (fun θ ↦ D.eigval m θ * ‖gammaFilterFT γ m θ‖ ^ 2) fμ :=
      ((continuous_eigval D hP m).mul
        ((continuous_gammaFilterFT (hγ m)).norm.pow 2)).integrableOn_Ioc
    rw [iI]; simp_rw [show ∀ θ, D.eigval m θ * ‖D.eigfun m θ - gammaFilterFT γ m θ‖ ^ 2 =
        (D.eigval m θ - 2 * (D.eigval m θ * (l2Inner (D.eigfun m θ) (gammaFilterFT γ m θ)).re)) +
          D.eigval m θ * ‖gammaFilterFT γ m θ‖ ^ 2 from fun θ ↦ by
      have hns := norm_sub_sq (𝕜 := ℂ) (D.eigfun m θ) (gammaFilterFT γ m θ)
      rw [D.norm_eigfun, one_pow, RCLike.re_to_complex, show (⟪D.eigfun m θ,
        gammaFilterFT γ m θ⟫_ℂ).re = (l2Inner (D.eigfun m θ) (gammaFilterFT γ m θ)).re by
          rw [l2Inner_def, ← inner_conj_symm, Complex.conj_re]] at hns; rw [hns]; ring]
    rw [integral_add hi12 hi3, integral_sub hi1 hi2, integral_const_mul]
  rw [iLp (P.memLp_X t) YLp,
    show ‖XLp - YLp‖ ^ 2 = ‖XLp‖ ^ 2 - 2 * (⟪YLp, XLp⟫_ℂ).re + ‖YLp‖ ^ 2 by
      simpa only [RCLike.re_to_complex, ← inner_conj_symm YLp XLp, Complex.conj_re] using
        norm_sub_sq (𝕜 := ℂ) XLp YLp, hX,
    show (⟪YLp, XLp⟫_ℂ).re = ∑ m ∈ Finset.range M,
        ∫ θ, D.eigval m θ * (l2Inner (D.eigfun m θ) (gammaFilterFT γ m θ)).re ∂fμ by
      rw [show YLp = ∑ m ∈ Finset.range M, dM P D γ m t from rfl, sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hm m, rI (iEFT D hP hγ m)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ Complex.re_ofReal_mul _ _),
    show ‖YLp‖ ^ 2 = ∑ m ∈ Finset.range M, ∫ θ, D.eigval m θ * ‖gammaFilterFT γ m θ‖ ^ 2 ∂fμ by
      have hY : ⟪YLp, YLp⟫_ℂ = ∑ m ∈ Finset.range M, ⟪dM P D γ m t, dM P D γ m t⟫_ℂ := by
        rw [show YLp = ∑ m ∈ Finset.range M, dM P D γ m t from rfl, sum_inner]
        refine Finset.sum_congr rfl fun m' hm' ↦ ?_; rw [inner_sum]
        exact Finset.sum_eq_single m' (fun m _ hmm ↦ by rw [iDM h0 hP D hγ, ing hmm])
          fun hn ↦ (hn hm').elim
      rw [show ‖YLp‖ ^ 2 = (⟪YLp, YLp⟫_ℂ).re by
        simp [← Complex.ofReal_pow, inner_self_eq_norm_sq_to_K], hY, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hisq : Integrable (fun θ ↦ (D.eigval m θ : ℂ) *
          l2Inner (gammaFilterFT γ m θ) (gammaFilterFT γ m θ)) fμ :=
        ((Complex.continuous_ofReal.comp (continuous_eigval D hP m)).mul
          ((continuous_gammaFilterFT (hγ m)).inner
            (continuous_gammaFilterFT (hγ m)))).integrableOn_Ioc
      rw [iDM h0 hP D hγ m m t, ip rfl, rI hisq]; congr 1; ext θ
      rw [l2Inner_self, Complex.re_ofReal_mul, ← Complex.ofReal_pow, Complex.ofReal_re]]
  simp_rw [hint_m, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring

private theorem iNSD {P : L2QProcess Q Ω μ} (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P) {γ : ℕ → ℤ → L2Q Q}
    (hγ : ∀ m, Summable fun l : ℤ ↦ ‖γ m l‖) (M : ℕ) (t : ℤ) :
    ∫ ω, ‖P.X t ω - dP P D γ M t ω‖ ^ 2 ∂μ =
      ∫ θ in (-Real.pi)..Real.pi, (spectralSqrtOp P D θ -
        (gammaFilterOp D γ M θ).comp (spectralSqrtOp P D θ)).hilbertSchmidtNorm ^ 2 := by
  have := fm
  let f (m : ℕ) (θ : ℝ) : ℝ :=
    if m < M then D.eigval m θ * ‖D.eigfun m θ - gammaFilterFT γ m θ‖ ^ 2 else D.eigval m θ
  have hf_nn (m : ℕ) (θ : ℝ) : 0 ≤ f m θ := by
    have := D.eigval_nonneg m θ; dsimp only [f]; split_ifs <;> positivity
  have hf_int (m : ℕ) : Integrable (f m) fμ := by
    by_cases hm : m < M
    · simp only [f, ip hm]
      refine (integrable_const (eB P * (1 + ∑' l : ℤ, ‖γ m l‖) ^ 2)).mono'
        ((continuous_eigval D hP m).aestronglyMeasurable.mul (((mEf D m).aestronglyMeasurable.sub
          (continuous_gammaFilterFT (hγ m)).aestronglyMeasurable).norm.pow 2))
        (Eventually.of_forall fun θ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (D.eigval_nonneg m θ) (sq_nonneg _))]
      exact mul_le_mul (eigval_le_tsum_autocovKernel D hP m θ) (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (add_le_add (D.norm_eigfun m θ).le (nGFT (hγ m) θ))) 2)
        (sq_nonneg _) (eB0 P)
    · rw [show f m = D.eigval m from funext fun θ ↦ ing hm]
      exact (continuous_eigval D hP m).integrableOn_Ioc
  have hf_sum : Summable fun m ↦ ∫ θ, f m θ ∂fμ :=
    (summable_nat_add_iff M).mp (((summable_nat_add_iff M).mpr
      (summable_integral_eigval D hP)).congr fun k ↦ by
        rw [iI]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ (ing (by omega)).symm))
  rw [iNSDT h0 hP D hγ M t, show
      (∑ m ∈ Finset.range M, ∫ θ in (-Real.pi)..Real.pi,
        D.eigval m θ * ‖D.eigfun m θ - gammaFilterFT γ m θ‖ ^ 2) +
      ∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi, D.eigval (k + M) θ = ∑' m : ℕ, ∫ θ, f m θ ∂fμ
    by rw [← hf_sum.sum_add_tsum_nat_add M]; congr 1 <;> [refine Finset.sum_congr rfl
        fun m hm ↦ ?_; refine tsum_congr fun k ↦ ?_] <;> rw [iI] <;>
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        first | exact (ip (Finset.mem_range.mp hm)).symm | exact (ing (by omega)).symm),
    ← integral_tsum (fun m ↦ (hf_int m).aestronglyMeasurable) (by
      simp_rw [fun m ↦ (by
        simp_rw [← ofReal_norm, fun θ ↦ Real.norm_of_nonneg (hf_nn m θ)]
        exact (ofReal_integral_eq_lintegral_ofReal (hf_int m)
          (Eventually.of_forall (hf_nn m))).symm :
        ∫⁻ θ, ‖f m θ‖ₑ ∂fμ = ENNReal.ofReal (∫ θ, f m θ ∂fμ)),
        ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ integral_nonneg (hf_nn m)) hf_sum]
      exact ENNReal.ofReal_ne_top), iI]
  exact integral_congr_ae
    ((ae_sq_hilbertSchmidtNorm_spectralSqrtOp_sub_gammaFilterOp D hP γ M).mono fun _ h ↦ h.symm)

private noncomputable def fTr (g : ℕ → ℤ → L2Q Q) (L m : ℕ) (l : ℤ) : L2Q Q :=
  if l ∈ lS L then g m l else 0
private theorem sfTr (g : ℕ → ℤ → L2Q Q) (L m : ℕ) : Summable fun l : ℤ ↦ ‖fTr g L m l‖ :=
  summable_of_ne_finset_zero (s := lS L) fun l hl ↦ by rw [fTr, ing hl, norm_zero]
private theorem iNSFT {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P) (g : ℕ → ℤ → L2Q Q)
    (M L : ℕ) (t : ℤ) :
    ∫ ω, ‖P.X t ω - ∑ m ∈ Finset.range M, ∑ l ∈ lS L,
      dynamicScore P D m (t + l) ω • g m l‖ ^ 2 ∂μ =
      ∫ ω, ‖P.X t ω - dP P D (fTr g L) M t ω‖ ^ 2 ∂μ :=
  integral_congr_ae ((dPAe (P := P) (D := D) (M := M) (γ := fTr g L)
    (fun m _ l hl ↦ ing hl) t).mono fun ω hω ↦ by
      dsimp only at hω ⊢; rw [hω]; exact congrArg (fun z ↦ ‖P.X t ω - z‖ ^ 2)
        (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l hl ↦ by simp only [fTr, ip hl]))

/-- **Lemma 4**: under Assumption 1 and for any linear filter sequence
$\gamma_{m, l} \in L^2(\mathcal{Q})$ with $\sum_{l \in \mathbb{Z}} \|\gamma_{m, l}\| < \infty$
and any `DynamicFPCRepresentation P D`,
$\mathbb{E}\|X_t - \gamma_{M, t}^{(Y)}\|_{L^2(\mathcal{Q})}^2 = \int_{-\pi}^{\pi}
\|\sqrt{F^X(\theta)} - \Gamma_M(\theta)\sqrt{F^X(\theta)}\|_{\mathcal{S}}^2 \, d\theta$. -/
theorem integral_norm_sq_sub_filteredFPCProcess {P : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary P) (hP : SummableAutocovKernel P)
    {D : SpectralDecomposition P} (FPC : DynamicFPCRepresentation P D)
    {γ : ℕ → ℤ → L2Q Q} (hγ : ∀ m, Summable fun l : ℤ ↦ ‖γ m l‖) (M : ℕ) (t : ℤ) :
    ∫ ω, ‖P.X t ω - filteredFPCProcess P D FPC γ M t ω‖ ^ 2 ∂μ =
      ∫ θ in (-Real.pi)..Real.pi, (spectralSqrtOp P D θ -
        (gammaFilterOp D γ M θ).comp (spectralSqrtOp P D θ)).hilbertSchmidtNorm ^ 2 := by
  rw [filteredFPCProcess_def P D FPC, fEqD P D FPC]; exact iNSD h0 hP D hγ M t

/-- Finite-lag form of **Lemma 4**: mean-square approximation error of the
truncated filtered FPC process $\sum_{m=1}^M \sum_{l=-L}^L Y_{m, t+l} g_{m, l}$. -/
theorem integral_norm_sq_sub_finiteFilteredFPCProcess {P : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary P) (hP : SummableAutocovKernel P)
    {D : SpectralDecomposition P} (FPC : DynamicFPCRepresentation P D)
    (g : ℕ → ℤ → L2Q Q) (M L : ℕ) (t : ℤ) :
    ∫ ω, ‖P.X t ω - finiteFilteredFPCProcess P D FPC g M L t ω‖ ^ 2 ∂μ =
      ∫ θ in (-Real.pi)..Real.pi,
        (spectralSqrtOp P D θ -
          (gammaFilterOp D (fun m l ↦ if l ∈ Finset.Icc (-(L : ℤ)) (L : ℤ) then g m l else 0)
            M θ).comp (spectralSqrtOp P D θ)).hilbertSchmidtNorm ^ 2 := by
  change _ = ∫ θ in (-Real.pi)..Real.pi, (spectralSqrtOp P D θ -
    (gammaFilterOp D (fTr g L) M θ).comp (spectralSqrtOp P D θ)).hilbertSchmidtNorm ^ 2
  rw [← integral_norm_sq_sub_filteredFPCProcess h0 hP FPC (sfTr g L) M t,
    filteredFPCProcess_def, fEqD, ← iNSFT D g M L t]
  refine integral_congr_ae ((aeF (Finset.range M) fun m _ ↦ aeF (lS L) fun l _ ↦
    FPC.ae_score_eq_dynamicScore m (t + l)).mono fun ω hω ↦ ?_)
  dsimp only at hω ⊢; rw [finiteFilteredFPCProcess_apply]
  exact congrArg (fun z ↦ ‖P.X t ω - z‖ ^ 2) (Finset.sum_congr rfl fun m hm ↦
    Finset.sum_congr rfl fun l hl ↦ by rw [hω m hm l hl])

end SpectralSqrtAndLemma4

/-! ### Section 3: General Existence of `DynamicFPCRepresentation` -/
section DynamicFPCExistence
variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem tInvDS {P : L2QProcess Q Ω μ} (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (D : SpectralDecomposition P) (t : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      ∫ ω, ‖P.X t ω - ∑ m ∈ Finset.range M, ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        dynamicScore P D m (t + h) ω • freqEigenCoeffs D m h‖ ^ 2 ∂μ < ε := by
  have hsum : HasSum (fun k : ℕ ↦ ∫ θ in (-Real.pi)..Real.pi, D.eigval k θ)
      (∫ ω, ‖P.X t ω‖ ^ 2 ∂μ) := by
    simpa only [show P.mean = 0 from h0, sub_zero] using hasSum_integral_eigval_sub_mean D hP t
  have htail : Tendsto (fun M : ℕ ↦ ∑' k : ℕ, ∫ θ in (-Real.pi)..Real.pi,
      D.eigval (k + M) θ) atTop (nhds 0) := by
    have hsub := (tendsto_const_nhds (x := ∫ ω, ‖P.X t ω‖ ^ 2 ∂μ)).sub hsum.tendsto_sum_nat
    rw [sub_self] at hsub; exact hsub.congr fun M ↦ by
      have hsp := hsum.summable.sum_add_tsum_nat_add M; rw [hsum.tsum_eq] at hsp; linarith
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (htail.eventually_lt_const (half_pos hε))
  refine ⟨M₀, fun M hM ↦ ?_⟩; let C₁ : ℝ := max (eB P) 1
  have hC₁ : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp ((eventually_all_finset (Finset.range M)).mpr fun m _ ↦
    (tTE D m).eventually_lt_const (by positivity : 0 < ε / (4 * ((M : ℝ) + 1) * C₁)))
  refine ⟨L₀, fun L hL ↦ ?_⟩
  rw [iNSFT D _ M L t, iNSDT h0 hP D (sfTr (freqEigenCoeffs D) L) M t]
  have hterm (m : ℕ) (hm : m ∈ Finset.range M) : ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ *
      ‖D.eigfun m θ - gammaFilterFT (fTr (freqEigenCoeffs D) L) m θ‖ ^ 2 <
        C₁ * (ε / (4 * ((M : ℝ) + 1) * C₁)) := by
    have hγ : gammaFilterFT (fTr (freqEigenCoeffs D) L) m =
        tP (freqEigenCoeffs D m) L := funext fun θ ↦ by
      rw [gammaFilterFT_of_finiteSupport (fun l hl ↦ ing hl)]
      exact Finset.sum_congr rfl fun l hl ↦ by simp only [fTr, ip hl, eM]
    have := fm; simp_rw [hγ, iI]
    refine ((integral_mono_of_nonneg (Eventually.of_forall fun θ ↦ mul_nonneg
      (D.eigval_nonneg m θ) (sq_nonneg _)) ((((mEf D m).sub
        (mTP _ L)).integrable_norm_pow two_ne_zero).const_mul C₁)
        (Eventually.of_forall fun θ ↦ mul_le_mul_of_nonneg_right
          ((eigval_le_tsum_autocovKernel D hP m θ).trans (le_max_left _ _))
          (sq_nonneg _))).trans_eq (integral_const_mul _ _)).trans_lt ?_
    refine mul_lt_mul_of_pos_left ?_ hC₁
    simpa only [Pi.sub_apply, norm_sub_rev (D.eigfun m _)] using hL₀ L hL m hm
  have hsum1 : ∑ m ∈ Finset.range M, ∫ θ in (-Real.pi)..Real.pi, D.eigval m θ *
      ‖D.eigfun m θ - gammaFilterFT (fTr (freqEigenCoeffs D) L) m θ‖ ^ 2 < ε / 2 := by
    have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rcases Nat.eq_zero_or_pos M with rfl | hMp
    · simpa using half_pos hε
    · refine (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hMp⟩ hterm).trans_le ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, show (M : ℝ) *
        (C₁ * (ε / (4 * ((M : ℝ) + 1) * C₁))) = ((M : ℝ) / ((M : ℝ) + 1)) * (ε / 4) by
          field_simp [hC₁.ne', hMpos.ne']]
      have : (M : ℝ) / ((M : ℝ) + 1) ≤ 1 := (div_le_one hMpos).mpr (by linarith)
      nlinarith
  linarith [hsum1, hM₀ M hM]

/-- Canonical `DynamicFPCRepresentation` (Eq. (2.6), Eq. (C.4)) built from the
mean-square limit `dynamicScore` of the truncated dynamic FPC scores. -/
noncomputable def canonicalDynamicFPCRepresentation {P : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary P) (hP : SummableAutocovKernel P)
    (D : SpectralDecomposition P) : DynamicFPCRepresentation P D where
  score := dynamicScore P D
  memLp_score := memLp_dynamicScore P D
  tendsto_score := tendsto_integral_norm_sq_partialFPCScore_sub_dynamicScore h0 hP D
  uncorrelated_score {m m'} hmm' t s := by
    rw [iSc h0 hP D m m' t s]; exact ing hmm'
  tendsto_inversion := tInvDS h0 hP D

@[simp] theorem canonicalDynamicFPCRepresentation_score {P : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary P) (hP : SummableAutocovKernel P)
    (D : SpectralDecomposition P) :
    (canonicalDynamicFPCRepresentation h0 hP D).score = dynamicScore P D := by rfl

/-- General existence of a `DynamicFPCRepresentation` (Eq. (2.6), Eq. (C.4)) for
every mean-zero weakly stationary process satisfying Assumption 1 and every measurable
`SpectralDecomposition`. -/
theorem nonempty_dynamicFPCRepresentation {P : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary P) (hP : SummableAutocovKernel P)
    (D : SpectralDecomposition P) : Nonempty (DynamicFPCRepresentation P D) :=
  ⟨canonicalDynamicFPCRepresentation h0 hP D⟩

end DynamicFPCExistence
end Papers.arxiv_2601_00284
