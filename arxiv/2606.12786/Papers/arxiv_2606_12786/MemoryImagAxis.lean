module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhou, Jiamin He, "Well-posedness and
   Stability of Thermoelastic Suspension Bridges with Cattaneo Heat Conduction: The Role of
   Viscoelastic Memory", arXiv:2606.12786, https://arxiv.org/abs/2606.12786. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.ApproxPointSpectrum
public import Papers.arxiv_2606_12786.MemoryWellPosedness

import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Imaginary-Axis Resolvent Inclusion for the Viscoelastic Bridge Operator $\mathcal{A}_2$

This module formalizes Section 3.2, Step 1 of `arXiv:2606.12786`, proving that the entire
imaginary axis lies in the resolvent set of the viscoelastic ($\delta = 1$) thermoelastic
suspension bridge operator $\mathcal{A}_2$ on $\mathcal{H}_2$ (valid for every admissible memory
kernel `mk : MemoryKernel p`, without assuming $0 < b_0$):

1. **Repaired spectral approximation lemma on $i\mathbb{R}$ (`spectralApprox_imag_axis`,
   `spectralApprox_imag_axis_contraction`)**: for any uniformly bounded complex-linear
   $C_0$-semigroup (`HasGrowthBound 0 M`) on a complex Banach space, and in particular any
   complex-linear $C_0$-contraction semigroup, $i\omega \in \sigma(A)$ if and only if
   $i\omega \in \sigma_{\mathrm{ap}}(A)$.
2. **Weyl-sequence component vanishing (Lemmas 3.7–3.12)**:
   for any unit-norm sequence $U_n \in \mathcal{D}(\mathcal{A}_2)$ satisfying
   $(i\omega I - \mathcal{A}_2) U_n \to 0$ in $\mathcal{H}_2$ ($\omega \neq 0$), proves
   sequentially that $v_n, q_n, \int_0^\infty g'(s)\|\eta_{nx}(s)\|^2\,\mathrm{d}s,
   \|\eta_n\|^2 \to 0$, $\theta_{nx}, \theta_n \to 0$, $u_n, u_{nx} \to 0$,
   $\varphi_n, \Phi_n \to 0$, $\varphi_{nx} + \psi_n \to 0$, and $\psi_{nx}, \Psi_{nx}, \Psi_n
   \to 0$.
3. **Imaginary-axis resolvent inclusion (`imag_mem_resolventSet_memoryOp`)**: combines
   `zero_mem_resolventSet_memoryOp` with the Weyl-sequence contradiction to establish
   $i\mathbb{R} \subset \rho(\mathcal{A}_2)$.

## Main declarations

- `spectralApprox_imag_axis`, `spectralApprox_imag_axis_contraction`
- `tendsto_norm_v_zero`, `tendsto_norm_q_zero`, `tendsto_integral_neg_g'_eta_zero`,
  `tendsto_integral_g'_eta_zero`, `tendsto_norm_eta_sq_zero`, `tendsto_norm_eta_zero`,
  `tendsto_integral_g_eta_zero`
- `tendsto_norm_theta_deriv_zero`, `tendsto_norm_theta_zero`
- `tendsto_norm_u_val_zero`, `tendsto_norm_u_deriv_zero`
- `tendsto_norm_varphi_val_zero`, `tendsto_norm_Phi_zero`
- `tendsto_norm_varphi_deriv_add_psi_zero`
- `tendsto_norm_psi_deriv_and_Psi_deriv_zero`, `tendsto_norm_psi_deriv_zero`,
  `tendsto_norm_Psi_deriv_zero`, `tendsto_norm_Psi_zero`
- `imag_mem_resolventSet_memoryOp`

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`):
  - `Lemma 3.6` (L1237–1246, repaired): `spectralApprox_imag_axis`,
    `spectralApprox_imag_axis_contraction`.
  - `Lemma 3.7` (L1270–1292): `tendsto_norm_v_zero`, `tendsto_norm_q_zero`,
    `tendsto_integral_neg_g'_eta_zero`, `tendsto_integral_g'_eta_zero`,
    `tendsto_norm_eta_sq_zero`, `tendsto_norm_eta_zero`, `tendsto_integral_g_eta_zero`.
  - `Lemma 3.8` (L1293–1305): `tendsto_norm_theta_deriv_zero`, `tendsto_norm_theta_zero`.
  - `Lemma 3.9` (L1306–1327): `tendsto_norm_u_val_zero`, `tendsto_norm_u_deriv_zero`.
  - `Lemma 3.10` (L1328–1348): `tendsto_norm_varphi_val_zero`, `tendsto_norm_Phi_zero`.
  - `Lemma 3.11` (L1349–1365): `tendsto_norm_varphi_deriv_add_psi_zero`.
  - `Lemma 3.12` (L1366–1409): `tendsto_norm_psi_deriv_and_Psi_deriv_zero`,
    `tendsto_norm_psi_deriv_zero`, `tendsto_norm_Psi_deriv_zero`, `tendsto_norm_Psi_zero`.
  - Step 1 conclusion (L1410): `imag_mem_resolventSet_memoryOp`.

## Formalization notes

* `Lemma 3.6` (L1237–1246) asserts
  $\sigma(\mathcal{A}) \cap i\mathbb{R} = \sigma_{\mathrm{ap}}(\mathcal{A}) \cap i\mathbb{R}$ for
  an arbitrary $C_0$-semigroup on a reflexive Banach space without assuming uniform boundedness,
  which is false in general (witnessed by the unilateral right-shift semigroup on
  $\ell^2(\mathbb{N}, \mathbb{C})$ in `LinearPMap.rightShiftSemigroup` and
  `ErrataCounterexamples.lean`). `spectralApprox_imag_axis` states and proves the sharp repaired
  result under `S.HasGrowthBound 0 M`, which holds with $M = 1$ for `memorySemigroup p mk`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace NNReal Topology

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad MemorylessPhaseSpace H1ZeroSpace MemoryPhaseSpace

/-! ### 1. Repaired Spectral Approximation Lemma -/

section SpectralApprox

/-- **Repaired spectral approximation lemma on the imaginary axis**: if `S` is a uniformly
bounded complex-linear $C_0$-semigroup
(`S.HasGrowthBound 0 M`) on a complex Banach space `X`, then $i\omega$ belongs to the spectrum
of its complex generator if and only if $i\omega$ belongs to its approximate point spectrum.
The source omits uniform boundedness, which is necessary (counterexample via the right-shift
semigroup on $\ell^2(\mathbb{N}, \mathbb{C})$ in `ErrataCounterexamples.lean`). -/
theorem spectralApprox_imag_axis {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) {M : ℝ} (hb : S.HasGrowthBound 0 M) (ω : ℝ) :
    (ω : ℂ) * Complex.I ∈ (S.complexGenerator hS).spectrum ↔
      (ω : ℂ) * Complex.I ∈ (S.complexGenerator hS).approxPointSpectrum :=
  S.imag_mem_spectrum_iff_mem_approxPointSpectrum hS hb ω

/-- Corollary of `spectralApprox_imag_axis` for any complex-linear $C_0$-contraction semigroup
(`HasGrowthBound 0 1`), applied directly to `memorySemigroup p mk`. -/
theorem spectralApprox_imag_axis_contraction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (S : TauCeti.Semigroups.ContractionSemigroup X)
    (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) (ω : ℝ) :
    (ω : ℂ) * Complex.I ∈ (S.toStronglyContinuousSemigroup.complexGenerator hS).spectrum ↔
      (ω : ℂ) * Complex.I ∈
        (S.toStronglyContinuousSemigroup.complexGenerator hS).approxPointSpectrum :=
  spectralApprox_imag_axis S.toStronglyContinuousSemigroup hS S.hasGrowthBound ω

end SpectralApprox

/-! ### 2. Private Convergence, IBP, and Residual Helpers -/

section Helpers

private lemma imag_tendsto_zero_of_le_mul {a b : ℕ → ℝ} (C : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hle : ∀ n, a n ≤ C * b n) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) :=
  squeeze_zero ha hle (by simpa only [mul_zero] using hb.const_mul C)

private lemma imag_tendsto_zero_of_sq {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsq : Tendsto (fun n ↦ a n ^ 2) atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr fun n ↦ Real.sqrt_sq (ha n)

private lemma imag_tendsto_inner_zero_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : ℕ → E} {C : ℝ}
    (hx : Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0)) (hy : ∀ n, ‖y n‖ ≤ C) :
    Tendsto (fun n ↦ ⟪x n, y n⟫_ℂ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine imag_tendsto_zero_of_le_mul C (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hx
  calc ‖⟪x n, y n⟫_ℂ‖ ≤ ‖x n‖ * ‖y n‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖x n‖ * C := mul_le_mul_of_nonneg_left (hy n) (norm_nonneg _)
    _ = C * ‖x n‖ := mul_comm _ _

private lemma imag_tendsto_inner_zero_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : ℕ → E} {C : ℝ}
    (hx : ∀ n, ‖x n‖ ≤ C) (hy : Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⟪x n, y n⟫_ℂ) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine imag_tendsto_zero_of_le_mul C (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hy
  calc ‖⟪x n, y n⟫_ℂ‖ ≤ ‖x n‖ * ‖y n‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ C * ‖y n‖ := mul_le_mul_of_nonneg_right (hx n) (norm_nonneg _)

private lemma imag_tendsto_norm_zero_of_complex_mul_inner_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {c : ℝ} (hc : 0 < c) {x : ℕ → E}
    (h : Tendsto (fun n ↦ (c : ℂ) * ⟪x n, x n⟫_ℂ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖x n‖) atTop (𝓝 0) := by
  have hre : Tendsto (fun n ↦ c * ‖x n‖ ^ 2) atTop (𝓝 0) := by
    have h1 := (Complex.continuous_re.tendsto 0).comp h
    simp only [Complex.zero_re] at h1
    refine h1.congr fun n ↦ ?_
    change ((c : ℂ) * ⟪x n, x n⟫_ℂ).re = c * ‖x n‖ ^ 2
    rw [Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hsq : Tendsto (fun n ↦ ‖x n‖ ^ 2) atTop (𝓝 0) := by
    have h2 := hre.const_mul c⁻¹
    simp only [mul_zero] at h2
    refine h2.congr fun n ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  exact imag_tendsto_zero_of_sq (fun _ ↦ norm_nonneg _) hsq

private lemma imag_ibp_zeroGrad_zeroMean {L : ℝ} (u : H1ZeroGrad L) (v : H1ZeroMeanGrad L) :
    ⟪u.deriv, v.val⟫_ℂ = -⟪u.val, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroGrad.deriv_def, ← H1ZeroGrad.val_def, ← H1ZeroMeanGrad.val_def,
    ← H1ZeroMeanGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_left u.toW12.2 v.toW12.1

private lemma imag_ibp_w12_zeroGrad {L : ℝ} (u : H1Interval L) (v : H1ZeroGrad L) :
    ⟪W12Complex.deriv u, v.val⟫_ℂ = -⟪W12Complex.value u, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroGrad.val_def, ← H1ZeroGrad.deriv_def] using
    W12Complex.inner_deriv_value_eq_neg_of_mem_w12ZeroSubmodule_right u v.toW12.2

private lemma imag_ibp_zeroMean_zeroGrad {L : ℝ} (u : H1ZeroMeanGrad L) (v : H1ZeroGrad L) :
    ⟪u.deriv, v.val⟫_ℂ = -⟪u.val, v.deriv⟫_ℂ := by
  simpa only [← H1ZeroMeanGrad.deriv_def, ← H1ZeroMeanGrad.val_def] using
    imag_ibp_w12_zeroGrad u.toW12.1 v

private lemma imag_re_inner_smul_I_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ω : ℝ) (x : E) : (⟪((ω : ℂ) * Complex.I) • x, x⟫_ℂ).re = 0 := by
  have him : (⟪x, x⟫_ℂ).im = 0 := by
    rw [← RCLike.im_eq_complex_im]
    exact inner_self_im x
  rw [inner_smul_left, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, him]
  ring

private lemma imag_residual_re_inner_eq {p : BridgeParameters} {mk : MemoryKernel p} (ω : ℝ)
    (U : (memoryOp p mk).domain) :
    (⟪((ω : ℂ) * Complex.I) • (U : MemoryPhaseSpace p mk) - memoryOp p mk U,
        (U : MemoryPhaseSpace p mk)⟫_ℂ).re =
      p.γ * ‖((U : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 +
      p.σ * ‖(U : MemoryPhaseSpace p mk).q‖ ^ 2 +
      (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2 := by
  rw [inner_sub_left, Complex.sub_re, imag_re_inner_smul_I_self, zero_sub,
    re_inner_memoryOp p mk U]
  ring

private lemma imag_integral_neg_g'_nonneg {p : BridgeParameters} {mk : MemoryKernel p}
    (U : (memoryOp p mk).domain) :
    0 ≤ ∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U : MemoryPhaseSpace p mk).η s‖ ^ 2 :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs ↦
    mul_nonneg (neg_nonneg.mpr (mk.hg.deriv_nonpos hs)) (sq_nonneg _)

private lemma imag_tendsto_re_residual_zero {p : BridgeParameters} {mk : MemoryKernel p} {ω : ℝ}
    {U : ℕ → (memoryOp p mk).domain}
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (⟪((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n), (U n : MemoryPhaseSpace p mk)⟫_ℂ).re) atTop (𝓝 0) := by
  have hfn : Tendsto (fun n ↦ ‖((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp htend
  have h1 : Tendsto (fun n ↦ ⟪((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n), (U n : MemoryPhaseSpace p mk)⟫_ℂ) atTop (𝓝 0) :=
    imag_tendsto_inner_zero_left hfn (fun n ↦ (hnorm n).le)
  have h2 := (Complex.continuous_re.tendsto 0).comp h1
  simp only [Complex.zero_re] at h2
  refine h2.congr fun _ ↦ rfl

private lemma imag_tendsto_res_comp {p : BridgeParameters} {mk : MemoryKernel p} {ω : ℝ}
    {U : ℕ → (memoryOp p mk).domain} (f : MemoryPhaseSpace p mk → ℝ) (C : ℝ)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_le : ∀ x, f x ≤ C * ‖x‖)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ f (((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n))) atTop (𝓝 0) :=
  imag_tendsto_zero_of_le_mul C (fun _ ↦ hf_nn _) (fun _ ↦ hf_le _)
    (tendsto_zero_iff_norm_tendsto_zero.mp htend)

end Helpers

/-! ### 3. Weyl-Sequence Lemmas (Lemma 3.7–Lemma 3.12) -/

section WeylLemmas

variable {p : BridgeParameters} {mk : MemoryKernel p} {ω : ℝ}
  {U : ℕ → (memoryOp p mk).domain}

/-- `Lemma 3.7`, `eq. (173)`: $\|v_n\|_{L^2} \to 0$. -/
theorem tendsto_norm_v_zero
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖((U n : MemoryPhaseSpace p mk).v : L2Interval p.L)‖) atTop (𝓝 0) := by
  have hre := imag_tendsto_re_residual_zero hnorm htend
  refine imag_tendsto_zero_of_sq (fun _ ↦ norm_nonneg _)
    (imag_tendsto_zero_of_le_mul p.γ⁻¹ (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hre)
  have heq := imag_residual_re_inner_eq ω (U n)
  have hnn1 : 0 ≤ p.σ * ‖(U n : MemoryPhaseSpace p mk).q‖ ^ 2 :=
    mul_nonneg p.hσ.le (sq_nonneg _)
  have hnn2 : 0 ≤ (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ),
      (-mk.g' s) * ‖(U n : MemoryPhaseSpace p mk).η s‖ ^ 2 :=
    mul_nonneg (by norm_num) (imag_integral_neg_g'_nonneg (U n))
  rw [le_inv_mul_iff₀ p.hγ]
  linarith

/-- `Lemma 3.7`, `eq. (174)`: $\|q_n\|_{L^2} \to 0$. -/
theorem tendsto_norm_q_zero
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).q‖) atTop (𝓝 0) := by
  have hre := imag_tendsto_re_residual_zero hnorm htend
  refine imag_tendsto_zero_of_sq (fun _ ↦ norm_nonneg _)
    (imag_tendsto_zero_of_le_mul p.σ⁻¹ (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hre)
  have heq := imag_residual_re_inner_eq ω (U n)
  have hnn1 : 0 ≤ p.γ * ‖((U n : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 :=
    mul_nonneg p.hγ.le (sq_nonneg _)
  have hnn2 : 0 ≤ (1 / 2 : ℝ) * ∫ s in Ioi (0 : ℝ),
      (-mk.g' s) * ‖(U n : MemoryPhaseSpace p mk).η s‖ ^ 2 :=
    mul_nonneg (by norm_num) (imag_integral_neg_g'_nonneg (U n))
  rw [le_inv_mul_iff₀ p.hσ]
  linarith

/-- `Lemma 3.7`, `eq. (175)` (nonnegative sign):
$\int_0^\infty (-g'(s))\|\eta_{nx}(s)\|^2\,\mathrm{d}s \to 0$. -/
theorem tendsto_integral_neg_g'_eta_zero
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ s in Ioi (0 : ℝ), (-mk.g' s) * ‖(U n : MemoryPhaseSpace p mk).η s‖ ^ 2)
      atTop (𝓝 0) := by
  have hre := imag_tendsto_re_residual_zero hnorm htend
  refine imag_tendsto_zero_of_le_mul 2
    (fun n ↦ imag_integral_neg_g'_nonneg (U n)) (fun n ↦ ?_) hre
  have heq := imag_residual_re_inner_eq ω (U n)
  have hnn1 : 0 ≤ p.γ * ‖((U n : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 :=
    mul_nonneg p.hγ.le (sq_nonneg _)
  have hnn2 : 0 ≤ p.σ * ‖(U n : MemoryPhaseSpace p mk).q‖ ^ 2 :=
    mul_nonneg p.hσ.le (sq_nonneg _)
  linarith

/-- `Lemma 3.7`, `eq. (175)`:
$\int_0^\infty g'(s)\|\eta_{nx}(s)\|^2\,\mathrm{d}s \to 0$. -/
theorem tendsto_integral_g'_eta_zero
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ s in Ioi (0 : ℝ), mk.g' s * ‖(U n : MemoryPhaseSpace p mk).η s‖ ^ 2)
      atTop (𝓝 0) := by
  have hneg := (tendsto_integral_neg_g'_eta_zero hnorm htend).neg
  simp only [neg_zero] at hneg
  refine hneg.congr fun n ↦ ?_
  rw [← integral_neg]
  congr 1; ext s; ring

/-- `Lemma 3.7`, `eq. (176)` in norm-squared form:
$\|\eta_n\|_{L_g^2(\mathbb{R}^+; H_0^1)}^2 \to 0$. -/
theorem tendsto_norm_eta_sq_zero
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).η‖ ^ 2) atTop (𝓝 0) := by
  have hre := imag_tendsto_re_residual_zero hnorm htend
  refine imag_tendsto_zero_of_le_mul (2 / mk.κ₁) (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hre
  have hle := re_inner_memoryOp_le p mk (U n)
  have hres : (⟪((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) - memoryOp p mk (U n),
      (U n : MemoryPhaseSpace p mk)⟫_ℂ).re =
      -(⟪memoryOp p mk (U n), (U n : MemoryPhaseSpace p mk)⟫_ℂ).re := by
    rw [inner_sub_left, Complex.sub_re, imag_re_inner_smul_I_self, zero_sub]
  have hnn1 : 0 ≤ p.γ * ‖((U n : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 :=
    mul_nonneg p.hγ.le (sq_nonneg _)
  have hnn2 : 0 ≤ p.σ * ‖(U n : MemoryPhaseSpace p mk).q‖ ^ 2 :=
    mul_nonneg p.hσ.le (sq_nonneg _)
  have hbound : (mk.κ₁ / 2) * ‖(U n : MemoryPhaseSpace p mk).η‖ ^ 2 ≤
      (⟪((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) - memoryOp p mk (U n),
        (U n : MemoryPhaseSpace p mk)⟫_ℂ).re := by linarith
  have hmul := mul_le_mul_of_nonneg_left hbound
    (by positivity [mk.hg.decayRate_pos] : 0 ≤ 2 / mk.κ₁)
  have hcancel : (2 / mk.κ₁) * ((mk.κ₁ / 2) * ‖(U n : MemoryPhaseSpace p mk).η‖ ^ 2) =
      ‖(U n : MemoryPhaseSpace p mk).η‖ ^ 2 := by
    field_simp [mk.hg.decayRate_pos.ne']
  linarith

/-- `Lemma 3.7`: $\|\eta_n\|_{L_g^2(\mathbb{R}^+; H_0^1)} \to 0$. -/
theorem tendsto_norm_eta_zero
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).η‖) atTop (𝓝 0) :=
  imag_tendsto_zero_of_sq (fun _ ↦ norm_nonneg _) (tendsto_norm_eta_sq_zero hnorm htend)

/-- `Lemma 3.7`, `eq. (176)` in integral form:
$\int_0^\infty g(s)\|\eta_{nx}(s)\|^2\,\mathrm{d}s \to 0$. -/
theorem tendsto_integral_g_eta_zero
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ s in Ioi (0 : ℝ), mk.g s * ‖(U n : MemoryPhaseSpace p mk).η s‖ ^ 2)
      atTop (𝓝 0) :=
  (tendsto_norm_eta_sq_zero hnorm htend).congr fun n ↦
    norm_sq_eq_integral_pastHistorySpace mk.hg.aestronglyMeasurable_Ioi mk.hg.ae_nonneg_Ioi
      (U n : MemoryPhaseSpace p mk).η

/-- `Lemma 3.8`, `eq. (177)`: $\|\theta_{nx}\|_{L^2} \to 0$. -/
theorem tendsto_norm_theta_deriv_zero
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(memDomθH1 (U n)).deriv‖) atTop (𝓝 0) := by
  let F : ℕ → MemoryPhaseSpace p mk := fun n ↦
    ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) - memoryOp p mk (U n)
  have hq := tendsto_norm_q_zero hnorm htend
  have hFq := imag_tendsto_res_comp (fun x ↦ ‖x.q‖) (Real.sqrt p.τ)⁻¹
    (fun _ ↦ norm_nonneg _) MemoryPhaseSpace.norm_q_le htend
  have hsum : Tendsto (fun n ↦ p.τ * ‖(F n).q‖ +
      ‖(ω : ℂ) * Complex.I * (p.τ : ℂ) + (p.σ : ℂ)‖ * ‖(U n : MemoryPhaseSpace p mk).q‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hFq.const_mul p.τ).add
      (hq.const_mul ‖(ω : ℂ) * Complex.I * (p.τ : ℂ) + (p.σ : ℂ)‖)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
  have hsys := ((memory_resolvent_imag_eq_iff p mk ω (U n) (F n)).mp rfl).2.2.2.2.2.2.2.1
  have hθx : (memDomθH1 (U n)).deriv =
      (p.τ : ℂ) • (F n).q -
        ((ω : ℂ) * Complex.I * (p.τ : ℂ) + (p.σ : ℂ)) • (U n : MemoryPhaseSpace p mk).q := by
    rw [← hsys, add_smul]
    abel
  rw [hθx]
  calc ‖(p.τ : ℂ) • (F n).q -
          ((ω : ℂ) * Complex.I * (p.τ : ℂ) + (p.σ : ℂ)) • (U n : MemoryPhaseSpace p mk).q‖
      ≤ ‖(p.τ : ℂ) • (F n).q‖ +
          ‖((ω : ℂ) * Complex.I * (p.τ : ℂ) + (p.σ : ℂ)) • (U n : MemoryPhaseSpace p mk).q‖ :=
        norm_sub_le _ _
    _ = p.τ * ‖(F n).q‖ +
          ‖(ω : ℂ) * Complex.I * (p.τ : ℂ) + (p.σ : ℂ)‖ * ‖(U n : MemoryPhaseSpace p mk).q‖ := by
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg p.hτ.le]

/-- Corollary of `Lemma 3.8` via Poincaré's inequality:
$\|\theta_n\|_{L^2} \to 0$. -/
theorem tendsto_norm_theta_zero
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).θ‖) atTop (𝓝 0) := by
  have : Fact (0 < p.L) := ⟨p.hL⟩
  refine imag_tendsto_zero_of_le_mul p.L (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_norm_theta_deriv_zero hnorm htend)
  rw [← memDomθH1_val (U n)]
  simpa only [H1ZeroGrad.norm_eq_norm_deriv] using H1ZeroGrad.norm_val_le (memDomθH1 (U n))

/-- First step of `Lemma 3.9`: $\|u_n\|_{L^2} \to 0$. -/
theorem tendsto_norm_u_val_zero (hω : ω ≠ 0)
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).u.val‖) atTop (𝓝 0) := by
  let F : ℕ → MemoryPhaseSpace p mk := fun n ↦
    ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) - memoryOp p mk (U n)
  have hv := tendsto_norm_v_zero hnorm htend
  have hFu := imag_tendsto_res_comp (fun x ↦ ‖x.u.val‖) (p.L * (Real.sqrt p.α)⁻¹)
    (fun _ ↦ norm_nonneg _) MemoryPhaseSpace.norm_u_val_le htend
  have hsum : Tendsto (fun n ↦ ‖(F n).u.val‖ +
      ‖((U n : MemoryPhaseSpace p mk).v : L2Interval p.L)‖) atTop (𝓝 0) := by
    simpa only [add_zero] using hFu.add hv
  have hmul : Tendsto (fun n ↦ |ω| * ‖(U n : MemoryPhaseSpace p mk).u.val‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)) (fun n ↦ ?_) hsum
    have hsys := ((memory_resolvent_imag_eq_iff p mk ω (U n) (F n)).mp rfl).1
    have hval := congrArg H1ZeroMeanGrad.val hsys
    rw [H1ZeroMeanGrad.val_sub, H1ZeroMeanGrad.val_smul, memDomVH1_val] at hval
    have heq : ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk).u.val =
        (F n).u.val + ((U n : MemoryPhaseSpace p mk).v : L2Interval p.L) := by
      rw [← hval]; abel
    have hnorm_eq : |ω| * ‖(U n : MemoryPhaseSpace p mk).u.val‖ =
        ‖((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk).u.val‖ := by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [hnorm_eq, heq]
    exact norm_add_le _ _
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  refine imag_tendsto_zero_of_le_mul |ω|⁻¹ (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmul
  rw [le_inv_mul_iff₀ hω_pos]

/-- `Lemma 3.9`, `eq. (178)`: $\|u_{nx}\|_{L^2} \to 0$. -/
theorem tendsto_norm_u_deriv_zero (hω : ω ≠ 0)
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).u.deriv‖) atTop (𝓝 0) := by
  let F : ℕ → MemoryPhaseSpace p mk := fun n ↦
    ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) - memoryOp p mk (U n)
  have hu_bd : ∀ n, ‖(U n : MemoryPhaseSpace p mk).u.val‖ ≤ p.L * (Real.sqrt p.α)⁻¹ := fun n ↦ by
    simpa only [hnorm n, mul_one] using
      MemoryPhaseSpace.norm_u_val_le (U n : MemoryPhaseSpace p mk)
  have hφu_bd : ∀ n, ‖(U n : MemoryPhaseSpace p mk).φ.val - (U n : MemoryPhaseSpace p mk).u.val‖ ≤
      (Real.sqrt p.β)⁻¹ := fun n ↦ by
    simpa only [hnorm n, mul_one] using
      MemoryPhaseSpace.norm_φ_sub_u_le (U n : MemoryPhaseSpace p mk)
  have hv := tendsto_norm_v_zero hnorm htend
  have hu := tendsto_norm_u_val_zero hω hnorm htend
  have hFv := imag_tendsto_res_comp (fun x ↦ ‖(x.v : L2Interval p.L)‖) (Real.sqrt p.ρ)⁻¹
    (fun _ ↦ norm_nonneg _) MemoryPhaseSpace.norm_v_le htend
  have hip_Fv := imag_tendsto_inner_zero_left hFv hu_bd
  have hip_v := imag_tendsto_inner_zero_left hv hu_bd
  have hip_φu := imag_tendsto_inner_zero_right hφu_bd hu
  refine imag_tendsto_norm_zero_of_complex_mul_inner_self p.hα ?_
  have hrhs : Tendsto (fun n ↦
      (p.ρ : ℂ) * ⟪((F n).v : L2Interval p.L), (U n : MemoryPhaseSpace p mk).u.val⟫_ℂ -
      starRingEnd ℂ ((ω : ℂ) * Complex.I * (p.ρ : ℂ)) *
        ⟪((U n : MemoryPhaseSpace p mk).v : L2Interval p.L),
          (U n : MemoryPhaseSpace p mk).u.val⟫_ℂ +
      (p.β : ℂ) * ⟪(U n : MemoryPhaseSpace p mk).φ.val - (U n : MemoryPhaseSpace p mk).u.val,
        (U n : MemoryPhaseSpace p mk).u.val⟫_ℂ -
      (p.γ : ℂ) * ⟪((U n : MemoryPhaseSpace p mk).v : L2Interval p.L),
        (U n : MemoryPhaseSpace p mk).u.val⟫_ℂ) atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero, add_zero] using
      (((hip_Fv.const_mul (p.ρ : ℂ)).sub
        (hip_v.const_mul (starRingEnd ℂ ((ω : ℂ) * Complex.I * (p.ρ : ℂ))))).add
        (hip_φu.const_mul (p.β : ℂ))).sub (hip_v.const_mul (p.γ : ℂ))
  refine hrhs.congr fun n ↦ ?_
  have hsys := ((memory_resolvent_imag_eq_iff p mk ω (U n) (F n)).mp rfl).2.1
  have hip := congrArg (fun z : L2Interval p.L ↦
    ⟪z, (U n : MemoryPhaseSpace p mk).u.val⟫_ℂ) hsys
  simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hip
  rw [imag_ibp_zeroGrad_zeroMean (memDomUxH1 (U n)), memDomUxH1_val] at hip
  rw [inner_sub_left]
  linear_combination -hip

/-- First step of `Lemma 3.10`: $\|\varphi_n\|_{L^2} \to 0$. -/
theorem tendsto_norm_varphi_val_zero (hω : ω ≠ 0)
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).φ.val‖) atTop (𝓝 0) := by
  let F : ℕ → MemoryPhaseSpace p mk := fun n ↦
    ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) - memoryOp p mk (U n)
  let Cφd : ℝ := Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / mk.bTilde)
  have hφd_bd : ∀ n, ‖(U n : MemoryPhaseSpace p mk).φ.deriv‖ ≤ Cφd := fun n ↦ by
    simpa only [hnorm n, mul_one] using
      MemoryPhaseSpace.norm_φ_deriv_le (U n : MemoryPhaseSpace p mk)
  have hφv_bd : ∀ n, ‖(U n : MemoryPhaseSpace p mk).φ.val‖ ≤ p.L * Cφd := fun n ↦ by
    simpa only [hnorm n, mul_one] using
      MemoryPhaseSpace.norm_φ_val_le (U n : MemoryPhaseSpace p mk)
  have hv := tendsto_norm_v_zero hnorm htend
  have hu := tendsto_norm_u_val_zero hω hnorm htend
  have hux := tendsto_norm_u_deriv_zero hω hnorm htend
  have hFv := imag_tendsto_res_comp (fun x ↦ ‖(x.v : L2Interval p.L)‖) (Real.sqrt p.ρ)⁻¹
    (fun _ ↦ norm_nonneg _) MemoryPhaseSpace.norm_v_le htend
  have hip_Fv := imag_tendsto_inner_zero_left hFv hφv_bd
  have hip_v := imag_tendsto_inner_zero_left hv hφv_bd
  have hip_u := imag_tendsto_inner_zero_left hu hφv_bd
  have hip_ux := imag_tendsto_inner_zero_left hux hφd_bd
  refine imag_tendsto_norm_zero_of_complex_mul_inner_self p.hβ ?_
  have hrhs : Tendsto (fun n ↦
      starRingEnd ℂ ((ω : ℂ) * Complex.I * (p.ρ : ℂ)) *
        ⟪((U n : MemoryPhaseSpace p mk).v : L2Interval p.L),
          (U n : MemoryPhaseSpace p mk).φ.val⟫_ℂ +
      (p.γ : ℂ) * ⟪((U n : MemoryPhaseSpace p mk).v : L2Interval p.L),
        (U n : MemoryPhaseSpace p mk).φ.val⟫_ℂ +
      (p.β : ℂ) * ⟪(U n : MemoryPhaseSpace p mk).u.val, (U n : MemoryPhaseSpace p mk).φ.val⟫_ℂ +
      (p.α : ℂ) * ⟪(U n : MemoryPhaseSpace p mk).u.deriv,
        (U n : MemoryPhaseSpace p mk).φ.deriv⟫_ℂ -
      (p.ρ : ℂ) * ⟪((F n).v : L2Interval p.L), (U n : MemoryPhaseSpace p mk).φ.val⟫_ℂ)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, sub_zero] using
      ((((hip_v.const_mul (starRingEnd ℂ ((ω : ℂ) * Complex.I * (p.ρ : ℂ)))).add
        (hip_v.const_mul (p.γ : ℂ))).add
        (hip_u.const_mul (p.β : ℂ))).add
        (hip_ux.const_mul (p.α : ℂ))).sub (hip_Fv.const_mul (p.ρ : ℂ))
  refine hrhs.congr fun n ↦ ?_
  have hsys := ((memory_resolvent_imag_eq_iff p mk ω (U n) (F n)).mp rfl).2.1
  have hip := congrArg (fun z : L2Interval p.L ↦
    ⟪z, (U n : MemoryPhaseSpace p mk).φ.val⟫_ℂ) hsys
  simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hip
  rw [imag_ibp_zeroGrad_zeroMean (memDomUxH1 (U n)), memDomUxH1_val] at hip
  linear_combination hip

/-- `Lemma 3.10`, `eq. (179)`: $\|\Phi_n\|_{L^2} \to 0$. -/
theorem tendsto_norm_Phi_zero (hω : ω ≠ 0)
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖((U n : MemoryPhaseSpace p mk).Φ : L2Interval p.L)‖) atTop (𝓝 0) := by
  let F : ℕ → MemoryPhaseSpace p mk := fun n ↦
    ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) - memoryOp p mk (U n)
  have hφ := tendsto_norm_varphi_val_zero hω hnorm htend
  have hFφ := imag_tendsto_res_comp (fun x ↦ ‖x.φ.val‖)
    (p.L * Real.sqrt (2 / p.κ + 2 * p.L ^ 2 / mk.bTilde))
    (fun _ ↦ norm_nonneg _) MemoryPhaseSpace.norm_φ_val_le htend
  have hsum : Tendsto (fun n ↦ |ω| * ‖(U n : MemoryPhaseSpace p mk).φ.val‖ + ‖(F n).φ.val‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hφ.const_mul |ω|).add hFφ
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
  have hsys := ((memory_resolvent_imag_eq_iff p mk ω (U n) (F n)).mp rfl).2.2.1
  have hval := congrArg H1ZeroMeanGrad.val hsys
  rw [H1ZeroMeanGrad.val_sub, H1ZeroMeanGrad.val_smul, memDomΦH1_val] at hval
  have heq : ((U n : MemoryPhaseSpace p mk).Φ : L2Interval p.L) =
      ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk).φ.val - (F n).φ.val := by
    rw [← hval]; abel
  rw [heq]
  calc ‖((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk).φ.val - (F n).φ.val‖
      ≤ ‖((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk).φ.val‖ + ‖(F n).φ.val‖ :=
        norm_sub_le _ _
    _ = |ω| * ‖(U n : MemoryPhaseSpace p mk).φ.val‖ + ‖(F n).φ.val‖ := by
        rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

/-- `Lemma 3.11`, `eq. (181)`:
$\|\varphi_{nx} + \psi_n\|_{L^2} \to 0$. -/
theorem tendsto_norm_varphi_deriv_add_psi_zero (hω : ω ≠ 0)
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦
      ‖(U n : MemoryPhaseSpace p mk).φ.deriv + (U n : MemoryPhaseSpace p mk).ψ.val‖)
      atTop (𝓝 0) := by
  let F : ℕ → MemoryPhaseSpace p mk := fun n ↦
    ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) - memoryOp p mk (U n)
  let w : ℕ → H1ZeroGrad p.L := fun n ↦ memDomφxH1 (U n) + (U n : MemoryPhaseSpace p mk).ψ
  have hΦ := tendsto_norm_Phi_zero hω hnorm htend
  have hφ := tendsto_norm_varphi_val_zero hω hnorm htend
  have hu := tendsto_norm_u_val_zero hω hnorm htend
  have hθx := tendsto_norm_theta_deriv_zero hnorm htend
  have hFΦ := imag_tendsto_res_comp (fun x ↦ ‖(x.Φ : L2Interval p.L)‖) (Real.sqrt p.ρ₁)⁻¹
    (fun _ ↦ norm_nonneg _) MemoryPhaseSpace.norm_Φ_le htend
  have hκw : Tendsto (fun n ↦ p.κ * ‖(w n).deriv‖) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦
        |ω| * p.ρ₁ * ‖((U n : MemoryPhaseSpace p mk).Φ : L2Interval p.L)‖ +
        p.β * (‖(U n : MemoryPhaseSpace p mk).φ.val‖ + ‖(U n : MemoryPhaseSpace p mk).u.val‖) +
        |p.m| * ‖(memDomθH1 (U n)).deriv‖ + p.ρ₁ * ‖((F n).Φ : L2Interval p.L)‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (((hΦ.const_mul (|ω| * p.ρ₁)).add ((hφ.add hu).const_mul p.β)).add
          (hθx.const_mul |p.m|)).add (hFΦ.const_mul p.ρ₁)
    refine squeeze_zero (fun _ ↦ mul_nonneg p.hκ.le (norm_nonneg _)) (fun n ↦ ?_) hsum
    have hsys := ((memory_resolvent_imag_eq_iff p mk ω (U n) (F n)).mp rfl).2.2.2.1
    have hder : (p.κ : ℂ) • (w n).deriv =
        ((ω : ℂ) * Complex.I * (p.ρ₁ : ℂ)) • ((U n : MemoryPhaseSpace p mk).Φ : L2Interval p.L) +
        (p.β : ℂ) • ((U n : MemoryPhaseSpace p mk).φ.val - (U n : MemoryPhaseSpace p mk).u.val) +
        (p.m : ℂ) • (memDomθH1 (U n)).deriv - (p.ρ₁ : ℂ) • ((F n).Φ : L2Interval p.L) := by
      dsimp only [w]
      rw [H1ZeroGrad.deriv_add, ← hsys]; abel
    have hnorm_l : p.κ * ‖(w n).deriv‖ = ‖(p.κ : ℂ) • (w n).deriv‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg p.hκ.le]
    rw [hnorm_l, hder]
    have h1 := norm_sub_le
      (((ω : ℂ) * Complex.I * (p.ρ₁ : ℂ)) • ((U n : MemoryPhaseSpace p mk).Φ : L2Interval p.L) +
        (p.β : ℂ) • ((U n : MemoryPhaseSpace p mk).φ.val - (U n : MemoryPhaseSpace p mk).u.val) +
        (p.m : ℂ) • (memDomθH1 (U n)).deriv) ((p.ρ₁ : ℂ) • ((F n).Φ : L2Interval p.L))
    have h2 := norm_add_le
      (((ω : ℂ) * Complex.I * (p.ρ₁ : ℂ)) • ((U n : MemoryPhaseSpace p mk).Φ : L2Interval p.L) +
        (p.β : ℂ) • ((U n : MemoryPhaseSpace p mk).φ.val - (U n : MemoryPhaseSpace p mk).u.val))
      ((p.m : ℂ) • (memDomθH1 (U n)).deriv)
    have h3 := norm_add_le
      (((ω : ℂ) * Complex.I * (p.ρ₁ : ℂ)) • ((U n : MemoryPhaseSpace p mk).Φ : L2Interval p.L))
      ((p.β : ℂ) • ((U n : MemoryPhaseSpace p mk).φ.val - (U n : MemoryPhaseSpace p mk).u.val))
    have h4 : ‖(U n : MemoryPhaseSpace p mk).φ.val - (U n : MemoryPhaseSpace p mk).u.val‖ ≤
        ‖(U n : MemoryPhaseSpace p mk).φ.val‖ + ‖(U n : MemoryPhaseSpace p mk).u.val‖ :=
      norm_sub_le _ _
    simp only [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_of_nonneg p.hρ₁.le, Real.norm_of_nonneg p.hβ.le, Real.norm_eq_abs] at h1 h2 h3
    nlinarith [p.hβ]
  have hw_der : Tendsto (fun n ↦ ‖(w n).deriv‖) atTop (𝓝 0) :=
    imag_tendsto_zero_of_le_mul p.κ⁻¹ (fun _ ↦ norm_nonneg _)
      (fun _ ↦ by rw [le_inv_mul_iff₀ p.hκ]) hκw
  have : Fact (0 < p.L) := ⟨p.hL⟩
  refine imag_tendsto_zero_of_le_mul p.L (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hw_der
  have hw_val : (w n).val =
      (U n : MemoryPhaseSpace p mk).φ.deriv + (U n : MemoryPhaseSpace p mk).ψ.val := by
    dsimp only [w]
    rw [H1ZeroGrad.val_add, memDomφxH1_val]
  rw [← hw_val]
  simpa only [H1ZeroGrad.norm_eq_norm_deriv] using H1ZeroGrad.norm_val_le (w n)

/-- `Lemma 3.12`, `eq. (182)` and `eq. (183)`:
$\|\psi_{nx}\|_{L^2} \to 0$ and $\|\Psi_{nx}\|_{L^2} \to 0$. -/
theorem tendsto_norm_psi_deriv_and_Psi_deriv_zero (hω : ω ≠ 0)
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).ψ.deriv‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(memDomΨH1 (U n)).deriv‖) atTop (𝓝 0) := by
  let F : ℕ → MemoryPhaseSpace p mk := fun n ↦
    ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) - memoryOp p mk (U n)
  have hψd_bd : ∀ n, ‖(U n : MemoryPhaseSpace p mk).ψ.deriv‖ ≤ (Real.sqrt mk.bTilde)⁻¹ :=
    fun n ↦ by
      simpa only [hnorm n, mul_one] using
        MemoryPhaseSpace.norm_ψ_deriv_le (U n : MemoryPhaseSpace p mk)
  have hψv_bd : ∀ n, ‖(U n : MemoryPhaseSpace p mk).ψ.val‖ ≤ p.L * (Real.sqrt mk.bTilde)⁻¹ :=
    fun n ↦ by
      simpa only [hnorm n, mul_one] using
        MemoryPhaseSpace.norm_ψ_val_le (U n : MemoryPhaseSpace p mk)
  -- Step 1 (`eq. (185)`): inner product of eq. (7) with `ψ_n` yields `⟪Ψ_n, ψ_n⟫ → 0`.
  have hθ := tendsto_norm_theta_zero hnorm htend
  have hq := tendsto_norm_q_zero hnorm htend
  have hΦ := tendsto_norm_Phi_zero hω hnorm htend
  have hFθ := imag_tendsto_res_comp (fun x ↦ ‖x.θ‖) (Real.sqrt p.ρ₃)⁻¹
    (fun _ ↦ norm_nonneg _) MemoryPhaseSpace.norm_θ_le htend
  have hip_mΨψ : Tendsto (fun n ↦
      (p.m : ℂ) * ⟪(U n : MemoryPhaseSpace p mk).Ψ, (U n : MemoryPhaseSpace p mk).ψ.val⟫_ℂ)
      atTop (𝓝 0) := by
    have hip_Fθ := imag_tendsto_inner_zero_left hFθ hψv_bd
    have hip_θ := imag_tendsto_inner_zero_left hθ hψv_bd
    have hip_q := imag_tendsto_inner_zero_left hq hψd_bd
    have hip_Φ := imag_tendsto_inner_zero_left hΦ hψd_bd
    have hrhs : Tendsto (fun n ↦
        (p.ρ₃ : ℂ) * ⟪(F n).θ, (U n : MemoryPhaseSpace p mk).ψ.val⟫_ℂ -
        starRingEnd ℂ ((ω : ℂ) * Complex.I * (p.ρ₃ : ℂ)) *
          ⟪(U n : MemoryPhaseSpace p mk).θ, (U n : MemoryPhaseSpace p mk).ψ.val⟫_ℂ +
        ⟪(U n : MemoryPhaseSpace p mk).q, (U n : MemoryPhaseSpace p mk).ψ.deriv⟫_ℂ +
        (p.m : ℂ) * ⟪((U n : MemoryPhaseSpace p mk).Φ : L2Interval p.L),
          (U n : MemoryPhaseSpace p mk).ψ.deriv⟫_ℂ) atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero, add_zero] using
        (((hip_Fθ.const_mul (p.ρ₃ : ℂ)).sub
          (hip_θ.const_mul (starRingEnd ℂ ((ω : ℂ) * Complex.I * (p.ρ₃ : ℂ))))).add
          hip_q).add (hip_Φ.const_mul (p.m : ℂ))
    refine hrhs.congr fun n ↦ ?_
    have hsys7 := ((memory_resolvent_imag_eq_iff p mk ω (U n) (F n)).mp rfl).2.2.2.2.2.2.1
    have hip := congrArg (fun z : L2Interval p.L ↦
      ⟪z, (U n : MemoryPhaseSpace p mk).ψ.val⟫_ℂ) hsys7
    simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal] at hip
    rw [imag_ibp_w12_zeroGrad (memDomQW12 (U n)), memDomQW12_value,
      imag_ibp_zeroMean_zeroGrad (memDomΦH1 (U n)), memDomΦH1_val] at hip
    linear_combination -hip
  have hip_Ψψ : Tendsto (fun n ↦
      ⟪(U n : MemoryPhaseSpace p mk).Ψ, (U n : MemoryPhaseSpace p mk).ψ.val⟫_ℂ) atTop (𝓝 0) := by
    have hmC : (p.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.hm
    have hmul := hip_mΨψ.const_mul (p.m : ℂ)⁻¹
    simp only [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ hmC, one_mul]
  -- Step 2 (`L1375–1378`): inner product of eq. (6) with `ψ_n` yields `‖ψ_{nx}‖ → 0`.
  have hη := tendsto_norm_eta_zero hnorm htend
  have hIη : Tendsto (fun n ↦
      ‖(pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi
        (U n : MemoryPhaseSpace p mk).η).deriv‖) atTop (𝓝 0) := by
    refine imag_tendsto_zero_of_le_mul (Real.sqrt mk.b₀) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hη
    rw [← H1ZeroSpace.norm_eq_norm_deriv]
    simpa only [MemoryKernel.b₀_def] using
      norm_pastHistoryIntegralCLM_apply_le mk.hg.integrableOn mk.hg.ae_nonneg_Ioi
        (U n : MemoryPhaseSpace p mk).η
  have hφψ := tendsto_norm_varphi_deriv_add_psi_zero hω hnorm htend
  have hFΨ := imag_tendsto_res_comp (fun x ↦ ‖x.Ψ‖) (Real.sqrt p.ρ₂)⁻¹
    (fun _ ↦ norm_nonneg _) MemoryPhaseSpace.norm_Ψ_le htend
  have hψx : Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).ψ.deriv‖) atTop (𝓝 0) := by
    have hip_FΨ := imag_tendsto_inner_zero_left hFΨ hψv_bd
    have hip_φψ := imag_tendsto_inner_zero_left hφψ hψv_bd
    have hip_θ := imag_tendsto_inner_zero_left hθ hψv_bd
    have hip_Iη := imag_tendsto_inner_zero_left hIη hψd_bd
    refine imag_tendsto_norm_zero_of_complex_mul_inner_self mk.bTilde_pos ?_
    have hrhs : Tendsto (fun n ↦
        (p.ρ₂ : ℂ) * ⟪(F n).Ψ, (U n : MemoryPhaseSpace p mk).ψ.val⟫_ℂ -
        starRingEnd ℂ ((ω : ℂ) * Complex.I * (p.ρ₂ : ℂ)) *
          ⟪(U n : MemoryPhaseSpace p mk).Ψ, (U n : MemoryPhaseSpace p mk).ψ.val⟫_ℂ -
        (p.κ : ℂ) * ⟪(U n : MemoryPhaseSpace p mk).φ.deriv + (U n : MemoryPhaseSpace p mk).ψ.val,
          (U n : MemoryPhaseSpace p mk).ψ.val⟫_ℂ +
        (p.m : ℂ) * ⟪(U n : MemoryPhaseSpace p mk).θ, (U n : MemoryPhaseSpace p mk).ψ.val⟫_ℂ -
        ⟪(pastHistoryIntegralCLM mk.hg.integrableOn mk.hg.ae_nonneg_Ioi
          (U n : MemoryPhaseSpace p mk).η).deriv, (U n : MemoryPhaseSpace p mk).ψ.deriv⟫_ℂ)
        atTop (𝓝 0) := by
      simpa only [mul_zero, sub_zero, add_zero] using
        ((((hip_FΨ.const_mul (p.ρ₂ : ℂ)).sub
          (hip_Ψψ.const_mul (starRingEnd ℂ ((ω : ℂ) * Complex.I * (p.ρ₂ : ℂ))))).sub
          (hip_φψ.const_mul (p.κ : ℂ))).add
          (hip_θ.const_mul (p.m : ℂ))).sub hip_Iη
    refine hrhs.congr fun n ↦ ?_
    have hsys6 := ((memory_resolvent_imag_eq_iff p mk ω (U n) (F n)).mp rfl).2.2.2.2.2.1
    have hip := congrArg (fun z : L2Interval p.L ↦
      ⟪z, (U n : MemoryPhaseSpace p mk).ψ.val⟫_ℂ) hsys6
    simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hip
    rw [imag_ibp_w12_zeroGrad (memDomCombinedW12 (U n)), memDomCombinedW12_value,
      inner_add_left, inner_smul_left, Complex.conj_ofReal] at hip
    rw [inner_add_left]
    linear_combination -hip
  -- Step 3: eq. (5) in `H₀¹` yields `‖Ψ_{nx}‖ → 0`.
  have hFψd := imag_tendsto_res_comp (fun x ↦ ‖x.ψ.deriv‖) (Real.sqrt mk.bTilde)⁻¹
    (fun _ ↦ norm_nonneg _) MemoryPhaseSpace.norm_ψ_deriv_le htend
  have hΨx : Tendsto (fun n ↦ ‖(memDomΨH1 (U n)).deriv‖) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ |ω| * ‖(U n : MemoryPhaseSpace p mk).ψ.deriv‖ +
        ‖(F n).ψ.deriv‖) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hψx.const_mul |ω|).add hFψd
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum
    have hsys5 := ((memory_resolvent_imag_eq_iff p mk ω (U n) (F n)).mp rfl).2.2.2.2.1
    have hder := congrArg H1ZeroGrad.deriv hsys5
    rw [H1ZeroGrad.deriv_sub, H1ZeroGrad.deriv_smul] at hder
    have heq : (memDomΨH1 (U n)).deriv =
        ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk).ψ.deriv - (F n).ψ.deriv := by
      rw [← hder]; abel
    rw [heq]
    calc ‖((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk).ψ.deriv - (F n).ψ.deriv‖
        ≤ ‖((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk).ψ.deriv‖ + ‖(F n).ψ.deriv‖ :=
          norm_sub_le _ _
      _ = |ω| * ‖(U n : MemoryPhaseSpace p mk).ψ.deriv‖ + ‖(F n).ψ.deriv‖ := by
          rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  exact ⟨hψx, hΨx⟩

/-- Projection of `Lemma 3.12`: $\|\psi_{nx}\|_{L^2} \to 0$. -/
theorem tendsto_norm_psi_deriv_zero (hω : ω ≠ 0)
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).ψ.deriv‖) atTop (𝓝 0) :=
  (tendsto_norm_psi_deriv_and_Psi_deriv_zero hω hnorm htend).1

/-- Projection of `Lemma 3.12`: $\|\Psi_{nx}\|_{L^2} \to 0$. -/
theorem tendsto_norm_Psi_deriv_zero (hω : ω ≠ 0)
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(memDomΨH1 (U n)).deriv‖) atTop (𝓝 0) :=
  (tendsto_norm_psi_deriv_and_Psi_deriv_zero hω hnorm htend).2

/-- Corollary of `Lemma 3.12` via Poincaré's inequality:
$\|\Psi_n\|_{L^2} \to 0$. -/
theorem tendsto_norm_Psi_zero (hω : ω ≠ 0)
    (hnorm : ∀ n, ‖(U n : MemoryPhaseSpace p mk)‖ = 1)
    (htend : Tendsto (fun n ↦ ((ω : ℂ) * Complex.I) • (U n : MemoryPhaseSpace p mk) -
      memoryOp p mk (U n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).Ψ‖) atTop (𝓝 0) := by
  have : Fact (0 < p.L) := ⟨p.hL⟩
  refine imag_tendsto_zero_of_le_mul p.L (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_norm_Psi_deriv_zero hω hnorm htend)
  rw [← memDomΨH1_val (U n)]
  simpa only [H1ZeroGrad.norm_eq_norm_deriv] using H1ZeroGrad.norm_val_le (memDomΨH1 (U n))

end WeylLemmas

/-! ### 4. Step 1 Conclusion: $i\mathbb{R} \subset \rho(\mathcal{A}_2)$ -/

section ResolventInclusion

/-- **Step 1 of Section 3.2**: the entire imaginary axis lies in the resolvent set of the
viscoelastic suspension bridge operator $\mathcal{A}_2$ on $\mathcal{H}_2$ (valid for every
`mk : MemoryKernel p`, including the degenerate zero kernel $g \equiv 0$). -/
theorem imag_mem_resolventSet_memoryOp (p : BridgeParameters) (mk : MemoryKernel p) (lam : ℝ) :
    ((lam : ℂ) * Complex.I) ∈ (memoryOp p mk).resolventSet := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simpa only [Complex.ofReal_zero, zero_mul] using zero_mem_resolventSet_memoryOp p mk
  · by_contra hnot
    have hspec : ((lam : ℂ) * Complex.I) ∈ (memoryOp p mk).spectrum :=
      (LinearPMap.mem_spectrum_iff _ _).mpr hnot
    rw [← memorySemigroup_complexGenerator p mk] at hspec
    have happrox : ((lam : ℂ) * Complex.I) ∈ (memoryOp p mk).approxPointSpectrum := by
      have h1 := (spectralApprox_imag_axis_contraction (memorySemigroup p mk)
        (memorySemigroup_isComplexLinear p mk) lam).mp hspec
      rwa [memorySemigroup_complexGenerator p mk] at h1
    obtain ⟨U, hnorm, htend⟩ := LinearPMap.mem_approxPointSpectrum_iff_seq.mp happrox
    have hv := (tendsto_norm_v_zero hnorm htend).pow 2
    have hux := (tendsto_norm_u_deriv_zero hlam hnorm htend).pow 2
    have hΦ := (tendsto_norm_Phi_zero hlam hnorm htend).pow 2
    have hΨ := (tendsto_norm_Psi_zero hlam hnorm htend).pow 2
    have hψx := (tendsto_norm_psi_deriv_zero hlam hnorm htend).pow 2
    have hφu : Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).φ.val -
        (U n : MemoryPhaseSpace p mk).u.val‖ ^ 2) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk).φ.val‖ +
          ‖(U n : MemoryPhaseSpace p mk).u.val‖) atTop (𝓝 0) := by
        simpa only [add_zero] using
          (tendsto_norm_varphi_val_zero hlam hnorm htend).add
            (tendsto_norm_u_val_zero hlam hnorm htend)
      have hlin := squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_sub_le _ _) hsum
      simpa only [zero_pow two_ne_zero] using hlin.pow 2
    have hφψ := (tendsto_norm_varphi_deriv_add_psi_zero hlam hnorm htend).pow 2
    have hθ := (tendsto_norm_theta_zero hnorm htend).pow 2
    have hq := (tendsto_norm_q_zero hnorm htend).pow 2
    have hη := tendsto_norm_eta_sq_zero hnorm htend
    have hnorm_sq_zero : Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk)‖ ^ 2) atTop (𝓝 0) := by
      have hsum : Tendsto (fun n ↦
          p.ρ * ‖((U n : MemoryPhaseSpace p mk).v : L2Interval p.L)‖ ^ 2 +
          p.α * ‖(U n : MemoryPhaseSpace p mk).u.deriv‖ ^ 2 +
          p.ρ₁ * ‖((U n : MemoryPhaseSpace p mk).Φ : L2Interval p.L)‖ ^ 2 +
          p.ρ₂ * ‖(U n : MemoryPhaseSpace p mk).Ψ‖ ^ 2 +
          mk.bTilde * ‖(U n : MemoryPhaseSpace p mk).ψ.deriv‖ ^ 2 +
          p.β * ‖(U n : MemoryPhaseSpace p mk).φ.val - (U n : MemoryPhaseSpace p mk).u.val‖ ^ 2 +
          p.κ * ‖(U n : MemoryPhaseSpace p mk).φ.deriv +
            (U n : MemoryPhaseSpace p mk).ψ.val‖ ^ 2 +
          p.ρ₃ * ‖(U n : MemoryPhaseSpace p mk).θ‖ ^ 2 +
          p.τ * ‖(U n : MemoryPhaseSpace p mk).q‖ ^ 2 +
          ‖(U n : MemoryPhaseSpace p mk).η‖ ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
          (((((((((hv.const_mul p.ρ).add (hux.const_mul p.α)).add
            (hΦ.const_mul p.ρ₁)).add (hΨ.const_mul p.ρ₂)).add
            (hψx.const_mul mk.bTilde)).add (hφu.const_mul p.β)).add
            (hφψ.const_mul p.κ)).add (hθ.const_mul p.ρ₃)).add
            (hq.const_mul p.τ)).add hη
      refine hsum.congr fun n ↦ (MemoryPhaseSpace.norm_sq_eq p mk (U n)).symm
    have hnorm_sq_one : Tendsto (fun n ↦ ‖(U n : MemoryPhaseSpace p mk)‖ ^ 2) atTop (𝓝 1) := by
      simpa only [one_pow] using
        (tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ by rw [hnorm n, one_pow]
    exact one_ne_zero (tendsto_nhds_unique hnorm_sq_one hnorm_sq_zero)

end ResolventInclusion

end Papers.arxiv_2606_12786

end
