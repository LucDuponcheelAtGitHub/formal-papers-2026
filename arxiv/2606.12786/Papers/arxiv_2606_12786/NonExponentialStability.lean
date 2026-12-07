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

public import Papers.arxiv_2606_12786.MemorylessWellPosedness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Exponential Stability of the Memoryless Suspension Bridge System

This module establishes the lack of uniform exponential stability for the memoryless
($\delta = 0$) thermoelastic suspension bridge semigroup $\{e^{t\mathcal{A}_1}\}_{t \ge 0}$ on
$\mathcal{H}_1$ (`arXiv:2606.12786`, Section 2.3 and `Theorem 2.3`):

1. **Trigonometric eigenmodes (`cosMode`, `sinMode`)**: constructs the Fourier modes
   $x \mapsto \cos(k_n x) \in H_*^1(0, L; \mathbb{C})$ and
   $x \mapsto \sin(k_n x) \in H_0^1(0, L; \mathbb{C})$ at
   $k_n = \frac{(n + 1)\pi}{L} = \omega \lambda_n$ ($\omega = \sqrt{\rho_2 / b}$), with exact
   Sobolev derivatives and $L^2$-norm $\|\sin(k_n \cdot)\|_{L^2}^2 = L / 2$.
2. **Algebraic resolvent matrix $M$ and exact factorization (`eq. (114)`--`eq. (131)`)**:
   constructs the $3 \times 3$ complex mode matrix $M(\lambda)$ and proves the exact factorization
   $\det M(\lambda) = (i m^2 + \kappa q_3(\lambda)) P(\lambda) \neq 0$ for all $\lambda > 0$,
   together with explicit Cramer's-rule coefficients $(A, B, C, D, E)$ yielding exact solutions
   $U_n \in \mathcal{D}(\mathcal{A}_1)$ to $(i\lambda_n I - \mathcal{A}_1) U_n = F_n$ for the
   uniformly bounded sequence $F_n = (0, 0, 0, 0, 0, \rho_2^{-1}\sin(\omega \lambda_n x), 0, 0)$.
3. **Asymptotic blowup (`tendsto_norm_resolvent_memorylessOp_atTop`)**: proves
   $\|U_n\|_{\mathcal{H}_1} \to \infty$ in both Case 1 ($\chi_0 \neq 0, \chi_1 \neq 0$) and
   Case 2 ($\chi_0 \neq 0, \chi_1 = 0$), while eliminating Case 3 ($\chi_0 = 0, \chi_1 = 0$) via
   the algebraic identity
   $\chi_0 + \chi_1 (\rho_2 / b - \rho_1 / \kappa) = m^2 \rho_1 / \kappa > 0$.
4. **Non-exponential stability (`nonExponentialStability_memoryless`)**: applies the complex
   Hilbert Gearhart--Prüss--Huang theorem
   (`ContractionSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag`) to conclude
   that `memorylessSemigroup p` is not uniformly exponentially stable, instantiated on both Case 1
   (`BridgeParameters.unitEqualSpeeds`) and Case 2 (`BridgeParameters.unequalChi0NeChi1Zero`).

## Main declarations

- `tendsto_norm_resolvent_memorylessOp_atTop`
- `not_isUniformlyExponentiallyStable_memoryless_of_chi0_ne_zero`
- `nonExponentialStability_memoryless`
- `not_isUniformlyExponentiallyStable_unitEqualSpeeds`
- `not_isUniformlyExponentiallyStable_unequalChi0NeChi1Zero`

## Source correspondence

* `Suspension-Bridge-Cattaneo-Heat3.tex` (`arXiv:2606.12786v2`):
  - `Theorem 2.3` (L235–242, L875–1017):
    `tendsto_norm_resolvent_memorylessOp_atTop`,
    `not_isUniformlyExponentiallyStable_memoryless_of_chi0_ne_zero`,
    `nonExponentialStability_memoryless`.

## Formalization notes

As noted in `Defs.lean`, Case 3 (`χ₀ = 0 ∧ χ₁ = 0`) in `Theorem 2.3`
cannot occur under the standing parameter assumptions because
`χ₀ + χ₁ (ρ₂ / b - ρ₁ / κ) = m² ρ₁ / κ > 0`, so the stated disjunction
`χ₀ ≠ 0 ∨ (χ₀ = 0 ∧ χ₁ = 0)` is mathematically equivalent to `χ₀ ≠ 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ComplexInnerProductSpace InnerProductSpace NNReal Topology Matrix

namespace Papers.arxiv_2606_12786

open scoped H1ZeroGrad H1ZeroMeanGrad MemorylessPhaseSpace

/-! ### 1. Resonant Frequencies and Trigonometric Modes on `(0, L)` -/

section TrigModes

private def omega (p : BridgeParameters) : ℝ := Real.sqrt (p.ρ₂ / p.b)

private lemma omega_pos (p : BridgeParameters) : 0 < omega p :=
  Real.sqrt_pos.mpr (div_pos p.hρ₂ p.hb)

private lemma omega_sq (p : BridgeParameters) : omega p ^ 2 = p.ρ₂ / p.b :=
  Real.sq_sqrt (div_pos p.hρ₂ p.hb).le

private lemma b_mul_omega_sq (p : BridgeParameters) : p.b * omega p ^ 2 = p.ρ₂ := by
  rw [omega_sq, mul_div_cancel₀ _ p.hb.ne']

private def modeFreq (p : BridgeParameters) (n : ℕ) : ℝ := ((n : ℝ) + 1) * Real.pi / p.L

private lemma modeFreq_pos (p : BridgeParameters) (n : ℕ) : 0 < modeFreq p n := by
  dsimp only [modeFreq]
  have := p.hL; have := Real.pi_pos
  positivity

private lemma modeFreq_mul_L (p : BridgeParameters) (n : ℕ) :
    modeFreq p n * p.L = ((n + 1 : ℕ) : ℝ) * Real.pi := by
  dsimp only [modeFreq]
  rw [div_mul_cancel₀ _ p.hL.ne', Nat.cast_add, Nat.cast_one]

private def modeLam (p : BridgeParameters) (n : ℕ) : ℝ := modeFreq p n / omega p

private lemma modeLam_pos (p : BridgeParameters) (n : ℕ) : 0 < modeLam p n :=
  div_pos (modeFreq_pos p n) (omega_pos p)

private lemma omega_mul_modeLam (p : BridgeParameters) (n : ℕ) :
    omega p * modeLam p n = modeFreq p n :=
  mul_div_cancel₀ _ (omega_pos p).ne'

private lemma tendsto_modeLam_atTop (p : BridgeParameters) :
    Tendsto (modeLam p) atTop atTop := by
  have hc : 0 < Real.pi / (p.L * omega p) :=
    div_pos Real.pi_pos (mul_pos p.hL (omega_pos p))
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine (hcast.atTop_mul_const hc).congr fun n ↦ ?_
  dsimp only [modeLam, modeFreq]
  ring

private def cosFn (p : BridgeParameters) (n : ℕ) (x : ℝ) : ℂ :=
  (Real.cos (modeFreq p n * x) : ℂ)

private def sinFn (p : BridgeParameters) (n : ℕ) (x : ℝ) : ℂ :=
  (Real.sin (modeFreq p n * x) : ℂ)

private lemma hasDerivAt_cosFn (p : BridgeParameters) (n : ℕ) (x : ℝ) :
    HasDerivAt (cosFn p n) (-((modeFreq p n : ℂ) * sinFn p n x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ modeFreq p n * t) (modeFreq p n) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (modeFreq p n)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (modeFreq p n * t))
      (-Real.sin (modeFreq p n * x) * modeFreq p n) x :=
    (Real.hasDerivAt_cos (modeFreq p n * x)).comp x h1
  have h3 : HasDerivAt (cosFn p n)
      ((-Real.sin (modeFreq p n * x) * modeFreq p n) • Complex.ofRealCLM 1) x :=
    (Complex.ofRealCLM.hasDerivAt (x := Real.cos (modeFreq p n * x))).scomp x h2
  refine h3.congr_deriv ?_
  simp only [sinFn, Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_one, mul_one,
    Complex.ofReal_mul, Complex.ofReal_neg]
  ring

private lemma hasDerivAt_sinFn (p : BridgeParameters) (n : ℕ) (x : ℝ) :
    HasDerivAt (sinFn p n) ((modeFreq p n : ℂ) * cosFn p n x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ modeFreq p n * t) (modeFreq p n) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (modeFreq p n)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (modeFreq p n * t))
      (Real.cos (modeFreq p n * x) * modeFreq p n) x :=
    (Real.hasDerivAt_sin (modeFreq p n * x)).comp x h1
  have h3 : HasDerivAt (sinFn p n)
      ((Real.cos (modeFreq p n * x) * modeFreq p n) • Complex.ofRealCLM 1) x :=
    (Complex.ofRealCLM.hasDerivAt (x := Real.sin (modeFreq p n * x))).scomp x h2
  refine h3.congr_deriv ?_
  simp only [cosFn, Complex.ofRealCLM_apply, Complex.real_smul, Complex.ofReal_one, mul_one,
    Complex.ofReal_mul]
  ring

private lemma contDiffOn_cosFn (p : BridgeParameters) (n : ℕ) :
    ContDiffOn ℝ 1 (cosFn p n) (Icc 0 p.L) := by
  have hc : ContDiff ℝ 1 (cosFn p n) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  exact hc.contDiffOn

private lemma contDiffOn_sinFn (p : BridgeParameters) (n : ℕ) :
    ContDiffOn ℝ 1 (sinFn p n) (Icc 0 p.L) := by
  have hc : ContDiff ℝ 1 (sinFn p n) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  exact hc.contDiffOn

private def cosW12 (p : BridgeParameters) (n : ℕ) : H1Interval p.L :=
  W12Complex.ofContDiffOn (contDiffOn_cosFn p n)

private def sinW12 (p : BridgeParameters) (n : ℕ) : H1Interval p.L :=
  W12Complex.ofContDiffOn (contDiffOn_sinFn p n)

private lemma deriv_cosW12 (p : BridgeParameters) (n : ℕ) :
    W12Complex.deriv (cosW12 p n) = -((modeFreq p n : ℂ) • W12Complex.value (sinW12 p n)) := by
  apply Lp.ext
  filter_upwards [W12Complex.deriv_ofContDiffOn_ae (contDiffOn_cosFn p n),
    W12Complex.value_ofContDiffOn_ae (contDiffOn_sinFn p n),
    Lp.coeFn_neg ((modeFreq p n : ℂ) • W12Complex.value (sinW12 p n)),
    Lp.coeFn_smul (modeFreq p n : ℂ) (W12Complex.value (sinW12 p n))] with x hd hv hneg hsmul
  rw [hneg, Pi.neg_apply, hsmul, Pi.smul_apply, smul_eq_mul]
  dsimp only [cosW12, sinW12]
  rw [hd, hv]
  exact (hasDerivAt_cosFn p n x).deriv

private lemma deriv_sinW12 (p : BridgeParameters) (n : ℕ) :
    W12Complex.deriv (sinW12 p n) = (modeFreq p n : ℂ) • W12Complex.value (cosW12 p n) := by
  apply Lp.ext
  filter_upwards [W12Complex.deriv_ofContDiffOn_ae (contDiffOn_sinFn p n),
    W12Complex.value_ofContDiffOn_ae (contDiffOn_cosFn p n),
    Lp.coeFn_smul (modeFreq p n : ℂ) (W12Complex.value (cosW12 p n))] with x hd hv hsmul
  rw [hsmul, Pi.smul_apply, smul_eq_mul]
  dsimp only [sinW12, cosW12]
  rw [hd, hv]
  exact (hasDerivAt_sinFn p n x).deriv

private lemma sinW12_mem_w12Zero (p : BridgeParameters) (n : ℕ) :
    sinW12 p n ∈ w12ZeroSubmodule volume (intervalOpen 0 p.L) := by
  rw [W12Complex.mem_w12ZeroSubmodule_iff_intervalTraceL_eq_zero p.hL,
    W12Complex.intervalOpenTraceL_apply]
  apply Prod.ext
  · change W12Complex.intervalOpenRepresentativeL p.hL (sinW12 p n) ⟨0, _⟩ = 0
    rw [sinW12, W12Complex.intervalRepresentativeL_ofContDiffOn]
    simp [sinFn]
  · change W12Complex.intervalOpenRepresentativeL p.hL (sinW12 p n) ⟨p.L, _⟩ = 0
    rw [sinW12, W12Complex.intervalRepresentativeL_ofContDiffOn]
    simp only [sinFn, modeFreq_mul_L, Real.sin_nat_mul_pi, Complex.ofReal_zero]

private lemma cosW12_mem_zeroMean (p : BridgeParameters) (n : ℕ) :
    cosW12 p n ∈ zeroMeanW12Submodule 0 p.L := by
  have hder : W12Complex.deriv (sinW12 p n) ∈ zeroMeanL2Submodule 0 p.L :=
    W12Complex.deriv_mem_zeroMeanL2Submodule_of_mem_w12ZeroSubmodule (sinW12_mem_w12Zero p n)
  rw [deriv_sinW12] at hder
  have hkC : (modeFreq p n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (modeFreq_pos p n).ne'
  have hval : W12Complex.value (cosW12 p n) ∈ zeroMeanL2Submodule 0 p.L := by
    have hsm := (zeroMeanL2Submodule 0 p.L).smul_mem (modeFreq p n : ℂ)⁻¹ hder
    simpa only [smul_smul, inv_mul_cancel₀ hkC, one_smul] using hsm
  rw [mem_zeroMeanW12Submodule_iff]
  exact (mem_zeroMeanL2Submodule_iff _).mp hval

private def cosMode (p : BridgeParameters) (n : ℕ) : H1ZeroMeanGrad p.L :=
  ⟨⟨cosW12 p n, cosW12_mem_zeroMean p n⟩⟩

private def sinMode (p : BridgeParameters) (n : ℕ) : H1ZeroGrad p.L :=
  ⟨⟨sinW12 p n, sinW12_mem_w12Zero p n⟩⟩

private lemma cosMode_val_eq (p : BridgeParameters) (n : ℕ) :
    (cosMode p n).val = W12Complex.value (cosW12 p n) := by
  rw [H1ZeroMeanGrad.val_def]; rfl

private lemma sinMode_val_eq (p : BridgeParameters) (n : ℕ) :
    (sinMode p n).val = W12Complex.value (sinW12 p n) := by
  rw [H1ZeroGrad.val_def]; rfl

private lemma cosMode_deriv (p : BridgeParameters) (n : ℕ) :
    (cosMode p n).deriv = -((modeFreq p n : ℂ) • (sinMode p n).val) := by
  rw [H1ZeroMeanGrad.deriv_def, sinMode_val_eq]
  exact deriv_cosW12 p n

private lemma sinMode_deriv (p : BridgeParameters) (n : ℕ) :
    (sinMode p n).deriv = (modeFreq p n : ℂ) • (cosMode p n).val := by
  rw [H1ZeroGrad.deriv_def, cosMode_val_eq]
  exact deriv_sinW12 p n

private lemma integral_sin_sq_mode (p : BridgeParameters) (n : ℕ) :
    ∫ x in (0 : ℝ)..p.L, Real.sin (modeFreq p n * x) ^ 2 = p.L / 2 := by
  set k : ℝ := modeFreq p n
  have hk : k ≠ 0 := (modeFreq_pos p n).ne'
  let G : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * k * x) / (4 * k)
  have hG : ∀ x ∈ uIcc (0 : ℝ) p.L, HasDerivAt G (Real.sin (k * x) ^ 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * k * t) (2 * k) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 * k)
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * k * t) / (4 * k))
        (Real.cos (2 * k * x) * (2 * k) / (4 * k)) x :=
      ((Real.hasDerivAt_sin (2 * k * x)).comp x h2).div_const (4 * k)
    convert h1.sub h3 using 1
    have hcos : Real.cos (2 * k * x) = 1 - 2 * Real.sin (k * x) ^ 2 := by
      have harg : 2 * k * x = k * x + k * x := by ring
      rw [harg, Real.cos_add]
      nlinarith [Real.sin_sq_add_cos_sq (k * x)]
    rw [hcos]
    field_simp [hk]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sin (k * x) ^ 2) volume 0 p.L :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
  have h2kL : 2 * k * p.L = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
    have hmul := modeFreq_mul_L p n
    calc 2 * k * p.L = 2 * (k * p.L) := by ring
      _ = 2 * (((n + 1 : ℕ) : ℝ) * Real.pi) := by rw [hmul]
      _ = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by push_cast; ring
  dsimp only [G]
  rw [h2kL, Real.sin_nat_mul_pi]
  simp

private lemma norm_sq_sinMode_val (p : BridgeParameters) (n : ℕ) :
    ‖(sinMode p n).val‖ ^ 2 = p.L / 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  have hae : (fun x ↦ RCLike.re ⟪(sinMode p n).val x, (sinMode p n).val x⟫_ℂ) =ᵐ[
      volume.restrict (Ioo 0 p.L)] fun x ↦ Real.sin (modeFreq p n * x) ^ 2 := by
    filter_upwards [W12Complex.value_ofContDiffOn_ae (contDiffOn_sinFn p n)] with x hx
    have hval : (sinMode p n).val x = sinFn p n x := by
      rw [sinMode_val_eq]
      exact hx
    rw [hval, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    simp only [sinFn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le p.hL.le]
  exact integral_sin_sq_mode p n

end TrigModes

/-! ### 2. Mode Matrix $M(\lambda)$, Determinant Factorization, and Cramer Solution -/

section ModeMatrix

private def modeD0 (p : BridgeParameters) (lam : ℝ) : ℂ :=
  ((p.β + (p.α * omega p ^ 2 - p.ρ) * lam ^ 2 : ℝ) : ℂ) + ((lam * p.γ : ℝ) : ℂ) * Complex.I

private lemma modeD0_im (p : BridgeParameters) (lam : ℝ) : (modeD0 p lam).im = lam * p.γ := by
  dsimp only [modeD0]
  rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma modeD0_ne_zero (p : BridgeParameters) {lam : ℝ} (hlam : 0 < lam) :
    modeD0 p lam ≠ 0 := by
  intro h0
  have him : (modeD0 p lam).im = 0 := by rw [h0, Complex.zero_im]
  rw [modeD0_im] at him
  linarith [mul_pos hlam p.hγ]

private lemma norm_modeD0_ge (p : BridgeParameters) {lam : ℝ} (hlam : 0 < lam) :
    lam * p.γ ≤ ‖modeD0 p lam‖ := by
  have h1 : |(modeD0 p lam).im| ≤ ‖modeD0 p lam‖ := Complex.abs_im_le_norm _
  rw [modeD0_im, abs_of_pos (mul_pos hlam p.hγ)] at h1
  exact h1

private lemma sigma_add_I_tau_ne_zero (p : BridgeParameters) (lam : ℝ) :
    (p.σ : ℂ) + Complex.I * ((lam * p.τ : ℝ) : ℂ) ≠ 0 := by
  intro h0
  have hre : ((p.σ : ℂ) + Complex.I * ((lam * p.τ : ℝ) : ℂ)).re = 0 := by
    rw [h0, Complex.zero_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
    add_zero] at hre
  linarith [p.hσ]

private def modeP (p : BridgeParameters) (lam : ℝ) : ℂ :=
  ((p.β - p.ρ₁ * lam ^ 2 : ℝ) : ℂ) - ((p.β ^ 2 : ℝ) : ℂ) / modeD0 p lam

private lemma modeP_im (p : BridgeParameters) (lam : ℝ) :
    (modeP p lam).im = p.β ^ 2 * (lam * p.γ) / Complex.normSq (modeD0 p lam) := by
  dsimp only [modeP]
  rw [div_eq_mul_inv, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.inv_im,
    modeD0_im]
  ring

private lemma modeP_ne_zero (p : BridgeParameters) {lam : ℝ} (hlam : 0 < lam) :
    modeP p lam ≠ 0 := by
  intro h0
  have him : (modeP p lam).im = 0 := by rw [h0, Complex.zero_im]
  rw [modeP_im] at him
  have hpos : 0 < p.β ^ 2 * (lam * p.γ) / Complex.normSq (modeD0 p lam) :=
    div_pos (mul_pos (sq_pos_of_pos p.hβ) (mul_pos hlam p.hγ))
      (Complex.normSq_pos.mpr (modeD0_ne_zero p hlam))
  linarith

private def modeQ1 (p : BridgeParameters) (lam : ℝ) : ℂ :=
  modeP p lam + ((p.κ * omega p ^ 2 * lam ^ 2 : ℝ) : ℂ)

private def modeQ3 (p : BridgeParameters) (lam : ℝ) : ℂ :=
  Complex.I * (p.ρ₃ : ℂ) +
    ((omega p ^ 2 * lam : ℝ) : ℂ) / ((p.σ : ℂ) + Complex.I * ((lam * p.τ : ℝ) : ℂ))

private def modeQFactor (p : BridgeParameters) (lam : ℝ) : ℂ :=
  Complex.I * ((p.m ^ 2 : ℝ) : ℂ) + (p.κ : ℂ) * modeQ3 p lam

private lemma denom_sigma_tau_pos (p : BridgeParameters) (lam : ℝ) :
    0 < p.σ ^ 2 + (lam * p.τ) ^ 2 := by
  have := p.hσ
  positivity

private lemma modeQ3_eq_re_im (p : BridgeParameters) (lam : ℝ) :
    modeQ3 p lam =
      ((p.σ * omega p ^ 2 * lam / (p.σ ^ 2 + (lam * p.τ) ^ 2) : ℝ) : ℂ) +
      Complex.I * ((p.ρ₃ - p.τ * omega p ^ 2 * lam ^ 2 /
        (p.σ ^ 2 + (lam * p.τ) ^ 2) : ℝ) : ℂ) := by
  dsimp only [modeQ3]
  have hd1 : (p.σ : ℂ) + Complex.I * ((lam * p.τ : ℝ) : ℂ) ≠ 0 := sigma_add_I_tau_ne_zero p lam
  have hd2 : ((p.σ ^ 2 + (lam * p.τ) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (denom_sigma_tau_pos p lam).ne'
  have hfrac : ((omega p ^ 2 * lam : ℝ) : ℂ) / ((p.σ : ℂ) + Complex.I * ((lam * p.τ : ℝ) : ℂ)) =
      (((p.σ * omega p ^ 2 * lam : ℝ) : ℂ) -
        Complex.I * ((p.τ * omega p ^ 2 * lam ^ 2 : ℝ) : ℂ)) /
      ((p.σ ^ 2 + (lam * p.τ) ^ 2 : ℝ) : ℂ) := by
    rw [div_eq_div_iff hd1 hd2]
    push_cast
    linear_combination ((omega p : ℂ) ^ 2 * (lam : ℂ) ^ 3 * (p.τ : ℂ) ^ 2) * Complex.I_sq
  rw [hfrac]
  push_cast
  ring

private lemma modeQFactor_eq_re_im (p : BridgeParameters) (lam : ℝ) :
    modeQFactor p lam =
      ((p.κ * p.σ * omega p ^ 2 * lam / (p.σ ^ 2 + (lam * p.τ) ^ 2) : ℝ) : ℂ) +
      Complex.I * ((-p.chi1 +
        p.κ * omega p ^ 2 * p.σ ^ 2 / (p.τ * (p.σ ^ 2 + (lam * p.τ) ^ 2)) : ℝ) : ℂ) := by
  dsimp only [modeQFactor]
  rw [modeQ3_eq_re_im]
  have hre : (p.κ : ℂ) * ((p.σ * omega p ^ 2 * lam / (p.σ ^ 2 + (lam * p.τ) ^ 2) : ℝ) : ℂ) =
      ((p.κ * p.σ * omega p ^ 2 * lam / (p.σ ^ 2 + (lam * p.τ) ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  have him_real : p.m ^ 2 + p.κ * (p.ρ₃ - p.τ * omega p ^ 2 * lam ^ 2 /
        (p.σ ^ 2 + (lam * p.τ) ^ 2)) =
      -p.chi1 + p.κ * omega p ^ 2 * p.σ ^ 2 / (p.τ * (p.σ ^ 2 + (lam * p.τ) ^ 2)) := by
    rw [BridgeParameters.chi1_def, omega_sq]
    set d : ℝ := p.σ ^ 2 + (lam * p.τ) ^ 2
    have hτ : p.τ ≠ 0 := p.hτ.ne'
    have hb : p.b ≠ 0 := p.hb.ne'
    have hd : d ≠ 0 := (denom_sigma_tau_pos p lam).ne'
    have hmul : p.τ * d ≠ 0 := mul_ne_zero hτ hd
    have hd_eq : d = p.σ ^ 2 + (lam * p.τ) ^ 2 := rfl
    field_simp [hτ, hb, hd, hmul]
    rw [hd_eq]
    ring
  have him : Complex.I * ((p.m ^ 2 : ℝ) : ℂ) +
      (p.κ : ℂ) * (Complex.I *
        ((p.ρ₃ - p.τ * omega p ^ 2 * lam ^ 2 / (p.σ ^ 2 + (lam * p.τ) ^ 2) : ℝ) : ℂ)) =
      Complex.I * ((-p.chi1 +
        p.κ * omega p ^ 2 * p.σ ^ 2 / (p.τ * (p.σ ^ 2 + (lam * p.τ) ^ 2)) : ℝ) : ℂ) := by
    rw [← him_real]
    push_cast; ring
  linear_combination hre + him

private lemma modeQFactor_re (p : BridgeParameters) (lam : ℝ) :
    (modeQFactor p lam).re = p.κ * p.σ * omega p ^ 2 * lam / (p.σ ^ 2 + (lam * p.τ) ^ 2) := by
  rw [modeQFactor_eq_re_im, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re,
    Complex.ofReal_im, neg_zero, add_zero]

private lemma modeQFactor_ne_zero (p : BridgeParameters) {lam : ℝ} (hlam : 0 < lam) :
    modeQFactor p lam ≠ 0 := by
  intro h0
  have hre : (modeQFactor p lam).re = 0 := by rw [h0, Complex.zero_re]
  rw [modeQFactor_re] at hre
  have hpos : 0 < p.κ * p.σ * omega p ^ 2 * lam / (p.σ ^ 2 + (lam * p.τ) ^ 2) :=
    div_pos (mul_pos (mul_pos (mul_pos p.hκ p.hσ) (sq_pos_of_pos (omega_pos p))) hlam)
      (denom_sigma_tau_pos p lam)
  linarith

private def modeMatrix (p : BridgeParameters) (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![modeQ1 p lam, -((p.κ * omega p * lam : ℝ) : ℂ), ((p.m * omega p * lam : ℝ) : ℂ);
     -((p.κ * omega p * lam : ℝ) : ℂ), (p.κ : ℂ), -(p.m : ℂ);
     -(Complex.I * ((p.m * omega p * lam : ℝ) : ℂ)), Complex.I * (p.m : ℂ), modeQ3 p lam]

private lemma det_modeMatrix (p : BridgeParameters) (lam : ℝ) :
    (modeMatrix p lam).det = modeQFactor p lam * modeP p lam := by
  rw [Matrix.det_fin_three]
  dsimp only [modeMatrix, modeQFactor, modeQ1]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Fin.isValue]
  push_cast
  ring

private lemma det_modeMatrix_ne_zero (p : BridgeParameters) {lam : ℝ} (hlam : 0 < lam) :
    (modeMatrix p lam).det ≠ 0 := by
  rw [det_modeMatrix]
  exact mul_ne_zero (modeQFactor_ne_zero p hlam) (modeP_ne_zero p hlam)

private def coeffNumC (p : BridgeParameters) (lam : ℝ) : ℂ :=
  modeQ1 p lam * modeQ3 p lam + Complex.I * ((p.m ^ 2 * omega p ^ 2 * lam ^ 2 : ℝ) : ℂ)

private def coeffB (p : BridgeParameters) (lam : ℝ) : ℂ :=
  (((omega p * lam : ℝ) : ℂ) * modeQFactor p lam) / (modeMatrix p lam).det

private def coeffC (p : BridgeParameters) (lam : ℝ) : ℂ :=
  coeffNumC p lam / (modeMatrix p lam).det

private def coeffD (p : BridgeParameters) (lam : ℝ) : ℂ :=
  -(Complex.I * (p.m : ℂ) * modeP p lam) / (modeMatrix p lam).det

private def coeffA (p : BridgeParameters) (lam : ℝ) : ℂ :=
  (p.β : ℂ) / modeD0 p lam * coeffB p lam

private def coeffE (p : BridgeParameters) (lam : ℝ) : ℂ :=
  -(((omega p * lam : ℝ) : ℂ) / ((p.σ : ℂ) + Complex.I * ((lam * p.τ : ℝ) : ℂ))) *
    coeffD p lam

private lemma modeMatrix_mulVec_BCD (p : BridgeParameters) {lam : ℝ} (hlam : 0 < lam) :
    (modeMatrix p lam) *ᵥ ![coeffB p lam, coeffC p lam, coeffD p lam] = ![0, 1, 0] := by
  have hQ : modeQFactor p lam ≠ 0 := modeQFactor_ne_zero p hlam
  have hP : modeP p lam ≠ 0 := modeP_ne_zero p hlam
  dsimp only [coeffB, coeffC, coeffD, coeffNumC]
  rw [det_modeMatrix]
  ext i
  fin_cases i <;>
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, modeMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.isValue]
    field_simp [hQ, hP]
    dsimp only [modeQFactor, modeQ1]
    push_cast
    ring

private lemma mode_scalar_eq2 (p : BridgeParameters) {lam : ℝ} (hlam : 0 < lam) :
    ((lam : ℂ) * Complex.I * (p.ρ : ℂ)) * ((lam : ℂ) * Complex.I * coeffA p lam) -
      (p.α : ℂ) * (-((omega p * lam : ℝ) : ℂ) ^ 2 * coeffA p lam) -
      (p.β : ℂ) * (coeffB p lam - coeffA p lam) +
      (p.γ : ℂ) * ((lam : ℂ) * Complex.I * coeffA p lam) = 0 := by
  have hd0 : modeD0 p lam ≠ 0 := modeD0_ne_zero p hlam
  dsimp only [coeffA]
  have hD : modeD0 p lam = ((p.β : ℂ) + (p.α : ℂ) * ((omega p * lam : ℝ) : ℂ) ^ 2 -
      (p.ρ : ℂ) * (lam : ℂ) ^ 2 + (lam : ℂ) * Complex.I * (p.γ : ℂ)) := by
    dsimp only [modeD0]; push_cast; ring
  have hcalc : ((lam : ℂ) * Complex.I * (p.ρ : ℂ)) * ((lam : ℂ) * Complex.I *
        ((p.β : ℂ) / modeD0 p lam * coeffB p lam)) -
      (p.α : ℂ) * (-((omega p * lam : ℝ) : ℂ) ^ 2 * ((p.β : ℂ) / modeD0 p lam * coeffB p lam)) -
      (p.β : ℂ) * (coeffB p lam - (p.β : ℂ) / modeD0 p lam * coeffB p lam) +
      (p.γ : ℂ) * ((lam : ℂ) * Complex.I * ((p.β : ℂ) / modeD0 p lam * coeffB p lam)) =
      (p.β : ℂ) * coeffB p lam * ((modeD0 p lam) / modeD0 p lam - 1) := by
    field_simp [hd0]
    rw [hD]
    linear_combination (p.ρ : ℂ) * (p.β : ℂ) * coeffB p lam * (lam : ℂ) ^ 2 * Complex.I_sq
  rw [hcalc, div_self hd0, sub_self, mul_zero]

private lemma mode_scalar_eq4 (p : BridgeParameters) {lam : ℝ} (hlam : 0 < lam) :
    ((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) * ((lam : ℂ) * Complex.I * coeffB p lam) -
      (p.κ : ℂ) * (-((omega p * lam : ℝ) : ℂ) ^ 2 * coeffB p lam +
        ((omega p * lam : ℝ) : ℂ) * coeffC p lam) +
      (p.β : ℂ) * (coeffB p lam - coeffA p lam) +
      (p.m : ℂ) * (((omega p * lam : ℝ) : ℂ) * coeffD p lam) = 0 := by
  have hrow0 := congrFun (modeMatrix_mulVec_BCD p hlam) 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, modeMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue] at hrow0
  dsimp only [coeffA, modeQ1, modeP] at hrow0 ⊢
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast at hrow0 ⊢
  linear_combination hrow0 + (p.ρ₁ : ℂ) * coeffB p lam * (lam : ℂ) ^ 2 * hI

private lemma mode_scalar_eq6 (p : BridgeParameters) {lam : ℝ} (hlam : 0 < lam) :
    ((lam : ℂ) * Complex.I * (p.ρ₂ : ℂ)) * ((lam : ℂ) * Complex.I * coeffC p lam) -
      (p.b : ℂ) * (-((omega p * lam : ℝ) : ℂ) ^ 2 * coeffC p lam) +
      (p.κ : ℂ) * (-((omega p * lam : ℝ) : ℂ) * coeffB p lam + coeffC p lam) -
      (p.m : ℂ) * coeffD p lam = 1 := by
  have hrow1 := congrFun (modeMatrix_mulVec_BCD p hlam) 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, modeMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue] at hrow1
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hbw : (p.b : ℂ) * (omega p : ℂ) ^ 2 = (p.ρ₂ : ℂ) := by
    exact_mod_cast b_mul_omega_sq p
  push_cast at hrow1 ⊢
  linear_combination hrow1 + (p.ρ₂ : ℂ) * coeffC p lam * (lam : ℂ) ^ 2 * hI +
    coeffC p lam * (lam : ℂ) ^ 2 * hbw

private lemma mode_scalar_eq7 (p : BridgeParameters) {lam : ℝ} (hlam : 0 < lam) :
    ((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) * coeffD p lam +
      (-((omega p * lam : ℝ) : ℂ) * coeffE p lam) +
      (p.m : ℂ) * (-((lam : ℂ) * Complex.I * ((omega p * lam : ℝ) : ℂ) * coeffB p lam) +
        (lam : ℂ) * Complex.I * coeffC p lam) = 0 := by
  have hrow2 := congrFun (modeMatrix_mulVec_BCD p hlam) 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, modeMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue] at hrow2
  dsimp only [coeffE, modeQ3] at hrow2 ⊢
  push_cast at hrow2 ⊢
  linear_combination (lam : ℂ) * hrow2

private lemma mode_scalar_eq8 (p : BridgeParameters) (lam : ℝ) :
    ((lam : ℂ) * Complex.I * (p.τ : ℂ)) * coeffE p lam + (p.σ : ℂ) * coeffE p lam +
      ((omega p * lam : ℝ) : ℂ) * coeffD p lam = 0 := by
  dsimp only [coeffE]
  set d : ℂ := (p.σ : ℂ) + Complex.I * ((lam * p.τ : ℝ) : ℂ)
  have hd : d ≠ 0 := sigma_add_I_tau_ne_zero p lam
  have hd_eq : ((lam : ℂ) * Complex.I * (p.τ : ℂ)) + (p.σ : ℂ) = d := by
    dsimp only [d]; push_cast; ring
  calc ((lam : ℂ) * Complex.I * (p.τ : ℂ)) * (-(((omega p * lam : ℝ) : ℂ) / d) * coeffD p lam) +
        (p.σ : ℂ) * (-(((omega p * lam : ℝ) : ℂ) / d) * coeffD p lam) +
        ((omega p * lam : ℝ) : ℂ) * coeffD p lam
      = ((((lam : ℂ) * Complex.I * (p.τ : ℂ)) + (p.σ : ℂ)) *
          (-(((omega p * lam : ℝ) : ℂ) / d)) + ((omega p * lam : ℝ) : ℂ)) * coeffD p lam := by
        ring
    _ = (d * (-(((omega p * lam : ℝ) : ℂ) / d)) + ((omega p * lam : ℝ) : ℂ)) *
          coeffD p lam := by rw [hd_eq]
    _ = 0 := by field_simp [hd]; ring

end ModeMatrix

/-! ### 3. Resolvent Sequence `(F_n, U_n)` and Energy Lower Bound -/

section ModeSequence

private def modeRhs (p : BridgeParameters) (n : ℕ) : MemorylessPhaseSpace p where
  u := 0
  v := 0
  φ := 0
  Φ := 0
  ψ := 0
  Ψ := (p.ρ₂⁻¹ : ℂ) • (sinMode p n).val
  θ := 0
  q := 0

private lemma norm_modeRhs_sq (p : BridgeParameters) (n : ℕ) :
    ‖modeRhs p n‖ ^ 2 = p.L / (2 * p.ρ₂) := by
  rw [MemorylessPhaseSpace.norm_sq_eq]
  simp only [modeRhs, H1ZeroMeanGrad.deriv_zero, H1ZeroMeanGrad.val_zero, H1ZeroGrad.deriv_zero,
    H1ZeroGrad.val_zero, ZeroMemClass.coe_zero, sub_zero, add_zero, norm_zero,
    zero_pow two_ne_zero, mul_zero, zero_add, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg p.hρ₂.le, mul_pow, inv_pow, norm_sq_sinMode_val]
  have hρ₂ : p.ρ₂ ≠ 0 := p.hρ₂.ne'
  field_simp [hρ₂]

private lemma norm_modeRhs_eq (p : BridgeParameters) (n : ℕ) :
    ‖modeRhs p n‖ = Real.sqrt (p.L / (2 * p.ρ₂)) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [norm_modeRhs_sq, Real.sq_sqrt (div_nonneg p.hL.le (by positivity [p.hρ₂]))]

private def modeSolRaw (p : BridgeParameters) (n : ℕ) : MemorylessPhaseSpace p :=
  let lam := modeLam p n
  let A := coeffA p lam
  let B := coeffB p lam
  let C := coeffC p lam
  let D := coeffD p lam
  let E := coeffE p lam
  { u := A • cosMode p n
    v := ((lam : ℂ) * Complex.I * A) • (cosMode p n).valZeroMean
    φ := B • cosMode p n
    Φ := ((lam : ℂ) * Complex.I * B) • (cosMode p n).valZeroMean
    ψ := C • sinMode p n
    Ψ := ((lam : ℂ) * Complex.I * C) • (sinMode p n).val
    θ := D • (sinMode p n).val
    q := E • (cosMode p n).val }

private lemma modeSolRaw_mem_domain (p : BridgeParameters) (n : ℕ) :
    modeSolRaw p n ∈ (memorylessOp p).domain := by
  set lam := modeLam p n
  set k := modeFreq p n
  set A := coeffA p lam
  set B := coeffB p lam
  set C := coeffC p lam
  set D := coeffD p lam
  set E := coeffE p lam
  rw [mem_memorylessOp_domain_iff]
  refine ⟨⟨((lam : ℂ) * Complex.I * A) • cosW12 p n, ?_⟩,
    ⟨((lam : ℂ) * Complex.I * B) • cosW12 p n, ?_⟩,
    ⟨-(A * (k : ℂ)) • sinW12 p n, (w12ZeroSubmodule volume (intervalOpen 0 p.L)).smul_mem _
        (sinW12_mem_w12Zero p n), ?_⟩,
    ⟨-(B * (k : ℂ)) • sinW12 p n, (w12ZeroSubmodule volume (intervalOpen 0 p.L)).smul_mem _
        (sinW12_mem_w12Zero p n), ?_⟩,
    ⟨D • sinW12 p n, (w12ZeroSubmodule volume (intervalOpen 0 p.L)).smul_mem _
        (sinW12_mem_w12Zero p n), ?_⟩,
    ⟨((lam : ℂ) * Complex.I * C) • sinW12 p n,
      (w12ZeroSubmodule volume (intervalOpen 0 p.L)).smul_mem _ (sinW12_mem_w12Zero p n), ?_⟩,
    ⟨(C * (k : ℂ)) • cosW12 p n, ?_⟩,
    ⟨E • cosW12 p n, ?_⟩⟩
  · rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
    change _ = (((lam : ℂ) * Complex.I * A) • (cosMode p n).valZeroMean : L2Interval p.L)
    rw [H1ZeroMeanGrad.valZeroMean_coe, cosMode_val_eq]
  · rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
    change _ = (((lam : ℂ) * Complex.I * B) • (cosMode p n).valZeroMean : L2Interval p.L)
    rw [H1ZeroMeanGrad.valZeroMean_coe, cosMode_val_eq]
  · rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
    change _ = (A • cosMode p n).deriv
    rw [H1ZeroMeanGrad.deriv_smul, cosMode_deriv, sinMode_val_eq, smul_neg, neg_smul, smul_smul]
  · rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
    change _ = (B • cosMode p n).deriv
    rw [H1ZeroMeanGrad.deriv_smul, cosMode_deriv, sinMode_val_eq, smul_neg, neg_smul, smul_smul]
  · rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
    change _ = D • (sinMode p n).val
    rw [sinMode_val_eq]
  · rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
    change _ = ((lam : ℂ) * Complex.I * C) • (sinMode p n).val
    rw [sinMode_val_eq]
  · rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
    change _ = (C • sinMode p n).deriv
    rw [H1ZeroGrad.deriv_smul, sinMode_deriv, cosMode_val_eq, smul_smul]
  · rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
    change _ = E • (cosMode p n).val
    rw [cosMode_val_eq]

private def modeSol (p : BridgeParameters) (n : ℕ) : (memorylessOp p).domain :=
  ⟨modeSolRaw p n, modeSolRaw_mem_domain p n⟩

private lemma resolvent_imag_modeSol (p : BridgeParameters) (n : ℕ) :
    ((modeLam p n : ℂ) * Complex.I) • (modeSol p n : MemorylessPhaseSpace p) -
      memorylessOp p (modeSol p n) = modeRhs p n := by
  set lam := modeLam p n
  set k := modeFreq p n
  have hlam : 0 < lam := modeLam_pos p n
  have hk_eq : omega p * lam = k := omega_mul_modeLam p n
  have hkC_eq : ((omega p * lam : ℝ) : ℂ) = (k : ℂ) := congrArg Complex.ofReal hk_eq
  set A := coeffA p lam
  set B := coeffB p lam
  set C := coeffC p lam
  set D := coeffD p lam
  set E := coeffE p lam
  set U : (memorylessOp p).domain := modeSol p n
  have h_v : domVH1 U = ((lam : ℂ) * Complex.I * A) • cosMode p n :=
    domVH1_eq_of_val_eq (by
      rw [H1ZeroMeanGrad.val_smul]
      change _ = (((lam : ℂ) * Complex.I * A) • (cosMode p n).valZeroMean : L2Interval p.L)
      rw [H1ZeroMeanGrad.valZeroMean_coe])
  have h_Φ : domΦH1 U = ((lam : ℂ) * Complex.I * B) • cosMode p n :=
    domΦH1_eq_of_val_eq (by
      rw [H1ZeroMeanGrad.val_smul]
      change _ = (((lam : ℂ) * Complex.I * B) • (cosMode p n).valZeroMean : L2Interval p.L)
      rw [H1ZeroMeanGrad.valZeroMean_coe])
  have h_Ψ : domΨH1 U = ((lam : ℂ) * Complex.I * C) • sinMode p n :=
    domΨH1_eq_of_val_eq (by rw [H1ZeroGrad.val_smul]; rfl)
  have h_θ : domθH1 U = D • sinMode p n :=
    domθH1_eq_of_val_eq (by rw [H1ZeroGrad.val_smul]; rfl)
  have h_ux : domUxH1 U = -(A * (k : ℂ)) • sinMode p n :=
    domUxH1_eq_of_val_eq (by
      rw [H1ZeroGrad.val_smul]
      change _ = (A • cosMode p n).deriv
      rw [H1ZeroMeanGrad.deriv_smul, cosMode_deriv, smul_neg, neg_smul, smul_smul])
  have h_φx : domφxH1 U = -(B * (k : ℂ)) • sinMode p n :=
    domφxH1_eq_of_val_eq (by
      rw [H1ZeroGrad.val_smul]
      change _ = (B • cosMode p n).deriv
      rw [H1ZeroMeanGrad.deriv_smul, cosMode_deriv, smul_neg, neg_smul, smul_smul])
  have h_ψx : domψxW12 U = (C * (k : ℂ)) • cosW12 p n :=
    domψxW12_eq_of_value_eq (by
      rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
      change _ = (C • sinMode p n).deriv
      rw [H1ZeroGrad.deriv_smul, sinMode_deriv, cosMode_val_eq, smul_smul])
  have h_q : domQW12 U = E • cosW12 p n :=
    domQW12_eq_of_value_eq (by
      rw [← W12Complex.valueL_apply, map_smul, W12Complex.valueL_apply]
      change _ = E • (cosMode p n).val
      rw [cosMode_val_eq])
  rw [resolvent_imag_eq_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_v]; change ((lam : ℂ) * Complex.I) • (A • cosMode p n) - _ = 0
    rw [smul_smul, sub_self]
  · rw [h_ux]
    change ((lam : ℂ) * Complex.I * (p.ρ : ℂ)) •
        ((((lam : ℂ) * Complex.I * A) • (cosMode p n).valZeroMean : L2Interval p.L)) -
      (p.α : ℂ) • (-(A * (k : ℂ)) • sinMode p n).deriv -
      (p.β : ℂ) • ((B • cosMode p n).val - (A • cosMode p n).val) +
      (p.γ : ℂ) • ((((lam : ℂ) * Complex.I * A) • (cosMode p n).valZeroMean : L2Interval p.L)) =
      (p.ρ : ℂ) • (0 : L2Interval p.L)
    rw [H1ZeroMeanGrad.valZeroMean_coe, H1ZeroGrad.deriv_smul, sinMode_deriv,
      H1ZeroMeanGrad.val_smul, H1ZeroMeanGrad.val_smul]
    have hs := mode_scalar_eq2 p hlam
    rw [hkC_eq] at hs
    simp only [smul_smul, smul_zero, sub_eq_add_neg, ← neg_smul, ← add_smul]
    rw [← zero_smul ℂ (cosMode p n).val]
    congr 1
    dsimp only [A, B, k] at hs ⊢
    linear_combination hs
  · rw [h_Φ]; change ((lam : ℂ) * Complex.I) • (B • cosMode p n) - _ = 0
    rw [smul_smul, sub_self]
  · rw [h_φx, h_θ]
    change ((lam : ℂ) * Complex.I * (p.ρ₁ : ℂ)) •
        ((((lam : ℂ) * Complex.I * B) • (cosMode p n).valZeroMean : L2Interval p.L)) -
      (p.κ : ℂ) • ((-(B * (k : ℂ)) • sinMode p n).deriv + (C • sinMode p n).deriv) +
      (p.β : ℂ) • ((B • cosMode p n).val - (A • cosMode p n).val) +
      (p.m : ℂ) • (D • sinMode p n).deriv = (p.ρ₁ : ℂ) • (0 : L2Interval p.L)
    rw [H1ZeroMeanGrad.valZeroMean_coe, H1ZeroGrad.deriv_smul, H1ZeroGrad.deriv_smul,
      H1ZeroGrad.deriv_smul, sinMode_deriv, H1ZeroMeanGrad.val_smul, H1ZeroMeanGrad.val_smul]
    have hs := mode_scalar_eq4 p hlam
    rw [hkC_eq] at hs
    simp only [smul_smul, smul_zero, sub_eq_add_neg, ← neg_smul, ← add_smul]
    rw [← zero_smul ℂ (cosMode p n).val]
    congr 1
    dsimp only [A, B, C, D, k] at hs ⊢
    linear_combination hs
  · rw [h_Ψ]; change ((lam : ℂ) * Complex.I) • (C • sinMode p n) - _ = 0
    rw [smul_smul, sub_self]
  · rw [h_ψx]
    change ((lam : ℂ) * Complex.I * (p.ρ₂ : ℂ)) •
        (((lam : ℂ) * Complex.I * C) • (sinMode p n).val) -
      (p.b : ℂ) • W12Complex.deriv ((C * (k : ℂ)) • cosW12 p n) +
      (p.κ : ℂ) • ((B • cosMode p n).deriv + (C • sinMode p n).val) -
      (p.m : ℂ) • (D • (sinMode p n).val) = (p.ρ₂ : ℂ) • ((p.ρ₂⁻¹ : ℂ) • (sinMode p n).val)
    rw [W12Complex.deriv_smul, deriv_cosW12, ← sinMode_val_eq, H1ZeroMeanGrad.deriv_smul,
      cosMode_deriv, H1ZeroGrad.val_smul]
    have hs := mode_scalar_eq6 p hlam
    rw [hkC_eq] at hs
    simp only [smul_smul, sub_eq_add_neg, ← neg_smul, ← add_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr p.hρ₂.ne')]
    congr 1
    dsimp only [B, C, D, k] at hs ⊢
    linear_combination hs
  · rw [h_q, h_Φ]
    change ((lam : ℂ) * Complex.I * (p.ρ₃ : ℂ)) • (D • (sinMode p n).val) +
      W12Complex.deriv (E • cosW12 p n) +
      (p.m : ℂ) • ((((lam : ℂ) * Complex.I * B) • cosMode p n).deriv +
        ((lam : ℂ) * Complex.I * C) • (sinMode p n).val) = (p.ρ₃ : ℂ) • (0 : L2Interval p.L)
    rw [W12Complex.deriv_smul, deriv_cosW12, ← sinMode_val_eq, H1ZeroMeanGrad.deriv_smul,
      cosMode_deriv]
    have hs := mode_scalar_eq7 p hlam
    rw [hkC_eq] at hs
    simp only [smul_smul, smul_zero, ← neg_smul, ← add_smul]
    rw [← zero_smul ℂ (sinMode p n).val]
    congr 1
    dsimp only [B, C, D, E, k] at hs ⊢
    linear_combination hs
  · rw [h_θ]
    change ((lam : ℂ) * Complex.I * (p.τ : ℂ)) • (E • (cosMode p n).val) +
      (p.σ : ℂ) • (E • (cosMode p n).val) + (D • sinMode p n).deriv =
      (p.τ : ℂ) • (0 : L2Interval p.L)
    rw [H1ZeroGrad.deriv_smul, sinMode_deriv, smul_zero, smul_smul, smul_smul, smul_smul,
      ← add_smul, ← add_smul]
    have hs := mode_scalar_eq8 p lam
    rw [hkC_eq] at hs
    have hcoeff : ((lam : ℂ) * Complex.I * (p.τ : ℂ)) * E + (p.σ : ℂ) * E + D * (k : ℂ) = 0 := by
      linear_combination hs
    rw [hcoeff, zero_smul]

private lemma norm_modeSol_ge (p : BridgeParameters) (n : ℕ) :
    Real.sqrt (p.ρ₂ * p.L / 2) * (modeLam p n * ‖coeffC p (modeLam p n)‖) ≤
      ‖(modeSol p n : MemorylessPhaseSpace p)‖ := by
  have hΨ_sq := MemorylessPhaseSpace.norm_Ψ_sq_le (modeSol p n : MemorylessPhaseSpace p)
  have hΨ_norm : ‖(modeSol p n : MemorylessPhaseSpace p).Ψ‖ ^ 2 =
      (modeLam p n * ‖coeffC p (modeLam p n)‖) ^ 2 * (p.L / 2) := by
    change ‖((modeLam p n : ℂ) * Complex.I * coeffC p (modeLam p n)) • (sinMode p n).val‖ ^ 2 = _
    rw [norm_smul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (modeLam_pos p n).le, Complex.norm_I, mul_one, mul_pow,
      norm_sq_sinMode_val]
  have hsq : (Real.sqrt (p.ρ₂ * p.L / 2) * (modeLam p n * ‖coeffC p (modeLam p n)‖)) ^ 2 ≤
      ‖(modeSol p n : MemorylessPhaseSpace p)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity [p.hρ₂, p.hL])]
    rw [hΨ_norm] at hΨ_sq
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq

end ModeSequence

/-! ### 4. Asymptotic Analysis as $n \to \infty$ (Case 1 and Case 2) -/

section Asymptotics

private lemma tendsto_inv_modeLam (p : BridgeParameters) :
    Tendsto (fun n ↦ (modeLam p n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_modeLam_atTop p)

private lemma tendsto_inv_modeLam_sq (p : BridgeParameters) :
    Tendsto (fun n ↦ (modeLam p n ^ 2)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_inv_modeLam p).pow 2
  simpa only [zero_pow two_ne_zero, inv_pow] using h

private lemma tendsto_lam_sq_div_sigma_tau (p : BridgeParameters) :
    Tendsto (fun n ↦ modeLam p n ^ 2 / (p.σ ^ 2 + (modeLam p n * p.τ) ^ 2))
      atTop (𝓝 (p.τ ^ 2)⁻¹) := by
  have hden : Tendsto (fun n ↦ p.σ ^ 2 * (modeLam p n ^ 2)⁻¹ + p.τ ^ 2)
      atTop (𝓝 (p.τ ^ 2)) := by
    simpa only [mul_zero, zero_add] using
      (tendsto_const_nhds.mul (tendsto_inv_modeLam_sq p)).add tendsto_const_nhds
  have hinv := hden.inv₀ (sq_pos_of_pos p.hτ).ne'
  refine hinv.congr fun n ↦ ?_
  have hl : modeLam p n ≠ 0 := (modeLam_pos p n).ne'
  have hd : p.σ ^ 2 + (modeLam p n * p.τ) ^ 2 ≠ 0 := (denom_sigma_tau_pos p (modeLam p n)).ne'
  field_simp [hl, hd]

private lemma tendsto_lam_div_sigma_tau (p : BridgeParameters) :
    Tendsto (fun n ↦ modeLam p n / (p.σ ^ 2 + (modeLam p n * p.τ) ^ 2)) atTop (𝓝 0) := by
  have h := (tendsto_inv_modeLam p).mul (tendsto_lam_sq_div_sigma_tau p)
  rw [zero_mul] at h
  refine h.congr fun n ↦ ?_
  have hl : modeLam p n ≠ 0 := (modeLam_pos p n).ne'
  have hd : p.σ ^ 2 + (modeLam p n * p.τ) ^ 2 ≠ 0 := (denom_sigma_tau_pos p (modeLam p n)).ne'
  field_simp [hl, hd]

private lemma tendsto_inv_sigma_tau (p : BridgeParameters) :
    Tendsto (fun n ↦ (p.σ ^ 2 + (modeLam p n * p.τ) ^ 2)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_inv_modeLam_sq p).mul (tendsto_lam_sq_div_sigma_tau p)
  rw [zero_mul] at h
  refine h.congr fun n ↦ ?_
  have hl : modeLam p n ≠ 0 := (modeLam_pos p n).ne'
  have hd : p.σ ^ 2 + (modeLam p n * p.τ) ^ 2 ≠ 0 := (denom_sigma_tau_pos p (modeLam p n)).ne'
  field_simp [hl, hd]

private lemma tendsto_beta_sq_div_D0 (p : BridgeParameters) :
    Tendsto (fun n ↦ ((p.β ^ 2 : ℝ) : ℂ) / modeD0 p (modeLam p n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hub : Tendsto (fun n ↦ (p.β ^ 2 / p.γ) * (modeLam p n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_inv_modeLam p)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hub
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg p.β)]
  have hpos : 0 < modeLam p n * p.γ := mul_pos (modeLam_pos p n) p.hγ
  have hle : p.β ^ 2 / ‖modeD0 p (modeLam p n)‖ ≤ p.β ^ 2 / (modeLam p n * p.γ) :=
    div_le_div_of_nonneg_left (sq_nonneg p.β) hpos (norm_modeD0_ge p (modeLam_pos p n))
  calc p.β ^ 2 / ‖modeD0 p (modeLam p n)‖ ≤ p.β ^ 2 / (modeLam p n * p.γ) := hle
    _ = (p.β ^ 2 / p.γ) * (modeLam p n)⁻¹ := by
        have hγ : p.γ ≠ 0 := p.hγ.ne'
        have hl : modeLam p n ≠ 0 := (modeLam_pos p n).ne'
        field_simp [hγ, hl]

private lemma tendsto_ofReal_inv_modeLam_sq (p : BridgeParameters) :
    Tendsto (fun n ↦ (((modeLam p n ^ 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_modeLam_sq p)
  simpa only [Function.comp_def, Complex.ofReal_zero] using h

private lemma tendsto_modeP_div_sq (p : BridgeParameters) :
    Tendsto (fun n ↦ modeP p (modeLam p n) / ((modeLam p n : ℂ) ^ 2))
      atTop (𝓝 (-(p.ρ₁ : ℂ))) := by
  have h1 : Tendsto (fun n ↦ (p.β : ℂ) * (((modeLam p n ^ 2)⁻¹ : ℝ) : ℂ) - (p.ρ₁ : ℂ) -
      (((p.β ^ 2 : ℝ) : ℂ) / modeD0 p (modeLam p n)) * (((modeLam p n ^ 2)⁻¹ : ℝ) : ℂ))
      atTop (𝓝 (-(p.ρ₁ : ℂ))) := by
    have ht := (((tendsto_const_nhds (x := (p.β : ℂ))).mul (tendsto_ofReal_inv_modeLam_sq p)).sub
      (tendsto_const_nhds (x := (p.ρ₁ : ℂ)))).sub
      ((tendsto_beta_sq_div_D0 p).mul (tendsto_ofReal_inv_modeLam_sq p))
    simpa only [mul_zero, zero_sub, sub_zero] using ht
  refine h1.congr fun n ↦ ?_
  dsimp only [modeP]
  have hl : (modeLam p n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (modeLam_pos p n).ne'
  push_cast
  field_simp [hl]

private lemma tendsto_modeQ1_div_sq (p : BridgeParameters) :
    Tendsto (fun n ↦ modeQ1 p (modeLam p n) / ((modeLam p n : ℂ) ^ 2))
      atTop (𝓝 (((p.κ * (p.ρ₂ / p.b - p.ρ₁ / p.κ) : ℝ) : ℂ))) := by
  have hlim : -(p.ρ₁ : ℂ) + ((p.κ * omega p ^ 2 : ℝ) : ℂ) =
      ((p.κ * (p.ρ₂ / p.b - p.ρ₁ / p.κ) : ℝ) : ℂ) := by
    rw [omega_sq]
    have hκ : p.κ ≠ 0 := p.hκ.ne'
    have hb : p.b ≠ 0 := p.hb.ne'
    push_cast
    field_simp [hκ, hb]
    ring
  have h1 := (tendsto_modeP_div_sq p).add
    (tendsto_const_nhds (x := ((p.κ * omega p ^ 2 : ℝ) : ℂ)))
  rw [hlim] at h1
  refine h1.congr fun n ↦ ?_
  dsimp only [modeQ1]
  have hl : (modeLam p n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (modeLam_pos p n).ne'
  push_cast
  field_simp [hl]

private lemma tendsto_modeQ3 (p : BridgeParameters) :
    Tendsto (fun n ↦ modeQ3 p (modeLam p n))
      atTop (𝓝 (Complex.I * ((p.ρ₃ - p.ρ₂ / (p.b * p.τ) : ℝ) : ℂ))) := by
  have hre : Tendsto (fun n ↦
      p.σ * omega p ^ 2 * modeLam p n / (p.σ ^ 2 + (modeLam p n * p.τ) ^ 2)) atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := p.σ * omega p ^ 2) |>.mul (tendsto_lam_div_sigma_tau p)
    rw [mul_zero] at h
    exact h.congr fun n ↦ by ring
  have him : Tendsto (fun n ↦
      p.ρ₃ - p.τ * omega p ^ 2 * modeLam p n ^ 2 / (p.σ ^ 2 + (modeLam p n * p.τ) ^ 2))
      atTop (𝓝 (p.ρ₃ - p.ρ₂ / (p.b * p.τ))) := by
    have h := tendsto_const_nhds (x := p.ρ₃) |>.sub
      ((tendsto_const_nhds (x := p.τ * omega p ^ 2)).mul (tendsto_lam_sq_div_sigma_tau p))
    have hval : p.ρ₃ - p.τ * omega p ^ 2 * (p.τ ^ 2)⁻¹ = p.ρ₃ - p.ρ₂ / (p.b * p.τ) := by
      rw [omega_sq]
      have hτ : p.τ ≠ 0 := p.hτ.ne'
      have hb : p.b ≠ 0 := p.hb.ne'
      field_simp [hτ, hb]
    rw [hval] at h
    exact h.congr fun n ↦ by ring
  have hc := ((Complex.continuous_ofReal.tendsto 0).comp hre).add
    ((tendsto_const_nhds (x := Complex.I)).mul
      ((Complex.continuous_ofReal.tendsto _).comp him))
  simp only [Complex.ofReal_zero, zero_add] at hc
  refine hc.congr fun n ↦ ?_
  exact (modeQ3_eq_re_im p (modeLam p n)).symm

private lemma tendsto_coeffNumC_div_sq (p : BridgeParameters) :
    Tendsto (fun n ↦ coeffNumC p (modeLam p n) / ((modeLam p n : ℂ) ^ 2))
      atTop (𝓝 (Complex.I * (p.chi0 : ℂ))) := by
  have h1 := ((tendsto_modeQ1_div_sq p).mul (tendsto_modeQ3 p)).add
    (tendsto_const_nhds (x := Complex.I * ((p.m ^ 2 * omega p ^ 2 : ℝ) : ℂ)))
  have hlim : ((p.κ * (p.ρ₂ / p.b - p.ρ₁ / p.κ) : ℝ) : ℂ) *
        (Complex.I * ((p.ρ₃ - p.ρ₂ / (p.b * p.τ) : ℝ) : ℂ)) +
      Complex.I * ((p.m ^ 2 * omega p ^ 2 : ℝ) : ℂ) = Complex.I * (p.chi0 : ℂ) := by
    rw [BridgeParameters.chi0_def, omega_sq]
    push_cast
    ring
  rw [hlim] at h1
  refine h1.congr fun n ↦ ?_
  dsimp only [coeffNumC]
  have hl : (modeLam p n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (modeLam_pos p n).ne'
  push_cast
  field_simp [hl]

private lemma tendsto_modeQFactor (p : BridgeParameters) :
    Tendsto (fun n ↦ modeQFactor p (modeLam p n))
      atTop (𝓝 (Complex.I * (-(p.chi1 : ℂ)))) := by
  have hre : Tendsto (fun n ↦
      p.κ * p.σ * omega p ^ 2 * modeLam p n / (p.σ ^ 2 + (modeLam p n * p.τ) ^ 2))
      atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := p.κ * p.σ * omega p ^ 2) |>.mul
      (tendsto_lam_div_sigma_tau p)
    rw [mul_zero] at h
    exact h.congr fun n ↦ by ring
  have him : Tendsto (fun n ↦
      -p.chi1 + p.κ * omega p ^ 2 * p.σ ^ 2 / (p.τ * (p.σ ^ 2 + (modeLam p n * p.τ) ^ 2)))
      atTop (𝓝 (-p.chi1)) := by
    have h := tendsto_const_nhds (x := -p.chi1) |>.add
      ((tendsto_const_nhds (x := p.κ * omega p ^ 2 * p.σ ^ 2 / p.τ)).mul
        (tendsto_inv_sigma_tau p))
    rw [mul_zero, add_zero] at h
    refine h.congr fun n ↦ ?_
    rw [← div_eq_mul_inv, div_div]
  have hc := ((Complex.continuous_ofReal.tendsto 0).comp hre).add
    ((tendsto_const_nhds (x := Complex.I)).mul
      ((Complex.continuous_ofReal.tendsto _).comp him))
  simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_neg] at hc
  refine hc.congr fun n ↦ ?_
  exact (modeQFactor_eq_re_im p (modeLam p n)).symm

private lemma tendsto_det_div_sq (p : BridgeParameters) :
    Tendsto (fun n ↦ (modeMatrix p (modeLam p n)).det / ((modeLam p n : ℂ) ^ 2))
      atTop (𝓝 (Complex.I * ((p.ρ₁ * p.chi1 : ℝ) : ℂ))) := by
  have h := (tendsto_modeQFactor p).mul (tendsto_modeP_div_sq p)
  have hlim : Complex.I * -(p.chi1 : ℂ) * -(p.ρ₁ : ℂ) =
      Complex.I * ((p.ρ₁ * p.chi1 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hlim] at h
  refine h.congr fun n ↦ ?_
  rw [det_modeMatrix]
  ring

private lemma tendsto_lam_mul_norm_coeffC_case1 (p : BridgeParameters)
    (hχ0 : p.chi0 ≠ 0) (hχ1 : p.chi1 ≠ 0) :
    Tendsto (fun n ↦ modeLam p n * ‖coeffC p (modeLam p n)‖) atTop atTop := by
  have hden_ne : Complex.I * ((p.ρ₁ * p.chi1 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero p.hρ₁.ne' hχ1))
  have hC : Tendsto (fun n ↦ coeffC p (modeLam p n)) atTop
      (𝓝 ((Complex.I * (p.chi0 : ℂ)) / (Complex.I * ((p.ρ₁ * p.chi1 : ℝ) : ℂ)))) := by
    have hdiv := (tendsto_coeffNumC_div_sq p).div (tendsto_det_div_sq p) hden_ne
    refine hdiv.congr fun n ↦ ?_
    dsimp only [Pi.div_apply, coeffC]
    have hl : (modeLam p n : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (modeLam_pos p n).ne')
    exact div_div_div_cancel_right₀ hl _ _
  have hnormC : Tendsto (fun n ↦ ‖coeffC p (modeLam p n)‖) atTop
      (𝓝 ‖(Complex.I * (p.chi0 : ℂ)) / (Complex.I * ((p.ρ₁ * p.chi1 : ℝ) : ℂ))‖) :=
    hC.norm
  have hpos : 0 < ‖(Complex.I * (p.chi0 : ℂ)) / (Complex.I * ((p.ρ₁ * p.chi1 : ℝ) : ℂ))‖ := by
    rw [norm_pos_iff]
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hχ0)) hden_ne
  exact (tendsto_modeLam_atTop p).atTop_mul_pos hpos hnormC

private lemma tendsto_lam_mul_modeQFactor_case2 (p : BridgeParameters) (hχ1 : p.chi1 = 0) :
    Tendsto (fun n ↦ (modeLam p n : ℂ) * modeQFactor p (modeLam p n))
      atTop (𝓝 ((p.κ * p.σ * omega p ^ 2 / p.τ ^ 2 : ℝ) : ℂ)) := by
  have hre : Tendsto (fun n ↦
      p.κ * p.σ * omega p ^ 2 * modeLam p n ^ 2 / (p.σ ^ 2 + (modeLam p n * p.τ) ^ 2))
      atTop (𝓝 (p.κ * p.σ * omega p ^ 2 / p.τ ^ 2)) := by
    have h := tendsto_const_nhds (x := p.κ * p.σ * omega p ^ 2) |>.mul
      (tendsto_lam_sq_div_sigma_tau p)
    have hval : p.κ * p.σ * omega p ^ 2 * (p.τ ^ 2)⁻¹ = p.κ * p.σ * omega p ^ 2 / p.τ ^ 2 := by
      ring
    rw [hval] at h
    exact h.congr fun n ↦ by ring
  have him : Tendsto (fun n ↦
      p.κ * omega p ^ 2 * p.σ ^ 2 * modeLam p n / (p.τ * (p.σ ^ 2 + (modeLam p n * p.τ) ^ 2)))
      atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := p.κ * omega p ^ 2 * p.σ ^ 2 / p.τ) |>.mul
      (tendsto_lam_div_sigma_tau p)
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    rw [div_mul_div_comm]
  have hc := ((Complex.continuous_ofReal.tendsto _).comp hre).add
    ((tendsto_const_nhds (x := Complex.I)).mul
      ((Complex.continuous_ofReal.tendsto 0).comp him))
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hc
  refine hc.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [modeQFactor_eq_re_im, hχ1, neg_zero, zero_add]
  push_cast
  ring

private lemma tendsto_det_div_lam_case2 (p : BridgeParameters) (hχ1 : p.chi1 = 0) :
    Tendsto (fun n ↦ (modeMatrix p (modeLam p n)).det / (modeLam p n : ℂ))
      atTop (𝓝 (-((p.κ * p.ρ₁ * p.σ * omega p ^ 2 / p.τ ^ 2 : ℝ) : ℂ))) := by
  have h := (tendsto_lam_mul_modeQFactor_case2 p hχ1).mul (tendsto_modeP_div_sq p)
  have hlim : ((p.κ * p.σ * omega p ^ 2 / p.τ ^ 2 : ℝ) : ℂ) * -(p.ρ₁ : ℂ) =
      -((p.κ * p.ρ₁ * p.σ * omega p ^ 2 / p.τ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hlim] at h
  refine h.congr fun n ↦ ?_
  rw [det_modeMatrix]
  have hl : (modeLam p n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (modeLam_pos p n).ne'
  field_simp [hl]

private lemma tendsto_lam_mul_norm_coeffC_case2 (p : BridgeParameters)
    (hχ0 : p.chi0 ≠ 0) (hχ1 : p.chi1 = 0) :
    Tendsto (fun n ↦ modeLam p n * ‖coeffC p (modeLam p n)‖) atTop atTop := by
  have hden_real : 0 < p.κ * p.ρ₁ * p.σ * omega p ^ 2 / p.τ ^ 2 := by
    have := p.hκ; have := p.hρ₁; have := p.hσ; have := omega_pos p; have := p.hτ
    positivity
  have hden_ne : -((p.κ * p.ρ₁ * p.σ * omega p ^ 2 / p.τ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hden_real.ne')
  have hCdiv : Tendsto (fun n ↦ coeffC p (modeLam p n) / (modeLam p n : ℂ)) atTop
      (𝓝 ((Complex.I * (p.chi0 : ℂ)) /
        -((p.κ * p.ρ₁ * p.σ * omega p ^ 2 / p.τ ^ 2 : ℝ) : ℂ))) := by
    have hdiv := (tendsto_coeffNumC_div_sq p).div (tendsto_det_div_lam_case2 p hχ1) hden_ne
    refine hdiv.congr fun n ↦ ?_
    dsimp only [Pi.div_apply, coeffC]
    have hl : (modeLam p n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (modeLam_pos p n).ne'
    field_simp [hl]
  have hnorm_div : Tendsto (fun n ↦ ‖coeffC p (modeLam p n)‖ / modeLam p n) atTop
      (𝓝 ‖(Complex.I * (p.chi0 : ℂ)) /
        -((p.κ * p.ρ₁ * p.σ * omega p ^ 2 / p.τ ^ 2 : ℝ) : ℂ)‖) := by
    refine hCdiv.norm.congr fun n ↦ ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (modeLam_pos p n).le]
  have hpos : 0 < ‖(Complex.I * (p.chi0 : ℂ)) /
      -((p.κ * p.ρ₁ * p.σ * omega p ^ 2 / p.τ ^ 2 : ℝ) : ℂ)‖ := by
    rw [norm_pos_iff]
    exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hχ0)) hden_ne
  have hC_top : Tendsto (fun n ↦ ‖coeffC p (modeLam p n)‖) atTop atTop := by
    refine ((tendsto_modeLam_atTop p).atTop_mul_pos hpos hnorm_div).congr fun n ↦ ?_
    exact mul_div_cancel₀ _ (modeLam_pos p n).ne'
  exact (tendsto_modeLam_atTop p).atTop_mul_atTop₀ hC_top

private lemma tendsto_norm_modeSol_atTop (p : BridgeParameters) (hχ0 : p.chi0 ≠ 0) :
    Tendsto (fun n ↦ ‖(modeSol p n : MemorylessPhaseSpace p)‖) atTop atTop := by
  have hlamC : Tendsto (fun n ↦ modeLam p n * ‖coeffC p (modeLam p n)‖) atTop atTop := by
    by_cases hχ1 : p.chi1 = 0
    · exact tendsto_lam_mul_norm_coeffC_case2 p hχ0 hχ1
    · exact tendsto_lam_mul_norm_coeffC_case1 p hχ0 hχ1
  have hc_pos : 0 < Real.sqrt (p.ρ₂ * p.L / 2) :=
    Real.sqrt_pos.mpr (by positivity [p.hρ₂, p.hL])
  exact tendsto_atTop_mono (norm_modeSol_ge p) (hlamC.const_mul_atTop hc_pos)

end Asymptotics

/-! ### 5. Non-Exponential Stability Theorem -/

section MainResults

/-- **Unboundedness of the imaginary-axis resolvent of $\mathcal{A}_1$**: whenever $\chi_0 \neq
0$, there exist
frequencies $\lambda_n \to \infty$, a uniformly bounded forcing sequence $F_n \in \mathcal{H}_1$,
and domain solutions $U_n \in \mathcal{D}(\mathcal{A}_1)$ to
$(i\lambda_n I - \mathcal{A}_1) U_n = F_n$ with $\|U_n\|_{\mathcal{H}_1} \to \infty$. -/
theorem tendsto_norm_resolvent_memorylessOp_atTop (p : BridgeParameters) (hχ : p.chi0 ≠ 0) :
    ∃ (lam : ℕ → ℝ) (F : ℕ → MemorylessPhaseSpace p) (U : ℕ → (memorylessOp p).domain),
      Tendsto lam atTop atTop ∧
      (∃ B : ℝ, ∀ n, ‖F n‖ ≤ B) ∧
      (∀ n, ((lam n : ℂ) * Complex.I) • (U n : MemorylessPhaseSpace p) -
        memorylessOp p (U n) = F n) ∧
      Tendsto (fun n ↦ ‖(U n : MemorylessPhaseSpace p)‖) atTop atTop :=
  ⟨modeLam p, modeRhs p, modeSol p, tendsto_modeLam_atTop p,
    ⟨Real.sqrt (p.L / (2 * p.ρ₂)), fun n ↦ (norm_modeRhs_eq p n).le⟩,
    resolvent_imag_modeSol p, tendsto_norm_modeSol_atTop p hχ⟩

/-- **Non-exponential stability under $\chi_0 \neq 0$**: if $\chi_0 \neq 0$, the contraction
semigroup `memorylessSemigroup p` generated by $\mathcal{A}_1$ is not uniformly exponentially
stable. -/
theorem not_isUniformlyExponentiallyStable_memoryless_of_chi0_ne_zero
    (p : BridgeParameters) (hχ : p.chi0 ≠ 0) :
    ¬ (memorylessSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  intro hexp
  have hgp :=
    (Semigroups.ContractionSemigroup.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag
      (memorylessSemigroup p) (memorylessSemigroup_isComplexLinear p)).mp hexp
  rw [memorylessSemigroup_complexGenerator p] at hgp
  obtain ⟨hmem, K, hK⟩ := hgp
  obtain ⟨lam, F, U, -, ⟨B, hB⟩, hEq, hU_top⟩ := tendsto_norm_resolvent_memorylessOp_atTop p hχ
  have hbound : ∀ n, ‖(U n : MemorylessPhaseSpace p)‖ ≤ max K 0 * max B 0 := fun n ↦ by
    have hres : (memorylessOp p).resolvent ((lam n : ℂ) * Complex.I) (F n) =
        (U n : MemorylessPhaseSpace p) := by
      rw [← hEq n]
      exact LinearPMap.resolvent_smul_sub_apply (hmem (lam n)) (U n)
    calc ‖(U n : MemorylessPhaseSpace p)‖
        = ‖(memorylessOp p).resolvent ((lam n : ℂ) * Complex.I) (F n)‖ := by rw [hres]
      _ ≤ ‖(memorylessOp p).resolvent ((lam n : ℂ) * Complex.I)‖ * ‖F n‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ max K 0 * max B 0 :=
          mul_le_mul ((hK (lam n)).trans (le_max_left K 0)) ((hB n).trans (le_max_left B 0))
            (norm_nonneg _) (le_max_right K 0)
  obtain ⟨n, hn⟩ := (hU_top.eventually (Filter.eventually_gt_atTop (max K 0 * max B 0))).exists
  linarith [hbound n]

/-- **Non-exponential stability of the memoryless thermoelastic suspension bridge system**: if
either $\chi_0 \neq 0$, or $\chi_0 = 0$ and
$\chi_1 = 0$, then the $C_0$-semigroup $\{e^{t\mathcal{A}_1}\}_{t \ge 0}$ generated by
$\mathcal{A}_1$ is not uniformly exponentially stable. -/
theorem nonExponentialStability_memoryless (p : BridgeParameters)
    (hχ : p.chi0 ≠ 0 ∨ (p.chi0 = 0 ∧ p.chi1 = 0)) :
    ¬ (memorylessSemigroup p).toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  rcases hχ with hχ0 | hboth
  · exact not_isUniformlyExponentiallyStable_memoryless_of_chi0_ne_zero p hχ0
  · exact (p.not_chi0_eq_zero_and_chi1_eq_zero hboth).elim

/-- Concrete Case 1 ($\chi_0 \neq 0$, $\chi_1 \neq 0$) witness of non-exponential stability on
`BridgeParameters.unitEqualSpeeds`. -/
theorem not_isUniformlyExponentiallyStable_unitEqualSpeeds :
    ¬ ((memorylessSemigroup BridgeParameters.unitEqualSpeeds).toStronglyContinuousSemigroup
      ).IsUniformlyExponentiallyStable :=
  nonExponentialStability_memoryless BridgeParameters.unitEqualSpeeds
    (Or.inl BridgeParameters.unitEqualSpeeds_chi0_ne_zero)

/-- Concrete Case 2 ($\chi_0 \neq 0$, $\chi_1 = 0$) witness of non-exponential stability on
`BridgeParameters.unequalChi0NeChi1Zero`. -/
theorem not_isUniformlyExponentiallyStable_unequalChi0NeChi1Zero :
    ¬ ((memorylessSemigroup BridgeParameters.unequalChi0NeChi1Zero).toStronglyContinuousSemigroup
      ).IsUniformlyExponentiallyStable :=
  nonExponentialStability_memoryless BridgeParameters.unequalChi0NeChi1Zero
    (Or.inl BridgeParameters.unequalChi0NeChi1Zero_chi0_ne_zero)

end MainResults

end Papers.arxiv_2606_12786

end
