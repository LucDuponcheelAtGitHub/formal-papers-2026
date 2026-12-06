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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2601_00284.Preliminaries

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Probability.Moments.Basic

/-!
# Stationary $L^2(\mathcal{Q})$ Processes, Spectral Density Operators, Cospectrum, and Quadspectrum

This module formalizes the second-order stationary functional time series setting, Assumption 1,
the spectral density operator $F^X(\theta)$ and kernel $f^X(\theta)$, the cospectrum
$p^X(\theta)$, the quadspectrum $q^X(\theta)$, and Hermitian symmetry (Remark 3.1, part 1) from
Section 2 of Neda Mohammadi, Soham Sarkar, and Piotr Kokoszka, *"Deep learning estimation of the
spectral density of functional time series on large domains"* (`arXiv:2601.00284v1`).

## Main declarations

* `L2QProcess`: $L^2(\mathcal{Q})$-valued weakly stationary process $\{X_t\}_{t \in \mathbb{Z}}$
  with constant mean `mean` and lag-$h$ autocovariance kernel $c_h \in L^2(\mathcal{Q} \times
  \mathcal{Q})$.
* `autocovKernel`, `autocovOp`: the lag-$h$ autocovariance kernel $c_h$ and integral operator
  $C_h = \mathcal{K}_{c_h}$.
* `IsMeanZeroWeaklyStationary`, `IsRealValuedProcess`: mean-zero and real-valued trajectory
  conditions.
* `SummableAutocovKernel`: Assumption 1 (Assumption 2.1),
  $\sum_{h \in \mathbb{Z}} \|c_h\|_{L^2(\mathcal{Q} \times \mathcal{Q})} < \infty$.
* `spectralDensityKernel`, `spectralDensityOp`: the spectral density kernel
  $f^X(\theta) = \frac{1}{2\pi} \sum_{h \in \mathbb{Z}} c_h e^{-\mi h \theta}$ and operator
  $F^X(\theta) = \mathcal{K}_{f^X(\theta)}$.
* `cospectrum`, `quadspectrum`: the cospectrum $p^X(\theta)$ and quadspectrum $q^X(\theta)$, with
  $f^X(\theta) = p^X(\theta) - \mi q^X(\theta)$ and reality for real-valued processes.
* `isSelfAdjointKernel_spectralDensityKernel`, `isNonnegDefiniteKernel_spectralDensityKernel`,
  `continuous_spectralDensityKernel`, `spectralDensityKernel_neg`: self-adjointness, non-negative
  definiteness, norm-continuity in $\theta \in \mathbb{R}$, and conjugate symmetry.

## Source correspondence

* `spectral_NN.tex` (Section 2, lines 300–353; Remark 3.1, lines 616–627):
  - Assumption 1 (Assumption 2.1): `SummableAutocovKernel`, `IsMeanZeroWeaklyStationary`,
    `IsRealValuedProcess`
  - Eq. (2.1): `spectralDensityKernel`, `spectralDensityOp`, `hasSum_spectralDensityKernel`,
    `hasSum_spectralDensityOp`
  - Eq. (2.2): `cospectrum`, `hasSum_cospectrum`
  - Eq. (2.3): `quadspectrum`, `hasSum_quadspectrum`
  - Remark 3.1 (part 1): `spectralDensityKernel_neg`, `spectralDensityOp_neg`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

/-! ### Section 1: $L^2(\mathcal{Q})$ Stationary Processes and Autocovariance Kernels -/

section ProcessDefinitions

/-- An $L^2(\mathcal{Q})$-valued weakly stationary stochastic process $\{X_t\}_{t \in \mathbb{Z}}$
on a measure space $(\Omega, \mathcal{F}, \mu)$ with finite second moments $\mathbb{E}\|X_t\|^2 <
\infty$, constant mean element $\mu_X \in L^2(\mathcal{Q})$, and lag-$h$ autocovariance kernels
$c_h = \mathbb{E}[(X_{t+h} - \mu_X) \otimes (X_t - \mu_X)] \in L^2(\mathcal{Q} \times
\mathcal{Q})$. -/
structure L2QProcess {d : ℕ} (Q : Set (EuclideanDomain d))
    (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Process trajectories $X_t(\omega) \in L^2(\mathcal{Q})$ indexed by $t \in \mathbb{Z}$. -/
  X : ℤ → Ω → L2Q Q
  /-- Every marginal $X_t$ belongs to $L^2(\mu; L^2(\mathcal{Q}))$. -/
  memLp_X : ∀ t : ℤ, MemLp (X t) 2 μ
  /-- Common mean $\mathbb{E}[X_t] \in L^2(\mathcal{Q})$. -/
  mean : L2Q Q
  /-- Constant expectation $\mathbb{E}[X_t] = \mathrm{mean}$ for all $t \in \mathbb{Z}$. -/
  integral_X : ∀ t : ℤ, ∫ ω, X t ω ∂μ = mean
  /-- Lag-$h$ autocovariance kernel $c_h \in L^2(\mathcal{Q} \times \mathcal{Q})$. -/
  autocov : ℤ → L2QQ Q
  /-- Bochner integral representation $c_h = \mathbb{E}[(X_{t+h} - \mathrm{mean}) \otimes
  (X_t - \mathrm{mean})]$ independent of $t \in \mathbb{Z}$. -/
  autocov_eq_integral : ∀ t h : ℤ,
    autocov h = ∫ ω, tensorKernel (X (t + h) ω - mean) (X t ω - mean) ∂μ
  /-- Bochner integrability of $(X_{t+h} - \mathrm{mean}) \otimes (X_t - \mathrm{mean})$. -/
  integrable_tensorKernel : ∀ t h : ℤ,
    Integrable (fun ω ↦ tensorKernel (X (t + h) ω - mean) (X t ω - mean)) μ

/-- The lag-$h$ autocovariance kernel $c_h \in L^2(\mathcal{Q} \times \mathcal{Q})$. -/
@[expose]
def autocovKernel {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (P : L2QProcess Q Ω μ) (h : ℤ) : L2QQ Q :=
  P.autocov h

theorem autocovKernel_def {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (P : L2QProcess Q Ω μ) (h : ℤ) :
    autocovKernel P h = P.autocov h := by rfl

/-- The lag-$h$ autocovariance operator $C_h = \mathcal{K}_{c_h} : L^2(\mathcal{Q}) \to
L^2(\mathcal{Q})$. -/
@[expose]
noncomputable def autocovOp {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (P : L2QProcess Q Ω μ) (h : ℤ) : L2Q Q →L[ℂ] L2Q Q :=
  kernelCLM (autocovKernel P h)

theorem autocovOp_def {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (P : L2QProcess Q Ω μ) (h : ℤ) :
    autocovOp P h = kernelCLM (autocovKernel P h) := by rfl

@[simp]
theorem hilbertSchmidtNorm_autocovOp {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (P : L2QProcess Q Ω μ) (h : ℤ) :
    (autocovOp P h).hilbertSchmidtNorm = ‖autocovKernel P h‖ :=
  hilbertSchmidtNorm_kernelCLM (autocovKernel P h)

/-- Weakly stationary mean-zero condition: $\mathbb{E}[X_t] = 0$ for all $t \in \mathbb{Z}$. -/
@[expose]
def IsMeanZeroWeaklyStationary {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (P : L2QProcess Q Ω μ) : Prop :=
  P.mean = 0

@[simp]
theorem isMeanZeroWeaklyStationary_iff {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (P : L2QProcess Q Ω μ) :
    IsMeanZeroWeaklyStationary P ↔ P.mean = 0 := by rfl

/-- Real-valuedness of an $L^2(\mathcal{Q})$ process: every trajectory satisfies
$\overline{X_t(\omega)} = X_t(\omega)$ in $L^2(\mathcal{Q})$. -/
@[expose]
def IsRealValuedProcess {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (P : L2QProcess Q Ω μ) : Prop :=
  ∀ t : ℤ, ∀ ω : Ω, star (P.X t ω) = P.X t ω

theorem isRealValuedProcess_iff {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} (P : L2QProcess Q Ω μ) :
    IsRealValuedProcess P ↔ ∀ t : ℤ, ∀ ω : Ω, star (P.X t ω) = P.X t ω := by rfl

end ProcessDefinitions

/-! ### Section 2: Autocovariance Properties and Assumption 1 -/

section AutocovarianceProperties

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}

/-- Centered second moment $\mathbb{E}\|X_0 - \mathrm{mean}\|^2$. -/
@[expose]
noncomputable def varianceL2Q (P : L2QProcess Q Ω μ) : ℝ :=
  ∫ ω, ‖P.X 0 ω - P.mean‖ ^ 2 ∂μ

theorem varianceL2Q_def (P : L2QProcess Q Ω μ) :
    varianceL2Q P = ∫ ω, ‖P.X 0 ω - P.mean‖ ^ 2 ∂μ := by rfl

theorem integrable_norm_sq_sub_mean (P : L2QProcess Q Ω μ) (t : ℤ) [IsFiniteMeasure μ] :
    Integrable (fun ω ↦ ‖P.X t ω - P.mean‖ ^ 2) μ :=
  ((P.memLp_X t).sub (memLp_const P.mean)).integrable_norm_pow two_ne_zero

theorem integrable_norm_sq_X (P : L2QProcess Q Ω μ) (t : ℤ) :
    Integrable (fun ω ↦ ‖P.X t ω‖ ^ 2) μ :=
  (P.memLp_X t).integrable_norm_pow two_ne_zero

theorem autocovKernel_eq_integral_of_mean_zero {P : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary P) (t h : ℤ) :
    autocovKernel P h = ∫ ω, tensorKernel (P.X (t + h) ω) (P.X t ω) ∂μ := by
  have hm : P.mean = 0 := h0
  rw [autocovKernel_def, P.autocov_eq_integral t h]
  simp only [hm, sub_zero]

/-- Continuous linear evaluation of the inner product $\langle \cdot, K \rangle_{\mathcal{S}}$
inside the Bochner integral defining `autocovKernel`:
$\langle c_h, K \rangle_{\mathcal{S}} = \mathbb{E}[\langle (X_{t+h} - \mu) \otimes (X_t - \mu),
K \rangle_{\mathcal{S}}]$. -/
theorem hsInner_autocovKernel_eq_integral (P : L2QProcess Q Ω μ) (t h : ℤ) (K : L2QQ Q) :
    hsInner (autocovKernel P h) K =
      ∫ ω, hsInner (tensorKernel (P.X (t + h) ω - P.mean) (P.X t ω - P.mean)) K ∂μ := by
  rw [hsInner_def, autocovKernel_def, P.autocov_eq_integral t h]
  have hcomm := (innerSL ℂ K).integral_comp_comm (P.integrable_tensorKernel t h)
  change ⟪K, ∫ ω, tensorKernel (P.X (t + h) ω - P.mean) (P.X t ω - P.mean) ∂μ⟫_ℂ = _
  rw [← innerSL_apply_apply ℂ K, ← hcomm]
  rfl

/-- Bilinear inner-product identity for the autocovariance operator:
$\langle C_h g, f \rangle = \mathbb{E}[\langle X_{t+h} - \mu, f \rangle
\langle g, X_t - \mu \rangle]$. -/
theorem l2Inner_autocovOp_eq_integral (P : L2QProcess Q Ω μ) (t h : ℤ) (f g : L2Q Q) :
    l2Inner (autocovOp P h g) f =
      ∫ ω, l2Inner (P.X (t + h) ω - P.mean) f * l2Inner g (P.X t ω - P.mean) ∂μ := by
  rw [autocovOp_def, l2Inner_kernelCLM, hsInner_autocovKernel_eq_integral P t h (tensorKernel f g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [hsInner_tensorKernel, star_l2Inner]

theorem l2Inner_autocovOp_eq_integral_of_mean_zero {P : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary P) (t h : ℤ) (f g : L2Q Q) :
    l2Inner (autocovOp P h g) f =
      ∫ ω, l2Inner (P.X (t + h) ω) f * l2Inner g (P.X t ω) ∂μ := by
  have hm : P.mean = 0 := h0
  rw [l2Inner_autocovOp_eq_integral P t h f g]
  simp only [hm, sub_zero]

/-- Adjoint relation between lag $h$ and lag $-h$ autocovariance operators:
$\langle C_{-h} g, f \rangle = \langle g, C_h f \rangle$. -/
theorem l2Inner_autocovOp_neg (P : L2QProcess Q Ω μ) (h : ℤ) (f g : L2Q Q) :
    l2Inner (autocovOp P (-h) g) f = l2Inner g (autocovOp P h f) := by
  rw [l2Inner_autocovOp_eq_integral P h (-h) f g, add_neg_cancel,
    ← star_l2Inner (autocovOp P h f) g, l2Inner_autocovOp_eq_integral P 0 h g f, zero_add]
  have hint : Integrable (fun ω ↦
      l2Inner (P.X h ω - P.mean) g * l2Inner f (P.X 0 ω - P.mean)) μ := by
    have h1 := ((innerSL ℂ (tensorKernel g f)).integrable_comp (P.integrable_tensorKernel 0 h))
    refine h1.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, innerSL_apply_apply]
    rw [zero_add, ← hsInner_def, hsInner_tensorKernel, star_l2Inner]
  have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  change ∫ ω, l2Inner (P.X 0 ω - P.mean) f * l2Inner g (P.X h ω - P.mean) ∂μ =
      star (∫ ω, l2Inner (P.X h ω - P.mean) g * l2Inner f (P.X 0 ω - P.mean) ∂μ)
  have hconj' : ∫ ω, star (l2Inner (P.X h ω - P.mean) g * l2Inner f (P.X 0 ω - P.mean)) ∂μ =
      star (∫ ω, l2Inner (P.X h ω - P.mean) g * l2Inner f (P.X 0 ω - P.mean) ∂μ) := hconj
  rw [← hconj']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [star_mul', star_l2Inner, star_l2Inner, mul_comm]

private noncomputable def starL2QQ (Q : Set (EuclideanDomain d)) : L2QQ Q →L[ℝ] L2QQ Q :=
  (starL' ℝ (A := L2QQ Q)).toContinuousLinearMap

/-- Real-valued trajectories yield real-valued autocovariance kernels
($\overline{c_h} = c_h$ in $L^2(\mathcal{Q} \times \mathcal{Q})$) when `star P.mean = P.mean`. -/
theorem star_autocovKernel_of_star_mean (P : L2QProcess Q Ω μ) (hreal : IsRealValuedProcess P)
    (hmean : star P.mean = P.mean) (h : ℤ) :
    star (autocovKernel P h) = autocovKernel P h := by
  rw [autocovKernel_def, P.autocov_eq_integral 0 h, zero_add]
  have hint : Integrable (fun ω ↦ tensorKernel (P.X h ω - P.mean) (P.X 0 ω - P.mean)) μ := by
    simpa only [zero_add] using P.integrable_tensorKernel 0 h
  have hstar_comm := (starL2QQ Q).integral_comp_comm hint
  change star (∫ ω, tensorKernel (P.X h ω - P.mean) (P.X 0 ω - P.mean) ∂μ) =
      ∫ ω, tensorKernel (P.X h ω - P.mean) (P.X 0 ω - P.mean) ∂μ
  have hstar_comm' : ∫ ω, star (tensorKernel (P.X h ω - P.mean) (P.X 0 ω - P.mean)) ∂μ =
      star (∫ ω, tensorKernel (P.X h ω - P.mean) (P.X 0 ω - P.mean) ∂μ) := hstar_comm
  rw [← hstar_comm']
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [star_tensorKernel, star_sub, star_sub, hreal h ω, hreal 0 ω, hmean]

theorem star_autocovKernel {P : L2QProcess Q Ω μ} (h0 : IsMeanZeroWeaklyStationary P)
    (hreal : IsRealValuedProcess P) (h : ℤ) :
    star (autocovKernel P h) = autocovKernel P h :=
  star_autocovKernel_of_star_mean P hreal (by rw [h0, star_zero]) h

/-- **Assumption 1**: the autocovariance operators $\{C_h\}_{h \in
\mathbb{Z}}$ satisfy $\sum_{h \in \mathbb{Z}} \|C_h\|_{\mathcal{S}} < \infty$ (equivalently
$\sum_{h \in \mathbb{Z}} \|c_h\|_{L^2(\mathcal{Q} \times \mathcal{Q})} < \infty$). -/
@[expose]
def SummableAutocovKernel (P : L2QProcess Q Ω μ) : Prop :=
  Summable fun h : ℤ ↦ ‖autocovKernel P h‖

theorem summableAutocovKernel_iff {P : L2QProcess Q Ω μ} :
    SummableAutocovKernel P ↔ Summable fun h : ℤ ↦ ‖autocovKernel P h‖ := by rfl

theorem summableAutocovKernel_iff_hsNorm {P : L2QProcess Q Ω μ} :
    SummableAutocovKernel P ↔ Summable fun h : ℤ ↦ (autocovOp P h).hilbertSchmidtNorm := by
  simp only [summableAutocovKernel_iff, hilbertSchmidtNorm_autocovOp]

/-- Non-negative definiteness of finite-time covariance quadratic forms:
$\sum_{j, k \in s} \langle C_{j - k} g_k, g_j \rangle$ is real and $\ge 0$ for any finite family
$g : s \to L^2(\mathcal{Q})$. -/
theorem re_sum_l2Inner_autocovOp_nonneg (P : L2QProcess Q Ω μ) (s : Finset ℤ)
    (g : ℤ → L2Q Q) :
    0 ≤ (∑ j ∈ s, ∑ k ∈ s, l2Inner (autocovOp P (j - k) (g k)) (g j)).re := by
  have heq : ∀ j k : ℤ,
      l2Inner (autocovOp P (j - k) (g k)) (g j) =
        ∫ ω, l2Inner (P.X j ω - P.mean) (g j) * l2Inner (g k) (P.X k ω - P.mean) ∂μ := by
    intro j k
    have hj := l2Inner_autocovOp_eq_integral P k (j - k) (g j) (g k)
    rwa [add_sub_cancel] at hj
  have hint : ∀ j k : ℤ, Integrable
      (fun ω ↦ l2Inner (P.X j ω - P.mean) (g j) * l2Inner (g k) (P.X k ω - P.mean)) μ := by
    intro j k
    have hj := (innerSL ℂ (tensorKernel (g j) (g k))).integrable_comp
      (P.integrable_tensorKernel k (j - k))
    refine hj.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Function.comp_apply, innerSL_apply_apply]
    rw [add_sub_cancel, ← hsInner_def, hsInner_tensorKernel, star_l2Inner]
  have hsum_prod : Integrable (fun ω ↦ ∑ p ∈ s ×ˢ s,
      l2Inner (P.X p.1 ω - P.mean) (g p.1) * l2Inner (g p.2) (P.X p.2 ω - P.mean)) μ :=
    integrable_finsetSum (s ×ˢ s) fun p _ ↦ hint p.1 p.2
  have hre_comm := Complex.reCLM.integral_comp_comm hsum_prod
  have hint_eq : ∑ j ∈ s, ∑ k ∈ s, l2Inner (autocovOp P (j - k) (g k)) (g j) =
      ∫ ω, ∑ p ∈ s ×ˢ s,
        l2Inner (P.X p.1 ω - P.mean) (g p.1) * l2Inner (g p.2) (P.X p.2 ω - P.mean) ∂μ := by
    simp_rw [heq]
    rw [← Finset.sum_product']
    exact (integral_finsetSum (s ×ˢ s) fun p _ ↦ hint p.1 p.2).symm
  rw [hint_eq]
  change 0 ≤ Complex.reCLM (∫ ω, ∑ p ∈ s ×ˢ s,
      l2Inner (P.X p.1 ω - P.mean) (g p.1) * l2Inner (g p.2) (P.X p.2 ω - P.mean) ∂μ)
  rw [← hre_comm]
  refine integral_nonneg fun ω ↦ ?_
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  have hprod_sum : ∑ p ∈ s ×ˢ s,
      l2Inner (P.X p.1 ω - P.mean) (g p.1) * l2Inner (g p.2) (P.X p.2 ω - P.mean) =
      ∑ j ∈ s, ∑ k ∈ s,
        l2Inner (P.X j ω - P.mean) (g j) * l2Inner (g k) (P.X k ω - P.mean) :=
    Finset.sum_product' (s := s) (t := s)
      (f := fun j k ↦ l2Inner (P.X j ω - P.mean) (g j) * l2Inner (g k) (P.X k ω - P.mean))
  have hfact : ∑ j ∈ s, ∑ k ∈ s,
      l2Inner (P.X j ω - P.mean) (g j) * l2Inner (g k) (P.X k ω - P.mean) =
      (∑ j ∈ s, l2Inner (P.X j ω - P.mean) (g j)) *
        starRingEnd ℂ (∑ k ∈ s, l2Inner (P.X k ω - P.mean) (g k)) := by
    simp_rw [map_sum, conj_l2Inner, Finset.sum_mul, Finset.mul_sum]
  rw [hprod_sum, hfact, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

end AutocovarianceProperties

/-! ### Section 3: Spectral Density Kernel, Operator, Cospectrum, and Quadspectrum -/

section SpectralDensityDefinitions

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}

/-- Fourier weight $\frac{1}{2\pi} e^{-\mi h \theta} \in \mathbb{C}$ for lag $h \in \mathbb{Z}$
and frequency $\theta \in \mathbb{R}$. -/
@[expose]
noncomputable def spectralWeight (h : ℤ) (θ : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I))

theorem spectralWeight_def (h : ℤ) (θ : ℝ) :
    spectralWeight h θ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) := by rfl

@[simp]
theorem norm_spectralWeight (h : ℤ) (θ : ℝ) :
    ‖spectralWeight h θ‖ = (2 * Real.pi)⁻¹ := by
  rw [spectralWeight_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hexp : ‖Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
    have hre : (-((h : ℂ) * (θ : ℂ) * Complex.I)).re = 0 := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [hexp, mul_one]

theorem star_spectralWeight (h : ℤ) (θ : ℝ) :
    star (spectralWeight h θ) = spectralWeight (-h) θ := by
  rw [spectralWeight_def, spectralWeight_def, star_mul', RCLike.star_def, map_inv₀]
  have hconj_pi : (starRingEnd ℂ) ((2 * Real.pi : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hconj_h : (starRingEnd ℂ) (h : ℂ) = (h : ℂ) := by
    rw [← Complex.ofReal_intCast, Complex.conj_ofReal]
  have hconj_exp :
      (starRingEnd ℂ) (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I))) =
        Complex.exp (-((-h : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_conj, map_neg, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      hconj_h]
    congr 1
    push_cast
    ring
  rw [hconj_pi, hconj_exp]
  congr 1
  congr 1
  push_cast
  ring

/-- The **spectral density kernel** of a weakly stationary process $X$ at
frequency $\theta \in \mathbb{R}$:
$f^X(\theta) = \frac{1}{2\pi} \sum_{h \in \mathbb{Z}} e^{-\mi h \theta} c_h \in
L^2(\mathcal{Q} \times \mathcal{Q})$. -/
@[expose]
noncomputable def spectralDensityKernel (P : L2QProcess Q Ω μ) (θ : ℝ) : L2QQ Q :=
  ∑' h : ℤ, spectralWeight h θ • autocovKernel P h

theorem spectralDensityKernel_def (P : L2QProcess Q Ω μ) (θ : ℝ) :
    spectralDensityKernel P θ = ∑' h : ℤ, spectralWeight h θ • autocovKernel P h := by rfl

/-- The **spectral density operator** $F^X(\theta) = \mathcal{K}_{f^X(\theta)} :
L^2(\mathcal{Q}) \to L^2(\mathcal{Q})$. -/
@[expose]
noncomputable def spectralDensityOp (P : L2QProcess Q Ω μ) (θ : ℝ) : L2Q Q →L[ℂ] L2Q Q :=
  kernelCLM (spectralDensityKernel P θ)

theorem spectralDensityOp_def (P : L2QProcess Q Ω μ) (θ : ℝ) :
    spectralDensityOp P θ = kernelCLM (spectralDensityKernel P θ) := by rfl

/-- The **cospectrum**:
$p^X(\theta) = \frac{1}{2\pi} \sum_{h \in \mathbb{Z}} \cos(h \theta) c_h \in
L^2(\mathcal{Q} \times \mathcal{Q})$. -/
@[expose]
noncomputable def cospectrum (P : L2QProcess Q Ω μ) (θ : ℝ) : L2QQ Q :=
  ∑' h : ℤ, (((2 * Real.pi : ℝ)⁻¹ * Real.cos ((h : ℝ) * θ) : ℝ) : ℂ) • autocovKernel P h

theorem cospectrum_def (P : L2QProcess Q Ω μ) (θ : ℝ) :
    cospectrum P θ =
      ∑' h : ℤ, (((2 * Real.pi : ℝ)⁻¹ * Real.cos ((h : ℝ) * θ) : ℝ) : ℂ) •
        autocovKernel P h := by rfl

/-- The **quadspectrum**:
$q^X(\theta) = \frac{1}{2\pi} \sum_{h \in \mathbb{Z}} \sin(h \theta) c_h \in
L^2(\mathcal{Q} \times \mathcal{Q})$. -/
@[expose]
noncomputable def quadspectrum (P : L2QProcess Q Ω μ) (θ : ℝ) : L2QQ Q :=
  ∑' h : ℤ, (((2 * Real.pi : ℝ)⁻¹ * Real.sin ((h : ℝ) * θ) : ℝ) : ℂ) • autocovKernel P h

theorem quadspectrum_def (P : L2QProcess Q Ω μ) (θ : ℝ) :
    quadspectrum P θ =
      ∑' h : ℤ, (((2 * Real.pi : ℝ)⁻¹ * Real.sin ((h : ℝ) * θ) : ℝ) : ℂ) •
        autocovKernel P h := by rfl

end SpectralDensityDefinitions

/-! ### Section 4: Convergence, Continuity, Cospectrum/Quadspectrum Split, and Positivity -/

section SpectralDensityTheorems

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω}

theorem summable_spectral_term {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P) (θ : ℝ) :
    Summable fun h : ℤ ↦ spectralWeight h θ • autocovKernel P h := by
  refine Summable.of_norm_bounded (hP.mul_left (2 * Real.pi)⁻¹) fun h ↦ ?_
  rw [norm_smul, norm_spectralWeight]

theorem hasSum_spectralDensityKernel {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P)
    (θ : ℝ) :
    HasSum (fun h : ℤ ↦ spectralWeight h θ • autocovKernel P h) (spectralDensityKernel P θ) :=
  (summable_spectral_term hP θ).hasSum

theorem summable_cospectrum_term {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P) (θ : ℝ) :
    Summable fun h : ℤ ↦
      (((2 * Real.pi : ℝ)⁻¹ * Real.cos ((h : ℝ) * θ) : ℝ) : ℂ) • autocovKernel P h := by
  refine Summable.of_norm_bounded (hP.mul_left (2 * Real.pi)⁻¹) fun h ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  calc (2 * Real.pi)⁻¹ * |Real.cos ((h : ℝ) * θ)| * ‖autocovKernel P h‖
      ≤ (2 * Real.pi)⁻¹ * 1 * ‖autocovKernel P h‖ := by
        gcongr; exact Real.abs_cos_le_one _
    _ = (2 * Real.pi)⁻¹ * ‖autocovKernel P h‖ := by rw [mul_one]

theorem summable_quadspectrum_term {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P) (θ : ℝ) :
    Summable fun h : ℤ ↦
      (((2 * Real.pi : ℝ)⁻¹ * Real.sin ((h : ℝ) * θ) : ℝ) : ℂ) • autocovKernel P h := by
  refine Summable.of_norm_bounded (hP.mul_left (2 * Real.pi)⁻¹) fun h ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  calc (2 * Real.pi)⁻¹ * |Real.sin ((h : ℝ) * θ)| * ‖autocovKernel P h‖
      ≤ (2 * Real.pi)⁻¹ * 1 * ‖autocovKernel P h‖ := by
        gcongr; exact Real.abs_sin_le_one _
    _ = (2 * Real.pi)⁻¹ * ‖autocovKernel P h‖ := by rw [mul_one]

theorem hasSum_cospectrum {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P) (θ : ℝ) :
    HasSum
      (fun h : ℤ ↦ (((2 * Real.pi : ℝ)⁻¹ * Real.cos ((h : ℝ) * θ) : ℝ) : ℂ) • autocovKernel P h)
      (cospectrum P θ) :=
  (summable_cospectrum_term hP θ).hasSum

theorem hasSum_quadspectrum {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P) (θ : ℝ) :
    HasSum
      (fun h : ℤ ↦ (((2 * Real.pi : ℝ)⁻¹ * Real.sin ((h : ℝ) * θ) : ℝ) : ℂ) • autocovKernel P h)
      (quadspectrum P θ) :=
  (summable_quadspectrum_term hP θ).hasSum

/-- Spectral density operator series convergence in operator norm:
$F^X(\theta) = \frac{1}{2\pi} \sum_{h \in \mathbb{Z}} e^{-\mi h \theta} C_h$. -/
theorem hasSum_spectralDensityOp {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P) (θ : ℝ) :
    HasSum (fun h : ℤ ↦ spectralWeight h θ • autocovOp P h) (spectralDensityOp P θ) := by
  have hmap := (hasSum_spectralDensityKernel hP θ).mapL (kernelCLMMap (Q := Q))
  refine hmap.congr_fun fun h ↦ ?_
  rw [kernelCLMMap_apply, kernelCLM_smul, autocovOp_def]

theorem norm_spectralDensityKernel_le {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P)
    (θ : ℝ) :
    ‖spectralDensityKernel P θ‖ ≤ (2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖ := by
  have hnorm : Summable fun h : ℤ ↦ ‖spectralWeight h θ • autocovKernel P h‖ := by
    simpa only [norm_smul, norm_spectralWeight] using hP.mul_left (2 * Real.pi)⁻¹
  calc ‖spectralDensityKernel P θ‖
      ≤ ∑' h : ℤ, ‖spectralWeight h θ • autocovKernel P h‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ = (2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖ := by
        simp_rw [norm_smul, norm_spectralWeight, tsum_mul_left]

/-- Continuity of the spectral density kernel $\theta \mapsto f^X(\theta)$ in
$L^2(\mathcal{Q} \times \mathcal{Q})$. -/
theorem continuous_spectralDensityKernel {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P) :
    Continuous (spectralDensityKernel P) := by
  refine continuous_tsum (u := fun h : ℤ ↦ (2 * Real.pi)⁻¹ * ‖autocovKernel P h‖)
    (f := fun (h : ℤ) (θ : ℝ) ↦ spectralWeight h θ • autocovKernel P h)
    (fun h ↦ ?_) (hP.mul_left (2 * Real.pi)⁻¹) fun h θ ↦ ?_
  · have hsw : Continuous fun θ : ℝ ↦ spectralWeight h θ := by
      change Continuous fun θ : ℝ ↦
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I))
      fun_prop
    exact hsw.smul continuous_const
  · rw [norm_smul, norm_spectralWeight]

/-- Continuity of the spectral density operator $\theta \mapsto F^X(\theta)$ in operator norm
(and Hilbert–Schmidt norm). -/
theorem continuous_spectralDensityOp {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P) :
    Continuous (spectralDensityOp P) :=
  kernelCLMMap.continuous.comp (continuous_spectralDensityKernel hP)

/-- Periodicity of the spectral density kernel: $f^X(\theta + 2\pi) = f^X(\theta)$. -/
theorem spectralDensityKernel_add_two_pi (P : L2QProcess Q Ω μ) (θ : ℝ) :
    spectralDensityKernel P (θ + 2 * Real.pi) = spectralDensityKernel P θ := by
  simp only [spectralDensityKernel_def P, spectralWeight_def]
  congr 1
  ext h
  have hexp : Complex.exp (-((h : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hsplit : -((h : ℂ) * ((θ : ℂ) + 2 * Real.pi) * Complex.I) =
        -((h : ℂ) * (θ : ℂ) * Complex.I) + ((-h : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp]

/-- Decomposition $f^X(\theta) = p^X(\theta) - \mi q^X(\theta)$ into cospectrum and quadspectrum. -/
theorem spectralDensityKernel_eq_cospectrum_sub_I_quadspectrum {P : L2QProcess Q Ω μ}
    (hP : SummableAutocovKernel P) (θ : ℝ) :
    spectralDensityKernel P θ = cospectrum P θ - Complex.I • quadspectrum P θ := by
  have hterm : ∀ h : ℤ,
      spectralWeight h θ • autocovKernel P h =
        (((2 * Real.pi : ℝ)⁻¹ * Real.cos ((h : ℝ) * θ) : ℝ) : ℂ) • autocovKernel P h -
          Complex.I • ((((2 * Real.pi : ℝ)⁻¹ * Real.sin ((h : ℝ) * θ) : ℝ) : ℂ) •
            autocovKernel P h) := by
    intro h
    rw [smul_smul, ← sub_smul]
    congr 1
    rw [spectralWeight_def]
    have hexp : Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) =
        (Real.cos ((h : ℝ) * θ) : ℂ) - Complex.I * (Real.sin ((h : ℝ) * θ) : ℂ) := by
      have harg : -((h : ℂ) * (θ : ℂ) * Complex.I) =
          (((-((h : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    rw [hexp]
    push_cast
    ring
  have hsub := (hasSum_cospectrum hP θ).sub ((hasSum_quadspectrum hP θ).const_smul Complex.I)
  refine (hasSum_spectralDensityKernel hP θ).unique ?_
  simpa only [← hterm] using hsub

/-- Real-valuedness of the cospectrum $p^X(\theta)$ and quadspectrum $q^X(\theta)$ when the
random fields $X_t$ are real-valued. -/
theorem star_cospectrum_of_star_mean {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P)
    (hreal : IsRealValuedProcess P) (hmean : star P.mean = P.mean) (θ : ℝ) :
    star (cospectrum P θ) = cospectrum P θ := by
  have hstar : HasSum
      (fun h : ℤ ↦ star ((((2 * Real.pi : ℝ)⁻¹ * Real.cos ((h : ℝ) * θ) : ℝ) : ℂ) •
        autocovKernel P h))
      (star (cospectrum P θ)) := (hasSum_cospectrum hP θ).mapL (starL2QQ Q)
  have heq : (fun h : ℤ ↦
      star ((((2 * Real.pi : ℝ)⁻¹ * Real.cos ((h : ℝ) * θ) : ℝ) : ℂ) • autocovKernel P h)) =
      fun h : ℤ ↦ (((2 * Real.pi : ℝ)⁻¹ * Real.cos ((h : ℝ) * θ) : ℝ) : ℂ) •
        autocovKernel P h := by
    ext h
    rw [star_smul, RCLike.star_def, Complex.conj_ofReal,
      star_autocovKernel_of_star_mean P hreal hmean h]
  rw [heq] at hstar
  exact hstar.unique (hasSum_cospectrum hP θ)

theorem star_quadspectrum_of_star_mean {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P)
    (hreal : IsRealValuedProcess P) (hmean : star P.mean = P.mean) (θ : ℝ) :
    star (quadspectrum P θ) = quadspectrum P θ := by
  have hstar : HasSum
      (fun h : ℤ ↦ star ((((2 * Real.pi : ℝ)⁻¹ * Real.sin ((h : ℝ) * θ) : ℝ) : ℂ) •
        autocovKernel P h))
      (star (quadspectrum P θ)) := (hasSum_quadspectrum hP θ).mapL (starL2QQ Q)
  have heq : (fun h : ℤ ↦
      star ((((2 * Real.pi : ℝ)⁻¹ * Real.sin ((h : ℝ) * θ) : ℝ) : ℂ) • autocovKernel P h)) =
      fun h : ℤ ↦ (((2 * Real.pi : ℝ)⁻¹ * Real.sin ((h : ℝ) * θ) : ℝ) : ℂ) •
        autocovKernel P h := by
    ext h
    rw [star_smul, RCLike.star_def, Complex.conj_ofReal,
      star_autocovKernel_of_star_mean P hreal hmean h]
  rw [heq] at hstar
  exact hstar.unique (hasSum_quadspectrum hP θ)

/-- Conjugate symmetry in frequency (Remark 3.1, part 1):
$f^X(-\theta) = \overline{f^X(\theta)}$ when $X_t$ is real-valued. -/
theorem spectralDensityKernel_neg {P : L2QProcess Q Ω μ} (hP : SummableAutocovKernel P)
    (hreal : IsRealValuedProcess P) (hmean : star P.mean = P.mean) (θ : ℝ) :
    spectralDensityKernel P (-θ) = star (spectralDensityKernel P θ) := by
  rw [spectralDensityKernel_eq_cospectrum_sub_I_quadspectrum hP (-θ),
    spectralDensityKernel_eq_cospectrum_sub_I_quadspectrum hP θ, star_sub, star_smul,
    Complex.star_def, Complex.conj_I,
    star_cospectrum_of_star_mean hP hreal hmean θ, star_quadspectrum_of_star_mean hP hreal hmean θ]
  have hcos : cospectrum P (-θ) = cospectrum P θ := by
    simp only [cospectrum_def, mul_neg, Real.cos_neg]
  have hsin : quadspectrum P (-θ) = -quadspectrum P θ := by
    have hneg := (hasSum_quadspectrum hP θ).neg
    have hfun : (fun h : ℤ ↦ -((((2 * Real.pi : ℝ)⁻¹ * Real.sin ((h : ℝ) * θ) : ℝ) : ℂ) •
        autocovKernel P h)) =
        fun h : ℤ ↦ (((2 * Real.pi : ℝ)⁻¹ * Real.sin ((h : ℝ) * (-θ)) : ℝ) : ℂ) •
          autocovKernel P h := by
      ext h
      rw [mul_neg, Real.sin_neg, mul_neg, Complex.ofReal_neg, neg_smul]
    exact (hasSum_quadspectrum hP (-θ)).unique (by simpa only [← hfun] using hneg)
  rw [hcos, hsin, smul_neg, sub_neg_eq_add, neg_smul, sub_neg_eq_add]

/-- Self-adjointness of the spectral density operator $F^X(\theta)$ (and kernel $f^X(\theta)$). -/
theorem isSelfAdjointKernel_spectralDensityKernel {P : L2QProcess Q Ω μ}
    (hP : SummableAutocovKernel P) (θ : ℝ) :
    IsSelfAdjointKernel (spectralDensityKernel P θ) := by
  rw [isSelfAdjointKernel_iff]
  intro f g
  have hsl : HasSum (fun h : ℤ ↦ l2Inner ((spectralWeight h θ • autocovOp P h) f) g)
      (l2Inner (spectralDensityOp P θ f) g) := by
    have h0 := (hasSum_spectralDensityOp hP θ).mapL (ContinuousLinearMap.apply ℂ (L2Q Q) f)
    have h1 := h0.mapL (innerSL ℂ g)
    refine h1.congr_fun fun h ↦ ?_
    rfl
  have hsr : HasSum (fun h : ℤ ↦ l2Inner f ((spectralWeight h θ • autocovOp P h) g))
      (l2Inner f (spectralDensityOp P θ g)) := by
    have h0 := (hasSum_spectralDensityOp hP θ).mapL (ContinuousLinearMap.apply ℂ (L2Q Q) g)
    have h1 := h0.mapL (innerSL ℂ f)
    have h2 := h1.mapL Complex.conjCLE.toContinuousLinearMap
    have heq : (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ)
        ((innerSL ℂ f) ((ContinuousLinearMap.apply ℂ (L2Q Q) g) (spectralDensityOp P θ))) =
        l2Inner f (spectralDensityOp P θ g) := by
      dsimp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
        ContinuousLinearMap.apply_apply, innerSL_apply_apply]
      rw [← l2Inner_def, conj_l2Inner]
    rw [heq] at h2
    refine h2.congr_fun fun h ↦ ?_
    dsimp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    rw [← l2Inner_def, conj_l2Inner]
  have hsr' : HasSum (fun h : ℤ ↦ l2Inner f ((spectralWeight (-h) θ • autocovOp P (-h)) g))
      (l2Inner f (spectralDensityOp P θ g)) :=
    (Equiv.neg ℤ).hasSum_iff.mpr hsr
  have hmatch : ∀ h : ℤ,
      l2Inner f ((spectralWeight (-h) θ • autocovOp P (-h)) g) =
        l2Inner ((spectralWeight h θ • autocovOp P h) f) g := by
    intro h
    simp only [smul_apply, l2Inner_smul_left, l2Inner_smul_right, star_spectralWeight, neg_neg]
    rw [← l2Inner_autocovOp_neg, neg_neg, mul_comm]
  rw [spectralDensityOp_def] at hsl hsr'
  exact hsl.unique (hsr'.congr_fun fun h ↦ (hmatch h).symm)

/-- Non-negative definiteness of the spectral density operator $F^X(\theta)$ (and kernel
$f^X(\theta)$), proved via the Cesàro / Fejér positivity argument:
$2\pi \mathrm{Re}\langle F^X(\theta) f, f \rangle = \lim_{N \to \infty} \frac{1}{N}
\sum_{j, k = 0}^{N - 1} \mathrm{Re}\langle C_{j - k} (e^{\mi k \theta} f), e^{\mi j \theta} f
\rangle \ge 0$. -/
theorem isNonnegDefiniteKernel_spectralDensityKernel {P : L2QProcess Q Ω μ}
    (hP : SummableAutocovKernel P) (θ : ℝ) :
    IsNonnegDefiniteKernel (spectralDensityKernel P θ) := by
  refine ⟨isSelfAdjointKernel_spectralDensityKernel hP θ, fun f ↦ ?_⟩
  set c : ℤ → ℂ := fun h ↦
    Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) * l2Inner (autocovOp P h f) f
  have hc_sum : Summable (fun h : ℤ ↦ ‖c h‖) := by
    refine Summable.of_norm_bounded (hP.mul_right (‖f‖ * ‖f‖)) fun h ↦ ?_
    have hexp : ‖Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
      have hre : (-((h : ℂ) * (θ : ℂ) * Complex.I)).re = 0 := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [norm_norm, norm_mul, hexp, one_mul, autocovOp_def]
    calc ‖l2Inner (kernelCLM (autocovKernel P h) f) f‖
        ≤ ‖kernelCLM (autocovKernel P h) f‖ * ‖f‖ := norm_l2Inner_le _ _
      _ ≤ ‖kernelCLM (autocovKernel P h)‖ * ‖f‖ * ‖f‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖autocovKernel P h‖ * ‖f‖ * ‖f‖ := by
          gcongr; exact norm_kernelCLM_le _
      _ = ‖autocovKernel P h‖ * (‖f‖ * ‖f‖) := mul_assoc _ _ _
  have hsum_val : HasSum c (((2 * Real.pi : ℝ) : ℂ) * l2Inner (spectralDensityOp P θ f) f) := by
    have h0 := (hasSum_spectralDensityOp hP θ).mapL (ContinuousLinearMap.apply ℂ (L2Q Q) f)
    have h1 := h0.mapL (innerSL ℂ f)
    have h2 := h1.const_smul ((2 * Real.pi : ℝ) : ℂ)
    refine h2.congr_fun fun h ↦ ?_
    simp only [ContinuousLinearMap.apply_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      spectralWeight_def, ← l2Inner_def, l2Inner_smul_left]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    dsimp only [c]
    field_simp [hpi]
  have hcesaro_nonneg : ∀ N : ℕ, 0 < N →
      0 ≤ (∑ h ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
        ((1 - (h.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * c h).re := by
    intro N hN
    let g : ℤ → L2Q Q := fun k ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) • f
    have hnonneg := re_sum_l2Inner_autocovOp_nonneg P (Finset.Ico 0 (N : ℤ)) g
    have hquad : ∑ j ∈ Finset.Ico (0 : ℤ) N, ∑ k ∈ Finset.Ico (0 : ℤ) N,
        l2Inner (autocovOp P (j - k) (g k)) (g j) =
        ∑ h ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
          (((N : ℝ) - (h.natAbs : ℝ)) : ℂ) * c h := by
      have hterm : ∀ j k : ℤ,
          l2Inner (autocovOp P (j - k) (g k)) (g j) = c (j - k) := by
        intro j k
        simp only [g, map_smul, l2Inner_smul_left, l2Inner_smul_right, RCLike.star_def,
          ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        have hconj_j : (starRingEnd ℂ) (j : ℂ) = (j : ℂ) := by
          rw [← Complex.ofReal_intCast, Complex.conj_ofReal]
        rw [hconj_j]
        have hexp_mul :
            Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
              Complex.exp ((j : ℂ) * (θ : ℂ) * -Complex.I) =
              Complex.exp (-(((j - k : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc Complex.exp ((j : ℂ) * (θ : ℂ) * -Complex.I) *
              (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                l2Inner (autocovOp P (j - k) f) f)
            = (Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I) *
                Complex.exp ((j : ℂ) * (θ : ℂ) * -Complex.I)) *
                l2Inner (autocovOp P (j - k) f) f := by ring
          _ = c (j - k) := by rw [hexp_mul]
      simp_rw [hterm]
      rw [← Finset.sum_product']
      have hmaps : ∀ p ∈ Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) N,
          p.1 - p.2 ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ) := by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hp ⊢
        omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hfib_const :
          ∑ p ∈ (Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) N).filter
              (fun p : ℤ × ℤ ↦ p.1 - p.2 = h), c (p.1 - p.2) =
            (((Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) N).filter
              (fun p : ℤ × ℤ ↦ p.1 - p.2 = h)).card : ℂ) * c h := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      have hcard :
          ((Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) N).filter
              (fun p : ℤ × ℤ ↦ p.1 - p.2 = h)).card = N - h.natAbs := by
        rcases le_or_gt 0 h with hh0 | hh0
        · rw [← Finset.card_range (N - h.natAbs)]
          refine Finset.card_bij (fun p _ ↦ p.2.toNat) (fun p hp ↦ ?_)
            (fun p₁ hp₁ p₂ hp₂ hpq ↦ ?_) (fun k hk ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
              Finset.mem_range] at hp ⊢
            omega
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp₁ hp₂
            ext <;> omega
          · simp only [Finset.mem_range] at hk
            refine ⟨((k : ℤ) + h, (k : ℤ)), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
              omega
            · simp
        · rw [← Finset.card_range (N - h.natAbs)]
          refine Finset.card_bij (fun p _ ↦ p.1.toNat) (fun p hp ↦ ?_)
            (fun p₁ hp₁ p₂ hp₂ hpq ↦ ?_) (fun k hk ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
              Finset.mem_range] at hp ⊢
            omega
          · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp₁ hp₂
            ext <;> omega
          · simp only [Finset.mem_range] at hk
            refine ⟨((k : ℤ), (k : ℤ) - h), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
              omega
            · simp
      have hle : h.natAbs ≤ N := by
        simp only [Finset.mem_Icc] at hh
        omega
      rw [hfib_const, hcard, ← Complex.ofReal_natCast, Nat.cast_sub hle]
      simp
    have hdiv : (∑ h ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
        ((1 - (h.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * c h).re =
        (N : ℝ)⁻¹ * (∑ j ∈ Finset.Ico (0 : ℤ) N, ∑ k ∈ Finset.Ico (0 : ℤ) N,
          l2Inner (autocovOp P (j - k) (g k)) (g j)).re := by
      have hn0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      rw [hquad]
      have hmul : (∑ h ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
          ((1 - (h.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * c h) =
          ((N : ℝ)⁻¹ : ℂ) * ∑ h ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
            (((N : ℝ) - (h.natAbs : ℝ)) : ℂ) * c h := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have hreal : 1 - (h.natAbs : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ * ((N : ℝ) - (h.natAbs : ℝ)) := by
          field_simp [hn0]
        have hc_eq : ((1 - (h.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) =
            ((N : ℝ)⁻¹ : ℂ) * (((N : ℝ) - (h.natAbs : ℝ)) : ℂ) := by
          rw [hreal, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub,
            Complex.ofReal_natCast, Complex.ofReal_natCast]
        rw [hc_eq, mul_assoc]
      have hinv_coe : ((N : ℝ)⁻¹ : ℂ) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hmul, hinv_coe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hdiv]
    exact mul_nonneg (by positivity) hnonneg
  let F : ℕ → ℤ → ℂ := fun N h ↦
    if h.natAbs < N then ((1 - (h.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * c h else 0
  have hF_lim : Filter.Tendsto (fun N : ℕ ↦ ∑' h : ℤ, F N h) Filter.atTop
      (nhds (((2 * Real.pi : ℝ) : ℂ) * l2Inner (spectralDensityOp P θ f) f)) := by
    rw [← hsum_val.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence hc_sum (fun h ↦ ?_)
      (Eventually.of_forall fun N h ↦ ?_)
    · have hdiv : Filter.Tendsto (fun N : ℕ ↦ (h.natAbs : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (h.natAbs : ℝ)
      have hlin : Filter.Tendsto
          (fun N : ℕ ↦ ((1 - (h.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * c h)
          Filter.atTop (nhds (c h)) := by
        have hc0 : Filter.Tendsto (fun N : ℕ ↦ 1 - (h.natAbs : ℝ) / (N : ℝ))
            Filter.atTop (nhds 1) := by
          simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
        have hc1 : Filter.Tendsto (fun N : ℕ ↦ ((1 - (h.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ))
            Filter.atTop (nhds (1 : ℂ)) := by
          simpa only [Function.comp_def, Complex.ofReal_one] using
            (Complex.continuous_ofReal.tendsto 1).comp hc0
        simpa only [one_mul] using hc1.mul_const (c h)
      refine hlin.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop h.natAbs] with N hN
      dsimp only [F]
      exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot hN).elim).symm
    · dsimp only [F]
      split_ifs with hlt
      · have hn_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) hlt)
        have h1 : 0 ≤ 1 - (h.natAbs : ℝ) / (N : ℝ) := by
          rw [sub_nonneg, div_le_one hn_pos]
          exact Nat.cast_le.mpr hlt.le
        have h2 : 1 - (h.natAbs : ℝ) / (N : ℝ) ≤ 1 :=
          sub_le_self 1 (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]
        exact mul_le_of_le_one_left (norm_nonneg _) h2
      · simp
  have hF_re : Filter.Tendsto (fun N : ℕ ↦ (∑' h : ℤ, F N h).re) Filter.atTop
      (nhds (2 * Real.pi * (l2Inner (spectralDensityOp P θ f) f).re)) := by
    have hcont : Filter.Tendsto (fun N : ℕ ↦ (∑' h : ℤ, F N h).re) Filter.atTop
        (nhds ((((2 * Real.pi : ℝ) : ℂ) * l2Inner (spectralDensityOp P θ f) f).re)) :=
      Complex.continuous_re.continuousAt.tendsto.comp hF_lim
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using hcont
  have hev_nonneg : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ (∑' h : ℤ, F N h).re := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have htsum : ∑' h : ℤ, F N h =
        ∑ h ∈ Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ),
          ((1 - (h.natAbs : ℝ) / (N : ℝ) : ℝ) : ℂ) * c h := by
      rw [tsum_eq_sum (s := Finset.Icc (-(N - 1 : ℤ)) (N - 1 : ℤ)) fun h hh ↦ ?_]
      · refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hlt : h.natAbs < N := by simp only [Finset.mem_Icc] at hh; omega
        exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hlt).elim
      · have hge : ¬ h.natAbs < N := by simp only [Finset.mem_Icc] at hh; omega
        exact ite_eq_right_iff.mpr fun hlt ↦ (hge hlt).elim
    rw [htsum]
    exact hcesaro_nonneg N hN
  have hprod_nonneg : 0 ≤ 2 * Real.pi * (l2Inner (spectralDensityOp P θ f) f).re :=
    ge_of_tendsto hF_re hev_nonneg
  rw [← spectralDensityOp_def]
  exact nonneg_of_mul_nonneg_right hprod_nonneg (mul_pos two_pos Real.pi_pos)

end SpectralDensityTheorems

end Papers.arxiv_2601_00284
