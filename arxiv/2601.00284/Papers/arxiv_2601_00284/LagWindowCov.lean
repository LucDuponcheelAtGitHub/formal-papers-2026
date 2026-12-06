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

public import Papers.arxiv_2601_00284.NetworkEstimators
public import Papers.arxiv_2601_00284.SimulationModels
public import Papers.arxiv_2601_00284.SpectralClasses

import Papers.arxiv_2601_00284.InnovationKernels
import Papers.arxiv_2601_00284.SpectralFiltering

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Assumption 3.3, Lag-Window Spectral Kernels, and Lemma C.2

This module formalizes Assumption 3.3, lag-window spectral kernels and operators,
latent score rescaling, second-moment stationarity, and Lemma C.2 from Section 3 and Appendix C
of Neda Mohammadi, Soham Sarkar, and Piotr Kokoszka, *"Deep learning estimation of the spectral
density of functional time series on large domains"* (`arXiv:2601.00284v1`):

1. **Assumption 3.3 and lag-window spectral kernels**: `IsPaperLagWindowKernel`,
   `HasLagWindowDecay`, `IsAdmissibleBandwidthSeq`, normalized `lagWindowSpectralKernel` /
   `lagWindowSpectralOp`, literal unnormalized `literalLagWindowSumKernel` /
   `literalLagWindowSumOp`, and latent score rescaling `NeuralFieldProcess.scaleScores`.
2. **Lemma C.2**: uniform-in-lag Hilbert-Schmidt
   autocovariance convergence `sup_{h : Z} ‖C_h^{X~} - C_h^X‖_S^2 -> 0`, including the
   real-valued Remark 3.1 specialization.

## Source correspondence

* `spectral_NN.tex` (Assumption 3.3, lines 673–679;
  Lemma C.2, lines 1710–1766; Remark 3.1, lines 616–628).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

private theorem two_pi_pos_lwc : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
private theorem two_pi_ne_zero_c_lwc : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast two_pi_pos_lwc.ne'

/-! ### Section 1: Assumption 4, Lag-Window Kernels, and Score Rescaling -/

section AssumptionFourSection

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Admissibility predicate identifying the three paper lag-window kernels (Truncated, Bartlett,
Parzen; Assumption 3.3). -/
def IsPaperLagWindowKernel (ω : ℝ → ℝ) : Prop :=
  ω = truncKernel ∨ ω = bartlettKernel ∨ ω = parzenKernel

@[simp]
theorem isPaperLagWindowKernel_iff (ω : ℝ → ℝ) :
    IsPaperLagWindowKernel ω ↔ ω = truncKernel ∨ ω = bartlettKernel ∨ ω = parzenKernel := Iff.rfl

theorem isPaperLagWindowKernel_trunc : IsPaperLagWindowKernel truncKernel := Or.inl rfl
theorem isPaperLagWindowKernel_bartlett : IsPaperLagWindowKernel bartlettKernel :=
  Or.inr (Or.inl rfl)
theorem isPaperLagWindowKernel_parzen : IsPaperLagWindowKernel parzenKernel :=
  Or.inr (Or.inr rfl)

theorem isPaperLagWindowKernel_lagWindowKernel (k : LagWindowKind) :
    IsPaperLagWindowKernel (lagWindowKernel k) := by
  cases k <;> simp [IsPaperLagWindowKernel, lagWindowKernel_def]

theorem norm_le_one_of_isPaperLagWindowKernel {ω : ℝ → ℝ} (hω : IsPaperLagWindowKernel ω)
    (s : ℝ) : ‖ω s‖ ≤ 1 := by
  rcases hω with rfl | rfl | rfl
  · exact norm_truncKernel_le_one s
  · exact norm_bartlettKernel_le_one s
  · exact norm_parzenKernel_le_one s

/-- **Assumption 3.3 kernel & decay condition (`spectral_NN.tex`, lines 673–677)**: $\omega$ is
Truncated, Bartlett, or Parzen, and when Bartlett or Parzen is used,
$\sum_{h \in \mathbb{Z}} |h|^{\alpha} \|C_h^X\|_{\mathcal{S}} < \infty$ for some
$\alpha \in (0, 1]$. -/
def HasLagWindowDecay (ω : ℝ → ℝ) (P : L2QProcess Q Ω μ) : Prop :=
  IsPaperLagWindowKernel ω ∧
    ((ω = bartlettKernel ∨ ω = parzenKernel) →
      ∃ α ∈ Set.Ioc (0 : ℝ) 1,
        Summable fun h : ℤ ↦ (h.natAbs : ℝ) ^ α * (autocovOp P h).hilbertSchmidtNorm)

theorem hasLagWindowDecay_iff (ω : ℝ → ℝ) (P : L2QProcess Q Ω μ) :
    HasLagWindowDecay ω P ↔ IsPaperLagWindowKernel ω ∧
      ((ω = bartlettKernel ∨ ω = parzenKernel) →
        ∃ α ∈ Set.Ioc (0 : ℝ) 1,
          Summable fun h : ℤ ↦ (h.natAbs : ℝ) ^ α * (autocovOp P h).hilbertSchmidtNorm) := by rfl

private theorem bartlettKernel_ne_truncKernel : bartlettKernel ≠ truncKernel := fun h ↦ by
  have h1 := congrFun h 1
  simp only [bartlettKernel_apply, truncKernel_apply, abs_one, le_refl, ↓reduceIte, sub_self] at h1
  norm_num at h1

private theorem parzenKernel_ne_truncKernel : parzenKernel ≠ truncKernel := fun h ↦ by
  have h1 := congrFun h 1
  simp only [parzenKernel_apply, truncKernel_apply, abs_one] at h1
  norm_num at h1

theorem hasLagWindowDecay_trunc (P : L2QProcess Q Ω μ) : HasLagWindowDecay truncKernel P :=
  ⟨Or.inl rfl, fun h ↦ h.elim (fun h1 ↦ (bartlettKernel_ne_truncKernel h1.symm).elim)
    (fun h1 ↦ (parzenKernel_ne_truncKernel h1.symm).elim)⟩

theorem hasLagWindowDecay_of_isWhiteNoiseProcess {Z : L2QProcess Q Ω μ}
    (hZ : IsWhiteNoiseProcess Z) {ω : ℝ → ℝ} (hω : IsPaperLagWindowKernel ω) :
    HasLagWindowDecay ω Z := by
  have ⟨_, hZ2⟩ := (isWhiteNoiseProcess_iff Z).mp hZ
  refine ⟨hω, fun _ ↦ ⟨1, ⟨zero_lt_one, le_rfl⟩, summable_of_ne_finset_zero (s := ∅) fun h _ ↦ ?_⟩⟩
  by_cases hh : h = 0
  · subst hh; simp
  · rw [hilbertSchmidtNorm_autocovOp, hZ2 h hh, norm_zero, mul_zero]

theorem hasLagWindowDecay_far1Process (Z : L2QProcess Q Ω μ) (hZ : IsWhiteNoiseProcess Z)
    [IsFiniteMeasure μ] {γ : ℝ} (hγ : |γ| < 1) (k : LagWindowKind) :
    HasLagWindowDecay (lagWindowKernel k) (far1Process Z hZ hγ) :=
  ⟨isPaperLagWindowKernel_lagWindowKernel k, fun _ ↦ ⟨1, ⟨zero_lt_one, le_rfl⟩,
    summable_rpow_natAbs_mul_hilbertSchmidtNorm_far1Process Z hZ hγ zero_le_one⟩⟩

/-- **Assumption 3.3 bandwidth asymptotics (`spectral_NN.tex`, line 678)**: $q_N \to \infty$ and
$q_N / N \to 0$ as $N \to \infty$. -/
def IsAdmissibleBandwidthSeq (q : ℕ → ℕ) : Prop :=
  Tendsto q atTop atTop ∧ Tendsto (fun N : ℕ ↦ (q N : ℝ) / (N : ℝ)) atTop (nhds 0)

theorem isAdmissibleBandwidthSeq_iff (q : ℕ → ℕ) :
    IsAdmissibleBandwidthSeq q ↔
      Tendsto q atTop atTop ∧ Tendsto (fun N : ℕ ↦ (q N : ℝ) / (N : ℝ)) atTop (nhds 0) :=
  Iff.rfl

/-- Normalized population lag-window spectral kernel:
$\frac{1}{2\pi} \sum_{|h| \le q} \omega(h/q) e^{-\mi h \theta} c_h^P$. -/
noncomputable def lagWindowSpectralKernel (ω : ℝ → ℝ) (q : ℕ) (P : L2QProcess Q Ω μ)
    (θ : ℝ) : L2QQ Q :=
  ∑ h ∈ Finset.Icc (-(q : ℤ)) q, tildeWeight ω q h θ • autocovKernel P h

theorem lagWindowSpectralKernel_def (ω : ℝ → ℝ) (q : ℕ) (P : L2QProcess Q Ω μ) (θ : ℝ) :
    lagWindowSpectralKernel ω q P θ =
      ∑ h ∈ Finset.Icc (-(q : ℤ)) q, tildeWeight ω q h θ • autocovKernel P h := by rfl

/-- Normalized population lag-window spectral operator $\mathcal{K}_{f_{\omega, q}^P(\theta)}$. -/
noncomputable def lagWindowSpectralOp (ω : ℝ → ℝ) (q : ℕ) (P : L2QProcess Q Ω μ)
    (θ : ℝ) : L2Q Q →L[ℂ] L2Q Q :=
  kernelCLM (lagWindowSpectralKernel ω q P θ)

theorem lagWindowSpectralOp_def (ω : ℝ → ℝ) (q : ℕ) (P : L2QProcess Q Ω μ) (θ : ℝ) :
    lagWindowSpectralOp ω q P θ = kernelCLM (lagWindowSpectralKernel ω q P θ) := by rfl

@[simp]
theorem hilbertSchmidtNorm_lagWindowSpectralOp (ω : ℝ → ℝ) (q : ℕ) (P : L2QProcess Q Ω μ)
    (θ : ℝ) : (lagWindowSpectralOp ω q P θ).hilbertSchmidtNorm =
      ‖lagWindowSpectralKernel ω q P θ‖ := by
  rw [lagWindowSpectralOp_def ω q P θ, hilbertSchmidtNorm_kernelCLM]

theorem continuous_lagWindowSpectralKernel (ω : ℝ → ℝ) (q : ℕ) (P : L2QProcess Q Ω μ) :
    Continuous (lagWindowSpectralKernel ω q P) := by
  rw [show lagWindowSpectralKernel ω q P = fun θ : ℝ ↦ ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
      tildeWeight ω q h θ • autocovKernel P h from funext (lagWindowSpectralKernel_def ω q P)]
  have hw : ∀ h : ℤ, Continuous fun θ : ℝ ↦ tildeWeight ω q h θ := fun h ↦ by
    rw [show tildeWeight ω q h = fun θ : ℝ ↦ (((2 * Real.pi : ℝ)⁻¹ * ω ((h : ℝ) / q) : ℝ) : ℂ) *
      Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) from funext (tildeWeight_def ω q h)]
    fun_prop
  fun_prop

/-- Literal unnormalized lag-window spectral kernel sum written in Theorem 3.3
and Remark 3.2:
$\sum_{|h| \le q} \omega(h/q) e^{-\mi h \theta} c_h^P$. -/
noncomputable def literalLagWindowSumKernel (ω : ℝ → ℝ) (q : ℕ) (P : L2QProcess Q Ω μ)
    (θ : ℝ) : L2QQ Q :=
  ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
    ((ω ((h : ℝ) / q) : ℝ) : ℂ) •
      (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) • autocovKernel P h)

theorem literalLagWindowSumKernel_def (ω : ℝ → ℝ) (q : ℕ) (P : L2QProcess Q Ω μ) (θ : ℝ) :
    literalLagWindowSumKernel ω q P θ =
      ∑ h ∈ Finset.Icc (-(q : ℤ)) q, ((ω ((h : ℝ) / q) : ℝ) : ℂ) •
        (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) • autocovKernel P h) := by rfl

/-- Literal unnormalized lag-window spectral operator written in Theorem 3.3:
$\sum_{|h| \le q} \omega(h/q) C_h^P \exp(-\mi h \theta)$. -/
noncomputable def literalLagWindowSumOp (ω : ℝ → ℝ) (q : ℕ) (P : L2QProcess Q Ω μ)
    (θ : ℝ) : L2Q Q →L[ℂ] L2Q Q :=
  kernelCLM (literalLagWindowSumKernel ω q P θ)

theorem literalLagWindowSumOp_def (ω : ℝ → ℝ) (q : ℕ) (P : L2QProcess Q Ω μ) (θ : ℝ) :
    literalLagWindowSumOp ω q P θ = kernelCLM (literalLagWindowSumKernel ω q P θ) := by rfl

@[simp]
theorem hilbertSchmidtNorm_literalLagWindowSumOp (ω : ℝ → ℝ) (q : ℕ) (P : L2QProcess Q Ω μ)
    (θ : ℝ) : (literalLagWindowSumOp ω q P θ).hilbertSchmidtNorm =
      ‖literalLagWindowSumKernel ω q P θ‖ := by
  rw [literalLagWindowSumOp_def ω q P θ, hilbertSchmidtNorm_kernelCLM]

theorem continuous_literalLagWindowSumKernel (ω : ℝ → ℝ) (q : ℕ) (P : L2QProcess Q Ω μ) :
    Continuous (literalLagWindowSumKernel ω q P) := by
  rw [show literalLagWindowSumKernel ω q P = fun θ : ℝ ↦ ∑ h ∈ Finset.Icc (-(q : ℤ)) q,
      ((ω ((h : ℝ) / q) : ℝ) : ℂ) •
        (Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) • autocovKernel P h) from
    funext (literalLagWindowSumKernel_def ω q P)]
  fun_prop

theorem lagWindowSpectralKernel_eq_inv_two_pi_smul_literal (ω : ℝ → ℝ) (q : ℕ)
    (P : L2QProcess Q Ω μ) (θ : ℝ) :
    lagWindowSpectralKernel ω q P θ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ • literalLagWindowSumKernel ω q P θ := by
  rw [lagWindowSpectralKernel_def ω q P θ, literalLagWindowSumKernel_def ω q P θ, Finset.smul_sum]
  exact Finset.sum_congr rfl fun h _ ↦ by
    rw [smul_smul, smul_smul, tildeWeight_def]; congr 1; push_cast; ring

theorem literalLagWindowSumKernel_eq_two_pi_smul_lagWindow (ω : ℝ → ℝ) (q : ℕ)
    (P : L2QProcess Q Ω μ) (θ : ℝ) :
    literalLagWindowSumKernel ω q P θ =
      ((2 * Real.pi : ℝ) : ℂ) • lagWindowSpectralKernel ω q P θ := by
  rw [lagWindowSpectralKernel_eq_inv_two_pi_smul_literal ω q P θ, smul_smul,
    mul_inv_cancel₀ two_pi_ne_zero_c_lwc, one_smul]

/-- Rescales the latent scores $\xi_{m, t}$ of a `NeuralFieldProcess` by a real constant $c$,
multiplying all lag autocovariance kernels by $c^2$ while preserving `M`, `L`, `g`, and
real-valuedness. -/
@[expose] noncomputable def NeuralFieldProcess.scaleScores {kind : ArchKind} {σ : ℝ → ℝ}
    (N : NeuralFieldProcess kind σ Q Ω μ) (c : ℝ) : NeuralFieldProcess kind σ Q Ω μ where
  M := N.M
  L := N.L
  g := N.g
  g_inNN := N.g_inNN
  g_zero := N.g_zero
  ξ m t ω := (c : ℂ) * N.ξ m t ω
  memLp_ξ m t := (N.memLp_ξ m t).const_mul (c : ℂ)
  mean_zero m t := by rw [integral_const_mul, N.mean_zero m t, mul_zero]
  uncorrelated {m m'} hmm' t s := by
    have heq : (fun ω ↦ ((c : ℂ) * N.ξ m t ω) * star ((c : ℂ) * N.ξ m' s ω)) =
        fun ω ↦ ((c ^ 2 : ℝ) : ℂ) * (N.ξ m t ω * star (N.ξ m' s ω)) := funext fun ω ↦ by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [heq, integral_const_mul, N.uncorrelated hmm' t s, mul_zero]
  covDiag m h := ((c ^ 2 : ℝ) : ℂ) * N.covDiag m h
  cov_eq m t h := by
    have heq : (fun ω ↦ ((c : ℂ) * N.ξ m (t + h) ω) * star ((c : ℂ) * N.ξ m t ω)) =
        fun ω ↦ ((c ^ 2 : ℝ) : ℂ) * (N.ξ m (t + h) ω * star (N.ξ m t ω)) := funext fun ω ↦ by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [heq, integral_const_mul, N.cov_eq m t h]
  summable_hsNorm := by
    have heq : (fun h : ℤ ↦ √(∑ m : Fin N.M, ‖((c ^ 2 : ℝ) : ℂ) * N.covDiag m h‖ ^ 2)) =
        fun h : ℤ ↦ c ^ 2 * √(∑ m : Fin N.M, ‖N.covDiag m h‖ ^ 2) := funext fun h ↦ by
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c), mul_pow,
        ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg (c ^ 2)), Real.sqrt_sq (sq_nonneg c)]
    rw [heq]; exact N.summable_hsNorm.mul_left (c ^ 2)

theorem NeuralFieldProcess.autocovKernel_scaleScores {kind : ArchKind} {σ : ℝ → ℝ}
    (N : NeuralFieldProcess kind σ Q Ω μ) [IsFiniteMeasure μ] (c : ℝ) (h : ℤ) :
    autocovKernel (N.scaleScores c).toL2QProcess h =
      ((c ^ 2 : ℝ) : ℂ) • autocovKernel N.toL2QProcess h := by
  rw [autocovKernel_toL2QProcess, autocovKernel_toL2QProcess]
  change (∑ s ∈ Finset.Icc (-(N.L : ℤ)) (N.L : ℤ), ∑ s' ∈ Finset.Icc (-(N.L : ℤ)) (N.L : ℤ),
    ∑ m : Fin N.M, (((c ^ 2 : ℝ) : ℂ) * N.covDiag m (h + s - s')) •
      tensorKernel (N.g m s) (N.g m s')) = _
  simp only [mul_smul, ← Finset.smul_sum]

theorem NeuralFieldProcess.isRealValuedProcess_scaleScores {kind : ArchKind} {σ : ℝ → ℝ}
    (N : NeuralFieldProcess kind σ Q Ω μ) [IsFiniteMeasure μ] (c : ℝ)
    (hg : ∀ m : Fin N.M, ∀ h : ℤ, |h| ≤ (N.L : ℤ) → star (N.g m h) = N.g m h)
    (hξ : ∀ (m : Fin N.M) (t : ℤ) (ω : Ω), star (N.ξ m t ω) = N.ξ m t ω) :
    IsRealValuedProcess (N.scaleScores c).toL2QProcess ∧
      (∀ m : Fin (N.scaleScores c).M, ∀ h : ℤ, |h| ≤ ((N.scaleScores c).L : ℤ) →
        star ((N.scaleScores c).g m h) = (N.scaleScores c).g m h) ∧
      (∀ (m : Fin (N.scaleScores c).M) (t : ℤ) (ω : Ω),
        star ((N.scaleScores c).ξ m t ω) = (N.scaleScores c).ξ m t ω) := by
  have hξ' : ∀ (m : Fin (N.scaleScores c).M) (t : ℤ) (ω : Ω),
      star ((N.scaleScores c).ξ m t ω) = (N.scaleScores c).ξ m t ω := fun m t ω ↦ by
    change star ((c : ℂ) * N.ξ ⟨m.1, m.2⟩ t ω) = (c : ℂ) * N.ξ ⟨m.1, m.2⟩ t ω
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hξ ⟨m.1, m.2⟩ t ω]
  exact ⟨(N.scaleScores c).isRealValuedProcess_toL2QProcess hg hξ', hg, hξ'⟩

theorem literalLagWindowSumKernel_scaleScores_inv_sqrt_two_pi (ω : ℝ → ℝ) (q : ℕ)
    {kind : ArchKind} {σ : ℝ → ℝ} (N : NeuralFieldProcess kind σ Q Ω μ) [IsFiniteMeasure μ]
    (θ : ℝ) :
    literalLagWindowSumKernel ω q (N.scaleScores (Real.sqrt (2 * Real.pi))⁻¹).toL2QProcess θ =
      lagWindowSpectralKernel ω q N.toL2QProcess θ := by
  rw [literalLagWindowSumKernel_def, lagWindowSpectralKernel_def]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [NeuralFieldProcess.autocovKernel_scaleScores, inv_pow,
    Real.sq_sqrt two_pi_pos_lwc.le, smul_smul, smul_smul, tildeWeight_def]
  congr 1; push_cast; ring

end AssumptionFourSection

/-! ### Section 2: Second-Moment Stationarity and Lemma 5 -/

section LemmaFiveSection

variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem exists_countable_hilbertBasis_support_lwc {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → L2Q Q} (hf : AEStronglyMeasurable f ν)
    {s : Set (L2Q Q)} (b : HilbertBasis s ℂ (L2Q Q)) :
    ∃ I : Set s, I.Countable ∧ ∀ᵐ x ∂ν, ∀ i : s, i ∉ I → ⟪b i, f x⟫_ℂ = 0 := by
  let f' := hf.mk f
  have : TopologicalSpace.SeparableSpace (Set.range f' ∪ {0} : Set (L2Q Q)) :=
    hf.stronglyMeasurable_mk.separableSpace_range_union_singleton
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ :=
    TopologicalSpace.exists_countable_dense (Set.range f' ∪ {0} : Set (L2Q Q))
  let I : Set s := ⋃ d ∈ D₀, {i : s | ⟪b i, (d : L2Q Q)⟫_ℂ ≠ 0}
  have hI_cnt : I.Countable := hD₀_cnt.biUnion fun d _ ↦
    (b.hasSum_norm_sq_inner (d : L2Q Q)).summable.countable_support.mono
      fun i (hi : ⟪b i, (d : L2Q Q)⟫_ℂ ≠ 0) ↦ by simp [Function.mem_support, hi]
  refine ⟨I, hI_cnt, ?_⟩
  filter_upwards [hf.ae_eq_mk] with x hx i hi
  rw [hx]
  have hg_zero : Set.EqOn (fun w : (Set.range f' ∪ {0} : Set (L2Q Q)) ↦ ⟪b i, (w : L2Q Q)⟫_ℂ)
      0 D₀ := fun d hd ↦ by by_contra hne; exact hi (Set.mem_biUnion hd hne)
  exact Set.EqOn.closure hg_zero ((innerSL ℂ (b i)).continuous.comp continuous_subtype_val)
    continuous_const (hD₀_dense ⟨f' x, Set.mem_union_left _ ⟨x, rfl⟩⟩)

private theorem tsum_lintegral_norm_sq_inner_eq_lwc {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {F : α → L2Q Q} (hF_meas : AEStronglyMeasurable F ν)
    (hF_sq : Integrable (fun x ↦ ‖F x‖ ^ 2) ν) {s : Set (L2Q Q)} (b : HilbertBasis s ℂ (L2Q Q))
    {I : Set s} [Countable I] (hI_ae : ∀ᵐ x ∂ν, ∀ i : s, i ∉ I → ⟪b i, F x⟫_ℂ = 0) :
    (∑' i : I, ∫⁻ x, ENNReal.ofReal (‖⟪b i.1, F x⟫_ℂ‖ ^ 2) ∂ν) =
      ENNReal.ofReal (∫ x, ‖F x‖ ^ 2 ∂ν) := by
  have hm (i : I) : AEMeasurable (fun x ↦ ENNReal.ofReal (‖⟪b i.1, F x⟫_ℂ‖ ^ 2)) ν :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((innerSL ℂ (b i.1)).continuous.comp_aestronglyMeasurable
        hF_meas).norm.pow 2).aemeasurable
  rw [← lintegral_tsum hm,
    ofReal_integral_eq_lintegral_ofReal hF_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr_ae (hI_ae.mono fun x hx ↦ ?_)
  dsimp only
  have hsum : HasSum (fun i : I ↦ ‖⟪b i.1, F x⟫_ℂ‖ ^ 2) (‖F x‖ ^ 2) :=
    (hasSum_subtype_iff_of_support_subset (s := I) fun i hi ↦
      by_contra fun hnI ↦ hi (by simp [hx i hnI])).mpr (b.hasSum_norm_sq_inner (F x))
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable]

/-- Second-moment stationarity for mean-zero weakly stationary processes:
$\mathbb{E}\|X_t\|_{L^2(\mathcal{Q})}^2 = \mathbb{E}\|X_0\|_{L^2(\mathcal{Q})}^2$. -/
theorem integral_norm_sq_X_eq_varianceL2Q {P : L2QProcess Q Ω μ}
    (h0 : IsMeanZeroWeaklyStationary P) (t : ℤ) :
    ∫ ω, ‖P.X t ω‖ ^ 2 ∂μ = varianceL2Q P := by
  have hm : P.mean = 0 := h0
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ (L2Q Q)
  obtain ⟨I₁, hI₁_cnt, hI₁_ae⟩ :=
    exists_countable_hilbertBasis_support_lwc (P.memLp_X t).aestronglyMeasurable b
  obtain ⟨I₂, hI₂_cnt, hI₂_ae⟩ :=
    exists_countable_hilbertBasis_support_lwc (P.memLp_X 0).aestronglyMeasurable b
  let I : Set s := I₁ ∪ I₂
  have : Countable I := (hI₁_cnt.union hI₂_cnt).to_subtype
  have hsq_eq (u : ℤ) (hI_ae : ∀ᵐ ω ∂μ, ∀ i : s, i ∉ I → ⟪b i, P.X u ω⟫_ℂ = 0) :
      ENNReal.ofReal (∫ ω, ‖P.X u ω‖ ^ 2 ∂μ) =
        ∑' i : I, ENNReal.ofReal (l2Inner (autocovOp P 0 (b i.1)) (b i.1)).re := by
    rw [← tsum_lintegral_norm_sq_inner_eq_lwc (P.memLp_X u).aestronglyMeasurable
      (integrable_norm_sq_X P u) b hI_ae]
    refine tsum_congr fun i ↦ ?_
    have hint_i : Integrable (fun ω ↦ ‖⟪b i.1, P.X u ω⟫_ℂ‖ ^ 2) μ :=
      (integrable_norm_sq_X P u).mono'
        (((innerSL ℂ (b i.1)).continuous.comp_aestronglyMeasurable
          (P.memLp_X u).aestronglyMeasurable).norm.pow 2)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [b.orthonormal.1 i.1] using
              norm_inner_le_norm (𝕜 := ℂ) (b i.1) (P.X u ω)) 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_i (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    congr 1
    have hc := Complex.ofRealCLM.integral_comp_comm hint_i
    simp only [Complex.ofRealCLM_apply] at hc
    rw [← Complex.ofReal_re (∫ ω, ‖⟪b i.1, P.X u ω⟫_ℂ‖ ^ 2 ∂μ), ← hc]
    congr 1
    rw [l2Inner_autocovOp_eq_integral_of_mean_zero h0 u 0 (b i.1) (b i.1)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [add_zero, l2Inner_def, l2Inner_def, ← inner_conj_symm (P.X u ω) (b i.1),
      Complex.mul_conj', ← Complex.ofReal_pow]
  have heq :=
    (hsq_eq t (hI₁_ae.mono fun ω hω i hi ↦ hω i fun h ↦ hi (Set.mem_union_left _ h))).trans
      (hsq_eq 0 (hI₂_ae.mono fun ω hω i hi ↦ hω i fun h ↦ hi (Set.mem_union_right _ h))).symm
  rw [ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)] at heq
  simpa only [varianceL2Q_def, hm, sub_zero] using heq

/-- Uniform lag-wise Hilbert-Schmidt autocovariance bound (`spectral_NN.tex`, lines 1726–1743):
$\|C_h^{P_2} - C_h^{P_1}\|_{\mathcal{S}} \le \delta + 2\sqrt{\delta\,\mathbb{E}\|P_1 X_0\|^2}$
whenever $\sup_{t \in \mathbb{Z}} \mathbb{E}\|P_1 X_t - P_2 X_t\|^2 \le \delta$. -/
theorem hilbertSchmidtNorm_autocovOp_sub_le
    {P₁ P₂ : L2QProcess Q Ω μ} (h0₁ : IsMeanZeroWeaklyStationary P₁)
    (h0₂ : IsMeanZeroWeaklyStationary P₂) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbd : ∀ t : ℤ, ∫ ω, ‖P₁.X t ω - P₂.X t ω‖ ^ 2 ∂μ ≤ δ) (h : ℤ) :
    (autocovOp P₂ h - autocovOp P₁ h).hilbertSchmidtNorm ≤
      δ + 2 * Real.sqrt (δ * varianceL2Q P₁) := by
  have hm₁ : P₁.mean = 0 := h0₁
  have hm₂ : P₂.mean = 0 := h0₂
  have hit₂ : Integrable (fun ω ↦ tensorKernel (P₂.X h ω) (P₂.X 0 ω)) μ := by
    simpa only [zero_add, hm₂, sub_zero] using P₂.integrable_tensorKernel 0 h
  have hit₁ : Integrable (fun ω ↦ tensorKernel (P₁.X h ω) (P₁.X 0 ω)) μ := by
    simpa only [zero_add, hm₁, sub_zero] using P₁.integrable_tensorKernel 0 h
  have hsub_eq : autocovKernel P₂ h - autocovKernel P₁ h =
      ∫ ω, (tensorKernel (P₂.X h ω) (P₂.X 0 ω) - tensorKernel (P₁.X h ω) (P₁.X 0 ω)) ∂μ := by
    rw [autocovKernel_def, autocovKernel_def, P₂.autocov_eq_integral 0 h,
      P₁.autocov_eq_integral 0 h]
    simp only [zero_add, hm₁, hm₂, sub_zero]
    exact (integral_sub hit₂ hit₁).symm
  have hd_mem (t : ℤ) : MemLp (fun ω ↦ ‖P₂.X t ω - P₁.X t ω‖) 2 μ :=
    ((P₂.memLp_X t).sub (P₁.memLp_X t)).norm
  have h1_mem (t : ℤ) : MemLp (fun ω ↦ ‖P₁.X t ω‖) 2 μ := (P₁.memLp_X t).norm
  have hint_dom : Integrable (fun ω ↦ ‖P₂.X h ω - P₁.X h ω‖ * ‖P₂.X 0 ω - P₁.X 0 ω‖ +
      ‖P₂.X h ω - P₁.X h ω‖ * ‖P₁.X 0 ω‖ + ‖P₁.X h ω‖ * ‖P₂.X 0 ω - P₁.X 0 ω‖) μ :=
    (((hd_mem h).integrable_mul (hd_mem 0)).add ((hd_mem h).integrable_mul (h1_mem 0))).add
      ((h1_mem h).integrable_mul (hd_mem 0))
  have hint_lhs : Integrable (fun ω ↦ ‖tensorKernel (P₂.X h ω) (P₂.X 0 ω) -
      tensorKernel (P₁.X h ω) (P₁.X 0 ω)‖) μ := (hit₂.sub hit₁).norm
  have hpt (ω : Ω) : ‖tensorKernel (P₂.X h ω) (P₂.X 0 ω) -
      tensorKernel (P₁.X h ω) (P₁.X 0 ω)‖ ≤
      ‖P₂.X h ω - P₁.X h ω‖ * ‖P₂.X 0 ω - P₁.X 0 ω‖ +
        ‖P₂.X h ω - P₁.X h ω‖ * ‖P₁.X 0 ω‖ + ‖P₁.X h ω‖ * ‖P₂.X 0 ω - P₁.X 0 ω‖ := by
    have hid : tensorKernel (P₂.X h ω) (P₂.X 0 ω) - tensorKernel (P₁.X h ω) (P₁.X 0 ω) =
        tensorKernel (P₂.X h ω - P₁.X h ω) (P₂.X 0 ω - P₁.X 0 ω) +
          tensorKernel (P₂.X h ω - P₁.X h ω) (P₁.X 0 ω) +
          tensorKernel (P₁.X h ω) (P₂.X 0 ω - P₁.X 0 ω) := by
      simp only [tensorKernel_sub_left, tensorKernel_sub_right]; abel
    rw [hid]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_) ?_)
    · rw [norm_tensorKernel, norm_tensorKernel]
    · rw [norm_tensorKernel]
  have hcs {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) {a b : ℝ}
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hfa : ∫ ω, f ω ^ 2 ∂μ ≤ a) (hgb : ∫ ω, g ω ^ 2 ∂μ ≤ b) :
      ∫ ω, f ω * g ω ∂μ ≤ Real.sqrt (a * b) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) ?_
    rw [Real.sq_sqrt (mul_nonneg ha hb)]
    exact (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf hg).trans
      (mul_le_mul hfa hgb (integral_nonneg fun _ ↦ sq_nonneg _) ha)
  have hd_sq (t : ℤ) : ∫ ω, ‖P₂.X t ω - P₁.X t ω‖ ^ 2 ∂μ ≤ δ := by
    simpa only [norm_sub_rev] using hbd t
  have hvar : 0 ≤ varianceL2Q P₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have h_dd : ∫ ω, ‖P₂.X h ω - P₁.X h ω‖ * ‖P₂.X 0 ω - P₁.X 0 ω‖ ∂μ ≤ δ :=
    (hcs (hd_mem h) (hd_mem 0) hδ hδ (hd_sq h) (hd_sq 0)).trans_eq
      (by rw [← sq, Real.sqrt_sq hδ])
  have h_d1 : ∫ ω, ‖P₂.X h ω - P₁.X h ω‖ * ‖P₁.X 0 ω‖ ∂μ ≤ Real.sqrt (δ * varianceL2Q P₁) :=
    hcs (hd_mem h) (h1_mem 0) hδ hvar (hd_sq h) (integral_norm_sq_X_eq_varianceL2Q h0₁ 0).le
  have h_1d : ∫ ω, ‖P₁.X h ω‖ * ‖P₂.X 0 ω - P₁.X 0 ω‖ ∂μ ≤ Real.sqrt (δ * varianceL2Q P₁) := by
    simpa only [mul_comm (varianceL2Q P₁) δ] using
      hcs (h1_mem h) (hd_mem 0) hvar hδ (integral_norm_sq_X_eq_varianceL2Q h0₁ h).le (hd_sq 0)
  have ha1 := integral_add (((hd_mem h).integrable_mul (hd_mem 0)).add
    ((hd_mem h).integrable_mul (h1_mem 0))) ((h1_mem h).integrable_mul (hd_mem 0))
  have ha2 := integral_add ((hd_mem h).integrable_mul (hd_mem 0))
    ((hd_mem h).integrable_mul (h1_mem 0))
  dsimp only [Pi.add_apply, Pi.mul_apply] at ha1 ha2
  rw [autocovOp_def, autocovOp_def, ← kernelCLM_sub, hilbertSchmidtNorm_kernelCLM, hsub_eq]
  calc ‖∫ ω, (tensorKernel (P₂.X h ω) (P₂.X 0 ω) - tensorKernel (P₁.X h ω) (P₁.X 0 ω)) ∂μ‖
      ≤ ∫ ω, ‖tensorKernel (P₂.X h ω) (P₂.X 0 ω) - tensorKernel (P₁.X h ω) (P₁.X 0 ω)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (‖P₂.X h ω - P₁.X h ω‖ * ‖P₂.X 0 ω - P₁.X 0 ω‖ +
          ‖P₂.X h ω - P₁.X h ω‖ * ‖P₁.X 0 ω‖ + ‖P₁.X h ω‖ * ‖P₂.X 0 ω - P₁.X 0 ω‖) ∂μ :=
        integral_mono hint_lhs hint_dom hpt
    _ = (∫ ω, ‖P₂.X h ω - P₁.X h ω‖ * ‖P₂.X 0 ω - P₁.X 0 ω‖ ∂μ) +
          (∫ ω, ‖P₂.X h ω - P₁.X h ω‖ * ‖P₁.X 0 ω‖ ∂μ) +
          (∫ ω, ‖P₁.X h ω‖ * ‖P₂.X 0 ω - P₁.X 0 ω‖ ∂μ) := by
        rw [ha1, ha2]
    _ ≤ δ + 2 * Real.sqrt (δ * varianceL2Q P₁) := by linarith

/-- Squared Hilbert-Schmidt autocovariance bound (`spectral_NN.tex`, lines 1745–1758). -/
theorem hilbertSchmidtNorm_sq_autocovOp_sub_le
    {P₁ P₂ : L2QProcess Q Ω μ} (h0₁ : IsMeanZeroWeaklyStationary P₁)
    (h0₂ : IsMeanZeroWeaklyStationary P₂) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbd : ∀ t : ℤ, ∫ ω, ‖P₁.X t ω - P₂.X t ω‖ ^ 2 ∂μ ≤ δ) (h : ℤ) :
    (autocovOp P₂ h - autocovOp P₁ h).hilbertSchmidtNorm ^ 2 ≤
      4 * (δ ^ 2 + 2 * δ * varianceL2Q P₁) := by
  have hvar : 0 ≤ varianceL2Q P₁ := integral_nonneg fun _ ↦ sq_nonneg _
  have hle := hilbertSchmidtNorm_autocovOp_sub_le h0₁ h0₂ hδ hbd h
  have hsq : (autocovOp P₂ h - autocovOp P₁ h).hilbertSchmidtNorm ^ 2 ≤
      (δ + Real.sqrt (δ * varianceL2Q P₁) + Real.sqrt (δ * varianceL2Q P₁)) ^ 2 :=
    pow_le_pow_left₀ (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (by linarith) 2
  have h3 : (δ + Real.sqrt (δ * varianceL2Q P₁) + Real.sqrt (δ * varianceL2Q P₁)) ^ 2 ≤
      4 * (δ ^ 2 + Real.sqrt (δ * varianceL2Q P₁) ^ 2 + Real.sqrt (δ * varianceL2Q P₁) ^ 2) := by
    nlinarith [sq_nonneg (δ - Real.sqrt (δ * varianceL2Q P₁)),
      sq_nonneg (δ + Real.sqrt (δ * varianceL2Q P₁) + Real.sqrt (δ * varianceL2Q P₁))]
  rw [Real.sq_sqrt (mul_nonneg hδ hvar)] at h3
  exact hsq.trans (h3.trans_eq (by ring))

private theorem lag_sup_bound_of_prop2 [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ)
    (h0 : IsMeanZeroWeaklyStationary P) {kind : ArchKind} {σ : ℝ → ℝ}
    (N : ℕ → ℕ → NeuralFieldProcess kind σ Q Ω μ)
    (hlim : ∀ {ε : ℝ}, 0 < ε → ∃ M₀ L₀ : ℕ, ∀ M ≥ M₀, ∀ L ≥ L₀,
      ∀ t : ℤ, ∫ ω, ‖P.X t ω - (N M L).toL2QProcess.X t ω‖ ^ 2 ∂μ < ε) :
    ∀ {ε : ℝ}, 0 < ε → ∃ M₀ L₀ : ℕ, ∀ M ≥ M₀, ∀ L ≥ L₀,
      (∀ h : ℤ, (autocovOp (N M L).toL2QProcess h - autocovOp P h).hilbertSchmidtNorm ^ 2 < ε) ∧
      (⨆ h : ℤ, (autocovOp (N M L).toL2QProcess h - autocovOp P h).hilbertSchmidtNorm ^ 2) < ε := by
  intro ε hε
  let V : ℝ := varianceL2Q P
  have hV : 0 ≤ V := integral_nonneg fun _ ↦ sq_nonneg _
  let δ : ℝ := min 1 ((ε / 8) / (1 + 2 * V))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨M₀, L₀, hML₀⟩ := hlim hδ
  refine ⟨M₀, L₀, fun M hM L hL ↦ ?_⟩
  have hle (h : ℤ) :
      (autocovOp (N M L).toL2QProcess h - autocovOp P h).hilbertSchmidtNorm ^ 2 ≤ ε / 2 := by
    have hbd := hilbertSchmidtNorm_sq_autocovOp_sub_le h0
      (N M L).isMeanZeroWeaklyStationary_toL2QProcess hδ.le (fun t ↦ (hML₀ M hM L hL t).le) h
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ (ε / 8) / (1 + 2 * V) := min_le_right _ _
    have hsq : δ ^ 2 + 2 * δ * V ≤ δ * (1 + 2 * V) := by nlinarith [hδ.le]
    have hmul : δ * (1 + 2 * V) ≤ ε / 8 :=
      (mul_le_mul_of_nonneg_right hδ2 (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
    exact hbd.trans (by linarith)
  exact ⟨fun h ↦ (hle h).trans_lt (half_lt_self hε),
    (ciSup_le hle).trans_lt (half_lt_self hε)⟩

/-- **Lemma 5 (Lemma C.2, `spectral_NN.tex`, lines 1710–1720)**: for the constructive
`NeuralFieldProcess` family $\widetilde{\mathfrak{X}}_t^{M, L}$ of Proposition 2 (Proposition C.1),
$\lim_{M, L \to \infty} \sup_{h \in \mathbb{Z}} \| C_h^{\widetilde{\mathfrak{X}}} - C_h^X
\|_{\mathcal{S}}^2 = 0$ jointly as $M, L \to \infty$. -/
theorem exists_lag_sup_hilbertSchmidtNorm_sq_autocovOp_sub_lt
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) :
    ∃ N : ℕ → ℕ → NeuralFieldProcess kind σ Q Ω μ,
      (∀ M L, (N M L).M = M ∧ (N M L).L = L) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ M₀ L₀ : ℕ, ∀ M ≥ M₀, ∀ L ≥ L₀,
        (∀ h : ℤ, (autocovOp (N M L).toL2QProcess h - autocovOp P h).hilbertSchmidtNorm ^ 2 < ε) ∧
        (⨆ h : ℤ, (autocovOp (N M L).toL2QProcess h - autocovOp P h).hilbertSchmidtNorm ^ 2) <
          ε) := by
  obtain ⟨N, hML, hlim⟩ := exists_neuralFieldProcess_seq_of_prop2 hQ_meas hQ_fin P h0 hP hUA
  exact ⟨N, hML, lag_sup_bound_of_prop2 P h0 N hlim⟩

/-- **Lemma 5 + Remark 1 (Lemma C.2 + Remark 3.1)**: real-valued specialization when
`IsRealValuedProcess P`. -/
theorem exists_real_lag_sup_hilbertSchmidtNorm_sq_autocovOp_sub_lt
    (hQ_meas : MeasurableSet Q) (hQ_fin : qMeasure Q Set.univ < ∞)
    [IsFiniteMeasure μ] (P : L2QProcess Q Ω μ) (h0 : IsMeanZeroWeaklyStationary P)
    (hP : SummableAutocovKernel P) (hreal : IsRealValuedProcess P) {kind : ArchKind}
    {σ : ℝ → ℝ} (hUA : HasUniversalApprox kind σ Q) :
    ∃ N : ℕ → ℕ → NeuralFieldProcess kind σ Q Ω μ,
      (∀ M L, (N M L).M = M ∧ (N M L).L = L) ∧
      (∀ M L, IsRealValuedProcess (N M L).toL2QProcess ∧
        (∀ m h, |h| ≤ (L : ℤ) → star ((N M L).g m h) = (N M L).g m h) ∧
        (∀ m t ω, star ((N M L).ξ m t ω) = (N M L).ξ m t ω)) ∧
      (∀ {ε : ℝ}, 0 < ε → ∃ M₀ L₀ : ℕ, ∀ M ≥ M₀, ∀ L ≥ L₀,
        (∀ h : ℤ, (autocovOp (N M L).toL2QProcess h - autocovOp P h).hilbertSchmidtNorm ^ 2 < ε) ∧
        (⨆ h : ℤ, (autocovOp (N M L).toL2QProcess h - autocovOp P h).hilbertSchmidtNorm ^ 2) <
          ε) := by
  obtain ⟨N, hML, hR, hlim⟩ :=
    exists_real_neuralFieldProcess_seq_of_prop2 hQ_meas hQ_fin P h0 hP hreal hUA
  exact ⟨N, hML, hR, lag_sup_bound_of_prop2 P h0 N hlim⟩

end LemmaFiveSection

end Papers.arxiv_2601_00284
