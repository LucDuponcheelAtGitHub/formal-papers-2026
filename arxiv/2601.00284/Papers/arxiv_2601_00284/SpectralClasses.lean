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
public import Papers.arxiv_2601_00284.UniversalApproximation

import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Spectral Neural Classes, Universal Approximation (Theorem 1), and Neural Random Fields

Formalizes Section 3 and Appendix C of Neda Mohammadi, Soham Sarkar, and Piotr Kokoszka,
*"Deep learning estimation of the spectral density of functional time series on large domains"*
(`arXiv:2601.00284v1`, lines 515–628, 1318–1550): classes $\mathcal{C}, \mathcal{D}, \mathcal{E}$,
Theorem 3.1, neural random fields (Eq. (3.6), Assumption 3.2), Theorem 3.2 (Eq. (3.7)), the
step-function counterexample to literal Eq. (3.8), the sharp Wiener-class characterization, and
Remark 3.1.

## Source correspondence

* `spectral_NN.tex` (Section 3, lines 515–628;
  Appendix C, lines 1318–1550): Eq. (3.3), Eq. (3.4), Eq. (3.5),
  Theorem 3.1, Eq. (3.6), Assumption 3.2, Theorem 3.2, Eq. (3.7),
  Eq. (3.8), Remark 3.1.

## Formalization Notes

* **Eq. (3.8) (`spectral_NN.tex`, lines 609–612, 1511–1529)**: Literal equality between
  $\mathcal{E}$ and spectral density kernels of neural random fields under Assumption 3.2 fails
  because every Assumption 3.2 spectral density is continuous while $\mathcal{E}$ contains
  `stepCounterexampleKernel` (`not_exists_neuralFieldProcess_stepCounterexample`). Restricting to
  `IsWienerMultiplierOn` yields `inNNSpectralWienerClass_iff_exists_neuralFieldProcess`.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal Topology BigOperators

section PrivateHelpers
private theorem neg_pi_le_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private theorem two_pi_ne_zero_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
private theorem ii_sum {ι E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  simpa only [← Finset.sum_apply] using IntervalIntegrable.sum s hf
private theorem ii_pi {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : ContinuousOn f (Set.Icc (-Real.pi) Real.pi)) :
    IntervalIntegrable f volume (-Real.pi) Real.pi := hf.intervalIntegrable_of_Icc neg_pi_le_pi
private theorem isFiniteMeasure_Ioc_pi :
    IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
private theorem ii_norm_sq_pi {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    IntervalIntegrable (fun θ ↦ ‖f θ‖ ^ 2) volume (-Real.pi) Real.pi :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mpr
    (hf.integrable_norm_pow two_ne_zero)
private theorem tensorKernel_sum_left {d : ℕ} {Q : Set (EuclideanDomain d)} {ι : Type*}
    (s : Finset ι) (f : ι → L2Q Q) (g : L2Q Q) :
    tensorKernel (∑ i ∈ s, f i) g = ∑ i ∈ s, tensorKernel (f i) g := by
  simpa only [tensorRightCLM_apply] using map_sum (tensorRightCLM g) f s
private theorem tensorKernel_sum_right {d : ℕ} {Q : Set (EuclideanDomain d)} {ι : Type*}
    (s : Finset ι) (f : L2Q Q) (g : ι → L2Q Q) :
    tensorKernel f (∑ i ∈ s, g i) = ∑ i ∈ s, tensorKernel f (g i) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih => simp [hi, ih]
private theorem continuous_tensorKernel_self {d : ℕ} {Q : Set (EuclideanDomain d)} :
    Continuous (fun f : L2Q Q ↦ tensorKernel f f) := by
  rw [Metric.continuous_iff]; intro g ε hε
  refine ⟨min 1 (ε / (2 * ‖g‖ + 2)), lt_min one_pos (by positivity), fun f hf ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev] at hf ⊢
  have hlt : 2 * ‖g‖ * ‖g - f‖ + ‖g - f‖ ^ 2 < (2 * ‖g‖ + 2) * (ε / (2 * ‖g‖ + 2)) := by
    nlinarith [hf.le.trans (min_le_left _ _), hf.trans_le (min_le_right _ _),
      norm_nonneg (g - f), norm_nonneg g]
  rw [mul_div_cancel₀ _ (by positivity)] at hlt
  exact (norm_tensorKernel_self_sub_le g f).trans_lt hlt
private theorem norm_exp_int_mul_I (h : ℤ) (θ : ℝ) :
    ‖Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp, show ((h : ℂ) * (θ : ℂ) * Complex.I).re = 0 by simp, Real.exp_zero]
private theorem star_exp_int_mul_I (h : ℤ) (θ : ℝ) : star (Complex.exp ((h : ℂ) * (θ : ℂ) *
    Complex.I)) = Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) := by
  rw [RCLike.star_def, ← Complex.exp_conj]; simp [mul_neg]
private theorem exp_mul_add_two_pi (h : ℤ) (θ : ℝ) :
    Complex.exp ((h : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) := by
  rw [show (h : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I = (h : ℂ) * (θ : ℂ) * Complex.I +
    (h : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private theorem continuous_spectralWeight (h : ℤ) : Continuous (spectralWeight h) := by
  rw [show spectralWeight h = fun θ : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp
    (-((h : ℂ) * (θ : ℂ) * Complex.I)) from funext (spectralWeight_def h)]; fun_prop
private theorem lt_abs_of_not_mem_Icc {L : ℕ} {h : ℤ}
    (hh : h ∉ Finset.Icc (-(L : ℤ)) (L : ℤ)) : (L : ℤ) < |h| := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hh; rcases abs_cases h <;> omega
end PrivateHelpers

/-! ### Section 1: Neural Sequence, Fourier, and Spectral Classes ($\mathcal{C}, \mathcal{D},
\mathcal{E}$) -/

section SpectralClassesSection
variable {d : ℕ} {Q : Set (EuclideanDomain d)}
/-- **Class $\mathcal{C}$ (Eq. (3.3))**: finitely supported neural sequences in
$L^2(\mathcal{Q})$. -/
def InNNSeqClass (kind : ArchKind) (σ : ℝ → ℝ) (g : ℤ → L2Q Q) : Prop :=
  ∃ L : ℕ, (∀ h : ℤ, |h| ≤ (L : ℤ) → InNNClass kind σ (g h)) ∧ (∀ h : ℤ, (L : ℤ) < |h| → g h = 0)
theorem inNNSeqClass_iff (kind : ArchKind) (σ : ℝ → ℝ) (g : ℤ → L2Q Q) :
    InNNSeqClass kind σ g ↔ ∃ L : ℕ, (∀ h : ℤ, |h| ≤ (L : ℤ) → InNNClass kind σ (g h)) ∧
      (∀ h : ℤ, (L : ℤ) < |h| → g h = 0) := Iff.rfl
theorem InNNSeqClass.zero (kind : ArchKind) (σ : ℝ → ℝ) : InNNSeqClass kind σ (0 : ℤ → L2Q Q) :=
  ⟨0, fun _ _ ↦ .zero kind σ, fun _ _ ↦ rfl⟩
theorem InNNSeqClass.inNNClass {kind : ArchKind} {σ : ℝ → ℝ} {g : ℤ → L2Q Q}
    (hg : InNNSeqClass kind σ g) (h : ℤ) : InNNClass kind σ (g h) :=
  let ⟨L, h1, h2⟩ := hg
  dite (|h| ≤ (L : ℤ)) (h1 h) fun hlt ↦ by rw [h2 h (lt_of_not_ge hlt)]; exact .zero kind σ
/-- Finite Fourier polynomial $\mathfrak{g}^{\ddagger}(\theta) = \sum_{h=-L}^L e^{\mi h \theta}
\mathfrak{g}_h$. -/
@[expose] noncomputable def nnFourierTransform (L : ℕ) (g : ℤ → L2Q Q) (θ : ℝ) : L2Q Q :=
  ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) • g h
theorem nnFourierTransform_def (L : ℕ) (g : ℤ → L2Q Q) (θ : ℝ) : nnFourierTransform L g θ =
    ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) • g h := rfl
@[simp] theorem nnFourierTransform_zero_seq (L : ℕ) (θ : ℝ) :
    nnFourierTransform L (0 : ℤ → L2Q Q) θ = 0 := by simp [nnFourierTransform_def]
theorem continuous_nnFourierTransform (L : ℕ) (g : ℤ → L2Q Q) :
    Continuous (nnFourierTransform L g) := by
  rw [show nnFourierTransform L g = fun θ : ℝ ↦ ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), Complex.exp
    ((h : ℂ) * (θ : ℂ) * Complex.I) • g h from funext (nnFourierTransform_def L g)]; fun_prop
theorem nnFourierTransform_add_two_pi (L : ℕ) (g : ℤ → L2Q Q) (θ : ℝ) :
    nnFourierTransform L g (θ + 2 * Real.pi) = nnFourierTransform L g θ :=
  Finset.sum_congr rfl fun h _ ↦ by rw [exp_mul_add_two_pi]
theorem nnFourierTransform_mono {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {g : ℤ → L2Q Q}
    (hg : ∀ h : ℤ, (L₁ : ℤ) < |h| → g h = 0) (θ : ℝ) :
    nnFourierTransform L₂ g θ = nnFourierTransform L₁ g θ :=
  (Finset.sum_subset (fun h hh ↦ by rw [Finset.mem_Icc] at hh ⊢; omega)
    fun h _ hh₁ ↦ by rw [hg h (lt_abs_of_not_mem_Icc hh₁), smul_zero]).symm
theorem isFourierTransformable_nnFourierTransform {L : ℕ} {g : ℤ → L2Q Q}
    (hg : ∀ h : ℤ, (L : ℤ) < |h| → g h = 0) : IsFourierTransformable g (nnFourierTransform L g) :=
  isFourierTransformable_of_finiteSupport L fun h hh ↦ hg h (lt_abs_of_not_mem_Icc hh)
/-- **Hermitian symmetry**: for real-valued coefficients (`star (g h) = g h`),
$\mathfrak{g}^{\ddagger}(-\theta) = \overline{\mathfrak{g}^{\ddagger}(\theta)}$. -/
theorem nnFourierTransform_neg_of_star_eq (L : ℕ) {g : ℤ → L2Q Q}
    (hreal : ∀ h : ℤ, |h| ≤ (L : ℤ) → star (g h) = g h) (θ : ℝ) :
    nnFourierTransform L g (-θ) = star (nnFourierTransform L g θ) := by
  rw [nnFourierTransform_def, nnFourierTransform_def, star_sum]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [star_smul, hreal h (abs_le.mpr (Finset.mem_Icc.mp hh)), star_exp_int_mul_I]; congr 2
  push_cast; ring
/-- **Class $\mathcal{D}$ (Eq. (3.4))**: Fourier transforms on $[-\pi, \pi]$ of
sequences in $\mathcal{C}$. -/
def InNNFourierClass (kind : ArchKind) (σ : ℝ → ℝ) (G : ℝ → L2Q Q) : Prop :=
  ∃ (L : ℕ) (g : ℤ → L2Q Q), (∀ h : ℤ, |h| ≤ (L : ℤ) → InNNClass kind σ (g h)) ∧
    (∀ h : ℤ, (L : ℤ) < |h| → g h = 0) ∧
    ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, G θ = nnFourierTransform L g θ
theorem inNNFourierClass_iff (kind : ArchKind) (σ : ℝ → ℝ) (G : ℝ → L2Q Q) :
    InNNFourierClass kind σ G ↔ ∃ (L : ℕ) (g : ℤ → L2Q Q),
      (∀ h : ℤ, |h| ≤ (L : ℤ) → InNNClass kind σ (g h)) ∧ (∀ h : ℤ, (L : ℤ) < |h| → g h = 0) ∧
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, G θ = nnFourierTransform L g θ := Iff.rfl
theorem InNNFourierClass.zero (kind : ArchKind) (σ : ℝ → ℝ) :
    InNNFourierClass kind σ (0 : ℝ → L2Q Q) :=
  ⟨0, 0, fun _ _ ↦ .zero kind σ, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
theorem InNNFourierClass.nnFourierTransform {kind : ArchKind} {σ : ℝ → ℝ} {L : ℕ}
    {g : ℤ → L2Q Q} (hin : ∀ h : ℤ, |h| ≤ (L : ℤ) → InNNClass kind σ (g h))
    (hz : ∀ h : ℤ, (L : ℤ) < |h| → g h = 0) :
    InNNFourierClass kind σ (nnFourierTransform L g) := ⟨L, g, hin, hz, fun _ _ ↦ rfl⟩
theorem InNNFourierClass.continuousOn {kind : ArchKind} {σ : ℝ → ℝ} {G : ℝ → L2Q Q}
    (hG : InNNFourierClass kind σ G) : ContinuousOn G (Set.Icc (-Real.pi) Real.pi) :=
  let ⟨L, g, _, _, hEq⟩ := hG; (continuous_nnFourierTransform L g).continuousOn.congr hEq
private theorem exists_uniform_bound_inNNFourierClass {kind : ArchKind} {σ : ℝ → ℝ} {M : ℕ}
    {g : Fin M → ℝ → L2Q Q} (hg : ∀ m : Fin M, InNNFourierClass kind σ (g m)) :
    ∃ (L : ℕ) (gSeq : Fin M → ℤ → L2Q Q),
      (∀ m h, |h| ≤ (L : ℤ) → InNNClass kind σ (gSeq m h)) ∧
      (∀ m h, (L : ℤ) < |h| → gSeq m h = 0) ∧
      ∀ m, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, g m θ = nnFourierTransform L (gSeq m) θ := by
  choose L_m g_m hin_m hz_m heq_m using hg; refine ⟨Finset.univ.sup L_m, g_m, fun m h _ ↦
    dite (|h| ≤ (L_m m : ℤ)) (hin_m m h) fun hlt ↦ by
      rw [hz_m m h (lt_of_not_ge hlt)]; exact .zero kind σ,
    fun m h hgt ↦ hz_m m h (lt_of_le_of_lt (Int.ofNat_le.mpr (Finset.le_sup (Finset.mem_univ m)))
      hgt), fun m θ hθ ↦ (heq_m m θ hθ).trans
      (nnFourierTransform_mono (Finset.le_sup (Finset.mem_univ m)) (hz_m m) θ).symm⟩
/-- Spectral kernel $\mathfrak{f}(\theta) = \sum_{m < M} \eta_m(\theta)
\mathfrak{g}^{\ddagger}_m(\theta) \otimes \mathfrak{g}^{\ddagger}_m(\theta)$ (Eq. (3.5)).
-/
@[expose] noncomputable def nnSpectralKernel (M : ℕ) (η : ℕ → ℝ → ℝ) (g : Fin M → ℝ → L2Q Q)
    (θ : ℝ) : L2QQ Q := ∑ m : Fin M, (η m θ : ℂ) • tensorKernel (g m θ) (g m θ)
theorem nnSpectralKernel_def (M : ℕ) (η : ℕ → ℝ → ℝ) (g : Fin M → ℝ → L2Q Q) (θ : ℝ) :
    nnSpectralKernel M η g θ = ∑ m : Fin M, (η m θ : ℂ) • tensorKernel (g m θ) (g m θ) := rfl
@[simp] theorem nnSpectralKernel_zero (η : ℕ → ℝ → ℝ) (g : Fin 0 → ℝ → L2Q Q) (θ : ℝ) :
    nnSpectralKernel 0 η g θ = 0 := by rw [nnSpectralKernel_def]; simp
/-- Spectral operator $\mathcal{K}_{\mathfrak{f}(\theta)}$ associated to `nnSpectralKernel`. -/
@[expose] noncomputable def nnSpectralOp (M : ℕ) (η : ℕ → ℝ → ℝ) (g : Fin M → ℝ → L2Q Q)
    (θ : ℝ) : L2Q Q →L[ℂ] L2Q Q := kernelCLM (nnSpectralKernel M η g θ)
theorem nnSpectralOp_def (M : ℕ) (η : ℕ → ℝ → ℝ) (g : Fin M → ℝ → L2Q Q) (θ : ℝ) :
    nnSpectralOp M η g θ = kernelCLM (nnSpectralKernel M η g θ) := rfl
/-- **Class $\mathcal{E}$ (Eq. (3.5))**: spectral density kernels built from multipliers
$\eta \in \mathcal{A}$ and Fourier-transformed networks $\mathfrak{g}_m^\ddagger \in \mathcal{D}$.
-/
def InNNSpectralClass (kind : ArchKind) (σ : ℝ → ℝ) (f : ℝ → L2QQ Q) : Prop :=
  ∃ (M : ℕ) (η : ℕ → ℝ → ℝ) (g : Fin M → ℝ → L2Q Q),
    BoundedNonnegMultiplierOn (↑(Finset.range M)) η ∧ (∀ m : Fin M, InNNFourierClass kind σ (g m))
    ∧ ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, f θ = nnSpectralKernel M η g θ
theorem inNNSpectralClass_iff (kind : ArchKind) (σ : ℝ → ℝ) (f : ℝ → L2QQ Q) :
    InNNSpectralClass kind σ f ↔ ∃ (M : ℕ) (η : ℕ → ℝ → ℝ) (g : Fin M → ℝ → L2Q Q),
      BoundedNonnegMultiplierOn (↑(Finset.range M)) η ∧
      (∀ m : Fin M, InNNFourierClass kind σ (g m)) ∧
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, f θ = nnSpectralKernel M η g θ := Iff.rfl
theorem InNNSpectralClass.zero (kind : ArchKind) (σ : ℝ → ℝ) :
    InNNSpectralClass kind σ (0 : ℝ → L2QQ Q) :=
  ⟨0, 0, Fin.elim0, (boundedNonnegMultiplierOn_iff _ _).mpr ⟨fun _ hm ↦ by simp at hm,
    fun _ _ _ _ ↦ rfl, ⟨0, by rintro _ ⟨_, hm, _⟩; simp at hm⟩⟩, fun m ↦ m.elim0,
    fun _ _ ↦ by simp⟩
theorem inNNSpectralClass_iff_boundedNonnegMultiplier (kind : ArchKind) (σ : ℝ → ℝ)
    (f : ℝ → L2QQ Q) :
    InNNSpectralClass kind σ f ↔ ∃ (M : ℕ) (η : ℕ → ℝ → ℝ) (g : Fin M → ℝ → L2Q Q),
      BoundedNonnegMultiplier η ∧ (∀ m : Fin M, InNNFourierClass kind σ (g m)) ∧
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, f θ = nnSpectralKernel M η g θ :=
  ⟨fun ⟨M, η, g, hη, hg, h⟩ ↦ ⟨M, η, g, hη.boundedNonnegMultiplier, hg, h⟩,
    fun ⟨M, η, g, hη, hg, h⟩ ↦ ⟨M, fun m θ ↦ if m < M then η m θ else 0, g,
      boundedNonnegMultiplierOn_range_of_boundedNonnegMultiplier hη M, hg, fun θ hθ ↦ by
        rw [h θ hθ, nnSpectralKernel_def, nnSpectralKernel_def]
        exact Finset.sum_congr rfl fun m _ ↦ by simp [m.isLt]⟩⟩
/-- Every spectral kernel $\mathfrak{f} \in \mathcal{E}$ is pointwise self-adjoint on
$[-\pi, \pi]$ (lines 545–546). -/
theorem isSelfAdjointKernel_of_inNNSpectralClass {kind : ArchKind} {σ : ℝ → ℝ} {f : ℝ → L2QQ Q}
    (hf : InNNSpectralClass kind σ f) {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    IsSelfAdjointKernel (f θ) := by
  obtain ⟨M, η, g, -, -, heq⟩ := hf; rw [heq θ hθ, nnSpectralKernel_def, isSelfAdjointKernel_iff]
  intro u v; simp_rw [← kernelCLMMap_apply, map_sum, sum_apply, l2Inner_def, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; simpa only [kernelCLMMap_apply, l2Inner_def] using
    (isSelfAdjointKernel_iff _).mp (isSelfAdjointKernel_real_smul_tensorKernel_self (η m θ)
      (g m θ)) u v
/-- Every spectral kernel $\mathfrak{f} \in \mathcal{E}$ is pointwise non-negative definite on
$[-\pi, \pi]$ (lines 545–546). -/
theorem isNonnegDefiniteKernel_of_inNNSpectralClass {kind : ArchKind} {σ : ℝ → ℝ}
    {f : ℝ → L2QQ Q} (hf : InNNSpectralClass kind σ f) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) : IsNonnegDefiniteKernel (f θ) := by
  refine ⟨isSelfAdjointKernel_of_inNNSpectralClass hf hθ, fun u ↦ ?_⟩
  obtain ⟨M, η, g, hη, -, heq⟩ := hf; rw [heq θ hθ, nnSpectralKernel_def]
  simp_rw [← kernelCLMMap_apply, map_sum, sum_apply, l2Inner_def, inner_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun m _ ↦ ?_; simpa only [kernelCLMMap_apply, l2Inner_def] using
    (isNonnegDefiniteKernel_smul_tensorKernel_self (hη.boundedNonnegMultiplier.nonneg m.1 hθ)
      (g m θ)).2 u
end SpectralClassesSection

/-! ### Section 2: Universal Approximation (Theorem 3.1) -/

section TheoremOneSection
variable {d : ℕ} {Q : Set (EuclideanDomain d)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
private theorem two_mul_add_one_le_two_pow_pred {L : ℕ} (hL : 5 ≤ L) :
    2 * L + 1 ≤ 2 ^ (L - 1) := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have : 2 ^ k = 2 ^ (k - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
    rw [Nat.add_sub_cancel]; omega
private theorem sum_inv_two_pow_natAbs_le_three (L : ℕ) :
    ∑ h ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), ((2 : ℝ) ^ h.natAbs)⁻¹ ≤ 3 := by
  suffices h : ∀ k : ℕ, ∑ h ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), ((2 : ℝ) ^ h.natAbs)⁻¹ ≤
      3 - 2 / (2 : ℝ) ^ k from (h L).trans (sub_le_self 3 (by positivity))
  intro k; induction k with
  | zero => norm_num
  | succ k ih =>
    have hsp : Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ) = insert ((k + 1 : ℕ) : ℤ)
        (insert (-((k + 1 : ℕ) : ℤ)) (Finset.Icc (-(k : ℤ)) (k : ℤ))) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    simp only [Int.natAbs_natCast, Int.natAbs_neg]; have : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    linarith [show ((2 : ℝ) ^ (k + 1))⁻¹ + ((2 : ℝ) ^ (k + 1))⁻¹ + (3 - 2 / (2 : ℝ) ^ k) =
      3 - 2 / (2 : ℝ) ^ (k + 1) by rw [pow_succ' 2 k]; field_simp; ring]
private theorem integral_norm_le_sqrt_two_pi_mul_sqrt_integral_sq {f : ℝ → L2Q Q}
    (hf : MemLp f 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) :
    (∫ θ in (-Real.pi)..Real.pi, ‖f θ‖) ≤
      Real.sqrt (2 * Real.pi) * Real.sqrt (∫ θ in (-Real.pi)..Real.pi, ‖f θ‖ ^ 2) := by
  have := isFiniteMeasure_Ioc_pi
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (memLp_const (1 : ℝ)) hf.norm
  simp only [one_mul, one_pow, ← intervalIntegral.integral_of_le neg_pi_le_pi,
    intervalIntegral.integral_const, smul_eq_mul, mul_one,
    show Real.pi - -Real.pi = 2 * Real.pi by ring] at hcs
  rw [← Real.sqrt_sq (intervalIntegral.integral_nonneg neg_pi_le_pi fun _ _ ↦ norm_nonneg _),
    ← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hcs
private theorem ii_trunc {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) (M : ℕ) :
    IntervalIntegrable (truncatedSpectralDensityKernel D M) volume (-Real.pi) Real.pi := by
  have := isFiniteMeasure_Ioc_pi
  rw [show truncatedSpectralDensityKernel D M = fun θ ↦ ∑ m ∈ Finset.range M,
      (D.eigval m θ : ℂ) • tensorKernel (D.eigfun m θ) (D.eigfun m θ) from
    funext (truncatedSpectralDensityKernel_def D M)]
  refine ii_sum (Finset.range M) fun m _ ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le
    neg_pi_le_pi).mpr (Integrable.of_bound ((Complex.continuous_ofReal.comp
      (continuous_eigval D hP m)).aestronglyMeasurable.smul
        (continuous_tensorKernel_self.comp_aestronglyMeasurable
          ((D.aestronglyMeasurable_eigfun m).mono_set Set.Ioc_subset_Icc_self)))
      ((2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖) (Eventually.of_forall fun θ ↦ by
        rw [norm_smul, norm_tensorKernel, D.norm_eigfun, mul_one, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (D.eigval_nonneg m θ)]
        exact eigval_le_tsum_autocovKernel D hP m θ))
private theorem memLp_sub_eigfun {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P) (m : ℕ)
    {g : ℝ → L2Q Q} (hg : Continuous g) :
    MemLp (fun θ ↦ D.eigfun m θ - g θ) 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
  have := isFiniteMeasure_Ioc_pi
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound (((D.aestronglyMeasurable_eigfun m).mono_set
    Set.Ioc_subset_Icc_self).sub hg.aestronglyMeasurable) (1 + C) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact (norm_sub_le _ _).trans (add_le_add (D.norm_eigfun m θ).le
    (hC θ (Set.Ioc_subset_Icc_self hθ)))
private theorem exists_nnFourier_l2_approx {P : L2QProcess Q Ω μ} (D : SpectralDecomposition P)
    {kind : ArchKind} {σ : ℝ → ℝ} (hUA : HasUniversalApprox kind σ Q) (M : ℕ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ (L : ℕ) (g_seq : Fin M → ℤ → L2Q Q),
      (∀ m h, |h| ≤ (L : ℤ) → InNNClass kind σ (g_seq m h)) ∧
      (∀ m h, (L : ℤ) < |h| → g_seq m h = 0) ∧ ∀ m : Fin M, (∫ θ in (-Real.pi)..Real.pi,
        ‖D.eigfun m.1 θ - nnFourierTransform L (g_seq m) θ‖ ^ 2) ≤ 8 * δ ^ 2 := by
  choose L_m hL_m using fun m : Fin M ↦ eventually_atTop.mp
    ((isFourierTransformable_freqEigenCoeffs D m.1).tendsto.eventually_lt_const (sq_pos_of_pos hδ))
  let L : ℕ := max 5 (Finset.univ.sup L_m); let I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let c : ℝ := (2 : ℝ) ^ (L - 1); have hc_pos : 0 < c := by positivity
  have hc_card : (I.card : ℝ) ≤ c := by
    dsimp only [c]; exact_mod_cast (show I.card = 2 * L + 1 by simp only [I, Int.card_Icc]; omega
      ).le.trans (two_mul_add_one_le_two_pow_pred (le_max_left _ _))
  choose g_raw hg_nn hg_norm using fun (m : Fin M) (h : ℤ) ↦ (hasUniversalApprox_iff.mp hUA)
    (freqEigenCoeffs D m.1 h) (Real.sqrt (δ ^ 2 / (6 * Real.pi * c * (2 : ℝ) ^ h.natAbs)))
    (by positivity)
  let g_seq : Fin M → ℤ → L2Q Q := fun m h ↦ if |h| ≤ (L : ℤ) then g_raw m h else 0
  refine ⟨L, g_seq, fun m h hh ↦ by simpa [g_seq, hh] using hg_nn m h,
    fun m h hh ↦ by simp [g_seq, hh.not_ge], fun m ↦ ?_⟩
  let g_ft := nnFourierTransform L (g_seq m)
  let S_φ := nnFourierTransform L (freqEigenCoeffs D m.1)
  have ii (s : ℤ → L2Q Q) :=
    ii_norm_sq_pi (memLp_sub_eigfun D m.1 (continuous_nnFourierTransform L s))
  have hint2 : IntervalIntegrable (fun θ ↦ ‖S_φ θ - g_ft θ‖ ^ 2) volume (-Real.pi) Real.pi :=
    ii_pi ((((continuous_nnFourierTransform L (freqEigenCoeffs D m.1)).sub
      (continuous_nnFourierTransform L (g_seq m))).norm.pow 2).continuousOn)
  have hpt2 (θ : ℝ) : ‖S_φ θ - g_ft θ‖ ^ 2 ≤ δ ^ 2 / (2 * Real.pi) := by
    let term (h : ℤ) :=
      Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) • (freqEigenCoeffs D m.1 h - g_raw m h)
    have hsub : S_φ θ - g_ft θ = ∑ h ∈ I, term h := by
      dsimp only [S_φ, g_ft, term]; rw [nnFourierTransform_def, nnFourierTransform_def,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h hh ↦ by
        simp [g_seq, abs_le.mpr (Finset.mem_Icc.mp hh), smul_sub]
    have hs2 : ∑ h ∈ I, ‖term h‖ ^ 2 ≤
        (δ ^ 2 / (6 * Real.pi * c)) * ∑ h ∈ I, ((2 : ℝ) ^ h.natAbs)⁻¹ := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h _ ↦ ?_
      rw [norm_smul, norm_exp_int_mul_I, one_mul]
      exact (pow_lt_pow_left₀ (hg_norm m h) (norm_nonneg _) two_ne_zero).le.trans_eq
        ((Real.sq_sqrt (by positivity)).trans (by ring))
    have hcs := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I fun h ↦ term h) 2).trans
      (by simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
        Finset.sum_mul_sq_le_sq_mul_sq I (fun _ ↦ (1 : ℝ)) fun h ↦ ‖term h‖)
    rw [hsub]; exact (hcs.trans (mul_le_mul_of_nonneg_right hc_card
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).trans ((mul_le_mul_of_nonneg_left
        (hs2.trans (mul_le_mul_of_nonneg_left (sum_inv_two_pow_natAbs_le_three L) (by positivity)))
        hc_pos.le).trans_eq (by field_simp [hc_pos.ne']; ring))
  have hI2 : (∫ θ in (-Real.pi)..Real.pi, ‖S_φ θ - g_ft θ‖ ^ 2) ≤ δ ^ 2 :=
    (intervalIntegral.integral_mono_on neg_pi_le_pi hint2 intervalIntegrable_const fun θ _ ↦
      hpt2 θ).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]
                           field_simp [Real.pi_pos.ne']; ring)
  have hI1 : (∫ θ in (-Real.pi)..Real.pi, ‖D.eigfun m.1 θ - S_φ θ‖ ^ 2) < δ ^ 2 := by
    simpa only [S_φ, nnFourierTransform_def, norm_sub_rev (D.eigfun m.1 _)] using
      hL_m m L (le_trans (Finset.le_sup (Finset.mem_univ m)) (le_max_right _ _))
  have hm := intervalIntegral.integral_mono_on neg_pi_le_pi (ii (g_seq m))
    (((ii (freqEigenCoeffs D m.1)).const_mul 2).add (hint2.const_mul 2)) fun θ _ ↦ by
      nlinarith [norm_sub_le_norm_sub_add_norm_sub (D.eigfun m.1 θ) (S_φ θ) (g_ft θ),
        sq_nonneg (‖D.eigfun m.1 θ - S_φ θ‖ - ‖S_φ θ - g_ft θ‖),
        norm_nonneg (D.eigfun m.1 θ - g_ft θ)]
  rw [intervalIntegral.integral_add ((ii (freqEigenCoeffs D m.1)).const_mul 2) (hint2.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
  linarith [hm, hI1, hI2, sq_nonneg δ]
/-- **Theorem 3.1 (via `SpectralDecomposition`)**: under Assumption 2.1 (`SummableAutocovKernel P`)
and Assumption 3.1 (`HasUniversalApprox kind σ Q`), every spectral density kernel $f^X$ is
approximated arbitrarily closely in $\int_{-\pi}^{\pi} \|f^X(\theta) -
\mathfrak{f}(\theta)\|_{\mathcal{S}} \, d\theta$ by an element $\mathfrak{f} \in \mathcal{E}$. -/
theorem exists_inNNSpectralClass_integral_norm_lt_of_decomp {P : L2QProcess Q Ω μ}
    (D : SpectralDecomposition P) (hP : SummableAutocovKernel P) {kind : ArchKind} {σ : ℝ → ℝ}
    (hUA : HasUniversalApprox kind σ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → L2QQ Q, InNNSpectralClass kind σ f ∧
      IntervalIntegrable (fun θ ↦ ‖spectralDensityKernel P θ - f θ‖) volume
        (-Real.pi) Real.pi ∧
      (∫ θ in (-Real.pi)..Real.pi, ‖spectralDensityKernel P θ - f θ‖) < ε := by
  have := isFiniteMeasure_Ioc_pi
  obtain ⟨M, hM_err⟩ :=
    exists_integral_norm_spectralDensityKernel_sub_truncated_lt D hP (half_pos hε)
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · exact ⟨0, .zero kind σ,
      by simpa only [Pi.zero_apply, sub_zero] using
        (ii_pi (continuous_spectralDensityKernel hP).continuousOn).norm,
      by simpa only [truncatedSpectralDensityKernel_zero, Pi.zero_apply] using
        hM_err.trans (half_lt_self hε)⟩
  let B : ℝ := (2 * Real.pi)⁻¹ * ∑' h : ℤ, ‖autocovKernel P h‖ + 1
  let C_m : ℝ := 2 * B * Real.sqrt (2 * Real.pi) * Real.sqrt 8 + B * 8
  let δ : ℝ := min 1 ((ε / 2) / (2 * (M : ℝ) * C_m))
  have hB_pos : 0 < B := by positivity
  have hC_pos : 0 < C_m := by positivity
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨L, g_seq, hg_in, hg_zero, h_l2⟩ := exists_nnFourier_l2_approx D hUA M hδ_pos
  let g_ft : Fin M → ℝ → L2Q Q := fun m ↦ nnFourierTransform L (g_seq m)
  let η : ℕ → ℝ → ℝ := fun m θ ↦ if m < M then D.eigval m θ else 0
  let f : ℝ → L2QQ Q := nnSpectralKernel M η g_ft
  have hdiff (m : Fin M) := memLp_sub_eigfun D m.1 (continuous_nnFourierTransform L (g_seq m))
  have hm1 (m : Fin M) : IntervalIntegrable (fun θ ↦ ‖D.eigfun m.1 θ - g_ft m θ‖) volume
      (-Real.pi) Real.pi := (intervalIntegrable_iff_integrableOn_Ioc_of_le neg_pi_le_pi).mpr
    ((hdiff m).norm.integrable one_le_two)
  have hm2 (m : Fin M) := ii_norm_sq_pi (hdiff m)
  have hf_cont : Continuous f := by
    rw [show f = fun θ ↦ ∑ m : Fin M, (η m θ : ℂ) • tensorKernel (g_ft m θ) (g_ft m θ) from
      funext (nnSpectralKernel_def M η g_ft)]
    exact continuous_finsetSum Finset.univ fun m _ ↦ (Complex.continuous_ofReal.comp (by
      simpa [η, m.isLt] using continuous_eigval D hP m.1)).smul
      (continuous_tensorKernel_self.comp (continuous_nnFourierTransform L (g_seq m)))
  have htrunc_int := ((ii_trunc D hP M).sub (ii_pi hf_cont.continuousOn)).norm
  have htrunc_err :
      (∫ θ in (-Real.pi)..Real.pi, ‖truncatedSpectralDensityKernel D M θ - f θ‖) < ε / 2 := by
    have hG (m : Fin M) := ((hm1 m).const_mul (2 * B)).add ((hm2 m).const_mul B)
    have hpt (θ : ℝ) : ‖truncatedSpectralDensityKernel D M θ - f θ‖ ≤ ∑ m : Fin M,
        (2 * B * ‖D.eigfun m.1 θ - g_ft m θ‖ + B * ‖D.eigfun m.1 θ - g_ft m θ‖ ^ 2) := by
      have hsplit : truncatedSpectralDensityKernel D M θ - f θ = ∑ m : Fin M,
          (D.eigval m.1 θ : ℂ) • (tensorKernel (D.eigfun m.1 θ) (D.eigfun m.1 θ) -
            tensorKernel (g_ft m θ) (g_ft m θ)) := by
        rw [truncatedSpectralDensityKernel_def, show f θ = _ from nnSpectralKernel_def _ _ _ _,
          Finset.sum_range (fun m ↦ (D.eigval m θ : ℂ) • tensorKernel (D.eigfun m θ)
            (D.eigfun m θ)), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by simp [η, m.isLt, smul_sub]
      rw [hsplit]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (D.eigval_nonneg m.1 θ)]
      have htk := norm_tensorKernel_self_sub_le (D.eigfun m.1 θ) (g_ft m θ)
      rw [D.norm_eigfun, mul_one] at htk
      exact (mul_le_mul ((eigval_le_tsum_autocovKernel D hP m.1 θ).trans (by linarith)) htk
        (norm_nonneg _) hB_pos.le).trans_eq (by ring)
    have hterm (m : Fin M) : (∫ θ in (-Real.pi)..Real.pi, (2 * B * ‖D.eigfun m.1 θ -
        g_ft m θ‖ + B * ‖D.eigfun m.1 θ - g_ft m θ‖ ^ 2)) ≤ C_m * δ := by
      rw [intervalIntegral.integral_add ((hm1 m).const_mul (2 * B)) ((hm2 m).const_mul B),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hcs := (integral_norm_le_sqrt_two_pi_mul_sqrt_integral_sq (hdiff m)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (h_l2 m)) (Real.sqrt_nonneg _))
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8) (δ ^ 2), Real.sqrt_sq hδ_pos.le] at hcs
      have hsq : δ ^ 2 ≤ δ := by nlinarith [min_le_left 1 ((ε / 2) / (2 * (M : ℝ) * C_m))]
      exact (add_le_add (mul_le_mul_of_nonneg_left hcs (by positivity)) (mul_le_mul_of_nonneg_left
        ((h_l2 m).trans (mul_le_mul_of_nonneg_left hsq (by norm_num))) hB_pos.le)).trans_eq
        (by dsimp only [C_m]; ring)
    have hmono := (intervalIntegral.integral_mono_on neg_pi_le_pi htrunc_int
      (ii_sum Finset.univ fun m _ ↦ hG m) fun θ _ ↦ hpt θ).trans_eq
      (intervalIntegral.integral_finsetSum fun m _ ↦ hG m)
    have hsum : (∑ m : Fin M, ∫ θ in (-Real.pi)..Real.pi, (2 * B * ‖D.eigfun m.1 θ - g_ft m θ‖ +
        B * ‖D.eigfun m.1 θ - g_ft m θ‖ ^ 2)) ≤ (M : ℝ) * (C_m * δ) := by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun m _ ↦ hterm m
    have hbd : (M : ℝ) * (C_m * δ) ≤ ε / 4 := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le) (Nat.cast_nonneg _)).trans_eq
        (by field_simp [(Nat.cast_ne_zero.mpr hM_pos.ne'), hC_pos.ne']; ring)
    linarith [hmono, hsum, hbd]
  have h1_int :=
    ((ii_pi (continuous_spectralDensityKernel hP).continuousOn).sub (ii_trunc D hP M)).norm
  have hf_int : IntervalIntegrable (fun θ ↦ ‖spectralDensityKernel P θ - f θ‖) volume
      (-Real.pi) Real.pi :=
    ((ii_pi (continuous_spectralDensityKernel hP).continuousOn).sub
      (ii_pi hf_cont.continuousOn)).norm
  refine ⟨f, ⟨M, η, g_ft, boundedNonnegMultiplierOn_range_of_boundedNonnegMultiplier
    (boundedNonnegMultiplier_eigval D hP) M,
    fun m ↦ InNNFourierClass.nnFourierTransform (hg_in m) (hg_zero m), fun _ _ ↦ rfl⟩,
    hf_int, ?_⟩
  have htri := intervalIntegral.integral_mono_on neg_pi_le_pi hf_int
    (h1_int.add htrunc_int) fun θ _ ↦ by
      rw [← sub_add_sub_cancel (spectralDensityKernel P θ)
        (truncatedSpectralDensityKernel D M θ) (f θ)]; exact norm_add_le _ _
  rw [intervalIntegral.integral_add h1_int htrunc_int] at htri; linarith [htri, hM_err, htrunc_err]
/-- **Theorem 3.1 (degenerate domain)**: when `Subsingleton (L2Q Q)`, taking $M = 0$ yields
$f = 0 \in \mathcal{E}$ with zero error. -/
theorem exists_inNNSpectralClass_integral_norm_lt_of_subsingleton (P : L2QProcess Q Ω μ)
    [Subsingleton (L2Q Q)] (kind : ArchKind) (σ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → L2QQ Q, InNNSpectralClass kind σ f ∧
      IntervalIntegrable (fun θ ↦ ‖spectralDensityKernel P θ - f θ‖) volume
        (-Real.pi) Real.pi ∧
      (∫ θ in (-Real.pi)..Real.pi, ‖spectralDensityKernel P θ - f θ‖) < ε := by
  have hsp := MeasureTheory.measure_spanningSets_lt_top (qMeasure Q)
  have hq0 : qMeasure Q = 0 := Measure.measure_univ_eq_zero.mp (by
    rw [← iUnion_spanningSets (qMeasure Q)]; refine measure_iUnion_null fun n ↦ ?_; by_contra hne
    have hn := congrArg norm (Subsingleton.elim (indicatorConstLp 2
      (MeasureTheory.measurableSet_spanningSets _ n) (hsp n).ne (1 : ℂ) : L2Q Q) 0)
    rw [norm_zero, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
      Measure.real_def] at hn
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hne (hsp n).ne)
      (1 / (2 : ℝ≥0∞).toReal)).ne' hn)
  have : Subsingleton (L2QQ Q) := ⟨fun K₁ K₂ ↦ Lp.ext_iff.mpr (ae_iff.mpr
    (measure_mono_null (Set.subset_univ _)
      (by rw [Measure.prod_apply MeasurableSet.univ, hq0]; simp)))⟩
  have hz : ∀ θ : ℝ, spectralDensityKernel P θ - (0 : ℝ → L2QQ Q) θ = 0 :=
    fun _ ↦ Subsingleton.elim _ _
  exact ⟨0, .zero kind σ, by simp only [hz, norm_zero, intervalIntegrable_const], by
    simpa only [hz, norm_zero, intervalIntegral.integral_zero] using hε⟩
end TheoremOneSection

/-! ### Section 3: Neural Random Fields (Eq. (3.6)) and Assumption 3.2 -/

section UnitIntervalCarrier
/-- The one-dimensional unit interval $[0, 1] \subseteq \mathbb{R}^1$. -/
@[expose] def unitIntervalDomain : Set (EuclideanDomain 1) :=
  WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
theorem unitIntervalDomain_def :
    unitIntervalDomain = WithLp.ofLp ⁻¹' Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := rfl
theorem mem_unitIntervalDomain_iff {u : EuclideanDomain 1} :
    u ∈ unitIntervalDomain ↔ ∀ i : Fin 1, u.ofLp i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨fun h i ↦ Set.mem_pi.mp h i trivial, fun h ↦ Set.mem_pi.mpr fun i _ ↦ h i⟩
theorem qMeasure_unitIntervalDomain_univ : qMeasure unitIntervalDomain Set.univ = 1 := by
  rw [qMeasure_def, Measure.restrict_apply_univ, unitIntervalDomain_def,
    (PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage (MeasurableSet.univ_pi
      fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi, Measure.pi_pi]; simp
theorem memLp_one_unitInterval :
    MemLp (fun _ : EuclideanDomain 1 ↦ (1 : ℂ)) 2 (qMeasure unitIntervalDomain) :=
  have : IsProbabilityMeasure (qMeasure unitIntervalDomain) := ⟨qMeasure_unitIntervalDomain_univ⟩
  memLp_const (1 : ℂ)
/-- Constant unit function $1_{[0, 1]} \in L^2([0, 1])$. -/
@[expose] noncomputable def unitIntervalOne : L2Q unitIntervalDomain :=
  memLp_one_unitInterval.toLp (fun _ ↦ (1 : ℂ))
theorem unitIntervalOne_def :
    unitIntervalOne = memLp_one_unitInterval.toLp (fun _ ↦ (1 : ℂ)) := rfl
@[simp] theorem norm_unitIntervalOne : ‖unitIntervalOne‖ = 1 := by
  have : IsProbabilityMeasure (qMeasure unitIntervalDomain) := ⟨qMeasure_unitIntervalDomain_univ⟩
  rw [unitIntervalOne_def, Lp.norm_toLp _ memLp_one_unitInterval,
    eLpNorm_const' (1 : ℂ) two_ne_zero ENNReal.ofNat_ne_top]; simp
end UnitIntervalCarrier

section NeuralRandomFieldsSection
/-- **Neural random field process (Eq. (3.6), Assumption 3.2)**:
$\widetilde{\mathfrak{X}}_t = \sum_{h=-L}^L \sum_{m < M} \xi_{m, t+h} \mathfrak{g}_{m, h}$
with $\mathfrak{g}_{m, h} \in \mathcal{C}^{\mathrm{nn}}$ and stationary mean-zero scores $\xi$
having uncorrelated components at all lags and Hilbert–Schmidt summable diagonal autocovariance
matrices $C_h^\xi = \mathrm{diag}(c_h^{\xi_m})$. -/
structure NeuralFieldProcess {d : ℕ} (kind : ArchKind) (σ : ℝ → ℝ)
    (Q : Set (EuclideanDomain d)) (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- Number of neural random field components $M$. -/
  M : ℕ
  /-- Finite filter half-width $L \in \mathbb{N}$ of the network sequence in $\mathcal{C}$. -/
  L : ℕ
  /-- Component neural network sequences $\{\mathfrak{g}_{m, h}\}_{h \in \mathbb{Z}}$. -/
  g : Fin M → ℤ → L2Q Q
  /-- Each active lag belongs to $\mathcal{C}^{\mathrm{nn}}$. -/
  g_inNN : ∀ m : Fin M, ∀ h : ℤ, |h| ≤ (L : ℤ) → InNNClass kind σ (g m h)
  /-- Vanishing outside $|h| \le L$. -/
  g_zero : ∀ m : Fin M, ∀ h : ℤ, (L : ℤ) < |h| → g m h = 0
  /-- Score stochastic processes $\xi_{m, t}(\omega) \in \mathbb{C}$. -/
  ξ : Fin M → ℤ → Ω → ℂ
  /-- Finite second moments $\xi_{m, t} \in L^2(\mu)$. -/
  memLp_ξ : ∀ (m : Fin M) (t : ℤ), MemLp (ξ m t) 2 μ
  /-- Mean-zero scores $\mathbb{E}[\xi_{m, t}] = 0$. -/
  mean_zero : ∀ (m : Fin M) (t : ℤ), ∫ ω, ξ m t ω ∂μ = 0
  /-- Uncorrelated components across distinct indices at all lags. -/
  uncorrelated : ∀ {m m' : Fin M}, m ≠ m' → ∀ t s : ℤ, ∫ ω, ξ m t ω * star (ξ m' s ω) ∂μ = 0
  /-- Stationary diagonal lag-$h$ autocovariance $c_h^{\xi_m}$. -/
  covDiag : Fin M → ℤ → ℂ
  /-- Lag-stationary autocovariance identity $\mathbb{E}[\xi_{m, t+h}\overline{\xi_{m, t}}] =
  c_h^{\xi_m}$. -/
  cov_eq : ∀ (m : Fin M) (t h : ℤ), ∫ ω, ξ m (t + h) ω * star (ξ m t ω) ∂μ = covDiag m h
  /-- Absolute Hilbert–Schmidt summability of the diagonal autocovariance matrices $C_h^\xi$. -/
  summable_hsNorm : Summable fun h : ℤ ↦ √(∑ m : Fin M, ‖covDiag m h‖ ^ 2)

namespace NeuralFieldProcess
variable {d : ℕ} {kind : ArchKind} {σ : ℝ → ℝ} {Q : Set (EuclideanDomain d)}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- Fourier transform $\mathfrak{g}_m^\ddagger(\theta) = \sum_{h=-L}^L e^{\mi h \theta}
\mathfrak{g}_{m, h}$ of the $m$-th neural filter sequence. -/
@[expose] noncomputable def gFT (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) (θ : ℝ) :
    L2Q Q := nnFourierTransform N.L (N.g m) θ
theorem gFT_def (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) (θ : ℝ) :
    N.gFT m θ = nnFourierTransform N.L (N.g m) θ := rfl
theorem inNNFourierClass_gFT (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) :
    InNNFourierClass kind σ (N.gFT m) :=
  InNNFourierClass.nnFourierTransform (N.g_inNN m) (N.g_zero m)
theorem continuous_gFT (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) :
    Continuous (N.gFT m) := continuous_nnFourierTransform N.L (N.g m)
theorem isFourierTransformable_g (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) :
    IsFourierTransformable (N.g m) (N.gFT m) :=
  isFourierTransformable_nnFourierTransform (N.g_zero m)
theorem gFT_neg_of_star_eq (N : NeuralFieldProcess kind σ Q Ω μ)
    (hreal : ∀ m : Fin N.M, ∀ h : ℤ, |h| ≤ (N.L : ℤ) → star (N.g m h) = N.g m h)
    (m : Fin N.M) (θ : ℝ) : N.gFT m (-θ) = star (N.gFT m θ) :=
  nnFourierTransform_neg_of_star_eq N.L (hreal m) θ
/-- Hilbert–Schmidt norm $\|C_h^\xi\|_{\mathcal{S}} = \sqrt{\sum_{m < M} |c_h^{\xi_m}|^2}$. -/
@[expose] noncomputable def xiHSNorm (N : NeuralFieldProcess kind σ Q Ω μ) (h : ℤ) : ℝ :=
  √(∑ m : Fin N.M, ‖N.covDiag m h‖ ^ 2)
theorem xiHSNorm_def (N : NeuralFieldProcess kind σ Q Ω μ) (h : ℤ) :
    N.xiHSNorm h = √(∑ m : Fin N.M, ‖N.covDiag m h‖ ^ 2) := rfl
/-- Nuclear norm $\|C_h^\xi\|_{\mathcal{N}} = \sum_{m < M} |c_h^{\xi_m}|$ of $C_h^\xi$. -/
@[expose] noncomputable def xiNuclearNorm (N : NeuralFieldProcess kind σ Q Ω μ) (h : ℤ) : ℝ :=
  ∑ m : Fin N.M, ‖N.covDiag m h‖
theorem xiNuclearNorm_def (N : NeuralFieldProcess kind σ Q Ω μ) (h : ℤ) :
    N.xiNuclearNorm h = ∑ m : Fin N.M, ‖N.covDiag m h‖ := rfl
/-- Equivalence between Hilbert–Schmidt summability and componentwise lag summability. -/
theorem summable_hsNorm_iff_forall (M : ℕ) (c : Fin M → ℤ → ℂ) :
    (Summable fun h : ℤ ↦ √(∑ m : Fin M, ‖c m h‖ ^ 2)) ↔
      (∀ m : Fin M, Summable fun h : ℤ ↦ ‖c m h‖) :=
  ⟨fun hs m ↦ hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun h ↦
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun m' _ ↦ sq_nonneg ‖c m' h‖) (Finset.mem_univ m))),
  fun hall ↦ (summable_sum (s := Finset.univ) fun m _ ↦ hall m).of_nonneg_of_le
    (fun _ ↦ Real.sqrt_nonneg _) fun h ↦ Real.sqrt_le_iff.mpr
      ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, (Finset.sum_le_sum fun m _ ↦ (sq _).trans_le
        (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun m' _ ↦ norm_nonneg (c m' h))
          (Finset.mem_univ m)) (norm_nonneg _))).trans_eq (by rw [← Finset.sum_mul, ← sq])⟩⟩
theorem summable_norm_covDiag (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) :
    Summable fun h : ℤ ↦ ‖N.covDiag m h‖ :=
  (summable_hsNorm_iff_forall N.M N.covDiag).mp N.summable_hsNorm m
/-- **Norm equivalence (Tavakoli Theorem 2.5.5 remark, lines 1535–1536)**:
$\|C_h^\xi\|_{\mathcal{N}} \le \sqrt{M}\,\|C_h^\xi\|_{\mathcal{S}}$. -/
theorem xiNuclearNorm_le_sqrt_mul_xiHSNorm (N : NeuralFieldProcess kind σ Q Ω μ) (h : ℤ) :
    N.xiNuclearNorm h ≤ √(N.M : ℝ) * N.xiHSNorm h := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N.M)) (fun _ ↦ (1 : ℝ))
    (fun m ↦ ‖N.covDiag m h‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  rw [xiNuclearNorm_def, xiHSNorm_def, ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    ← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hcs
/-- **Nuclear-norm summability (Tavakoli Theorem 2.5.5 remark, lines 1535–1536)**:
$\sum_{h \in \mathbb{Z}} \|C_h^\xi\|_{\mathcal{N}} < \infty$. -/
theorem summable_xiNuclearNorm (N : NeuralFieldProcess kind σ Q Ω μ) : Summable N.xiNuclearNorm :=
  (N.summable_hsNorm.mul_left √(N.M : ℝ)).of_nonneg_of_le
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) N.xiNuclearNorm_le_sqrt_mul_xiHSNorm
/-- Finitely supported filter norms are summable (Tavakoli Remark 2.5.6, lines 1538–1539). -/
theorem summable_norm_g (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) :
    Summable fun h : ℤ ↦ ‖N.g m h‖ := summable_of_ne_finset_zero
  (s := Finset.Icc (-(N.L : ℤ)) (N.L : ℤ)) fun h hh ↦ by
    rw [N.g_zero m h (lt_abs_of_not_mem_Icc hh), norm_zero]
/-- Diagonal spectral density entry $F_{m,m}^\xi(\theta) = \frac{1}{2\pi} \sum_{h \in \mathbb{Z}}
c_h^{\xi_m} e^{-\mi h \theta}$. -/
@[expose] noncomputable def xiSpectralDiag (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M)
    (θ : ℝ) : ℂ := ∑' h : ℤ, spectralWeight h θ * N.covDiag m h
theorem xiSpectralDiag_def (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) (θ : ℝ) :
    N.xiSpectralDiag m θ = ∑' h : ℤ, spectralWeight h θ * N.covDiag m h := rfl
theorem summable_xiSpectralDiag_term (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M)
    (θ : ℝ) : Summable fun h : ℤ ↦ spectralWeight h θ * N.covDiag m h :=
  Summable.of_norm_bounded ((N.summable_norm_covDiag m).mul_left (2 * Real.pi)⁻¹) fun h ↦ by
    rw [norm_mul, norm_spectralWeight]
theorem hasSum_xiSpectralDiag (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) (θ : ℝ) :
    HasSum (fun h : ℤ ↦ spectralWeight h θ * N.covDiag m h) (N.xiSpectralDiag m θ) :=
  (N.summable_xiSpectralDiag_term m θ).hasSum
private theorem star_covDiag_eq (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) (t h : ℤ) :
    star (N.covDiag m h) = ∫ ω, star (N.ξ m (t + h) ω) * N.ξ m t ω ∂μ := by
  have hc := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    ((N.memLp_ξ m (t + h)).integrable_mul (N.memLp_ξ m t).star)
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply,
    Pi.mul_apply, Pi.star_apply] at hc
  rw [← N.cov_eq m t h, ← hc]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [star_mul'])
theorem covDiag_neg (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) (h : ℤ) :
    N.covDiag m (-h) = star (N.covDiag m h) := by
  rw [N.star_covDiag_eq m (-h) h, neg_add_cancel, ← N.cov_eq m 0 (-h), zero_add]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [mul_comm])
theorem xiSpectralDiag_im_eq_zero (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) (θ : ℝ) :
    (N.xiSpectralDiag m θ).im = 0 := by
  refine Complex.conj_eq_iff_im.mp (((N.hasSum_xiSpectralDiag m θ).mapL
    Complex.conjCLE.toContinuousLinearMap).unique (((Equiv.neg ℤ).hasSum_iff.mpr
      (N.hasSum_xiSpectralDiag m θ)).congr_fun fun h ↦ ?_))
  simp only [Function.comp_apply, Equiv.neg_apply]
  change (starRingEnd ℂ) (spectralWeight h θ * N.covDiag m h) = _
  rw [map_mul, starRingEnd_apply, starRingEnd_apply, star_spectralWeight, N.covDiag_neg]
/-- Non-negativity of $F_{m,m}^\xi(\theta)$ deduced via the Fejér/Cesàro non-negativity of
the rank-one spectral density kernel `isNonnegDefiniteKernel_spectralDensityKernel`. -/
theorem xiSpectralDiag_re_nonneg (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) (θ : ℝ) :
    0 ≤ (N.xiSpectralDiag m θ).re := by
  have heq (t h : ℤ) (ω : Ω) : tensorKernel (N.ξ m (t + h) ω • unitIntervalOne)
      (N.ξ m t ω • unitIntervalOne) = (N.ξ m (t + h) ω * star (N.ξ m t ω)) •
        tensorKernel unitIntervalOne unitIntervalOne := by
    rw [tensorKernel_smul_left, tensorKernel_smul_right, smul_smul]
  let P₀ : L2QProcess unitIntervalDomain Ω μ :=
    { X t ω := N.ξ m t ω • unitIntervalOne, mean := 0
      memLp_X t :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight unitIntervalOne).comp_memLp' (N.memLp_ξ m t)
      integral_X t := by rw [integral_smul_const, N.mean_zero m t, zero_smul]
      autocov h := N.covDiag m h • tensorKernel unitIntervalOne unitIntervalOne
      autocov_eq_integral t h := by simp only [sub_zero, heq t h, integral_smul_const, N.cov_eq]
      integrable_tensorKernel t h := by
        simpa [heq t h] using (((N.memLp_ξ m (t + h)).integrable_mul
          (N.memLp_ξ m t).star)).smul_const (tensorKernel unitIntervalOne unitIntervalOne) }
  have hP₀ : SummableAutocovKernel P₀ := by rw [summableAutocovKernel_iff]; simpa [P₀,
    autocovKernel_def, norm_smul, norm_tensorKernel] using N.summable_norm_covDiag m
  have hker : spectralDensityKernel P₀ θ =
      N.xiSpectralDiag m θ • tensorKernel unitIntervalOne unitIntervalOne :=
    (hasSum_spectralDensityKernel hP₀ θ).unique (((N.hasSum_xiSpectralDiag m θ).smul_const
      _).congr_fun fun h ↦ by simp [P₀, autocovKernel_def, smul_smul])
  have hnn := (isNonnegDefiniteKernel_spectralDensityKernel hP₀ θ).2 unitIntervalOne
  rw [hker, l2Inner_kernelCLM_smul_tensorKernel_self, l2Inner_self, norm_unitIntervalOne] at hnn
  simpa using hnn
theorem xiSpectralDiag_eq_re (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) (θ : ℝ) :
    N.xiSpectralDiag m θ = (((N.xiSpectralDiag m θ).re : ℝ) : ℂ) :=
  Complex.ext rfl (by rw [N.xiSpectralDiag_im_eq_zero m θ, Complex.ofReal_im])
theorem continuous_xiSpectralDiag (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) :
    Continuous (N.xiSpectralDiag m) := by
  rw [show N.xiSpectralDiag m = fun θ ↦ ∑' h : ℤ, spectralWeight h θ * N.covDiag m h from
    funext (N.xiSpectralDiag_def m)]
  exact continuous_tsum (fun h ↦ (continuous_spectralWeight h).mul continuous_const)
    ((N.summable_norm_covDiag m).mul_left (2 * Real.pi)⁻¹) fun h θ ↦ by
      rw [norm_mul, norm_spectralWeight]
theorem xiSpectralDiag_add_two_pi (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M) (θ : ℝ) :
    N.xiSpectralDiag m (θ + 2 * Real.pi) = N.xiSpectralDiag m θ :=
  tsum_congr fun h ↦ congrArg (· * N.covDiag m h) (by
    simp only [spectralWeight_def]; congr 1; rw [show -((h : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) *
      Complex.I) = ((-h : ℤ) : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I by push_cast; ring,
      exp_mul_add_two_pi (-h) θ]; congr 1; push_cast; ring)
/-- **Remark 1**: real-valued scores $\xi_{m, t}$ yield even diagonal
spectra $F_{m, m}^\xi(-\theta) = F_{m, m}^\xi(\theta)$. -/
theorem xiSpectralDiag_neg_of_real (N : NeuralFieldProcess kind σ Q Ω μ) (m : Fin N.M)
    (hreal : ∀ t : ℤ, ∀ ω : Ω, star (N.ξ m t ω) = N.ξ m t ω) (θ : ℝ) :
    N.xiSpectralDiag m (-θ) = N.xiSpectralDiag m θ := by
  have hcov_real (h : ℤ) : star (N.covDiag m h) = N.covDiag m h := by
    rw [N.star_covDiag_eq m 0 h, zero_add, ← N.cov_eq m 0 h, zero_add]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [hreal h ω, hreal 0 ω])
  refine ((Equiv.neg ℤ).hasSum_iff.mpr (N.hasSum_xiSpectralDiag m (-θ))).unique
    ((N.hasSum_xiSpectralDiag m θ).congr_fun fun h ↦ ?_)
  simp only [Function.comp_apply, Equiv.neg_apply, N.covDiag_neg, hcov_real]
  congr 1; simp only [spectralWeight_def]; push_cast; ring_nf
private theorem neuralField_tensor_expand (N : NeuralFieldProcess kind σ Q Ω μ) (t h : ℤ)
    (ω : Ω) : let I := Finset.Icc (-(N.L : ℤ)) (N.L : ℤ)
    tensorKernel ((∑ s ∈ I, ∑ m : Fin N.M, N.ξ m (t + h + s) ω • N.g m s) - 0)
        ((∑ s' ∈ I, ∑ m' : Fin N.M, N.ξ m' (t + s') ω • N.g m' s') - 0) =
      ∑ s ∈ I, ∑ s' ∈ I, ∑ m : Fin N.M, ∑ m' : Fin N.M,
        (N.ξ m (t + h + s) ω * star (N.ξ m' (t + s') ω)) •
          tensorKernel (N.g m s) (N.g m' s') := by
  intro I; simp_rw [sub_zero, tensorKernel_sum_left, tensorKernel_sum_right,
    tensorKernel_smul_left, tensorKernel_smul_right, smul_smul]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
private theorem integrable_neuralField_term (N : NeuralFieldProcess kind σ Q Ω μ)
    (t h s s' : ℤ) (m m' : Fin N.M) : Integrable (fun ω ↦
      (N.ξ m (t + h + s) ω * star (N.ξ m' (t + s') ω)) • tensorKernel (N.g m s) (N.g m' s')) μ :=
  ((N.memLp_ξ m (t + h + s)).integrable_mul (N.memLp_ξ m' (t + s')).star).smul_const _
/-- Induced weakly stationary $L^2(\mathcal{Q})$ process
$\widetilde{\mathfrak{X}}_t = \sum_{h=-L}^L \sum_{m < M} \xi_{m, t+h} \mathfrak{g}_{m, h}$
(Eq. (3.6)). -/
@[expose] noncomputable def toL2QProcess (N : NeuralFieldProcess kind σ Q Ω μ)
    [IsFiniteMeasure μ] : L2QProcess Q Ω μ where
  X t ω := ∑ h ∈ Finset.Icc (-(N.L : ℤ)) (N.L : ℤ), ∑ m : Fin N.M, N.ξ m (t + h) ω • N.g m h
  memLp_X t := memLp_finsetSum _ fun h _ ↦ memLp_finsetSum _ fun m _ ↦
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (N.g m h)).comp_memLp' (N.memLp_ξ m (t + h))
  mean := 0
  integral_X t := by
    have hint (h : ℤ) (m : Fin N.M) : Integrable (fun ω ↦ N.ξ m (t + h) ω • N.g m h) μ :=
      (((ContinuousLinearMap.id ℂ ℂ).smulRight (N.g m h)).comp_memLp'
        (N.memLp_ξ m (t + h))).integrable one_le_two
    rw [integral_finsetSum _ fun h _ ↦ integrable_finsetSum Finset.univ fun m _ ↦ hint h m]
    exact Finset.sum_eq_zero fun h _ ↦ (integral_finsetSum Finset.univ fun m _ ↦ hint h m).trans
      (Finset.sum_eq_zero fun m _ ↦ by rw [integral_smul_const, N.mean_zero, zero_smul])
  autocov h := ∑ s ∈ Finset.Icc (-(N.L : ℤ)) (N.L : ℤ), ∑ s' ∈ Finset.Icc (-(N.L : ℤ)) (N.L : ℤ),
    ∑ m : Fin N.M, N.covDiag m (h + s - s') • tensorKernel (N.g m s) (N.g m s')
  autocov_eq_integral t h := by
    have hi (s s' : ℤ) (m : Fin N.M) := integrable_finsetSum Finset.univ fun m' _ ↦
      N.integrable_neuralField_term t h s s' m m'
    have his (s s' : ℤ) := integrable_finsetSum Finset.univ fun m _ ↦ hi s s' m
    simp_rw [neuralField_tensor_expand N t h]
    rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun s' _ ↦ his s s']
    refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [integral_finsetSum _ fun s' _ ↦ his s s']
    refine Finset.sum_congr rfl fun s' _ ↦ ?_; rw [integral_finsetSum _ fun m _ ↦ hi s s' m]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_finsetSum _ fun m' _ ↦ N.integrable_neuralField_term t h s s' m m',
      Finset.sum_eq_single m (fun m' _ hmm' ↦ by
        rw [integral_smul_const, N.uncorrelated hmm'.symm, zero_smul])
        (fun hm ↦ absurd (Finset.mem_univ m) hm), integral_smul_const,
      show t + h + s = t + s' + (h + s - s') by ring, N.cov_eq]
  integrable_tensorKernel t h := by
    simp_rw [neuralField_tensor_expand N t h]
    exact integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun s' _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun m' _ ↦
        N.integrable_neuralField_term t h s s' m m'
@[simp] theorem toL2QProcess_X_apply (N : NeuralFieldProcess kind σ Q Ω μ) [IsFiniteMeasure μ]
    (t : ℤ) (ω : Ω) : N.toL2QProcess.X t ω =
      ∑ h ∈ Finset.Icc (-(N.L : ℤ)) (N.L : ℤ), ∑ m : Fin N.M, N.ξ m (t + h) ω • N.g m h := rfl
theorem toL2QProcess_mean (N : NeuralFieldProcess kind σ Q Ω μ) [IsFiniteMeasure μ] :
    N.toL2QProcess.mean = 0 := rfl
theorem autocovKernel_toL2QProcess (N : NeuralFieldProcess kind σ Q Ω μ) [IsFiniteMeasure μ]
    (h : ℤ) : autocovKernel N.toL2QProcess h = ∑ s ∈ Finset.Icc (-(N.L : ℤ)) (N.L : ℤ),
      ∑ s' ∈ Finset.Icc (-(N.L : ℤ)) (N.L : ℤ),
        ∑ m : Fin N.M, N.covDiag m (h + s - s') • tensorKernel (N.g m s) (N.g m s') := rfl
theorem isMeanZeroWeaklyStationary_toL2QProcess (N : NeuralFieldProcess kind σ Q Ω μ)
    [IsFiniteMeasure μ] : IsMeanZeroWeaklyStationary N.toL2QProcess := by
  rw [isMeanZeroWeaklyStationary_iff, toL2QProcess_mean]
theorem summableAutocovKernel_toL2QProcess (N : NeuralFieldProcess kind σ Q Ω μ)
    [IsFiniteMeasure μ] : SummableAutocovKernel N.toL2QProcess := by
  rw [summableAutocovKernel_iff]
  have hdom : Summable fun h : ℤ ↦ ∑ s ∈ Finset.Icc (-(N.L : ℤ)) (N.L : ℤ),
      ∑ s' ∈ Finset.Icc (-(N.L : ℤ)) (N.L : ℤ), ∑ m : Fin N.M,
        ‖N.covDiag m (h + s - s')‖ * ‖tensorKernel (N.g m s) (N.g m s')‖ :=
    summable_sum fun s _ ↦ summable_sum fun s' _ ↦ summable_sum fun m _ ↦
      (((N.summable_norm_covDiag m).comp_injective (add_right_injective (s - s'))).mul_right
        ‖tensorKernel (N.g m s) (N.g m s')‖).congr fun h ↦ by
          dsimp only [Function.comp_apply]; rw [add_comm (s - s') h, ← add_sub_assoc]
  refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun h ↦ ?_; rw [autocovKernel_toL2QProcess]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun s' _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
      (norm_smul _ _).le)))
/-- **Remark 3.1**: real-valued networks and real-valued scores induce a
real-valued `L2QProcess`. -/
theorem isRealValuedProcess_toL2QProcess (N : NeuralFieldProcess kind σ Q Ω μ) [IsFiniteMeasure μ]
    (hg : ∀ m : Fin N.M, ∀ h : ℤ, |h| ≤ (N.L : ℤ) → star (N.g m h) = N.g m h)
    (hξ : ∀ (m : Fin N.M) (t : ℤ) (ω : Ω), star (N.ξ m t ω) = N.ξ m t ω) :
    IsRealValuedProcess N.toL2QProcess := fun t ω ↦ by
  simp only [toL2QProcess_X_apply, star_sum, star_smul]
  refine Finset.sum_congr rfl fun h hh ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [hξ m (t + h) ω, hg m h (abs_le.mpr (Finset.mem_Icc.mp hh))]
end NeuralFieldProcess
end NeuralRandomFieldsSection

/-! ### Section 4: Theorem 3.2, Counterexample, and Sharp Wiener Class -/

section TheoremTwoSection
variable {d : ℕ} {kind : ArchKind} {σ : ℝ → ℝ} {Q : Set (EuclideanDomain d)}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
/-- **Theorem 3.2 Step 1 (Eq. (3.7), kernel)**: the spectral density kernel of
$\widetilde{\mathfrak{X}}_t$ equals $\sum_{m < M} F_{m,m}^\xi(\theta)
\mathfrak{g}_m^\ddagger(\theta) \otimes \mathfrak{g}_m^\ddagger(\theta)$. -/
theorem spectralDensityKernel_neuralFieldProcess (N : NeuralFieldProcess kind σ Q Ω μ)
    [IsFiniteMeasure μ] (θ : ℝ) :
    spectralDensityKernel N.toL2QProcess θ =
      ∑ m : Fin N.M, N.xiSpectralDiag m θ • tensorKernel (N.gFT m θ) (N.gFT m θ) := by
  let I := Finset.Icc (-(N.L : ℤ)) (N.L : ℤ)
  let E (s : ℤ) : ℂ := Complex.exp ((s : ℂ) * (θ : ℂ) * Complex.I)
  have hterm (s s' : ℤ) (m : Fin N.M) : HasSum (fun h : ℤ ↦ spectralWeight h θ •
      (N.covDiag m (h + s - s') • tensorKernel (N.g m s) (N.g m s')))
      (N.xiSpectralDiag m θ • tensorKernel (E s • N.g m s) (E s' • N.g m s')) := by
    rw [← (Equiv.addRight (s' - s)).hasSum_iff, tensorKernel_smul_left, tensorKernel_smul_right,
      smul_smul, smul_smul]
    have hb := (N.hasSum_xiSpectralDiag m θ).smul_const
      ((E s * star (E s')) • tensorKernel (N.g m s) (N.g m s'))
    rw [smul_smul, ← mul_assoc (N.xiSpectralDiag m θ)] at hb; refine hb.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, Equiv.coe_addRight, smul_smul, E, star_exp_int_mul_I,
      spectralWeight_def, show k + (s' - s) + s - s' = k by ring]
    congr 1; rw [show -(((k + (s' - s) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
      -((k : ℂ) * (θ : ℂ) * Complex.I) + ((s : ℂ) * (θ : ℂ) * Complex.I +
        -((s' : ℂ) * (θ : ℂ) * Complex.I)) by push_cast; ring, Complex.exp_add, Complex.exp_add]
    ring
  have hsum : HasSum (fun h : ℤ ↦ spectralWeight h θ • autocovKernel N.toL2QProcess h)
      (∑ s ∈ I, ∑ s' ∈ I, ∑ m : Fin N.M, N.xiSpectralDiag m θ •
        tensorKernel (E s • N.g m s) (E s' • N.g m s')) :=
    (hasSum_sum fun s _ ↦ hasSum_sum fun s' _ ↦ hasSum_sum fun m _ ↦ hterm s s' m).congr_fun
      fun h ↦ by simp only [N.autocovKernel_toL2QProcess h, Finset.smul_sum]; rfl
  rw [(hasSum_spectralDensityKernel N.summableAutocovKernel_toL2QProcess θ).unique hsum,
    Finset.sum_comm]; simp_rw [Finset.sum_comm (s := I) (t := (Finset.univ : Finset (Fin N.M)))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.sum_comm]; simp_rw [← Finset.smul_sum]
  congr 1; rw [NeuralFieldProcess.gFT_def, nnFourierTransform_def, tensorKernel_sum_left]
  exact Finset.sum_congr rfl fun _ _ ↦ (tensorKernel_sum_right _ _ _).symm
/-- **Theorem 3.2 Step 1 (Eq. (3.7), operator)**: the spectral density operator of
$\widetilde{\mathfrak{X}}_t$ equals $\sum_{m < M} F_{m,m}^\xi(\theta)\,
(\mathfrak{g}_m^\ddagger(\theta) \otimes \mathfrak{g}_m^\ddagger(\theta))$. -/
theorem spectralDensityOp_neuralFieldProcess (N : NeuralFieldProcess kind σ Q Ω μ)
    [IsFiniteMeasure μ] (θ : ℝ) :
    spectralDensityOp N.toL2QProcess θ =
      ∑ m : Fin N.M, N.xiSpectralDiag m θ • kernelCLM (tensorKernel (N.gFT m θ) (N.gFT m θ)) := by
  rw [spectralDensityOp_def, spectralDensityKernel_neuralFieldProcess, ← kernelCLMMap_apply,
    map_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, kernelCLMMap_apply]
/-! #### Step-Function Counterexample to Literal Eq. (3.8) -/
theorem inRealNNClass_unitIntervalOne (kind : ArchKind) {σ : ℝ → ℝ} {x₀ : ℝ} (hσ : σ x₀ ≠ 0) :
    InRealNNClass kind σ unitIntervalOne := by
  have : IsProbabilityMeasure (qMeasure unitIntervalDomain) := ⟨qMeasure_unitIntervalDomain_univ⟩
  let P : ShallowNetwork 1 1 := ⟨fun _ ↦ 0, fun _ ↦ x₀, fun _ ↦ ((σ x₀)⁻¹ : ℂ)⟩
  have hev : P.eval σ = fun _ ↦ (1 : ℂ) := funext fun u ↦ by
    simp [ShallowNetwork.eval_apply, P, ← Complex.ofReal_inv, ← Complex.ofReal_mul, hσ]
  have hP := memLp_one_unitInterval.ae_eq (EventuallyEq.of_eq hev.symm)
  refine inRealNNClass_iff.mpr ⟨inNNClass_of_inShallowClass kind (inShallowClass_iff.mpr
    ⟨1, P, hP, MemLp.toLp_congr memLp_one_unitInterval hP (EventuallyEq.of_eq hev.symm)⟩), ?_⟩
  rw [unitIntervalOne_def, Lp.ext_iff]
  filter_upwards [Lp.coeFn_star (memLp_one_unitInterval.toLp (fun _ ↦ (1 : ℂ))),
    memLp_one_unitInterval.coeFn_toLp] with u h1 h2; rw [h1, Pi.star_apply, h2, star_one]
/-- Step-function spectral kernel $\mathfrak{f}_0(\theta) = \mathbf{1}_{|\theta| \le \pi / 2}\,
(1_{[0, 1]} \otimes 1_{[0, 1]})$. -/
@[expose] noncomputable def stepCounterexampleKernel (θ : ℝ) : L2QQ unitIntervalDomain :=
  (if |θ| ≤ Real.pi / 2 then (1 : ℂ) else 0) • tensorKernel unitIntervalOne unitIntervalOne
theorem stepCounterexampleKernel_def (θ : ℝ) : stepCounterexampleKernel θ =
    (if |θ| ≤ Real.pi / 2 then (1 : ℂ) else 0) •
      tensorKernel unitIntervalOne unitIntervalOne := rfl
theorem inNNSpectralClass_stepCounterexample (kind : ArchKind) {σ : ℝ → ℝ} {x₀ : ℝ}
    (hσ : σ x₀ ≠ 0) : InNNSpectralClass kind σ stepCounterexampleKernel := by
  let η : ℕ → ℝ → ℝ := fun m θ ↦ if m = 0 ∧ |θ| ≤ Real.pi / 2 then 1 else 0
  let g_seq : ℤ → L2Q unitIntervalDomain := fun h ↦ if h = 0 then unitIntervalOne else 0
  refine ⟨1, η, fun _ ↦ nnFourierTransform 0 g_seq, (boundedNonnegMultiplierOn_iff _ _).mpr
    ⟨fun _ _ _ _ ↦ by dsimp [η]; split_ifs <;> norm_num, fun m hm _ _ ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hm
      exact ite_eq_right_iff.mpr fun h ↦ (hm (by omega)).elim,
    ⟨1, by rintro _ ⟨_, _, _, -, rfl⟩; dsimp [η]; split_ifs <;> norm_num⟩⟩,
    fun _ ↦ InNNFourierClass.nnFourierTransform (fun h hh ↦ by
      have : h = 0 := by rcases abs_le.mp hh with ⟨_, _⟩; omega
      subst this; simp [g_seq, (inRealNNClass_iff.mp (inRealNNClass_unitIntervalOne kind hσ)).1])
      fun h hh ↦ by simp [g_seq, show h ≠ 0 by rintro rfl; simp at hh], fun θ _ ↦ ?_⟩
  rw [stepCounterexampleKernel_def, nnSpectralKernel_def, Fin.sum_univ_one,
    show nnFourierTransform 0 g_seq θ = unitIntervalOne by simp [nnFourierTransform_def, g_seq]]
  dsimp only [η]; simp only [Fin.val_zero, true_and]; split_ifs <;> simp
theorem not_ae_eq_continuous_stepCounterexample (H : ℝ → L2QQ unitIntervalDomain)
    (hH : Continuous H) :
    ¬ (stepCounterexampleKernel =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)] H) := by
  intro hae
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hH (Real.pi / 2) (1 / 2) (by norm_num)
  let r := min δ 1; have hr : 0 < r := lt_min hδ one_pos; have := Real.two_le_pi
  have hex (a b : ℝ) (ha : -Real.pi ≤ a) (hab : a < b) (hb : b ≤ Real.pi) :
      ∃ θ ∈ Set.Ioo a b, stepCounterexampleKernel θ = H θ := by
    have hpos : 0 < volume.restrict (Set.Ioc (-Real.pi) Real.pi) (Set.Ioo a b) := by
      rw [Measure.restrict_apply isOpen_Ioo.measurableSet,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc ha hb))]
      exact isOpen_Ioo.measure_pos volume ⟨(a + b) / 2, by linarith, by linarith⟩
    by_contra! hall; exact hpos.ne' (measure_mono_null (fun θ hθ ↦ hall θ hθ) (ae_iff.mp hae))
  obtain ⟨θ₁, hθ₁, he₁⟩ := hex (Real.pi / 2 - r) (Real.pi / 2)
    (by linarith [min_le_right δ 1]) (sub_lt_self _ hr) (by linarith)
  obtain ⟨θ₂, hθ₂, he₂⟩ := hex (Real.pi / 2) (Real.pi / 2 + r)
    (by linarith) (lt_add_of_pos_right _ hr) (by linarith [min_le_right δ 1])
  have hbd (θ : ℝ) (hθ : |θ - Real.pi / 2| < r) : ‖H θ - H (Real.pi / 2)‖ < 1 / 2 := by
    simpa only [dist_eq_norm] using
      hball θ (by rw [Real.dist_eq]; exact hθ.trans_le (min_le_left _ _))
  have hb1 : ‖tensorKernel unitIntervalOne unitIntervalOne - H (Real.pi / 2)‖ < 1 / 2 := by
    have h1 : stepCounterexampleKernel θ₁ = tensorKernel unitIntervalOne unitIntervalOne := by
      rw [stepCounterexampleKernel_def, ite_eq_left_iff.mpr fun h ↦ absurd
        (abs_le.mpr ⟨by linarith [hθ₁.1, min_le_right δ 1], hθ₁.2.le⟩) h, one_smul]
    simpa only [← he₁, h1] using
      hbd θ₁ (abs_sub_lt_iff.mpr ⟨by linarith [hθ₁.2], by linarith [hθ₁.1]⟩)
  have hb2 : ‖H (Real.pi / 2)‖ < 1 / 2 := by
    have h2 : stepCounterexampleKernel θ₂ = 0 := by
      rw [stepCounterexampleKernel_def, ite_eq_right_iff.mpr fun h ↦ absurd h
        (not_le.mpr (hθ₂.1.trans_le (le_abs_self θ₂))), zero_smul]
    simpa only [← he₂, h2, zero_sub, norm_neg] using
      hbd θ₂ (abs_sub_lt_iff.mpr ⟨by linarith [hθ₂.2], by linarith [hθ₂.1]⟩)
  have htri := norm_add_le (tensorKernel unitIntervalOne unitIntervalOne - H (Real.pi / 2))
    (H (Real.pi / 2))
  rw [sub_add_cancel, norm_tensorKernel, norm_unitIntervalOne, mul_one] at htri; linarith
/-- **Formal Counterexample to Literal Eq. (3.8)**: `stepCounterexampleKernel` belongs to
$\mathcal{E}$ (for `Real.sigmoid`), yet no `NeuralFieldProcess` on any finite measure space can
realize it (even up to Lebesgue-null sets on $(-\pi, \pi]$). -/
theorem not_exists_neuralFieldProcess_stepCounterexample (kind : ArchKind) :
    InNNSpectralClass kind Real.sigmoid stepCounterexampleKernel ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
        (N : NeuralFieldProcess kind Real.sigmoid unitIntervalDomain Ω μ),
        ¬ (stepCounterexampleKernel =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)]
          spectralDensityKernel N.toL2QProcess) :=
  ⟨inNNSpectralClass_stepCounterexample kind (Real.sigmoid_pos 0).ne', fun N ↦
    not_ae_eq_continuous_stepCounterexample _
      (continuous_spectralDensityKernel N.summableAutocovKernel_toL2QProcess)⟩
/-! #### Wiener-Class Multipliers and Sharp Repaired Eq. (3.8) -/
/-- Normalized Fourier coefficient on $[-\pi, \pi]$, matching `fourierCoeffOn` for $a = -\pi$,
$b = \pi$. -/
@[expose] noncomputable def wienerFourierCoeff (η : ℝ → ℝ) (h : ℤ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) * (η θ : ℂ)
theorem wienerFourierCoeff_def (η : ℝ → ℝ) (h : ℤ) : wienerFourierCoeff η h =
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) * (η θ : ℂ) := rfl
/-- **Wiener-class multiplier predicate $\mathcal{A}^{\mathrm{Wiener}}$**: for each $m < M$,
$\eta_m$ is continuous and nonnegative on $[-\pi, \pi]$ with $\eta_m(-\pi) = \eta_m(\pi)$ and
absolutely summable Fourier coefficients. -/
def IsWienerMultiplierOn (M : ℕ) (η : ℕ → ℝ → ℝ) : Prop :=
  ∀ m : ℕ, m < M → ContinuousOn (η m) (Set.Icc (-Real.pi) Real.pi) ∧
    η m (-Real.pi) = η m Real.pi ∧ (∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ η m θ) ∧
    Summable fun h : ℤ ↦ ‖wienerFourierCoeff (η m) h‖
theorem isWienerMultiplierOn_iff (M : ℕ) (η : ℕ → ℝ → ℝ) :
    IsWienerMultiplierOn M η ↔ ∀ m : ℕ, m < M →
      ContinuousOn (η m) (Set.Icc (-Real.pi) Real.pi) ∧ η m (-Real.pi) = η m Real.pi ∧
      (∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ η m θ) ∧
      Summable fun h : ℤ ↦ ‖wienerFourierCoeff (η m) h‖ := rfl.to_iff
/-- **Wiener-class neural spectral density class $\mathcal{E}^{\mathrm{Wiener}}$**: elements of
$\mathcal{E}$ whose multipliers belong to `IsWienerMultiplierOn`. -/
def InNNSpectralWienerClass (kind : ArchKind) (σ : ℝ → ℝ) (f : ℝ → L2QQ Q) : Prop :=
  ∃ (M : ℕ) (η : ℕ → ℝ → ℝ) (g : Fin M → ℝ → L2Q Q),
    IsWienerMultiplierOn M η ∧ (∀ m : Fin M, InNNFourierClass kind σ (g m)) ∧
    ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, f θ = nnSpectralKernel M η g θ
theorem inNNSpectralWienerClass_iff (kind : ArchKind) (σ : ℝ → ℝ) (f : ℝ → L2QQ Q) :
    InNNSpectralWienerClass kind σ f ↔ ∃ (M : ℕ) (η : ℕ → ℝ → ℝ) (g : Fin M → ℝ → L2Q Q),
      IsWienerMultiplierOn M η ∧ (∀ m : Fin M, InNNFourierClass kind σ (g m)) ∧
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, f θ = nnSpectralKernel M η g θ := rfl.to_iff
theorem InNNSpectralWienerClass.inNNSpectralClass {kind : ArchKind} {σ : ℝ → ℝ} {f : ℝ → L2QQ Q}
    (hf : InNNSpectralWienerClass kind σ f) : InNNSpectralClass kind σ f := by
  obtain ⟨M, η, g, hη, hg, hfeq⟩ := hf
  choose B hB using fun m : Fin M ↦ isCompact_Icc.bddAbove_image (hη m.1 m.2).1
  let η' : ℕ → ℝ → ℝ := fun m θ ↦ if m < M then η m θ else 0
  refine ⟨M, η', g, (boundedNonnegMultiplierOn_iff _ _).mpr ⟨fun m hm θ hθ ↦ ?_,
    fun m hm _ _ ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hm; exact ite_eq_right_iff.mpr fun h ↦ (hm h).elim,
    ⟨∑ m : Fin M, max 0 (B m), ?_⟩⟩, hg, fun θ hθ ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_range] at hm; simpa [η', hm] using (hη m hm).2.2.1 θ hθ
  · rintro _ ⟨m, hm, θ, hθ, rfl⟩; rw [Finset.mem_coe, Finset.mem_range] at hm
    simp only [η', ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
    exact (hB ⟨m, hm⟩ (Set.mem_image_of_mem _ hθ)).trans ((le_max_right 0 _).trans
      (Finset.single_le_sum (s := (Finset.univ : Finset (Fin M)))
        (fun m' _ ↦ le_max_left 0 (B m')) (Finset.mem_univ (⟨m, hm⟩ : Fin M))))
  · rw [hfeq θ hθ, nnSpectralKernel_def, nnSpectralKernel_def]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [η', m.isLt]
private theorem hasSum_spectralWeight_wiener {η : ℝ → ℝ}
    (hcont : ContinuousOn η (Set.Icc (-Real.pi) Real.pi)) (hper : η (-Real.pi) = η Real.pi)
    (hsum : Summable fun h : ℤ ↦ ‖wienerFourierCoeff η h‖)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun h : ℤ ↦ spectralWeight h θ * ∫ α in (-Real.pi)..Real.pi,
      (η α : ℂ) * Complex.exp ((h : ℂ) * (α : ℂ) * Complex.I)) (η θ : ℂ) := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨AddCircle.liftIoc (2 * Real.pi) (-Real.pi)
    (fun x ↦ (η x : ℂ)), AddCircle.liftIoc_continuous
      (by rw [hpi]; exact congrArg Complex.ofReal hper)
      (by rw [hpi]; exact Complex.continuous_ofReal.comp_continuousOn hcont)⟩
  have hcoeff (n : ℤ) : fourierCoeff F n = wienerFourierCoeff η n := by
    change fourierCoeff (AddCircle.liftIoc (2 * Real.pi) (-Real.pi) fun x ↦ (η x : ℂ)) n = _
    rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral _ n (lt_add_of_pos_right _ hT.out),
      hpi, show Real.pi - -Real.pi = 2 * Real.pi by ring, one_div, Complex.real_smul,
      Complex.ofReal_inv, wienerFourierCoeff_def]
    exact congrArg (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr fun α _ ↦
      by rw [smul_eq_mul, fourier_coe_apply]; congr 2; push_cast; field_simp [two_pi_ne_zero_c])
  have hpt := (Equiv.neg ℤ).hasSum_iff.mpr (has_pointwise_sum_fourier_series_of_summable
    (Summable.of_norm (hsum.congr fun n ↦ by rw [hcoeff n])) (θ : AddCircle (2 * Real.pi)))
  have hFv : F (θ : AddCircle (2 * Real.pi)) = (η θ : ℂ) := by
    change AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun x ↦ (η x : ℂ)) _ = _
    rcases eq_or_ne θ (-Real.pi) with rfl | hne
    · rw [show ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi))
          by rw [← AddCircle.coe_add_period (2 * Real.pi) (-Real.pi), hpi]]
      exact (AddCircle.liftIoc_coe_apply ⟨by linarith [Real.pi_pos], by rw [hpi]⟩).trans
        (congrArg Complex.ofReal hper.symm)
    · exact AddCircle.liftIoc_coe_apply ⟨lt_of_le_of_ne hθ.1 hne.symm, by rw [hpi]; exact hθ.2⟩
  rw [hFv] at hpt; refine hpt.congr_fun fun h ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, smul_eq_mul]
  rw [hcoeff (-h), wienerFourierCoeff_def, fourier_coe_apply, spectralWeight_def,
    show Complex.exp (2 * Real.pi * Complex.I * ((-h : ℤ) : ℂ) * (θ : ℂ) / (2 * Real.pi : ℝ))
      = Complex.exp (-((h : ℂ) * (θ : ℂ) * Complex.I)) by
      congr 1; push_cast; field_simp [two_pi_ne_zero_c],
    show (∫ α in (-Real.pi)..Real.pi, Complex.exp (-(((-h : ℤ) : ℂ) * (α : ℂ) * Complex.I)) *
      (η α : ℂ)) = ∫ α in (-Real.pi)..Real.pi, (η α : ℂ) * Complex.exp ((h : ℂ) * (α : ℂ) *
      Complex.I) from intervalIntegral.integral_congr fun _ _ ↦ by push_cast; ring_nf]; ring
private theorem integral_exp_mul_spectralWeight (k h : ℤ) :
    (∫ θ in (-Real.pi)..Real.pi, Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) *
      spectralWeight h θ) = if h = -k then 1 else 0 := by
  have hprod (θ : ℝ) : Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) * spectralWeight h θ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (((-k - h : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
    rw [spectralWeight_def, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hprod, intervalIntegral.integral_const_mul]; split_ifs with hhk
  · subst hhk; simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; field_simp [two_pi_ne_zero_c]; ring
  · set n : ℤ := -k - h
    have hc0 : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hhk))) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt (fun x : ℝ ↦
        ((n : ℂ) * Complex.I)⁻¹ * Complex.exp ((n : ℂ) * ((x : ℂ) * Complex.I)))
        (Complex.exp ((n : ℂ) * ((θ : ℂ) * Complex.I))) θ := fun θ _ ↦ by
      have hl := (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).const_mul (n : ℂ)
      simp only [id_eq, Complex.ofReal_one, one_mul] at hl
      exact (((Complex.hasDerivAt_exp _).comp θ hl).const_mul ((n : ℂ) * Complex.I)⁻¹).congr_deriv
        (by rw [mul_comm (Complex.exp _) ((n : ℂ) * Complex.I), inv_mul_cancel_left₀ hc0])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _),
      show (n : ℂ) * ((Real.pi : ℂ) * Complex.I) = (n : ℂ) * (((-Real.pi : ℝ) : ℂ) * Complex.I) +
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, mul_zero]
theorem inNNSpectralWienerClass_spectralDensityKernel_neuralField
    (N : NeuralFieldProcess kind σ Q Ω μ) [IsFiniteMeasure μ] :
    InNNSpectralWienerClass kind σ (spectralDensityKernel N.toL2QProcess) := by
  let η : ℕ → ℝ → ℝ := fun m θ ↦ if hm : m < N.M then (N.xiSpectralDiag ⟨m, hm⟩ θ).re else 0
  refine ⟨N.M, η, N.gFT, fun m hm ↦ ?_, fun m ↦ N.inNNFourierClass_gFT m, fun θ _ ↦ ?_⟩
  · have hη_eq (θ : ℝ) : (η m θ : ℂ) = N.xiSpectralDiag ⟨m, hm⟩ θ := by
      simp [η, hm, ← N.xiSpectralDiag_eq_re]
    refine ⟨(Complex.continuous_re.comp (N.continuous_xiSpectralDiag ⟨m, hm⟩)).continuousOn.congr
      (fun θ _ ↦ by simp [η, hm]), by
        simpa [η, hm, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
          congrArg Complex.re (N.xiSpectralDiag_add_two_pi ⟨m, hm⟩ (-Real.pi)).symm,
      fun θ _ ↦ by simpa [η, hm] using N.xiSpectralDiag_re_nonneg ⟨m, hm⟩ θ, ?_⟩
    have hcoeff (k : ℤ) : wienerFourierCoeff (η m) k =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * N.covDiag ⟨m, hm⟩ (-k) := by
      rw [wienerFourierCoeff_def]; simp_rw [hη_eq, intervalIntegral.integral_of_le neg_pi_le_pi]
      let ν : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
      let f (h : ℤ) (θ : ℝ) : ℂ := (Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) *
        spectralWeight h θ) * N.covDiag ⟨m, hm⟩ h
      have hterm (θ : ℝ) : Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I)) *
          N.xiSpectralDiag ⟨m, hm⟩ θ = ∑' h : ℤ, f h θ :=
        ((N.hasSum_xiSpectralDiag ⟨m, hm⟩ θ).mul_left _).tsum_eq.symm.trans
          (tsum_congr fun h ↦ by dsimp only [f]; ring)
      have hbd (h : ℤ) : (∫⁻ θ, ‖f h θ‖ₑ ∂ν) = ENNReal.ofReal ‖N.covDiag ⟨m, hm⟩ h‖ := by
        have h1 (θ : ℝ) : ‖Complex.exp (-((k : ℂ) * (θ : ℂ) * Complex.I))‖ = 1 := by
          rw [show -((k : ℂ) * (θ : ℂ) * Complex.I) = ((-k : ℤ) : ℂ) * (θ : ℂ) * Complex.I by
            push_cast; ring, norm_exp_int_mul_I]
        simp_rw [f, ← ofReal_norm, norm_mul, h1, one_mul, norm_spectralWeight, lintegral_const, ν,
          Measure.restrict_apply_univ, Real.volume_Ioc,
          show Real.pi - -Real.pi = 2 * Real.pi by ring]
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        field_simp [(mul_pos two_pos Real.pi_pos).ne']
      have hfin : ∑' h : ℤ, ∫⁻ θ, ‖f h θ‖ₑ ∂ν ≠ ⊤ := by
        rw [tsum_congr hbd, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
          (N.summable_norm_covDiag ⟨m, hm⟩)]; exact ENNReal.ofReal_ne_top
      have hmeas (h : ℤ) : AEStronglyMeasurable (f h) ν :=
        (((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (-((k : ℂ) * (θ : ℂ) *
          Complex.I))).mul (continuous_spectralWeight h)).mul
          continuous_const).aestronglyMeasurable
      have hint_f (h : ℤ) : (∫ θ, f h θ ∂ν) = if h = -k then N.covDiag ⟨m, hm⟩ (-k) else 0 := by
        dsimp only [f]; rw [integral_mul_const, ← intervalIntegral.integral_of_le neg_pi_le_pi,
          integral_exp_mul_spectralWeight]; split_ifs with hhk <;> simp [hhk]
      rw [integral_congr_ae (Eventually.of_forall hterm), integral_tsum hmeas hfin]
      simp_rw [hint_f]; rw [tsum_ite_eq]
    simp_rw [hcoeff, norm_mul, show ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
    exact ((Equiv.neg ℤ).summable_iff.mpr (N.summable_norm_covDiag ⟨m, hm⟩)).mul_left _
  · rw [spectralDensityKernel_neuralFieldProcess N θ, nnSpectralKernel_def]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [η, m.isLt, ← N.xiSpectralDiag_eq_re]
/-- **Theorem 3.2 Step 2 forward inclusion (`⊇` of Eq. (3.8))**: every neural random field
satisfying Assumption 3.2 has spectral density kernel in $\mathcal{E}$. -/
theorem inNNSpectralClass_spectralDensityKernel_neuralField
    (N : NeuralFieldProcess kind σ Q Ω μ) [IsFiniteMeasure μ] :
    InNNSpectralClass kind σ (spectralDensityKernel N.toL2QProcess) :=
  (inNNSpectralWienerClass_spectralDensityKernel_neuralField N).inNNSpectralClass
private noncomputable def gaussianCovKernel (M k : ℕ) (η : ℕ → ℝ → ℝ) (c : ℝ)
    (ψ : Fin k → ℤ → ℝ → ℂ) (p q : Fin M × ℤ × Fin k) : ℝ := if p.1 ≠ q.1 then 0 else
  c * ∫ θ in (-Real.pi)..Real.pi, η p.1 θ * (ψ p.2.2 p.2.1 θ * star (ψ q.2.2 q.2.1 θ)).re
private theorem isCovarianceKernel_gram {M k : ℕ} (η : ℕ → ℝ → ℝ)
    (hη_cont : ∀ m : Fin M, ContinuousOn (η m) (Set.Icc (-Real.pi) Real.pi))
    (hη_nn : ∀ m : Fin M, ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ η m θ) (c : ℝ) (hc : 0 ≤ c)
    (ψ : Fin k → ℤ → ℝ → ℂ) (hψ_cont : ∀ a t, Continuous (ψ a t)) :
    IsCovarianceKernel (gaussianCovKernel M k η c ψ) := by
  classical
  intro I; refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ ?_) fun x ↦ ?_
  · dsimp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, gaussianCovKernel]
    by_cases hm : j.1.1 = i.1.1
    · simp only [hm, ne_eq, not_true_eq_false, ↓reduceIte]
      refine congrArg (c * ·) (intervalIntegral.integral_congr fun θ _ ↦
        congrArg (η i.1.1 θ * ·) ?_)
      have h0 := Complex.conj_re (ψ j.1.2.2 j.1.2.1 θ * star (ψ i.1.2.2 i.1.2.1 θ))
      rw [map_mul, ← Complex.star_def, star_star, mul_comm] at h0; exact h0.symm
    · simp [hm, Ne.symm hm]
  · let F (i : I) (θ : ℝ) : ℂ := ψ i.1.2.2 i.1.2.1 θ
    let S (m : Fin M) : Finset I := Finset.univ.filter fun i : I ↦ i.1.1 = m
    have hm_int (m : Fin M) (i j : I) : IntervalIntegrable (fun θ : ℝ ↦ x i * x j *
        (η m θ * (F i θ * star (F j θ)).re)) volume (-Real.pi) Real.pi :=
      (ii_pi ((hη_cont m).mul (Complex.continuous_re.comp ((hψ_cont _ _).mul
        (continuous_star.comp (hψ_cont _ _)))).continuousOn)).const_mul _
    have hre_pt (m : Fin M) (θ : ℝ) : η m θ * ‖∑ i ∈ S m, (x i : ℂ) * F i θ‖ ^ 2 =
        ∑ i ∈ S m, ∑ j ∈ S m, x i * x j * (η m θ * (F i θ * star (F j θ)).re) := by
      rw [← Complex.ofReal_re (‖_‖ ^ 2), Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_mul,
        Complex.re_sum, Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ ?_]
      rw [map_sum, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [map_mul, Complex.conj_ofReal, ← Complex.star_def, show (x i : ℂ) * F i θ *
          ((x j : ℂ) * star (F j θ)) = ((x i * x j : ℝ) : ℂ) * (F i θ * star (F j θ)) by
          push_cast; ring, Complex.re_ofReal_mul]; ring
    have hquad : dotProduct (star x) (Matrix.mulVec (Matrix.of fun i j : I ↦
          gaussianCovKernel M k η c ψ i.1 j.1) x) = ∑ m : Fin M, c *
          ∫ θ in (-Real.pi)..Real.pi, η m θ * ‖∑ i ∈ S m, (x i : ℂ) * F i θ‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : I ↦ i.1.1) (t := Finset.univ)
        fun _ _ ↦ Finset.mem_univ _]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsum : ∑ i ∈ S m, ∑ j : I, x i * (gaussianCovKernel M k η c ψ i.1 j.1 * x j) =
          ∑ i ∈ S m, ∑ j ∈ S m, c * ∫ θ in (-Real.pi)..Real.pi,
            x i * x j * (η m θ * (F i θ * star (F j θ)).re) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hm : j.1.1 = m
        · simp [gaussianCovKernel, F, (Finset.mem_filter.mp hi).2, hm,
            intervalIntegral.integral_const_mul]; ring
        · simp [gaussianCovKernel, (Finset.mem_filter.mp hi).2, hm, Ne.symm hm]
      rw [hsum]; simp_rw [← Finset.mul_sum, hre_pt]; congr 1
      rw [intervalIntegral.integral_finsetSum fun i _ ↦ ii_sum _ fun j _ ↦ hm_int m i j]
      exact Finset.sum_congr rfl fun i _ ↦
        (intervalIntegral.integral_finsetSum fun j _ ↦ hm_int m i j).symm
    rw [hquad]; exact Finset.sum_nonneg fun m _ ↦ mul_nonneg hc (intervalIntegral.integral_nonneg
      neg_pi_le_pi fun θ hθ ↦ mul_nonneg (hη_nn m θ hθ) (sq_nonneg _))
private theorem summable_wienerCov {M : ℕ} {η : ℕ → ℝ → ℝ} (hη : IsWienerMultiplierOn M η)
    (c : Fin M → ℤ → ℂ) (hc : ∀ m h, c m h = ∫ θ in (-Real.pi)..Real.pi,
      (η m θ : ℂ) * Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I))
    (m : Fin M) : Summable fun h : ℤ ↦ ‖c m h‖ := by
  have hce (h : ℤ) : c m h = ((2 * Real.pi : ℝ) : ℂ) * wienerFourierCoeff (η m) (-h) := by
    rw [hc m h, wienerFourierCoeff_def, show (∫ θ in (-Real.pi)..Real.pi, Complex.exp
        (-(((-h : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * (η m θ : ℂ)) = ∫ θ in (-Real.pi)..Real.pi,
        (η m θ : ℂ) * Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) from
      intervalIntegral.integral_congr fun _ _ ↦ by push_cast; ring_nf,
      ← mul_assoc, mul_inv_cancel₀ two_pi_ne_zero_c, one_mul]
  simp_rw [hce, norm_mul, show ‖((2 * Real.pi : ℝ) : ℂ)‖ = 2 * Real.pi by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  exact ((Equiv.neg ℤ).summable_iff.mpr (hη m m.isLt).2.2.2).mul_left _
private theorem intervalIntegral_ofReal_mul_exp {η : ℝ → ℝ}
    (hη : ContinuousOn η (Set.Icc (-Real.pi) Real.pi)) (n : ℤ) :
    ((∫ θ in (-Real.pi)..Real.pi, η θ * (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)).re : ℝ) :
      ℂ) + Complex.I * ((∫ θ in (-Real.pi)..Real.pi,
        η θ * (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)).im : ℝ) : ℂ) =
      ∫ θ in (-Real.pi)..Real.pi, (η θ : ℂ) * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
  have hc (f : ℂ → ℝ) (hf : Continuous f) : ContinuousOn (fun θ ↦ η θ * f (Complex.exp
      ((n : ℂ) * (θ : ℂ) * Complex.I))) (Set.Icc (-Real.pi) Real.pi) :=
    hη.mul (hf.comp (by fun_prop)).continuousOn
  have hi (f : ℂ → ℝ) (hf : Continuous f) : IntervalIntegrable (fun θ ↦ ((η θ * f (Complex.exp
      ((n : ℂ) * (θ : ℂ) * Complex.I)) : ℝ) : ℂ)) volume (-Real.pi) Real.pi :=
    ii_pi (Complex.continuous_ofReal.comp_continuousOn (hc f hf))
  have hri (f : ℂ → ℝ) (hf : Continuous f) : ((∫ θ in (-Real.pi)..Real.pi, η θ * f (Complex.exp
      ((n : ℂ) * (θ : ℂ) * Complex.I)) : ℝ) : ℂ) = ∫ θ in (-Real.pi)..Real.pi,
      ((η θ * f (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)) : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.intervalIntegral_comp_comm (ii_pi (hc f hf))).symm
  rw [hri _ Complex.continuous_re, hri _ Complex.continuous_im,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hi _ Complex.continuous_re) ((hi _ Complex.continuous_im).const_mul _)]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  conv_rhs => rw [← Complex.re_add_im (Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I))]
  push_cast; ring
private theorem exists_gaussianNeuralFieldProcess {M L k : ℕ} {η : ℕ → ℝ → ℝ}
    (hη : IsWienerMultiplierOn M η) (gSeq : Fin M → ℤ → L2Q Q)
    (hg_in : ∀ m : Fin M, ∀ h : ℤ, |h| ≤ (L : ℤ) → InNNClass kind σ (gSeq m h))
    (hg_zero : ∀ m : Fin M, ∀ h : ℤ, (L : ℤ) < |h| → gSeq m h = 0)
    (scale : ℝ) (hscale : 0 ≤ scale) (ψ : Fin k → ℤ → ℝ → ℂ)
    (hψ_cont : ∀ a t, Continuous (ψ a t)) (w : Fin k → ℂ)
    (hc_match : ∀ (m : Fin M) (t s : ℤ), (∑ a : Fin k, ∑ b : Fin k, (w a * star (w b)) *
        ((gaussianCovKernel M k η scale ψ (m, t, a) (m, s, b) : ℝ) : ℂ)) =
      ∫ θ in (-Real.pi)..Real.pi,
        (η m θ : ℂ) * Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (N : NeuralFieldProcess kind σ Q Ω μ),
      ((∀ m h, |h| ≤ (L : ℤ) → star (gSeq m h) = gSeq m h) → (∀ a, star (w a) = w a) →
        IsRealValuedProcess N.toL2QProcess ∧ ∀ m t ω, star (N.ξ m t ω) = N.ξ m t ω) ∧
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, spectralDensityKernel N.toL2QProcess θ =
        nnSpectralKernel M η (fun m ↦ nnFourierTransform L (gSeq m)) θ := by
  let K := gaussianCovKernel M k η scale ψ
  have hK := isCovarianceKernel_gram η (fun m ↦ (hη m.1 m.isLt).1)
    (fun m ↦ (hη m.1 m.isLt).2.2.1) scale hscale ψ hψ_cont
  let μ := gaussianProcessLaw 0 K hK
  have hev (p : Fin M × ℤ × Fin k) : MemLp (fun ω : _ ↦ ω p) 2 μ :=
    (hasLaw_eval_gaussianProcessLaw 0 K hK p).hasGaussianLaw.memLp_two
  let ξ (m : Fin M) (t : ℤ) (ω : Fin M × ℤ × Fin k → ℝ) : ℂ := ∑ a, (ω (m, t, a) : ℂ) * w a
  let c (m : Fin M) (h : ℤ) : ℂ := ∫ θ in (-Real.pi)..Real.pi,
    (η m θ : ℂ) * Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I)
  have hξ_cov (m m' : Fin M) (t s : ℤ) :
      ∫ ω, ξ m t ω * star (ξ m' s ω) ∂μ = if m = m' then c m (t - s) else 0 := by
    let g (a b : Fin k) (ω : Fin M × ℤ × Fin k → ℝ) : ℂ :=
      (w a * star (w b)) * ((ω (m, t, a) * ω (m', s, b) : ℝ) : ℂ)
    have hm (a b : Fin k) : Integrable (fun ω ↦ ω (m, t, a) * ω (m', s, b)) μ :=
      (hev (m, t, a)).integrable_mul (hev (m', s, b))
    have ht (a b : Fin k) : Integrable (g a b) μ :=
      (Complex.ofRealCLM.integrable_comp (hm a b)).const_mul _
    simp_rw [show ∀ ω, ξ m t ω * star (ξ m' s ω) = ∑ a, ∑ b, g a b ω from fun ω ↦ by
      dsimp only [ξ, g]; rw [star_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ht a b]
    have hcov_ab (a b : Fin k) : ∫ ω, g a b ω ∂μ =
        (w a * star (w b)) * ((K (m, t, a) (m', s, b) : ℝ) : ℂ) := by
      have hc := Complex.ofRealCLM.integral_comp_comm (hm a b)
      have hcov := covariance_eq_sub (hev (m, t, a)) (hev (m', s, b))
      dsimp only [μ] at hcov; simp only [Complex.ofRealCLM_apply] at hc
      simp only [integral_eval_gaussianProcessLaw, Pi.zero_apply, mul_zero, sub_zero,
        covariance_eval_gaussianProcessLaw] at hcov
      rw [integral_const_mul, hc]; congr 2; exact hcov.symm
    simp_rw [integral_finsetSum Finset.univ fun b _ ↦ ht _ b, hcov_ab]; split_ifs with hmm'
    · subst hmm'; exact hc_match m t s
    · exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp [K, gaussianCovKernel, hmm']
  let N : NeuralFieldProcess kind σ Q (Fin M × ℤ × Fin k → ℝ) μ :=
    { M := M, L := L, g := gSeq, g_inNN := hg_in, g_zero := hg_zero, ξ := ξ, covDiag := c
      memLp_ξ := fun m t ↦ memLp_finsetSum _ fun a _ ↦
        (Complex.ofRealCLM.comp_memLp' (hev (m, t, a))).mul_const _
      mean_zero := fun m t ↦ by
        have ha (a : Fin k) : Integrable (fun ω ↦ (ω (m, t, a) : ℂ) * w a) μ :=
          (Complex.ofRealCLM.integrable_comp ((hev (m, t, a)).integrable one_le_two)).mul_const _
        dsimp only [ξ]; rw [integral_finsetSum Finset.univ fun a _ ↦ ha a]
        exact Finset.sum_eq_zero fun a _ ↦ by
          have i0 := Complex.ofRealCLM.integral_comp_comm ((hev (m, t, a)).integrable one_le_two)
          simp only [Complex.ofRealCLM_apply] at i0
          rw [integral_mul_const, i0, integral_eval_gaussianProcessLaw]; simp
      uncorrelated := fun hmm' t s ↦ by
        rw [hξ_cov _ _ t s, ite_eq_right_iff.mpr fun h ↦ (hmm' h).elim]
      cov_eq := fun m t h ↦ by
        rw [hξ_cov m m (t + h) t, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, add_sub_cancel_left]
      summable_hsNorm := (NeuralFieldProcess.summable_hsNorm_iff_forall M c).mpr
        (summable_wienerCov hη c fun _ _ ↦ rfl) }
  refine ⟨_, inferInstance, _, inferInstance, N, fun hg hw ↦ ?_, fun θ hθ ↦ ?_⟩
  · have hξ (m : Fin N.M) (t : ℤ) (ω : _) : star (N.ξ m t ω) = N.ξ m t ω := by
      simp only [N, ξ, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [← Complex.star_def, hw a, mul_comm]
    exact ⟨N.isRealValuedProcess_toL2QProcess hg hξ, hξ⟩
  · rw [spectralDensityKernel_neuralFieldProcess N θ, nnSpectralKernel_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [(N.hasSum_xiSpectralDiag m θ).unique (hasSum_spectralWeight_wiener
      (hη m m.isLt).1 (hη m m.isLt).2.1 (hη m m.isLt).2.2.2 hθ)]; rfl
/-- **Sharp Repaired Theorem 3.2 (Eq. (3.8) on $\mathcal{A}^{\mathrm{Wiener}}$)**: every spectral
kernel in $\mathcal{E}^{\mathrm{Wiener}}$ is realized identically on $[-\pi, \pi]$ by a
canonical Gaussian `NeuralFieldProcess` constructed via `gaussianProcessLaw`. -/
theorem exists_neuralFieldProcess_of_inNNSpectralWienerClass {kind : ArchKind} {σ : ℝ → ℝ}
    {f : ℝ → L2QQ Q} (hf : InNNSpectralWienerClass kind σ f) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (N : NeuralFieldProcess kind σ Q Ω μ),
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, spectralDensityKernel N.toL2QProcess θ = f θ := by
  obtain ⟨M, η, g, hη, hg, hfeq⟩ := hf
  obtain ⟨L, gSeq, hg_in, hg_zero, hg_eq⟩ := exists_uniform_bound_inNNFourierClass hg
  let ψ : Fin 2 → ℤ → ℝ → ℂ := fun a t θ ↦
    (if a = 0 then (1 : ℂ) else -Complex.I) * Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I)
  let w : Fin 2 → ℂ := fun a ↦ if a = 0 then 1 else Complex.I
  have hc_match (m : Fin M) (t s : ℤ) : (∑ a : Fin 2, ∑ b : Fin 2, (w a * star (w b)) *
        ((gaussianCovKernel M 2 η (1 / 2) ψ (m, t, a) (m, s, b) : ℝ) : ℂ)) =
      ∫ θ in (-Real.pi)..Real.pi,
        (η m θ : ℂ) * Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    let E (θ : ℝ) : ℂ := Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I)
    have hhexp (θ : ℝ) : Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I) *
        star (Complex.exp ((s : ℂ) * (θ : ℂ) * Complex.I)) = E θ := by
      rw [star_exp_int_mul_I, ← Complex.exp_add]; congr 1; push_cast; ring
    have h4 (θ : ℝ) : (ψ 0 t θ * star (ψ 0 s θ)).re = (E θ).re ∧
        (ψ 1 t θ * star (ψ 1 s θ)).re = (E θ).re ∧
        (ψ 0 t θ * star (ψ 1 s θ)).re = -(E θ).im ∧
        (ψ 1 t θ * star (ψ 0 s θ)).re = (E θ).im := by
      simp only [ψ, ↓reduceIte, one_ne_zero, one_mul, star_mul', star_neg, Complex.star_def,
        Complex.conj_I, neg_neg]
      exact ⟨congrArg Complex.re (hhexp θ),
        by rw [mul_mul_mul_comm, ← Complex.star_def, hhexp]; simp,
        by rw [← Complex.star_def, mul_left_comm, hhexp, Complex.mul_re]; simp,
        by rw [mul_assoc (-Complex.I), ← Complex.star_def, hhexp, Complex.mul_re]; simp⟩
    rw [← intervalIntegral_ofReal_mul_exp (hη m m.isLt).1 (t - s)]
    simp only [gaussianCovKernel, ne_eq, not_true_eq_false, ↓reduceIte, Fin.sum_univ_two,
      w, Fin.isValue, one_ne_zero, ↓reduceIte, one_mul, star_one]
    simp_rw [(h4 _).1, (h4 _).2.1, (h4 _).2.2.1, (h4 _).2.2.2]
    simp only [mul_neg, intervalIntegral.integral_neg, Complex.star_def, Complex.conj_I,
      Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_neg]
    dsimp only [E]; ring_nf; simp only [Complex.I_sq]; ring
  obtain ⟨Ω, mΩ, μ, hμ, N, -, hspec⟩ := exists_gaussianNeuralFieldProcess (kind := kind)
    (σ := σ) hη gSeq hg_in hg_zero (1 / 2) (by positivity) ψ
    (fun a t ↦ by dsimp [ψ]; fun_prop) w hc_match
  refine ⟨Ω, mΩ, μ, hμ, N, fun θ hθ ↦ ?_⟩
  rw [hspec θ hθ, hfeq θ hθ, nnSpectralKernel_def, nnSpectralKernel_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hg_eq m θ hθ]
/-- **Sharp Repaired Eq. (3.8) (Equivalence on $\mathcal{E}^{\mathrm{Wiener}}$)**:
a spectral kernel $f : [-\pi, \pi] \to L^2(\mathcal{Q} \times \mathcal{Q})$ belongs to
$\mathcal{E}^{\mathrm{Wiener}}$ iff it is the spectral density kernel of a neural random
field satisfying Assumption 3.2. -/
theorem inNNSpectralWienerClass_iff_exists_neuralFieldProcess (kind : ArchKind) (σ : ℝ → ℝ)
    (f : ℝ → L2QQ Q) :
    InNNSpectralWienerClass kind σ f ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (N : NeuralFieldProcess kind σ Q Ω μ),
        ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, spectralDensityKernel N.toL2QProcess θ = f θ := by
  refine ⟨exists_neuralFieldProcess_of_inNNSpectralWienerClass, fun ⟨_, _, _, _, N, hEq⟩ ↦ ?_⟩
  obtain ⟨M, η, g, hη, hg, hspec⟩ := inNNSpectralWienerClass_spectralDensityKernel_neuralField N
  exact ⟨M, η, g, hη, hg, fun θ hθ ↦ (hEq θ hθ).symm.trans (hspec θ hθ)⟩
/-- **Remark 1 Real-Score Realization**: when the neural filter coefficients
are real-valued (`InRealNNClass`) and the Wiener multipliers $\eta_m$ are even ($\eta_m(-\theta) =
\eta_m(\theta)$), the canonical Gaussian `NeuralFieldProcess` has strictly real-valued scores
$\xi_{m,t}$ and real-valued process trajectories `IsRealValuedProcess N.toL2QProcess`. -/
theorem exists_real_neuralFieldProcess_of_even_wiener {kind : ArchKind} {σ : ℝ → ℝ}
    {M L : ℕ} {η : ℕ → ℝ → ℝ} {gSeq : Fin M → ℤ → L2Q Q}
    (hη : IsWienerMultiplierOn M η)
    (heven : ∀ m : ℕ, m < M → ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, η m (-θ) = η m θ)
    (hg_in : ∀ m : Fin M, ∀ h : ℤ, |h| ≤ (L : ℤ) → InRealNNClass kind σ (gSeq m h))
    (hg_zero : ∀ m : Fin M, ∀ h : ℤ, (L : ℤ) < |h| → gSeq m h = 0) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (N : NeuralFieldProcess kind σ Q Ω μ),
      IsRealValuedProcess N.toL2QProcess ∧
      (∀ (m : Fin N.M) (t : ℤ) (ω : Ω), star (N.ξ m t ω) = N.ξ m t ω) ∧
      ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
        spectralDensityKernel N.toL2QProcess θ =
          nnSpectralKernel M η (fun m ↦ nnFourierTransform L (gSeq m)) θ := by
  let ψ : Fin 1 → ℤ → ℝ → ℂ := fun _ t θ ↦ Complex.exp ((t : ℂ) * (θ : ℂ) * Complex.I)
  have hc_match (m : Fin M) (t s : ℤ) :
      (∑ a : Fin 1, ∑ b : Fin 1, (((1 : ℂ) * star (1 : ℂ)) *
        ((gaussianCovKernel M 1 η 1 ψ (m, t, a) (m, s, b) : ℝ) : ℂ))) =
      ∫ θ in (-Real.pi)..Real.pi,
        (η m θ : ℂ) * Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
    have him : ∫ θ in (-Real.pi)..Real.pi,
        η m θ * (Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).im = 0 := by
      have hsym := (intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
        (f := fun θ ↦ η m θ * (Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).im)).symm
      have hc : (∫ θ in (-Real.pi)..Real.pi, η m (-θ) * (Complex.exp (((t - s : ℤ) : ℂ) *
          ((-θ : ℝ) : ℂ) * Complex.I)).im) = ∫ θ in (-Real.pi)..Real.pi, -(η m θ *
            (Complex.exp (((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).im) :=
        intervalIntegral.integral_congr fun θ hθ ↦ by
          simp_rw [← Complex.ofReal_intCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im,
            heven m m.isLt θ (Set.uIcc_of_le neg_pi_le_pi ▸ hθ)]; simp [mul_neg]
      rw [neg_neg, hc, intervalIntegral.integral_neg] at hsym; linarith
    rw [← intervalIntegral_ofReal_mul_exp (hη m m.isLt).1 (t - s), him]
    simp only [gaussianCovKernel, ne_eq, not_true_eq_false, ↓reduceIte, Fin.sum_univ_one,
      star_one, mul_one, one_mul, ψ, star_exp_int_mul_I, ← Complex.exp_add, show ∀ θ : ℝ,
        (t : ℂ) * (θ : ℂ) * Complex.I + -((s : ℂ) * (θ : ℂ) * Complex.I) =
          ((t - s : ℤ) : ℂ) * (θ : ℂ) * Complex.I by intro θ; push_cast; ring,
      Complex.ofReal_zero, mul_zero, add_zero]
  obtain ⟨Ω, mΩ, μ, hμ, N, hreal, hspec⟩ := exists_gaussianNeuralFieldProcess (kind := kind)
    (σ := σ) hη gSeq (fun m h hh ↦ (inRealNNClass_iff.mp (hg_in m h hh)).1) hg_zero 1 zero_le_one
    ψ (fun _ _ ↦ by dsimp [ψ]; fun_prop) (fun _ ↦ 1) hc_match
  have ⟨hp, hξ⟩ := hreal (fun m h hh ↦ (inRealNNClass_iff.mp (hg_in m h hh)).2) fun _ ↦ star_one _
  exact ⟨Ω, mΩ, μ, hμ, N, hp, hξ, hspec⟩
end TheoremTwoSection

end Papers.arxiv_2601_00284
