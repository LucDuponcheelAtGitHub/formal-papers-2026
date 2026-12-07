module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptMuon: Closed-Loop
   Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality",
   arXiv:2606.08783 (v2), https://arxiv.org/abs/2606.08783. Original paper copyright (c) 2026
   Ganzhao Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.Matrix
import TauCeti.Probability.Independence.CondExp

/-!
# Standing Assumptions, Natural Filtration, and Freezing Lemmas

Formalization of the standing optimization and stochastic-oracle assumptions (Section 3.2),
the natural sample filtration and conditional-expectation freezing identities, and the uniform
random iterate output identity from Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum
Methods for Stochastic Optimization with Zero-Noise Optimality* (`arXiv:2606.08783`, v1).

## Main declarations

* `Papers.arxiv_2606_08783.IsLowerBounded`: lower-bounded objective predicate.
* `Papers.arxiv_2606_08783.IsUnbiasedBoundedVar`: unbiased stochastic gradients with variance at
  most $\sigma^2$.
* `Papers.arxiv_2606_08783.IsIndividualSmooth`: Fréchet differentiability of $f$ together with
  samplewise $L$-Lipschitz stochastic gradients, plus `IsIndividualSmooth.hasLipschitzGrad`.
* `Papers.arxiv_2606_08783.IsBoundedStochGrad`: almost-sure Frobenius norm bound $\hat{G} > 0$
  uniform over matrices, plus `norm_gradf_le_of_boundedStochGrad`.
* `Papers.arxiv_2606_08783.IsIIDSampleSeq`, `Papers.arxiv_2606_08783.sampleFiltration`:
  independent identically distributed sample stream $\xi_t \sim \mathcal{D}$ and its natural
  filtration $\mathcal{F}_t = \sigma(\xi_1, \dots, \xi_t)$ with $\mathcal{F}_0 = \bot$.
* `Papers.arxiv_2606_08783.condExp_sgrad_ae_eq`,
  `Papers.arxiv_2606_08783.condExp_sgrad_sub_gradf_ae_eq_zero`,
  `Papers.arxiv_2606_08783.integral_norm_sgrad_sub_gradf_sq_le`,
  `Papers.arxiv_2606_08783.integral_mul_inner_sgrad_sub_gradf_eq_zero`: conditional-expectation
  freezing and martingale-difference orthogonality identities.
* `Papers.arxiv_2606_08783.integral_norm_gradf_uniform_output_eq`: equality between the expected
  gradient norm at an independent uniform iterate $R \sim \mathrm{Unif}\{1, \dots, T\}$ and the
  time-averaged expected gradient norm.

## Source correspondence

* `ass:F` (`main.tex:409-412`): `IsLowerBounded`.
* `ass:sigma` (`main.tex:414-422`): `IsUnbiasedBoundedVar`.
* `ass:f` (`main.tex:424-443`): `TauCeti.HasLipschitzGrad` (part (a)), `IsIndividualSmooth`
  (part (b)), `IsIndividualSmooth.hasLipschitzGrad`.
* `ass:BG` (`main.tex:445-454`): `IsBoundedStochGrad`, `norm_gradf_le_of_boundedStochGrad`.
* Uniform output identity (`main.tex:700-701`, `786-788`, `1642-1648`, `2228-2234`):
  `integral_norm_gradf_uniform_output_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

/-! ### 1. Matrix Frobenius Topology and Measurability Helpers -/

/-- Frobenius `ContinuousENorm` aligned with the default product topology on matrices. -/
@[reducible]
noncomputable scoped instance instFrobeniusContinuousENorm {m n E : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup E] : ContinuousENorm (Matrix m n E) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n E)
    Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n E)
      Matrix.frobeniusSeminormedAddCommGroup.toSeminormedAddGroup)

private noncomputable def frobEquivEuclidean (m n : ℕ) :
    Matrix (Fin m) (Fin n) ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m × Fin n) where
  toFun A := WithLp.toLp 2 (fun p : Fin m × Fin n ↦ A p.1 p.2)
  invFun v := Matrix.of (fun i j ↦ v.ofLp (i, j))
  left_inv A := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  map_add' A B := by ext ⟨i, j⟩; rfl
  map_smul' r A := by ext ⟨i, j⟩; rfl
  norm_map' A := by
    rw [PiLp.norm_eq_of_L2, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow, Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp

private lemma measurable_frobEquivEuclidean (m n : ℕ) :
    Measurable (frobEquivEuclidean m n) := by
  have h1 : Measurable (WithLp.toLp 2 : (Fin m × Fin n → ℝ) → EuclideanSpace ℝ (Fin m × Fin n)) :=
    WithLp.measurable_toLp 2 (Fin m × Fin n → ℝ)
  have h2 : Measurable (fun (A : Matrix (Fin m) (Fin n) ℝ) (p : Fin m × Fin n) ↦ A p.1 p.2) :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  exact h1.comp h2

/-- `Matrix (Fin m) (Fin n) ℝ` is pseudo-metrizable under its Frobenius topology. -/
scoped instance instMatrixPseudoMetrizableSpace {m n : ℕ} :
    TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin m) (Fin n) ℝ) :=
  (frobEquivEuclidean m n).toHomeomorph.isInducing.pseudoMetrizableSpace

/-- `Matrix (Fin m) (Fin n) ℝ` has a second-countable topology under its Frobenius topology. -/
scoped instance instMatrixSecondCountableTopology {m n : ℕ} :
    SecondCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
  (frobEquivEuclidean m n).toHomeomorph.secondCountableTopology

/-- Any measurable map into `Matrix (Fin m) (Fin n) ℝ` is strongly measurable. -/
theorem stronglyMeasurable_of_measurable_matrix {Ω : Type*} {m' : MeasurableSpace Ω} {m n : ℕ}
    {f : Ω → Matrix (Fin m) (Fin n) ℝ} (hf : Measurable[m'] f) :
    StronglyMeasurable[m'] f := by
  have heq : f = (frobEquivEuclidean m n).symm ∘ ((frobEquivEuclidean m n) ∘ f) := by
    ext ω i j
    exact (frobEquivEuclidean m n).symm_apply_apply (f ω) ▸ rfl
  rw [heq]
  exact (frobEquivEuclidean m n).symm.continuous.comp_stronglyMeasurable
    (((measurable_frobEquivEuclidean m n).comp hf).stronglyMeasurable)

/-- Pointwise difference of two measurable matrix-valued maps is measurable. -/
theorem measurable_matrix_sub {α : Type*} {mα : MeasurableSpace α} {m n : ℕ}
    {f g : α → Matrix (Fin m) (Fin n) ℝ} (hf : Measurable[mα] f) (hg : Measurable[mα] g) :
    Measurable[mα] (fun x ↦ f x - g x) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg)))

/-- Frobenius norm of a measurable matrix-valued map is measurable. -/
theorem measurable_frobenius_norm {α : Type*} {mα : MeasurableSpace α} {m n : ℕ}
    {f : α → Matrix (Fin m) (Fin n) ℝ} (hf : Measurable[mα] f) :
    Measurable[mα] (fun x ↦ ‖f x‖) := by
  have heq : (fun x ↦ ‖f x‖) = fun x ↦ ‖frobEquivEuclidean m n (f x)‖ := by
    ext x
    exact ((frobEquivEuclidean m n).norm_map (f x)).symm
  rw [heq]
  exact continuous_norm.measurable.comp ((measurable_frobEquivEuclidean m n).comp hf)

/-! ### 2. Standing Assumptions -/

/-- Lower-boundedness of a matrix objective: $f(X) \ge f_*$ for all
$X \in \mathbb{R}^{m \times n}$. -/
def IsLowerBounded {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ) (fStar : ℝ) : Prop :=
  ∀ X : Matrix (Fin m) (Fin n) ℝ, fStar ≤ f X

/-- Unapplied unfolding equation for `IsLowerBounded`. -/
theorem isLowerBounded_def {m n : ℕ} (f : Matrix (Fin m) (Fin n) ℝ → ℝ) (fStar : ℝ) :
    IsLowerBounded f fStar = ∀ X : Matrix (Fin m) (Fin n) ℝ, fStar ≤ f X := by rfl

/-- Characterization of `IsLowerBounded`. -/
@[simp, grind =]
theorem isLowerBounded_iff {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℝ → ℝ} {fStar : ℝ} :
    IsLowerBounded f fStar ↔ ∀ X : Matrix (Fin m) (Fin n) ℝ, fStar ≤ f X := by rfl

/-- Unbiased stochastic gradients with bounded variance $\sigma^2 \ge 0$ under sample law
$\mathcal{D}$: $\mathbb{E}_{\xi \sim \mathcal{D}}[G(X; \xi)] = \nabla f(X)$ and
$\mathbb{E}_{\xi \sim \mathcal{D}}[\|G(X; \xi) - \nabla f(X)\|_F^2] \le \sigma^2$. -/
def IsUnbiasedBoundedVar {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (𝒟 : Measure Ξ)
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ (∀ X, ∫ z, sgrad X z ∂𝒟 = gradf X) ∧
    ∀ X, ∫ z, ‖sgrad X z - gradf X‖ ^ 2 ∂𝒟 ≤ σ ^ 2

/-- Unapplied unfolding equation for `IsUnbiasedBoundedVar`. -/
theorem isUnbiasedBoundedVar_def {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (𝒟 : Measure Ξ)
    (gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) :
    IsUnbiasedBoundedVar 𝒟 gradf sgrad σ =
      (0 ≤ σ ∧ (∀ X, ∫ z, sgrad X z ∂𝒟 = gradf X) ∧
        ∀ X, ∫ z, ‖sgrad X z - gradf X‖ ^ 2 ∂𝒟 ≤ σ ^ 2) := by rfl

/-- Characterization of `IsUnbiasedBoundedVar`. -/
@[simp, grind =]
theorem isUnbiasedBoundedVar_iff {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {𝒟 : Measure Ξ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ} {σ : ℝ} :
    IsUnbiasedBoundedVar 𝒟 gradf sgrad σ ↔
      0 ≤ σ ∧ (∀ X, ∫ z, sgrad X z ∂𝒟 = gradf X) ∧
        ∀ X, ∫ z, ‖sgrad X z - gradf X‖ ^ 2 ∂𝒟 ≤ σ ^ 2 := by rfl

/-- Individual $L$-smoothness on a real inner product space: $f$ has Fréchet gradient `gradf`,
$L \ge 0$, and each sample gradient `X ↦ sgrad X z` is $L$-Lipschitz. -/
def IsIndividualSmooth {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : ℝ)
    (f : E → ℝ) (gradf : E → E) (sgrad : E → Ξ → E) : Prop :=
  0 ≤ L ∧ (∀ X : E, HasFDerivAt f (innerSL ℝ (gradf X)) X) ∧
    ∀ z X Y, ‖sgrad X z - sgrad Y z‖ ≤ L * ‖X - Y‖

/-- Unapplied unfolding equation for `IsIndividualSmooth`. -/
theorem isIndividualSmooth_def {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : E → ℝ) (gradf : E → E) (sgrad : E → Ξ → E) :
    IsIndividualSmooth L f gradf sgrad =
      (0 ≤ L ∧ (∀ X : E, HasFDerivAt f (innerSL ℝ (gradf X)) X) ∧
        ∀ z X Y, ‖sgrad X z - sgrad Y z‖ ≤ L * ‖X - Y‖) := by rfl

/-- Characterization of `IsIndividualSmooth`. -/
@[simp, grind =]
theorem isIndividualSmooth_iff {E Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {gradf : E → E} {sgrad : E → Ξ → E} :
    IsIndividualSmooth L f gradf sgrad ↔
      0 ≤ L ∧ (∀ X : E, HasFDerivAt f (innerSL ℝ (gradf X)) X) ∧
        ∀ z X Y, ‖sgrad X z - sgrad Y z‖ ≤ L * ‖X - Y‖ := by rfl

/-- Almost-sure uniform Frobenius bound $\hat{G} > 0$ on stochastic gradients:
$\mathcal{D}$-almost surely, $\|G(X; \xi)\|_F \le \hat{G}$ for all
$X \in \mathbb{R}^{m \times n}$. -/
def IsBoundedStochGrad {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (𝒟 : Measure Ξ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ) (hG : ℝ) : Prop :=
  0 < hG ∧ ∀ᵐ z ∂𝒟, ∀ X, ‖sgrad X z‖ ≤ hG

/-- Unapplied unfolding equation for `IsBoundedStochGrad`. -/
theorem isBoundedStochGrad_def {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] (𝒟 : Measure Ξ)
    (sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ) (hG : ℝ) :
    IsBoundedStochGrad 𝒟 sgrad hG = (0 < hG ∧ ∀ᵐ z ∂𝒟, ∀ X, ‖sgrad X z‖ ≤ hG) := by rfl

/-- Characterization of `IsBoundedStochGrad`. -/
@[simp, grind =]
theorem isBoundedStochGrad_iff {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ] {𝒟 : Measure Ξ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ} {hG : ℝ} :
    IsBoundedStochGrad 𝒟 sgrad hG ↔ 0 < hG ∧ ∀ᵐ z ∂𝒟, ∀ X, ‖sgrad X z‖ ≤ hG := by rfl

/-- Integrability of `z ↦ sgrad X z` under `𝒟` when `sgrad` is jointly measurable and uniformly
bounded by `hG`. -/
theorem integrable_sgrad_of_bounded {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ} {hG : ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (X : Matrix (Fin m) (Fin n) ℝ) :
    Integrable (fun z ↦ sgrad X z) 𝒟 := by
  have hm : Measurable (fun z ↦ sgrad X z) :=
    hsgrad_meas.comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound (stronglyMeasurable_of_measurable_matrix hm).aestronglyMeasurable
    hG ?_
  filter_upwards [hBG.2] with z hz
  exact hz X

/-- Jensen consequence of unbiasedness and bounded stochastic gradients:
$\|\nabla f(X)\|_F \le \hat{G}$ for every $X \in \mathbb{R}^{m \times n}$. -/
theorem norm_gradf_le_of_boundedStochGrad {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟]
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ} {σ hG : ℝ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) (X : Matrix (Fin m) (Fin n) ℝ) :
    ‖gradf X‖ ≤ hG := by
  rw [← hVar.2.1 X]
  calc ‖∫ z, sgrad X z ∂𝒟‖
      ≤ ∫ z, ‖sgrad X z‖ ∂𝒟 := norm_integral_le_integral_norm _
    _ ≤ ∫ _z, hG ∂𝒟 := by
        refine integral_mono_ae (integrable_sgrad_of_bounded hsgrad_meas hBG X).norm
          (integrable_const hG) ?_
        filter_upwards [hBG.2] with z hz
        exact hz X
    _ = hG := by simp

/-- Individual $L$-smoothness together with unbiased bounded stochastic gradients implies average
$L$-smoothness `TauCeti.HasLipschitzGrad L f gradf`. -/
theorem IsIndividualSmooth.hasLipschitzGrad {m n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {L σ hG : ℝ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    (hsmooth : IsIndividualSmooth L f gradf sgrad)
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG) :
    TauCeti.HasLipschitzGrad L f gradf := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hsmooth.1, hsmooth.2.1, fun X Y ↦ ?_⟩
  have hintX := integrable_sgrad_of_bounded hsgrad_meas hBG X
  have hintY := integrable_sgrad_of_bounded hsgrad_meas hBG Y
  rw [← hVar.2.1 X, ← hVar.2.1 Y, ← integral_sub hintX hintY]
  calc ‖∫ z, (sgrad X z - sgrad Y z) ∂𝒟‖
      ≤ ∫ z, ‖sgrad X z - sgrad Y z‖ ∂𝒟 := norm_integral_le_integral_norm _
    _ ≤ ∫ _z, L * ‖X - Y‖ ∂𝒟 := by
        refine integral_mono (hintX.sub hintY).norm (integrable_const _) fun z ↦ ?_
        exact hsmooth.2.2 z X Y
    _ = L * ‖X - Y‖ := by simp

/-! ### 3. Natural Filtration, I.I.D. Samples, and Freezing Lemmas -/

/-- A 1-indexed sample sequence `ξ : ℕ → Ω → Ξ` is independent and identically distributed with law
`𝒟` when `ξ_1, ξ_2, …` are measurable, mutually independent, and each has distribution `𝒟`. -/
structure IsIIDSampleSeq {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (𝒟 : Measure Ξ) (ξ : ℕ → Ω → Ξ) : Prop where
  measurable : ∀ t, 1 ≤ t → Measurable (ξ t)
  indep : iIndepFun (fun k : ℕ ↦ ξ (k + 1)) μ
  map_eq : ∀ t, 1 ≤ t → Measure.map (ξ t) μ = 𝒟

/-- Characterization of `IsIIDSampleSeq`. -/
@[simp, grind =]
theorem isIIDSampleSeq_iff {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {𝒟 : Measure Ξ} {ξ : ℕ → Ω → Ξ} :
    IsIIDSampleSeq μ 𝒟 ξ ↔
      (∀ t, 1 ≤ t → Measurable (ξ t)) ∧
        iIndepFun (fun k : ℕ ↦ ξ (k + 1)) μ ∧
        ∀ t, 1 ≤ t → Measure.map (ξ t) μ = 𝒟 :=
  ⟨fun h ↦ ⟨h.measurable, h.indep, h.map_eq⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Natural filtration $\mathcal{F}_t = \sigma(\xi_1, \dots, \xi_t)$ generated by the 1-indexed
sample sequence $\xi$, with $\mathcal{F}_0 = \bot$. -/
def sampleFiltration {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) : Filtration ℕ mΩ where
  seq t := ⨆ k ∈ {k : ℕ | k < t}, MeasurableSpace.comap (ξ (k + 1)) mΞ
  mono' _s _t hst := biSup_mono fun _ hk ↦ lt_of_lt_of_le hk hst
  le' _t := iSup₂_le fun k _ ↦ (hξ (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).comap_le

/-- At time `0`, `sampleFiltration` is the trivial $\sigma$-algebra $\bot$. -/
@[simp, grind =]
theorem sampleFiltration_zero {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) :
    sampleFiltration ξ hξ 0 = ⊥ := by
  simp [sampleFiltration]

/-- Explicit supremum characterization of `sampleFiltration ξ hξ t`. -/
theorem sampleFiltration_apply {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) (t : ℕ) :
    (sampleFiltration ξ hξ t : MeasurableSpace Ω) =
      ⨆ k ∈ {k : ℕ | k < t}, MeasurableSpace.comap (ξ (k + 1)) mΞ := by
  rfl

/-- For `t ≥ 1`, `ξ t` is measurable with respect to `sampleFiltration ξ hξ t`. -/
theorem measurable_sampleFiltration_self {Ω Ξ : Type*} [MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ t, 1 ≤ t → Measurable (ξ t)) {t : ℕ} (ht : 1 ≤ t) :
    Measurable[sampleFiltration ξ hξ t] (ξ t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hk : k ∈ {j : ℕ | j < k + 1} := Nat.lt_succ_self k
  exact (comap_measurable (ξ (k + 1))).mono
    (le_iSup₂ (f := fun j (_ : j < k + 1) ↦ MeasurableSpace.comap (ξ (j + 1)) mΞ) k hk) le_rfl

/-- For `t ≥ 1`, `ξ t` is independent of `sampleFiltration ξ hIID.measurable (t - 1)`. -/
theorem IsIIDSampleSeq.indep_sampleFiltration {Ω Ξ : Type*} [MeasurableSpace Ω]
    [mΞ : MeasurableSpace Ξ] {μ : Measure Ω} {𝒟 : Measure Ξ}
    {ξ : ℕ → Ω → Ξ} (hIID : IsIIDSampleSeq μ 𝒟 ξ) {t : ℕ} (ht : 1 ≤ t) :
    Indep (MeasurableSpace.comap (ξ t) mΞ) (sampleFiltration ξ hIID.measurable (t - 1)) μ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  suffices Indep (⨆ j ∈ ({k} : Set ℕ), MeasurableSpace.comap (ξ (j + 1)) mΞ)
      (⨆ j ∈ {j : ℕ | j < k}, MeasurableSpace.comap (ξ (j + 1)) mΞ) μ by
    simpa only [_root_.iSup_singleton, sampleFiltration] using this
  exact indep_iSup_of_disjoint
    (fun j ↦ (hIID.measurable (j + 1) (Nat.succ_le_succ (Nat.zero_le j))).comap_le)
    hIID.indep (by simp)

/-- Pulling back the almost-sure uniform gradient bound along `ξ t ~ 𝒟` yields
`∀ᵐ ω ∂μ, ∀ X, ‖sgrad X (ξ t ω)‖ ≤ hG`. -/
theorem IsIIDSampleSeq.ae_forall_norm_sgrad_le {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} {𝒟 : Measure Ξ} {ξ : ℕ → Ω → Ξ} {m n : ℕ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ} {hG : ℝ}
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    {t : ℕ} (ht : 1 ≤ t) :
    ∀ᵐ ω ∂μ, ∀ X, ‖sgrad X (ξ t ω)‖ ≤ hG := by
  have hnull : 𝒟 {z | ¬ ∀ X, ‖sgrad X z‖ ≤ hG} = 0 := ae_iff.mp hBG.2
  obtain ⟨N, hsub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  rw [ae_iff]
  refine measure_mono_null (t := ξ t ⁻¹' N) (fun ω hω ↦ hsub hω) ?_
  have hpre : μ (ξ t ⁻¹' N) = (Measure.map (ξ t) μ) N :=
    (Measure.map_apply (hIID.measurable t ht) hN_meas).symm
  rw [hpre, hIID.map_eq t ht, hN_zero]

/-- Conditional expectation freezing identity: for any $\mathcal{F}_{t-1}$-measurable matrix `Y`,
$\mathbb{E}[\nabla f(Y; \xi_t) \mid \mathcal{F}_{t-1}] = \nabla f(Y)$ almost surely. -/
theorem condExp_sgrad_ae_eq {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ}
    {m n : ℕ} {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ} {σ hG : ℝ}
    {ξ : ℕ → Ω → Ξ} (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) {t : ℕ} (ht : 1 ≤ t)
    {Y : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hY : StronglyMeasurable[sampleFiltration ξ hIID.measurable (t - 1)] Y) :
    μ[fun ω ↦ sgrad (Y ω) (ξ t ω) | sampleFiltration ξ hIID.measurable (t - 1)] =ᵐ[μ]
      fun ω ↦ gradf (Y ω) := by
  set ℱ := sampleFiltration ξ hIID.measurable
  have hY_amb : Measurable Y := (hY.mono (ℱ.le (t - 1))).measurable
  have hm_comp : Measurable (fun ω ↦ sgrad (Y ω) (ξ t ω)) :=
    hsgrad_meas.comp (hY_amb.prodMk (hIID.measurable t ht))
  have hint : Integrable (fun ω ↦ sgrad (Y ω) (ξ t ω)) μ := by
    refine Integrable.of_bound
      (stronglyMeasurable_of_measurable_matrix hm_comp).aestronglyMeasurable hG ?_
    filter_upwards [hIID.ae_forall_norm_sgrad_le hBG ht] with ω hω
    exact hω (Y ω)
  have hfreeze := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le (t - 1)) hY.measurable (hIID.measurable t ht) (hIID.indep_sampleFiltration ht)
    (stronglyMeasurable_of_measurable_matrix hsgrad_meas) hint
  filter_upwards [hfreeze] with ω hω
  dsimp only [Function.uncurry] at hω ⊢
  rw [hω, hIID.map_eq t ht, hVar.2.1 (Y ω)]

/-- Conditional expectation of the stochastic-gradient noise $\nabla f(Y; \xi_t) - \nabla f(Y)$
given $\mathcal{F}_{t-1}$ vanishes almost surely when `Y` is $\mathcal{F}_{t-1}$-measurable. -/
theorem condExp_sgrad_sub_gradf_ae_eq_zero {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ} {σ hG : ℝ}
    {ξ : ℕ → Ω → Ξ} (hgrad_meas : Measurable gradf)
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) {t : ℕ} (ht : 1 ≤ t)
    {Y : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hY : StronglyMeasurable[sampleFiltration ξ hIID.measurable (t - 1)] Y) :
    μ[fun ω ↦ sgrad (Y ω) (ξ t ω) - gradf (Y ω) |
      sampleFiltration ξ hIID.measurable (t - 1)] =ᵐ[μ] 0 := by
  set ℱ := sampleFiltration ξ hIID.measurable
  have hY_amb : Measurable Y := (hY.mono (ℱ.le (t - 1))).measurable
  have hG_int : Integrable (fun ω ↦ sgrad (Y ω) (ξ t ω)) μ := by
    refine Integrable.of_bound
      (stronglyMeasurable_of_measurable_matrix
        (hsgrad_meas.comp (hY_amb.prodMk (hIID.measurable t ht)))).aestronglyMeasurable hG ?_
    filter_upwards [hIID.ae_forall_norm_sgrad_le hBG ht] with ω hω
    exact hω (Y ω)
  have hgradY_sm : StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ gradf (Y ω)) :=
    stronglyMeasurable_of_measurable_matrix (hgrad_meas.comp hY.measurable)
  have hgradY_int : Integrable (fun ω ↦ gradf (Y ω)) μ :=
    Integrable.of_bound (hgradY_sm.mono (ℱ.le (t - 1))).aestronglyMeasurable hG
      (Eventually.of_forall fun ω ↦
        norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG (Y ω))
  have hsub := condExp_sub hG_int hgradY_int (ℱ (t - 1))
  have hcg := condExp_of_stronglyMeasurable (ℱ.le (t - 1)) hgradY_sm hgradY_int
  have hcs := condExp_sgrad_ae_eq hsgrad_meas hVar hBG hIID ht hY
  filter_upwards [hsub, hcs] with ω hs hu
  simp only [Pi.sub_apply] at hs ⊢
  change μ[(fun ω ↦ sgrad (Y ω) (ξ t ω)) - (fun ω ↦ gradf (Y ω)) | ℱ (t - 1)] ω = 0
  rw [hs, hcg, hu, sub_self]

/-- Unconditional variance bound $\mathbb{E}[\|\nabla f(Y; \xi_t) - \nabla f(Y)\|_F^2] \le \sigma^2$
for any $\mathcal{F}_{t-1}$-measurable matrix `Y`. -/
theorem integral_norm_sgrad_sub_gradf_sq_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ} {σ hG : ℝ}
    {ξ : ℕ → Ω → Ξ} (hgrad_meas : Measurable gradf)
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) {t : ℕ} (ht : 1 ≤ t)
    {Y : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hY : StronglyMeasurable[sampleFiltration ξ hIID.measurable (t - 1)] Y) :
    ∫ ω, ‖sgrad (Y ω) (ξ t ω) - gradf (Y ω)‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  set ℱ := sampleFiltration ξ hIID.measurable
  let phi : Matrix (Fin m) (Fin n) ℝ × Ξ → ℝ := fun p ↦ ‖sgrad p.1 p.2 - gradf p.1‖ ^ 2
  have hphi_sm : StronglyMeasurable phi := by
    have hm : Measurable phi :=
      (measurable_frobenius_norm
        (measurable_matrix_sub hsgrad_meas (hgrad_meas.comp measurable_fst))).pow_const 2
    exact hm.stronglyMeasurable
  have hint : Integrable (fun ω ↦ phi (Y ω, ξ t ω)) μ := by
    have hY_amb : Measurable Y := (hY.mono (ℱ.le (t - 1))).measurable
    have hm_comp : Measurable (fun ω ↦ phi (Y ω, ξ t ω)) :=
      hphi_sm.measurable.comp (hY_amb.prodMk (hIID.measurable t ht))
    refine Integrable.of_bound hm_comp.stronglyMeasurable.aestronglyMeasurable ((2 * hG) ^ 2) ?_
    filter_upwards [hIID.ae_forall_norm_sgrad_le hBG ht] with ω hω
    dsimp only [phi]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖sgrad (Y ω) (ξ t ω) - gradf (Y ω)‖ ≤ 2 * hG := by
      have hg := hω (Y ω)
      have hgr := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG (Y ω)
      exact (norm_sub_le _ _).trans (by linarith)
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hfreeze := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (ℱ.le (t - 1)) hY.measurable (hIID.measurable t ht) (hIID.indep_sampleFiltration ht)
    hphi_sm hint
  have hcond_le : μ[fun ω ↦ phi (Y ω, ξ t ω) | ℱ (t - 1)] ≤ᵐ[μ] fun _ ↦ σ ^ 2 := by
    filter_upwards [hfreeze] with ω hω
    rw [hω, hIID.map_eq t ht]
    exact hVar.2.2 (Y ω)
  rw [← integral_condExp (ℱ.le (t - 1))]
  calc ∫ ω, μ[fun ω' ↦ phi (Y ω', ξ t ω') | ℱ (t - 1)] ω ∂μ
      ≤ ∫ _ω, σ ^ 2 ∂μ := integral_mono_ae integrable_condExp (integrable_const _) hcond_le
    _ = σ ^ 2 := by simp

/-- Martingale-difference orthogonality: if `c`, `Z`, and `Y` are $\mathcal{F}_{t-1}$-measurable
with `c` and `Z` almost surely bounded, then
$\mathbb{E}[c \langle Z, \nabla f(Y; \xi_t) - \nabla f(Y)\rangle_F] = 0$. -/
theorem integral_mul_inner_sgrad_sub_gradf_eq_zero {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ} {σ hG Bc BZ : ℝ}
    {ξ : ℕ → Ω → Ξ} (hgrad_meas : Measurable gradf)
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ)
    (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) {t : ℕ} (ht : 1 ≤ t)
    {c : Ω → ℝ} {Z Y : Ω → Matrix (Fin m) (Fin n) ℝ}
    (hc_meas : StronglyMeasurable[sampleFiltration ξ hIID.measurable (t - 1)] c)
    (hZ_meas : StronglyMeasurable[sampleFiltration ξ hIID.measurable (t - 1)] Z)
    (hY_meas : StronglyMeasurable[sampleFiltration ξ hIID.measurable (t - 1)] Y)
    (hc_bdd : ∀ᵐ ω ∂μ, |c ω| ≤ Bc) (hZ_bdd : ∀ᵐ ω ∂μ, ‖Z ω‖ ≤ BZ) :
    ∫ ω, c ω * ⟪Z ω, sgrad (Y ω) (ξ t ω) - gradf (Y ω)⟫_ℝ ∂μ = 0 := by
  set ℱ := sampleFiltration ξ hIID.measurable
  have hF_le : ℱ (t - 1) ≤ mΩ := ℱ.le (t - 1)
  let eps : Ω → Matrix (Fin m) (Fin n) ℝ := fun ω ↦ sgrad (Y ω) (ξ t ω) - gradf (Y ω)
  have heps_zero : μ[eps | ℱ (t - 1)] =ᵐ[μ] 0 :=
    condExp_sgrad_sub_gradf_ae_eq_zero hgrad_meas hsgrad_meas hVar hBG hIID ht hY_meas
  have heps_bdd : ∀ᵐ ω ∂μ, ‖eps ω‖ ≤ 2 * hG := by
    filter_upwards [hIID.ae_forall_norm_sgrad_le hBG ht] with ω hω
    have hg := hω (Y ω)
    have hgr := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG (Y ω)
    exact (norm_sub_le _ _).trans (by linarith)
  have heps_meas : StronglyMeasurable eps := by
    have hY_amb : Measurable Y := (hY_meas.mono hF_le).measurable
    exact stronglyMeasurable_of_measurable_matrix
      (measurable_matrix_sub (hsgrad_meas.comp (hY_amb.prodMk (hIID.measurable t ht)))
        (hgrad_meas.comp hY_amb))
  have heps_int : Integrable eps μ :=
    Integrable.of_bound heps_meas.aestronglyMeasurable (2 * hG) heps_bdd
  have hBc0 : 0 ≤ max 0 Bc := le_max_left 0 Bc
  have hterm_zero : ∀ (i : Fin m) (j : Fin n),
      ∫ ω, (c ω * Z ω i j) * eps ω i j ∂μ = 0 := by
    intro i j
    let proj : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply j).comp (continuous_apply i) }
    have hZij_meas : StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ c ω * Z ω i j) :=
      hc_meas.mul (proj.continuous.comp_stronglyMeasurable hZ_meas)
    have heps_ij_int : Integrable (fun ω ↦ eps ω i j) μ :=
      proj.integrable_comp heps_int
    have hprod_int : Integrable (fun ω ↦ (c ω * Z ω i j) * eps ω i j) μ := by
      refine heps_ij_int.bdd_mul (c := max 0 Bc * max 0 BZ)
        (hZij_meas.mono hF_le).aestronglyMeasurable ?_
      filter_upwards [hc_bdd, hZ_bdd] with ω hc hZ
      rw [Real.norm_eq_abs, abs_mul]
      have hZij : |Z ω i j| ≤ max 0 BZ :=
        ((Matrix.norm_apply_le_frobenius_norm (Z ω) i j).trans hZ).trans (le_max_right 0 BZ)
      exact mul_le_mul (hc.trans (le_max_right 0 Bc)) hZij (abs_nonneg _) hBc0
    have hpull := condExp_mul_of_stronglyMeasurable_left hZij_meas hprod_int heps_ij_int
    have hcomm := (proj.comp_condExp_comm heps_int (m := ℱ (t - 1))).symm
    have hcond0 : μ[fun ω ↦ (c ω * Z ω i j) * eps ω i j | ℱ (t - 1)] =ᵐ[μ] 0 := by
      filter_upwards [hpull, hcomm, heps_zero] with ω hp hcm hz
      have h1 : μ[fun ω' ↦ (c ω' * Z ω' i j) * eps ω' i j | ℱ (t - 1)] ω =
          (c ω * Z ω i j) * μ[fun ω' ↦ eps ω' i j | ℱ (t - 1)] ω := hp
      have h2 : μ[fun ω' ↦ eps ω' i j | ℱ (t - 1)] ω = (μ[eps | ℱ (t - 1)] ω) i j := hcm
      have h3 : (μ[eps | ℱ (t - 1)] ω) i j = 0 := by rw [hz]; rfl
      rw [Pi.zero_apply, h1, h2, h3, mul_zero]
    rw [← integral_condExp hF_le, integral_congr_ae hcond0]
    simp
  have hsum_eq : (fun ω ↦ c ω * ⟪Z ω, eps ω⟫_ℝ) =
      fun ω ↦ ∑ i : Fin m, ∑ j : Fin n, (c ω * Z ω i j) * eps ω i j := by
    ext ω
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm_int : ∀ (i : Fin m) (j : Fin n),
      Integrable (fun ω ↦ (c ω * Z ω i j) * eps ω i j) μ := by
    intro i j
    let proj : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
      { toFun := fun A ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply j).comp (continuous_apply i) }
    have hZij_meas : StronglyMeasurable[ℱ (t - 1)] (fun ω ↦ c ω * Z ω i j) :=
      hc_meas.mul (proj.continuous.comp_stronglyMeasurable hZ_meas)
    refine (proj.integrable_comp heps_int).bdd_mul (c := max 0 Bc * max 0 BZ)
      (hZij_meas.mono hF_le).aestronglyMeasurable ?_
    filter_upwards [hc_bdd, hZ_bdd] with ω hc hZ
    rw [Real.norm_eq_abs, abs_mul]
    have hZij : |Z ω i j| ≤ max 0 BZ :=
      ((Matrix.norm_apply_le_frobenius_norm (Z ω) i j).trans hZ).trans (le_max_right 0 BZ)
    exact mul_le_mul (hc.trans (le_max_right 0 Bc)) hZij (abs_nonneg _) hBc0
  rw [hsum_eq, integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hterm_int i j)]
  exact Finset.sum_eq_zero fun j _ ↦ hterm_zero i j

/-! ### 4. Uniform Random Iterate Output Identity -/

/-- If `R` is uniformly distributed on `Icc 1 T` and independent of `ℱ T`, and each `X t`
(`1 ≤ t ≤ T`) is `ℱ (t - 1)`-strongly measurable with `‖gradf X‖ ≤ hG`, then
$\mathbb{E}[\|\nabla f(X_R)\|_F] =
\mathbb{E}\!\left[\frac{1}{T}\sum_{t=1}^T \|\nabla f(X_t)\|_F\right]$. -/
theorem integral_norm_gradf_uniform_output_eq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {m n T : ℕ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ} {hG : ℝ}
    (hgrad_meas : Measurable gradf) (hgrad_bdd : ∀ X, ‖gradf X‖ ≤ hG)
    {X : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hX_meas : ∀ t, 1 ≤ t → t ≤ T → StronglyMeasurable[ℱ (t - 1)] (X t))
    {R : Ω → ℕ} (hR_meas : Measurable R)
    (hR_law : Measure.map R μ = Measure.uniformOfFinset (Icc 1 T))
    (hR_indep : Indep (MeasurableSpace.comap R inferInstance) (ℱ T) μ) :
    ∫ ω, ‖gradf (X (R ω) ω)‖ ∂μ =
      ∫ ω, ((T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, ‖gradf (X t ω)‖) ∂μ := by
  have hcard : (Icc 1 T).card = T := by simp [Nat.card_Icc]
  have hR_mem_ae : ∀ᵐ ω ∂μ, R ω ∈ Icc 1 T := by
    rw [ae_iff]
    have hcompl_meas : MeasurableSet ((Icc 1 T : Set ℕ)ᶜ) := MeasurableSet.of_discrete
    have hmap := Measure.map_apply (μ := μ) hR_meas hcompl_meas
    change μ {ω | R ω ∉ Icc 1 T} = 0
    have hpre : {ω | R ω ∉ Icc 1 T} = R ⁻¹' ((Icc 1 T : Set ℕ)ᶜ) := rfl
    rw [hpre, ← hmap, hR_law, Measure.uniformOfFinset_apply]
    simp
  have hae_decomp : (fun ω ↦ ‖gradf (X (R ω) ω)‖) =ᵐ[μ]
      fun ω ↦ ∑ t ∈ Icc 1 T, ({ω' | R ω' = t}).indicator (fun ω' ↦ ‖gradf (X t ω')‖) ω := by
    filter_upwards [hR_mem_ae] with ω hmem
    rw [Finset.sum_eq_single (R ω)]
    · simp
    · intro t _ hne; simp [hne.symm]
    · intro hnot; exact absurd hmem hnot
  have h_norm_sm : ∀ t, 1 ≤ t → t ≤ T →
      StronglyMeasurable[ℱ T] (fun ω ↦ ‖gradf (X t ω)‖) := fun t ht1 htT ↦
    continuous_norm.comp_stronglyMeasurable
      ((stronglyMeasurable_of_measurable_matrix
        (hgrad_meas.comp (hX_meas t ht1 htT).measurable)).mono (ℱ.mono (by omega)))
  have h_norm_int : ∀ t, 1 ≤ t → t ≤ T → Integrable (fun ω ↦ ‖gradf (X t ω)‖) μ :=
    fun t ht1 htT ↦
      Integrable.of_bound ((h_norm_sm t ht1 htT).mono (ℱ.le T)).aestronglyMeasurable hG
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact hgrad_bdd (X t ω))
  have hind_int : ∀ t ∈ Icc 1 T,
      Integrable (({ω | R ω = t}).indicator (fun ω ↦ ‖gradf (X t ω)‖)) μ := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    exact (h_norm_int t ht1 htT).indicator (hR_meas (measurableSet_singleton t))
  have hterm_eq : ∀ t ∈ Icc 1 T,
      ∫ ω, ({ω' | R ω' = t}).indicator (fun ω' ↦ ‖gradf (X t ω')‖) ω ∂μ =
        (T : ℝ)⁻¹ * ∫ ω, ‖gradf (X t ω)‖ ∂μ := by
    intro t ht
    rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
    let ind_t : Ω → ℝ := ({ω | R ω = t}).indicator (fun _ ↦ (1 : ℝ))
    have hind_rewrite : ({ω | R ω = t}).indicator (fun ω ↦ ‖gradf (X t ω)‖) =
        fun ω ↦ ind_t ω * ‖gradf (X t ω)‖ := by
      ext ω
      by_cases h : R ω = t <;> simp [ind_t, h]
    have hind_meas : Measurable[MeasurableSpace.comap R inferInstance] ind_t := by
      have hset : MeasurableSet[MeasurableSpace.comap R inferInstance] {ω | R ω = t} :=
        ⟨{t}, measurableSet_singleton t, rfl⟩
      exact measurable_const.indicator hset
    have hindep_fun : IndepFun ind_t (fun ω ↦ ‖gradf (X t ω)‖) μ := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le hR_indep (Measurable.comap_le hind_meas)
        (Measurable.comap_le (h_norm_sm t ht1 htT).measurable)
    have hind_aemeas : AEStronglyMeasurable ind_t μ :=
      (hind_meas.mono hR_meas.comap_le le_rfl).stronglyMeasurable.aestronglyMeasurable
    rw [hind_rewrite,
      IndepFun.integral_fun_mul_eq_mul_integral hindep_fun hind_aemeas
        (h_norm_int t ht1 htT).aestronglyMeasurable]
    congr 1
    have hprob : μ {ω | R ω = t} = (T : ℝ≥0∞)⁻¹ := by
      have hm : μ (R ⁻¹' {t}) = (Measure.map R μ) {t} :=
        (Measure.map_apply (μ := μ) hR_meas (measurableSet_singleton t)).symm
      change μ (R ⁻¹' {t}) = _
      rw [hm, hR_law, Measure.uniformOfFinset_apply_singleton_of_mem ht, hcard]
    have hset_meas : MeasurableSet {ω | R ω = t} := hR_meas (measurableSet_singleton t)
    dsimp only [ind_t]
    rw [integral_indicator_const (1 : ℝ) hset_meas, smul_eq_mul,
      mul_one, Measure.real, hprob, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [integral_congr_ae hae_decomp, integral_finsetSum _ hind_int]
  calc ∑ t ∈ Icc 1 T, ∫ ω, ({ω' | R ω' = t}).indicator (fun ω' ↦ ‖gradf (X t ω')‖) ω ∂μ
      = ∑ t ∈ Icc 1 T, (T : ℝ)⁻¹ * ∫ ω, ‖gradf (X t ω)‖ ∂μ := Finset.sum_congr rfl hterm_eq
    _ = (T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, ∫ ω, ‖gradf (X t ω)‖ ∂μ := (Finset.mul_sum _ _ _).symm
    _ = (T : ℝ)⁻¹ * ∫ ω, ∑ t ∈ Icc 1 T, ‖gradf (X t ω)‖ ∂μ := by
          rw [integral_finsetSum _ fun t ht ↦
            h_norm_int t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2]
    _ = ∫ ω, ((T : ℝ)⁻¹ * ∑ t ∈ Icc 1 T, ‖gradf (X t ω)‖) ∂μ := (integral_const_mul _ _).symm

end Papers.arxiv_2606_08783
