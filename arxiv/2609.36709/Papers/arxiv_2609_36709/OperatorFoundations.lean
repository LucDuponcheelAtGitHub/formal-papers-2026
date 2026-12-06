module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.ConditionExamples
public import Papers.arxiv_2609_36709.TanhPolyEmulation
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Moments.CovarianceBilin

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Operator Learning Foundations, Holomorphic Operators, and OOD Examples (`arXiv:2609.36709v2`)

Formalizes the infinite-dimensional operator learning foundations, Karhunen–Loève pushforward laws,
holomorphic operator class, Bochner norm bridges, and concrete out-of-distribution test-measure
examples from Ben Adcock, Simone Brugiapaglia, and Xuemeng Wang, *"Into the danger zone: stable
extrapolation in high-dimensional function and operator learning"* (`arXiv:2609.36709v2`, 2026):

- Infinite and finite PCA encoders (`infEncoder`, `finEncoder`), infinite decoder (`infDecoder`),
  encoder-decoder neural operator realization (`dnoRealize`), exact Hilbert-basis inversion
  identities, and Borel measurability of `infDecoder`.
- Training-measure Karhunen–Loève assumption (`OplInDistAssump`), canonical pushforward law
  `klLaw`, unconditional verification `oplInDistAssump_klLaw`, and arbitrary-growth auxiliary decay
  construction `auxDecayEigen_spec`.
- Out-of-distribution test assumption (`OplOODAssump`), $(\bm{b}, \varepsilon)$-holomorphic
  operators (`IsBEpsHoloOperator`, `HoloOpBall`), uniform in-distribution bound, and
  $L^2$/$L^\infty$ Bochner pushforward norm identities.
- Rougher test distributions with shared PCA eigenbasis (`oplOODAssump_klLaw_iff`,
  `minRougherSide`, and power-law algebraic extrapolation `exists_extrapCondMonotone_rougher_alg`).
- Arbitrarily rough bounded-norm test distributions (`oplOODAssump_of_ae_norm_le`) and the concrete
  $L^2([0, 1])$ sine basis vs. piecewise-constant random field analysis (`orthonormal_sineModeLp`,
  `norm_piecewiseConstLp_le_three`, `abs_inner_piecewiseConstLp_sineModeLp_le`).

All results are proved under standard Lean axioms.

## Source correspondence

Corresponds to `arXiv_main_renamed.tex` (`§5.1`, `§5.3`) and
`arXiv_supplement_renamed.tex` (`§A.5.2–A.5.3`) in `arXiv:2609.36709v2`.
-/

open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

public section

/-! ### 1. Infinite and Finite PCA Encoders, Decoders, and DNO Realization -/

section EncodersAndDecoders

/-- Infinite PCA encoder $\mathcal{E}_{\mathcal{X}}(u) = (\langle u, \phi_i \rangle_{\mathcal{X}} /
\sqrt{3 \lambda_i})_{i \in \mathbb{N}}$. -/
noncomputable def infEncoder {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : ℕ → X) (lam : ℕ → ℝ) (u : X) (i : ℕ) : ℝ :=
  ⟪u, φ i⟫ / Real.sqrt (3 * lam i)

theorem infEncoder_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : ℕ → X) (lam : ℕ → ℝ) :
    infEncoder φ lam = fun u i ↦ ⟪u, φ i⟫ / Real.sqrt (3 * lam i) := by rfl

@[simp]
theorem infEncoder_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : ℕ → X) (lam : ℕ → ℝ) (u : X) (i : ℕ) :
    infEncoder φ lam u i = ⟪u, φ i⟫ / Real.sqrt (3 * lam i) := by rfl

theorem continuous_infEncoder {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : ℕ → X) (lam : ℕ → ℝ) : Continuous (infEncoder φ lam) :=
  continuous_pi fun _ ↦ (continuous_id.inner continuous_const).div_const _

theorem measurable_infEncoder {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (φ : ℕ → X) (lam : ℕ → ℝ) :
    Measurable (infEncoder φ lam) :=
  (continuous_infEncoder φ lam).measurable

/-- Finite $d_{\mathcal{X}}$-dimensional PCA encoder
$\hat{\mathcal{E}}_{\mathcal{X}}(u) = (\langle u, \phi_i \rangle_{\mathcal{X}} /
\sqrt{3 \lambda_i})_{i < d_{\mathcal{X}}}$. -/
noncomputable def finEncoder {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : ℕ → X) (lam : ℕ → ℝ) (d_X : ℕ) (u : X) (i : Fin d_X) : ℝ :=
  ⟪u, φ i⟫ / Real.sqrt (3 * lam i)

theorem finEncoder_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : ℕ → X) (lam : ℕ → ℝ) (d_X : ℕ) :
    finEncoder φ lam d_X = fun u (i : Fin d_X) ↦ ⟪u, φ i⟫ / Real.sqrt (3 * lam i) := by rfl

theorem finEncoder_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : ℕ → X) (lam : ℕ → ℝ) (d_X : ℕ) (u : X) (i : Fin d_X) :
    finEncoder φ lam d_X u i = ⟪u, φ i⟫ / Real.sqrt (3 * lam i) := by rfl

@[simp]
theorem finEncoder_eq_truncCoords_infEncoder {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (φ : ℕ → X) (lam : ℕ → ℝ) (d_X : ℕ) (u : X) :
    finEncoder φ lam d_X u = truncCoords d_X (infEncoder φ lam u) := by rfl

theorem continuous_finEncoder {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : ℕ → X) (lam : ℕ → ℝ) (d_X : ℕ) : Continuous (finEncoder φ lam d_X) :=
  continuous_pi fun _ ↦ (continuous_id.inner continuous_const).div_const _

theorem measurable_finEncoder {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (φ : ℕ → X) (lam : ℕ → ℝ) (d_X : ℕ) :
    Measurable (finEncoder φ lam d_X) :=
  (continuous_finEncoder φ lam d_X).measurable

/-- Infinite PCA decoder
$\mathcal{D}_{\mathcal{X}}(\bm{x}) =
\sum_{i \in \mathbb{N}} (\sqrt{3 \lambda_i}\, x_i)\, \phi_i$. -/
noncomputable def infDecoder {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : ℕ → X) (lam : ℕ → ℝ) (x : ℕ → ℝ) : X :=
  ∑' i : ℕ, (Real.sqrt (3 * lam i) * x i) • φ i

theorem infDecoder_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : ℕ → X) (lam : ℕ → ℝ) :
    infDecoder φ lam = fun x ↦ ∑' i : ℕ, (Real.sqrt (3 * lam i) * x i) • φ i := by rfl

theorem infDecoder_apply {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (φ : ℕ → X) (lam : ℕ → ℝ) (x : ℕ → ℝ) :
    infDecoder φ lam x = ∑' i : ℕ, (Real.sqrt (3 * lam i) * x i) • φ i := by rfl

/-- Encoder-decoder deep neural operator realization
$\hat{F}(u) = (\hat{\mathcal{D}}_{\mathcal{Y}} \circ \hat{N} \circ
\hat{\mathcal{E}}_{\mathcal{X}})(u)$ with $\tanh$ activation. -/
noncomputable def dnoRealize {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d_X d_Y : ℕ} (E_hat : X → (Fin d_X → ℝ)) (D_hat : (Fin d_Y → ℝ) →L[ℝ] Y)
    (N : NeuralNetwork.ANN) (hin : N.inDim = d_X) (hout : N.outDim = d_Y) (u : X) : Y :=
  D_hat (N.realizeAt Real.tanh hin hout (E_hat u))

theorem dnoRealize_def {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d_X d_Y : ℕ} (E_hat : X → (Fin d_X → ℝ)) (D_hat : (Fin d_Y → ℝ) →L[ℝ] Y)
    (N : NeuralNetwork.ANN) (hin : N.inDim = d_X) (hout : N.outDim = d_Y) :
    dnoRealize E_hat D_hat N hin hout =
      fun u ↦ D_hat (N.realizeAt Real.tanh hin hout (E_hat u)) := by rfl

@[simp]
theorem dnoRealize_apply {X Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d_X d_Y : ℕ} (E_hat : X → (Fin d_X → ℝ)) (D_hat : (Fin d_Y → ℝ) →L[ℝ] Y)
    (N : NeuralNetwork.ANN) (hin : N.inDim = d_X) (hout : N.outDim = d_Y) (u : X) :
    dnoRealize E_hat D_hat N hin hout u = D_hat (N.realizeAt Real.tanh hin hout (E_hat u)) := by
  rfl

end EncodersAndDecoders

/-! ### 2. Hilbert-Basis Inversion Identities and Borel Measurability of `infDecoder` -/

section InversionAndMeasurability

private lemma secondCountable_of_hilbertBasis {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ℕ ℝ X) :
    SecondCountableTopology X := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have _ : TopologicalSpace.SeparableSpace X :=
    b.repr.symm.surjective.denseRange.separableSpace b.repr.symm.continuous
  exact UniformSpace.secondCountable_of_separable X

/-- Exact series reconstruction $\sum_{i \in \mathbb{N}} (\sqrt{3 \lambda_i}\,
\mathcal{E}_{\mathcal{X}}(u)_i) \phi_i = u$ for every $u \in \mathcal{X}$. -/
theorem hasSum_infDecoder_infEncoder {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (hlam : ∀ i, 0 < lam i) (u : X) :
    HasSum (fun i : ℕ ↦ (Real.sqrt (3 * lam i) * infEncoder b lam u i) • b i) u := by
  have heq : (fun i : ℕ ↦ (Real.sqrt (3 * lam i) * infEncoder b lam u i) • b i) =
      fun i : ℕ ↦ b.repr u i • b i := by
    ext i
    have hpos : 0 < Real.sqrt (3 * lam i) := Real.sqrt_pos.mpr (by linarith [hlam i])
    rw [infEncoder_apply, mul_div_cancel₀ _ hpos.ne', real_inner_comm, b.repr_apply_apply]
  rw [heq]
  exact b.hasSum_repr u

/-- Left inverse identity $\mathcal{D}_{\mathcal{X}}(\mathcal{E}_{\mathcal{X}}(u)) = u$ on all of
$\mathcal{X}$. -/
@[simp]
theorem infDecoder_infEncoder {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (hlam : ∀ i, 0 < lam i) (u : X) :
    infDecoder b lam (infEncoder b lam u) = u := by
  rw [infDecoder_apply]
  exact (hasSum_infDecoder_infEncoder b hlam u).tsum_eq

theorem infDecoder_comp_infEncoder {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (hlam : ∀ i, 0 < lam i) :
    infDecoder b lam ∘ infEncoder b lam = id :=
  funext (infDecoder_infEncoder b hlam)

private lemma memℓp_two_sqrt_three_lam {lam x : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hx : Summable (fun i : ℕ ↦ lam i * (x i) ^ 2)) :
    Memℓp (fun i : ℕ ↦ Real.sqrt (3 * lam i) * x i) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  have heq : (fun i : ℕ ↦ ‖Real.sqrt (3 * lam i) * x i‖ ^ (2 : ℝ≥0∞).toReal) =
      fun i : ℕ ↦ 3 * (lam i * (x i) ^ 2) := by
    ext i
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [mul_pow, Real.sq_sqrt (by linarith [hlam i]), mul_assoc]
  rw [heq]
  exact hx.mul_left 3

/-- Whenever $\sum_{i=0}^\infty \lambda_i x_i^2 < \infty$, the series defining `infDecoder b lam x`
converges unconditionally in $\mathcal{X}$. -/
theorem hasSum_infDecoder_of_summable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b : HilbertBasis ℕ ℝ X) {lam x : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hx : Summable (fun i : ℕ ↦ lam i * (x i) ^ 2)) :
    HasSum (fun i : ℕ ↦ (Real.sqrt (3 * lam i) * x i) • b i) (infDecoder b lam x) := by
  let c : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun i ↦ Real.sqrt (3 * lam i) * x i,
    memℓp_two_sqrt_three_lam hlam hx⟩
  have hc : HasSum (fun i : ℕ ↦ (Real.sqrt (3 * lam i) * x i) • b i) (b.repr.symm c) :=
    b.hasSum_repr_symm c
  rw [infDecoder_apply, hc.tsum_eq]
  exact hc

/-- Inner product of `infDecoder b lam x` with the $j$-th basis vector when
$\sum_i \lambda_i x_i^2 < \infty$. -/
theorem inner_infDecoder_basis_of_summable {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ℕ ℝ X) {lam x : ℕ → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hx : Summable (fun i : ℕ ↦ lam i * (x i) ^ 2)) (j : ℕ) :
    ⟪infDecoder b lam x, b j⟫ = Real.sqrt (3 * lam j) * x j := by
  let c : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun i ↦ Real.sqrt (3 * lam i) * x i,
    memℓp_two_sqrt_three_lam hlam hx⟩
  have hsum : infDecoder b lam x = b.repr.symm c := by
    rw [infDecoder_apply, (b.hasSum_repr_symm c).tsum_eq]
  rw [hsum, real_inner_comm, ← b.repr_apply_apply, b.repr.apply_symm_apply]

/-- Parseval identity for `infDecoder b lam x`:
$\|\mathcal{D}_{\mathcal{X}}(\bm{x})\|_{\mathcal{X}}^2 = \sum_{i=0}^\infty 3 \lambda_i x_i^2$. -/
theorem norm_infDecoder_sq_of_summable {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ℕ ℝ X) {lam x : ℕ → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hx : Summable (fun i : ℕ ↦ lam i * (x i) ^ 2)) :
    ‖infDecoder b lam x‖ ^ 2 = ∑' i : ℕ, 3 * lam i * (x i) ^ 2 := by
  let c : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun i ↦ Real.sqrt (3 * lam i) * x i,
    memℓp_two_sqrt_three_lam hlam hx⟩
  have hsum : infDecoder b lam x = b.repr.symm c := by
    rw [infDecoder_apply, (b.hasSum_repr_symm c).tsum_eq]
  rw [hsum, b.repr.symm.norm_map]
  have hnorm := lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c
  simp only [ENNReal.toReal_ofNat] at hnorm
  have hterm : (fun i : ℕ ↦ ‖(c : ℕ → ℝ) i‖ ^ (2 : ℝ)) = fun i : ℕ ↦ 3 * lam i * (x i) ^ 2 := by
    ext i
    change ‖Real.sqrt (3 * lam i) * x i‖ ^ (2 : ℝ) = 3 * lam i * (x i) ^ 2
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by linarith [hlam i])]
  rw [hnorm, hterm]
  have hnn : 0 ≤ ∑' i : ℕ, 3 * lam i * (x i) ^ 2 :=
    tsum_nonneg fun i ↦ mul_nonneg (by linarith [hlam i]) (sq_nonneg _)
  rw [← Real.rpow_two, ← Real.rpow_mul hnn, one_div_mul_cancel (by norm_num), Real.rpow_one]

/-- Right inverse identity $\mathcal{E}_{\mathcal{X}}(\mathcal{D}_{\mathcal{X}}(\bm{x})) = \bm{x}$
whenever $\lambda_i > 0$ and $\sum_i \lambda_i x_i^2 < \infty$. -/
theorem infEncoder_infDecoder_of_summable {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ℕ ℝ X) {lam x : ℕ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hx : Summable (fun i : ℕ ↦ lam i * (x i) ^ 2)) :
    infEncoder b lam (infDecoder b lam x) = x := by
  ext i
  have hpos : 0 < Real.sqrt (3 * lam i) := Real.sqrt_pos.mpr (by linarith [hlam i])
  rw [infEncoder_apply, inner_infDecoder_basis_of_summable b (fun j ↦ (hlam j).le) hx i,
    mul_div_cancel_left₀ _ hpos.ne']

theorem summable_lam_mul_sq_of_mem_hyperrectBox {lam ω x : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable (fun i : ℕ ↦ lam i * (ω i) ^ 2)) (hx : x ∈ hyperrectBox ω) :
    Summable (fun i : ℕ ↦ lam i * (x i) ^ 2) := by
  refine hsum.of_nonneg_of_le (fun i ↦ mul_nonneg (hlam i) (sq_nonneg _)) fun i ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (hlam i)
  have hxi : |x i| ≤ ω i := hx i
  have hω_nn : 0 ≤ ω i := (abs_nonneg _).trans hxi
  nlinarith [sq_abs (x i), abs_nonneg (x i)]

theorem summable_lam_mul_sq_of_mem_unitCube {lam x : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hsum : Summable lam) (hx : x ∈ unitCube) :
    Summable (fun i : ℕ ↦ lam i * (x i) ^ 2) := by
  refine summable_lam_mul_sq_of_mem_hyperrectBox hlam ?_ hx
  simpa using hsum

theorem infEncoder_infDecoder_of_mem_hyperrectBox {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ℕ ℝ X) {lam ω x : ℕ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hsum : Summable (fun i : ℕ ↦ lam i * (ω i) ^ 2))
    (hx : x ∈ hyperrectBox ω) :
    infEncoder b lam (infDecoder b lam x) = x :=
  infEncoder_infDecoder_of_summable b hlam
    (summable_lam_mul_sq_of_mem_hyperrectBox (fun i ↦ (hlam i).le) hsum hx)

theorem infEncoder_infDecoder_of_mem_unitCube {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ℕ ℝ X) {lam x : ℕ → ℝ}
    (hlam : ∀ i, 0 < lam i) (hsum : Summable lam) (hx : x ∈ unitCube) :
    infEncoder b lam (infDecoder b lam x) = x :=
  infEncoder_infDecoder_of_summable b hlam
    (summable_lam_mul_sq_of_mem_unitCube (fun i ↦ (hlam i).le) hsum hx)

/-- Converse of unconditional convergence: if $\sum_i (\sqrt{3 \lambda_i} x_i) \phi_i$ is summable
in $\mathcal{X}$, then $\sum_i \lambda_i x_i^2 < \infty$. -/
private lemma summable_lam_mul_sq_of_summable_decoder_term {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ℕ ℝ X) {lam x : ℕ → ℝ}
    (hlam : ∀ i, 0 ≤ lam i)
    (hs : Summable (fun i : ℕ ↦ (Real.sqrt (3 * lam i) * x i) • b i)) :
    Summable (fun i : ℕ ↦ lam i * (x i) ^ 2) := by
  obtain ⟨v, hv⟩ := hs
  have hinner : ∀ j : ℕ, ⟪v, b j⟫ = Real.sqrt (3 * lam j) * x j := fun j ↦ by
    have hmap := hv.mapL (innerSL ℝ (b j))
    simp only [innerSL_apply_apply, inner_smul_right] at hmap
    have horth : (fun i : ℕ ↦ (Real.sqrt (3 * lam i) * x i) * ⟪b j, b i⟫) =
        fun i : ℕ ↦ if i = j then Real.sqrt (3 * lam j) * x j else 0 := by
      ext i
      rw [orthonormal_iff_ite.mp b.orthonormal j i]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [horth] at hmap
    rw [real_inner_comm]
    exact ((hasSum_ite_eq j (Real.sqrt (3 * lam j) * x j)).unique hmap).symm
  have hparseval := b.summable_inner_mul_inner v v
  have heq : (fun i : ℕ ↦ ⟪v, b i⟫ * ⟪b i, v⟫) = fun i : ℕ ↦ 3 * (lam i * (x i) ^ 2) := by
    ext i
    rw [real_inner_comm v (b i), hinner i, ← sq, mul_pow,
      Real.sq_sqrt (by linarith [hlam i]), mul_assoc]
  rw [heq] at hparseval
  exact (summable_mul_left_iff (by norm_num : (3 : ℝ) ≠ 0)).mp hparseval

/-- Borel measurability of the infinite PCA decoder `infDecoder b lam` on
$\mathbb{R}^{\mathbb{N}}$. -/
theorem measurable_infDecoder {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] (b : HilbertBasis ℕ ℝ X)
    {lam : ℕ → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    Measurable (infDecoder b lam) := by
  let S : Set (ℕ → ℝ) := {x | Summable (fun i : ℕ ↦ lam i * (x i) ^ 2)}
  have hS_eq : S = ⋃ M : ℕ, ⋂ N : ℕ,
      {x : ℕ → ℝ | ∑ i ∈ Finset.range N, lam i * (x i) ^ 2 ≤ (M : ℝ)} := by
    ext x
    simp only [S, mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hx
      obtain ⟨M, hM⟩ := exists_nat_ge (∑' i : ℕ, lam i * (x i) ^ 2)
      exact ⟨M, fun N ↦ (hx.sum_le_tsum (Finset.range N)
        fun i _ ↦ mul_nonneg (hlam i) (sq_nonneg _)).trans hM⟩
    · rintro ⟨M, hM⟩
      exact summable_of_sum_range_le (fun i ↦ mul_nonneg (hlam i) (sq_nonneg _)) hM
  have hS_meas : MeasurableSet S := by
    rw [hS_eq]
    refine MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun N ↦ ?_
    have hcont : Continuous (fun x : ℕ → ℝ ↦ ∑ i ∈ Finset.range N, lam i * (x i) ^ 2) := by
      fun_prop
    exact measurableSet_Iic.preimage hcont.measurable
  let g : ℕ → (ℕ → ℝ) → X := fun N ↦
    S.indicator (fun x ↦ ∑ i ∈ Finset.range N, (Real.sqrt (3 * lam i) * x i) • b i)
  have hg_meas : ∀ N : ℕ, Measurable (g N) := fun N ↦ by
    refine Measurable.indicator ?_ hS_meas
    have hcont : Continuous
        (fun x : ℕ → ℝ ↦ ∑ i ∈ Finset.range N, (Real.sqrt (3 * lam i) * x i) • b i) := by
      fun_prop
    exact hcont.measurable
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases hxS : x ∈ S
  · simp only [g, Set.indicator_of_mem hxS]
    exact (hasSum_infDecoder_of_summable b hlam hxS).tendsto_sum_nat
  · simp only [g, Set.indicator_of_notMem hxS]
    have hnot : ¬ Summable (fun i : ℕ ↦ (Real.sqrt (3 * lam i) * x i) • b i) := fun hs ↦
      hxS (summable_lam_mul_sq_of_summable_decoder_term b hlam hs)
    rw [infDecoder_apply, tsum_eq_zero_of_not_summable hnot]
    exact tendsto_const_nhds

end InversionAndMeasurability

/-! ### 3. In-Distribution Karhunen–Loève Law and Assumption (`OplInDistAssump`) -/

section InDistKarhunenLoeve

/-- Training-distribution PCA assumption on $\nu$: $\nu$ is a centered Borel probability measure on
$\mathcal{X}$ with finite second moment, positive summable nonincreasing covariance eigenvalues
$(\lambda_i)_{i \in \mathbb{N}}$ with orthonormal eigenbasis $b$, and i.i.d. $\mathcal{U}([-1, 1])$
normalized projections $\mathcal{E}_{\mathcal{X}} \sharp \nu = \varrho$. -/
structure OplInDistAssump {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) (b : HilbertBasis ℕ ℝ X) (lam : ℕ → ℝ) : Prop where
  isProbability : IsProbabilityMeasure ν
  memLp_two : MemLp id 2 ν
  mean_zero : ∫ u : X, u ∂ν = 0
  lam_antitone : Antitone lam
  lam_pos : ∀ i : ℕ, 0 < lam i
  lam_summable : Summable lam
  cov_eigen : ∀ i : ℕ, ProbabilityTheory.covarianceOperator ν (b i) = lam i • b i
  map_infEncoder : Measure.map (infEncoder b lam) ν = uniformProdMeasure

theorem oplInDistAssump_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ} :
    OplInDistAssump ν b lam ↔
      IsProbabilityMeasure ν ∧ MemLp id 2 ν ∧ (∫ u : X, u ∂ν = 0) ∧ Antitone lam ∧
        (∀ i : ℕ, 0 < lam i) ∧ Summable lam ∧
        (∀ i : ℕ, ProbabilityTheory.covarianceOperator ν (b i) = lam i • b i) ∧
        Measure.map (infEncoder b lam) ν = uniformProdMeasure :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Canonical Karhunen–Loève training law $\nu = \mathcal{D}_{\mathcal{X}} \sharp \varrho$ of
$X = \sum_{i=0}^\infty (\sqrt{3 \lambda_i}\, \xi_i) \phi_i$ with $\bm{\xi} \sim \varrho$. -/
noncomputable def klLaw {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] (φ : ℕ → X) (lam : ℕ → ℝ) : Measure X :=
  Measure.map (infDecoder φ lam) uniformProdMeasure

theorem klLaw_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] (φ : ℕ → X) (lam : ℕ → ℝ) :
    klLaw φ lam = Measure.map (infDecoder φ lam) uniformProdMeasure := by rfl

/-- Every probability measure satisfying `OplInDistAssump ν b lam` coincides with `klLaw b lam`. -/
theorem eq_klLaw_of_oplInDistAssump {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {b : HilbertBasis ℕ ℝ X} {lam : ℕ → ℝ} (h : OplInDistAssump ν b lam) :
    ν = klLaw b lam := by
  rw [klLaw_def, ← h.map_infEncoder,
    Measure.map_map (measurable_infDecoder b fun i ↦ (h.lam_pos i).le)
      (measurable_infEncoder b lam),
    infDecoder_comp_infEncoder b h.lam_pos, Measure.map_id]

private lemma tensorLegPoly_single_one (i : ℕ) (x : ℕ → ℝ) :
    tensorLegPoly (Finsupp.single i 1) x = Real.sqrt 3 * x i := by
  rw [tensorLegPoly_eq_prod_of_subset _ Finsupp.support_single_subset, Finset.prod_singleton,
    Finsupp.single_eq_same, univLegPoly_one]

private lemma integrable_coord_mul_uniformProdMeasure (i j : ℕ) :
    Integrable (fun x : ℕ → ℝ ↦ x i * x j) uniformProdMeasure :=
  Integrable.of_bound ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable 1
    (ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [hx i, hx j, abs_nonneg (x i), abs_nonneg (x j)])

private lemma integral_coord_uniformProdMeasure (i : ℕ) :
    ∫ x : ℕ → ℝ, x i ∂uniformProdMeasure = 0 := by
  have horth := integral_tensorLegPoly_mul 0 (Finsupp.single i 1)
  have hne : (0 : ℕ →₀ ℕ) ≠ Finsupp.single i 1 := fun h ↦ by
    have := DFunLike.congr_fun h i
    simp at this
  simp only [hne, ↓reduceIte, tensorLegPoly_zero, one_mul, tensorLegPoly_single_one] at horth
  rw [integral_const_mul] at horth
  exact (mul_eq_zero.mp horth).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))

private lemma integral_coord_mul_uniformProdMeasure (i j : ℕ) :
    ∫ x : ℕ → ℝ, x i * x j ∂uniformProdMeasure = if i = j then (1 / 3 : ℝ) else 0 := by
  have horth := integral_tensorLegPoly_mul (Finsupp.single i 1) (Finsupp.single j 1)
  have hfun : (fun x : ℕ → ℝ ↦
      tensorLegPoly (Finsupp.single i 1) x * tensorLegPoly (Finsupp.single j 1) x) =
      fun x ↦ 3 * (x i * x j) := by
    ext x
    rw [tensorLegPoly_single_one, tensorLegPoly_single_one]
    calc (Real.sqrt 3 * x i) * (Real.sqrt 3 * x j)
      _ = (Real.sqrt 3 * Real.sqrt 3) * (x i * x j) := by ring
      _ = 3 * (x i * x j) := by rw [Real.mul_self_sqrt (by norm_num)]
  rw [hfun, integral_const_mul] at horth
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte] at horth ⊢
    linarith
  · have hne : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := fun h ↦ by
      have := DFunLike.congr_fun h i
      simp [Finsupp.single_eq_of_ne hij] at this
    simp only [hij, hne, ↓reduceIte] at horth ⊢
    linarith

/-- **Unconditional Verification of the Training Karhunen–Loève Assumption**: for any real Hilbert
space $\mathcal{X}$ with Hilbert basis $b$ and any positive, nonincreasing, summable sequence
$(\lambda_i)_{i \in \mathbb{N}}$, the pushforward law `klLaw b lam` satisfies `OplInDistAssump`. -/
theorem oplInDistAssump_klLaw {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (hant : Antitone lam)
    (hpos : ∀ i : ℕ, 0 < lam i) (hsum : Summable lam) :
    OplInDistAssump (klLaw b lam) b lam := by
  have _ : SecondCountableTopology X := secondCountable_of_hilbertBasis b
  have hlam_nn : ∀ i : ℕ, 0 ≤ lam i := fun i ↦ (hpos i).le
  have hmeas_dec : Measurable (infDecoder b lam) := measurable_infDecoder b hlam_nn
  have hmeas_enc : Measurable (infEncoder b lam) := measurable_infEncoder b lam
  have hprob : IsProbabilityMeasure (klLaw b lam) := by
    refine ⟨?_⟩
    rw [klLaw_def, Measure.map_apply hmeas_dec MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hmem_dec : MemLp (infDecoder b lam) 2 uniformProdMeasure := by
    refine MemLp.of_bound hmeas_dec.aestronglyMeasurable
      (Real.sqrt (3 * ∑' i : ℕ, lam i)) (ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦ ?_)
    have hx_sum := summable_lam_mul_sq_of_mem_unitCube hlam_nn hsum hx
    have hsq : ‖infDecoder b lam x‖ ^ 2 ≤ 3 * ∑' i : ℕ, lam i := by
      rw [norm_infDecoder_sq_of_summable b hlam_nn hx_sum, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i ↦ ?_) (hx_sum.mul_left 3 |>.congr fun i ↦ by ring)
        (hsum.mul_left 3)
      have hxi : (x i) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (hx i)]
      nlinarith [hlam_nn i]
    exact Real.le_sqrt_of_sq_le hsq
  have hmem2 : MemLp (id : X → X) 2 (klLaw b lam) := by
    rw [klLaw_def]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hmeas_dec.aemeasurable).mpr hmem_dec
  have hint_id : Integrable (id : X → X) (klLaw b lam) :=
    memLp_one_iff_integrable.mp (hmem2.mono_exponent one_le_two)
  have hmean : ∫ u : X, u ∂(klLaw b lam) = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext j
    simp only [lp.coeFn_zero, Pi.zero_apply]
    rw [b.repr_apply_apply]
    change (innerSL ℝ (b j)) (∫ u : X, id u ∂(klLaw b lam)) = 0
    rw [← ContinuousLinearMap.integral_comp_comm (innerSL ℝ (b j)) hint_id]
    simp only [innerSL_apply_apply, id_eq, klLaw_def]
    rw [integral_map (f := fun u : X ↦ ⟪b j, u⟫) hmeas_dec.aemeasurable
      ((continuous_const.inner continuous_id).measurable.aestronglyMeasurable)]
    have hae : (fun x : ℕ → ℝ ↦ ⟪b j, infDecoder b lam x⟫) =ᵐ[uniformProdMeasure]
        fun x : ℕ → ℝ ↦ Real.sqrt (3 * lam j) * x j :=
      ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦ by
        dsimp only
        rw [real_inner_comm (infDecoder b lam x) (b j),
          inner_infDecoder_basis_of_summable b hlam_nn
            (summable_lam_mul_sq_of_mem_unitCube hlam_nn hsum hx) j]
    rw [integral_congr_ae hae, integral_const_mul, integral_coord_uniformProdMeasure j, mul_zero]
  have hcov : ∀ i : ℕ, ProbabilityTheory.covarianceOperator (klLaw b lam) (b i) = lam i • b i := by
    intro i
    apply b.repr.injective
    ext j
    rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm,
      ProbabilityTheory.covarianceOperator_inner hmem2 (b i) (b j), klLaw_def,
      integral_map (f := fun z : X ↦ ⟪b i, z⟫ * ⟪b j, z⟫) hmeas_dec.aemeasurable
        (((continuous_const.inner continuous_id).mul
          (continuous_const.inner continuous_id)).measurable.aestronglyMeasurable)]
    have hae : (fun x : ℕ → ℝ ↦ ⟪b i, infDecoder b lam x⟫ * ⟪b j, infDecoder b lam x⟫)
        =ᵐ[uniformProdMeasure]
        fun x : ℕ → ℝ ↦ (Real.sqrt (3 * lam i) * Real.sqrt (3 * lam j)) * (x i * x j) :=
      ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦ by
        dsimp only
        have hx_sum := summable_lam_mul_sq_of_mem_unitCube hlam_nn hsum hx
        rw [real_inner_comm (infDecoder b lam x) (b i),
          real_inner_comm (infDecoder b lam x) (b j),
          inner_infDecoder_basis_of_summable b hlam_nn hx_sum i,
          inner_infDecoder_basis_of_summable b hlam_nn hx_sum j]
        ring
    rw [integral_congr_ae hae, integral_const_mul, integral_coord_mul_uniformProdMeasure i j,
      inner_smul_right, orthonormal_iff_ite.mp b.orthonormal j i]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Real.mul_self_sqrt (by linarith [hlam_nn i])]
      ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  have hmap_enc : Measure.map (infEncoder b lam) (klLaw b lam) = uniformProdMeasure := by
    rw [klLaw_def, Measure.map_map hmeas_enc hmeas_dec]
    have hae : (infEncoder b lam ∘ infDecoder b lam) =ᵐ[uniformProdMeasure] id :=
      ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦
        infEncoder_infDecoder_of_mem_unitCube b hpos hsum hx
    rw [Measure.map_congr hae, Measure.map_id]
  exact ⟨hprob, hmem2, hmean, hant, hpos, hsum, hcov, hmap_enc⟩

/-- Exact trace formula for the second moment of `klLaw b lam`:
$\int_{\mathcal{X}} \|u\|_{\mathcal{X}}^2\, d\nu(u) = \sum_{i=0}^\infty \lambda_i$. -/
theorem integral_norm_sq_klLaw {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    (b : HilbertBasis ℕ ℝ X) {lam : ℕ → ℝ} (hpos : ∀ i : ℕ, 0 < lam i) (hsum : Summable lam) :
    ∫ u : X, ‖u‖ ^ 2 ∂(klLaw b lam) = ∑' i : ℕ, lam i := by
  have hlam_nn : ∀ i : ℕ, 0 ≤ lam i := fun i ↦ (hpos i).le
  have hmeas_dec : Measurable (infDecoder b lam) := measurable_infDecoder b hlam_nn
  rw [klLaw_def, integral_map (f := fun u : X ↦ ‖u‖ ^ 2) hmeas_dec.aemeasurable
    ((continuous_norm.pow 2).measurable.aestronglyMeasurable)]
  have hae : (fun x : ℕ → ℝ ↦ ‖infDecoder b lam x‖ ^ 2) =ᵐ[uniformProdMeasure]
      fun x : ℕ → ℝ ↦ ∑' i : ℕ, 3 * lam i * (x i) ^ 2 :=
    ae_mem_unitCube_uniformProdMeasure.mono fun x hx ↦
      norm_infDecoder_sq_of_summable b hlam_nn
        (summable_lam_mul_sq_of_mem_unitCube hlam_nn hsum hx)
  rw [integral_congr_ae hae]
  have hint_term : ∀ i : ℕ,
      Integrable (fun x : ℕ → ℝ ↦ 3 * lam i * (x i) ^ 2) uniformProdMeasure := fun i ↦ by
    have heq : (fun x : ℕ → ℝ ↦ 3 * lam i * (x i) ^ 2) =
        fun x : ℕ → ℝ ↦ (3 * lam i) * (x i * x i) := by ext x; ring
    rw [heq]
    exact (integrable_coord_mul_uniformProdMeasure i i).const_mul (3 * lam i)
  have hfin_tsum : (∑' i : ℕ, ∫⁻ a : ℕ → ℝ, ‖3 * lam i * (a i) ^ 2‖ₑ ∂uniformProdMeasure) ≠ ⊤ := by
    have hle_i : ∀ i : ℕ, ∫⁻ a : ℕ → ℝ, ‖3 * lam i * (a i) ^ 2‖ₑ ∂uniformProdMeasure ≤
        ENNReal.ofReal (3 * lam i) := fun i ↦ by
      have hae_i : ∀ᵐ a ∂uniformProdMeasure, ‖3 * lam i * (a i) ^ 2‖ₑ ≤
          ENNReal.ofReal (3 * lam i) :=
        ae_mem_unitCube_uniformProdMeasure.mono fun a ha ↦ by
          rw [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg (by linarith [hlam_nn i]) (sq_nonneg _))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hai : (a i) ^ 2 ≤ 1 := by nlinarith [abs_le.mp (ha i)]
          nlinarith [hlam_nn i]
      calc ∫⁻ a : ℕ → ℝ, ‖3 * lam i * (a i) ^ 2‖ₑ ∂uniformProdMeasure
        _ ≤ ∫⁻ _ : ℕ → ℝ, ENNReal.ofReal (3 * lam i) ∂uniformProdMeasure := lintegral_mono_ae hae_i
        _ = ENNReal.ofReal (3 * lam i) := by simp
    refine ne_top_of_le_ne_top ?_
      (Summable.tsum_le_tsum hle_i CompleteLattice.summable CompleteLattice.summable)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by linarith [hlam_nn i]) (hsum.mul_left 3)]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum (fun i ↦ (hint_term i).aestronglyMeasurable) hfin_tsum]
  have hterm_int : ∀ i : ℕ, ∫ x : ℕ → ℝ, 3 * lam i * (x i) ^ 2 ∂uniformProdMeasure = lam i := by
    intro i
    have heq : (fun x : ℕ → ℝ ↦ 3 * lam i * (x i) ^ 2) =
        fun x : ℕ → ℝ ↦ (3 * lam i) * (x i * x i) := by ext x; ring
    rw [heq, integral_const_mul, integral_coord_mul_uniformProdMeasure i i]
    simp; ring
  simp_rw [hterm_int]

/-- Auxiliary fast-decaying eigenvalue sequence adapted to an arbitrary sequence $\bm{\omega}$
so that $\sum_i \lambda_i \omega_i^2 < \infty$ holds alongside `OplInDistAssump`. -/
noncomputable def auxDecayEigen (ω : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((1 / 2 : ℝ) ^ (i + 1)) / (1 + ∑ j ∈ Finset.range (i + 1), (ω j) ^ 2)

theorem auxDecayEigen_def (ω : ℕ → ℝ) (i : ℕ) :
    auxDecayEigen ω i =
      ((1 / 2 : ℝ) ^ (i + 1)) / (1 + ∑ j ∈ Finset.range (i + 1), (ω j) ^ 2) := by
  rfl

/-- For every sequence $\bm{\omega}$, `auxDecayEigen ω` is positive, antitone, summable, and
satisfies $\sum_{i=0}^\infty \lambda_i \omega_i^2 < \infty$. -/
theorem auxDecayEigen_spec (ω : ℕ → ℝ) :
    Antitone (auxDecayEigen ω) ∧ (∀ i : ℕ, 0 < auxDecayEigen ω i) ∧
      Summable (auxDecayEigen ω) ∧ Summable (fun i : ℕ ↦ auxDecayEigen ω i * (ω i) ^ 2) := by
  let D : ℕ → ℝ := fun i ↦ 1 + ∑ j ∈ Finset.range (i + 1), (ω j) ^ 2
  have hD_ge1 : ∀ i : ℕ, 1 ≤ D i := fun i ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hD_pos : ∀ i : ℕ, 0 < D i := fun i ↦ zero_lt_one.trans_le (hD_ge1 i)
  have hD_mono : Monotone D := fun i j hij ↦
    add_le_add_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ ↦ sq_nonneg _) 1
  have hant : Antitone (auxDecayEigen ω) := fun i j hij ↦ by
    rw [auxDecayEigen_def, auxDecayEigen_def]
    change ((1 / 2 : ℝ) ^ (j + 1)) / D j ≤ ((1 / 2 : ℝ) ^ (i + 1)) / D i
    have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (i + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact div_le_div₀ (by positivity) hpow (hD_pos i) (hD_mono hij)
  have hpos : ∀ i : ℕ, 0 < auxDecayEigen ω i := fun i ↦ by
    rw [auxDecayEigen_def]
    exact div_pos (by positivity) (hD_pos i)
  have hgeom : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) := by
    simpa [pow_succ] using
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right
        (1 / 2 : ℝ)
  have hsum : Summable (auxDecayEigen ω) :=
    hgeom.of_nonneg_of_le (fun i ↦ (hpos i).le) fun i ↦ by
      rw [auxDecayEigen_def]
      exact div_le_self (by positivity) (hD_ge1 i)
  have hsum_sq : Summable (fun i : ℕ ↦ auxDecayEigen ω i * (ω i) ^ 2) :=
    hgeom.of_nonneg_of_le (fun i ↦ mul_nonneg (hpos i).le (sq_nonneg _)) fun i ↦ by
      rw [auxDecayEigen_def, div_mul_eq_mul_div]
      have hle : (ω i) ^ 2 ≤ D i :=
        le_add_of_nonneg_of_le zero_le_one
          (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega)))
      exact (div_le_iff₀ (hD_pos i)).mpr (mul_le_mul_of_nonneg_left hle (by positivity))
  exact ⟨hant, hpos, hsum, hsum_sq⟩

end InDistKarhunenLoeve

/-! ### 4. Out-of-Distribution Assumption, Holomorphic Operators, and Bochner Bridges -/

section OODAndHoloOperators

private lemma hyperrectBox_eq_univ_pi' (ω : ℕ → ℝ) :
    hyperrectBox ω = Set.univ.pi (fun i : ℕ ↦ Set.Icc (-ω i) (ω i)) := by
  ext x; simp only [mem_hyperrectBox_iff, Set.mem_univ_pi, Set.mem_Icc, abs_le]

private lemma isCompact_hyperrectBox' (ω : ℕ → ℝ) : IsCompact (hyperrectBox ω) := by
  rw [hyperrectBox_eq_univ_pi']; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma measurableSet_hyperrectBox' (ω : ℕ → ℝ) : MeasurableSet (hyperrectBox ω) := by
  rw [hyperrectBox_eq_univ_pi']; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Out-of-distribution test-measure assumption on $\mu$: $\bm{\omega} \ge \bm{1}$ and
$\mathcal{E}_{\mathcal{X}}(u) \in D_{\bm{\omega}}$ for $\mu$-almost every $u \in \mathcal{X}$. -/
def OplOODAssump {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [MeasurableSpace X]
    (μ : Measure X) (φ : ℕ → X) (lam ω : ℕ → ℝ) : Prop :=
  (∀ i : ℕ, 1 ≤ ω i) ∧ ∀ᵐ u ∂μ, infEncoder φ lam u ∈ hyperrectBox ω

theorem oplOODAssump_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] (μ : Measure X) (φ : ℕ → X) (lam ω : ℕ → ℝ) :
    OplOODAssump μ φ lam ω =
      ((∀ i : ℕ, 1 ≤ ω i) ∧ ∀ᵐ u ∂μ, infEncoder φ lam u ∈ hyperrectBox ω) := by rfl

@[simp]
theorem oplOODAssump_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] {μ : Measure X} {φ : ℕ → X} {lam ω : ℕ → ℝ} :
    OplOODAssump μ φ lam ω ↔
      (∀ i : ℕ, 1 ≤ ω i) ∧ ∀ᵐ u ∂μ, infEncoder φ lam u ∈ hyperrectBox ω := by rfl

/-- Pushforward characterization of `OplOODAssump`: the law $\mathcal{E}_{\mathcal{X}} \sharp \mu$
concentrates on $D_{\bm{\omega}}$. -/
theorem oplOODAssump_iff_ae_map {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {φ : ℕ → X} {lam ω : ℕ → ℝ} :
    OplOODAssump μ φ lam ω ↔
      (∀ i : ℕ, 1 ≤ ω i) ∧
        ∀ᵐ x ∂(Measure.map (infEncoder φ lam) μ), x ∈ hyperrectBox ω := by
  rw [oplOODAssump_iff, ae_map_iff (p := (· ∈ hyperrectBox ω))
    (measurable_infEncoder φ lam).aemeasurable (measurableSet_hyperrectBox' ω)]

/-- Pushforward recovery $\mathcal{E}_{\mathcal{X}} \sharp (\mathcal{D}_{\mathcal{X}} \sharp \mu_0)
= \mu_0$ for any measure $\mu_0$ on $\mathbb{R}^{\mathbb{N}}$ supported a.e. in $D_{\bm{\omega}}$
whenever $\sum_i \lambda_i \omega_i^2 < \infty$. -/
theorem map_infEncoder_map_infDecoder_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    (b : HilbertBasis ℕ ℝ X) {lam ω : ℕ → ℝ} (hlam : ∀ i, 0 < lam i)
    (hsum : Summable (fun i : ℕ ↦ lam i * (ω i) ^ 2)) {μ₀ : Measure (ℕ → ℝ)}
    (hμ₀ : ∀ᵐ x ∂μ₀, x ∈ hyperrectBox ω) :
    Measure.map (infEncoder b lam) (Measure.map (infDecoder b lam) μ₀) = μ₀ := by
  rw [Measure.map_map (measurable_infEncoder b lam)
    (measurable_infDecoder b fun i ↦ (hlam i).le)]
  have hae : (infEncoder b lam ∘ infDecoder b lam) =ᵐ[μ₀] id :=
    hμ₀.mono fun x hx ↦ infEncoder_infDecoder_of_mem_hyperrectBox b hlam hsum hx
  rw [Measure.map_congr hae, Measure.map_id]

/-- Pushing any coordinate measure $\mu_0$ supported a.e. in $D_{\bm{\omega}}$ forward under
`infDecoder b lam` satisfies `OplOODAssump` whenever $\sum_i \lambda_i \omega_i^2 < \infty$. -/
theorem oplOODAssump_map_infDecoder {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    (b : HilbertBasis ℕ ℝ X) {lam ω : ℕ → ℝ} (hlam : ∀ i, 0 < lam i) (hω : ∀ i, 1 ≤ ω i)
    (hsum : Summable (fun i : ℕ ↦ lam i * (ω i) ^ 2)) {μ₀ : Measure (ℕ → ℝ)}
    (hμ₀ : ∀ᵐ x ∂μ₀, x ∈ hyperrectBox ω) :
    OplOODAssump (Measure.map (infDecoder b lam) μ₀) b lam ω := by
  rw [oplOODAssump_iff_ae_map, map_infEncoder_map_infDecoder_eq b hlam hsum hμ₀]
  exact ⟨hω, hμ₀⟩

/-- Predicate that $F : \mathcal{X} \to \mathcal{Y}$ is a $(\bm{b}, \varepsilon)$-holomorphic
operator with respect to PCA features $(\phi_i, \lambda_i)$: $F = f \circ \mathcal{E}_{\mathcal{X}}$
for some $f \in \mathcal{H}(\bm{b}, \varepsilon; \mathcal{Y})$. -/
def IsBEpsHoloOperator {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b_seq : ℕ → ℝ) (ε : ℝ) (φ : ℕ → X) (lam : ℕ → ℝ) (F : X → Y) : Prop :=
  ∃ f ∈ UnitHoloBall b_seq ε Y, ∀ u : X, F u = f (infEncoder φ lam u)

theorem isBEpsHoloOperator_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b_seq : ℕ → ℝ) (ε : ℝ) (φ : ℕ → X) (lam : ℕ → ℝ) (F : X → Y) :
    IsBEpsHoloOperator b_seq ε φ lam F =
      (∃ f ∈ UnitHoloBall b_seq ε Y, ∀ u : X, F u = f (infEncoder φ lam u)) := by rfl

@[simp]
theorem isBEpsHoloOperator_iff {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b_seq : ℕ → ℝ} {ε : ℝ} {φ : ℕ → X} {lam : ℕ → ℝ} {F : X → Y} :
    IsBEpsHoloOperator b_seq ε φ lam F ↔
      ∃ f ∈ UnitHoloBall b_seq ε Y, ∀ u : X, F u = f (infEncoder φ lam u) := by rfl

/-- The class $\mathcal{H}(\bm{b}, \varepsilon; \mathcal{X}, \mathcal{Y})$ of
$(\bm{b}, \varepsilon)$-holomorphic operators from $\mathcal{X}$ to $\mathcal{Y}$. -/
def HoloOpBall {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b_seq : ℕ → ℝ) (ε : ℝ) (φ : ℕ → X) (lam : ℕ → ℝ)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Set (X → Y) :=
  {F | IsBEpsHoloOperator b_seq ε φ lam F}

theorem holoOpBall_def {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (b_seq : ℕ → ℝ) (ε : ℝ) (φ : ℕ → X) (lam : ℕ → ℝ)
    (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    HoloOpBall b_seq ε φ lam Y = {F | IsBEpsHoloOperator b_seq ε φ lam F} := by rfl

@[simp]
theorem mem_holoOpBall_iff {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b_seq : ℕ → ℝ} {ε : ℝ} {φ : ℕ → X} {lam : ℕ → ℝ} {F : X → Y} :
    F ∈ HoloOpBall b_seq ε φ lam Y ↔
      ∃ f ∈ UnitHoloBall b_seq ε Y, ∀ u : X, F u = f (infEncoder φ lam u) := by rfl

theorem comp_infEncoder_mem_holoOpBall {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b_seq : ℕ → ℝ} {ε : ℝ} (φ : ℕ → X) (lam : ℕ → ℝ)
    {f : (ℕ → ℝ) → Y} (hf : f ∈ UnitHoloBall b_seq ε Y) :
    (f ∘ infEncoder φ lam) ∈ HoloOpBall b_seq ε φ lam Y :=
  mem_holoOpBall_iff.mpr ⟨f, hf, fun _ ↦ rfl⟩

/-- Coordinate recovery $F(\mathcal{D}_{\mathcal{X}}(\bm{x})) = f(\bm{x})$ whenever
$F = f \circ \mathcal{E}_{\mathcal{X}}$ and $\sum_i \lambda_i x_i^2 < \infty$. -/
theorem holoOp_comp_infDecoder_eq_of_summable {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ℕ ℝ X)
    {lam x : ℕ → ℝ} (hlam : ∀ i, 0 < lam i) (hx : Summable (fun i : ℕ ↦ lam i * (x i) ^ 2))
    {F : X → Y} {f : (ℕ → ℝ) → Y} (hF : ∀ u : X, F u = f (infEncoder b lam u)) :
    F (infDecoder b lam x) = f x := by
  rw [hF, infEncoder_infDecoder_of_summable b hlam hx]

theorem holoOp_comp_infDecoder_eq_of_mem_unitCube {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (b : HilbertBasis ℕ ℝ X)
    {lam x : ℕ → ℝ} (hlam : ∀ i, 0 < lam i) (hsum : Summable lam) (hx : x ∈ unitCube)
    {F : X → Y} {f : (ℕ → ℝ) → Y} (hF : ∀ u : X, F u = f (infEncoder b lam u)) :
    F (infDecoder b lam x) = f x :=
  holoOp_comp_infDecoder_eq_of_summable b hlam
    (summable_lam_mul_sq_of_mem_unitCube (fun i ↦ (hlam i).le) hsum hx) hF

/-- Pointwise bound $\|F(u)\|_{\mathcal{Y}} \le 1$ whenever $F \in
\mathcal{H}(\bm{b}, \varepsilon; \mathcal{X}, \mathcal{Y})$ ($\varepsilon \ge 0$) and
$\mathcal{E}_{\mathcal{X}}(u) \in [-1, 1]^{\mathbb{N}}$. -/
theorem norm_holoOp_le_one_of_infEncoder_mem_unitCube {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b_seq : ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) {φ : ℕ → X} {lam : ℕ → ℝ}
    {F : X → Y} (hF : F ∈ HoloOpBall b_seq ε φ lam Y) {u : X}
    (hu : infEncoder φ lam u ∈ unitCube) :
    ‖F u‖ ≤ 1 := by
  obtain ⟨f, hf, hEq⟩ := mem_holoOpBall_iff.mp hF
  have hadm : IsAdmissibleRho b_seq ε (fun _ ↦ 1) := by
    have h0 : (fun i : ℕ ↦ ((1 + (1 : ℝ)⁻¹) / 2 - 1) * b_seq i) = fun _ ↦ 0 := by
      ext i; norm_num
    rw [isAdmissibleRho_iff, h0]
    exact ⟨fun _ ↦ le_rfl, summable_zero, tsum_zero.trans_le hε⟩
  rw [hEq u]
  exact norm_le_one_of_mem_UnitHoloBall hf
    (mem_holoDomain_iff.mpr ⟨fun _ ↦ 1, hadm, unitCube_subset_bernsteinPolyEllipse _ hu⟩)

/-- Almost-everywhere bound $\|F(u)\|_{\mathcal{Y}} \le 1$ under `OplInDistAssump` and hence
$\|F\|_{L^\infty_\nu(\mathcal{X}; \mathcal{Y})} \le 1$. -/
theorem ae_norm_holoOp_le_one {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ν : Measure X} {b : HilbertBasis ℕ ℝ X} {lam b_seq : ℕ → ℝ} {ε : ℝ}
    (hν : OplInDistAssump ν b lam) (hε : 0 ≤ ε)
    {F : X → Y} (hF : F ∈ HoloOpBall b_seq ε b lam Y) :
    ∀ᵐ u ∂ν, ‖F u‖ ≤ 1 := by
  have hcube : MeasurableSet unitCube := by
    rw [unitCube_def]; exact measurableSet_hyperrectBox' _
  have hae_enc : ∀ᵐ u ∂ν, infEncoder b lam u ∈ unitCube := by
    rw [← ae_map_iff (p := (· ∈ unitCube)) (measurable_infEncoder b lam).aemeasurable hcube,
      hν.map_infEncoder]
    exact ae_mem_unitCube_uniformProdMeasure
  exact hae_enc.mono fun u hu ↦ norm_holoOp_le_one_of_infEncoder_mem_unitCube hε hF hu

theorem bochnerNorm_top_le_one_of_mem_holoOpBall {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ν : Measure X} {b : HilbertBasis ℕ ℝ X} {lam b_seq : ℕ → ℝ} {ε : ℝ}
    (hν : OplInDistAssump ν b lam) (hε : 0 ≤ ε)
    {F : X → Y} (hF : F ∈ HoloOpBall b_seq ε b lam Y) :
    bochnerNorm ν ⊤ F ≤ 1 :=
  bochnerNorm_top_le_of_ae_bound zero_le_one (ae_norm_holoOp_le_one hν hε hF)

/-- General Bochner norm pushforward identity for `Measure.map`. -/
theorem bochnerNorm_map_eq {Ω₁ Ω₂ Y : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [NormedAddCommGroup Y] {μ : Measure Ω₁} {Φ : Ω₁ → Ω₂} (hΦ : AEMeasurable Φ μ)
    (q : ℝ≥0∞) {g : Ω₂ → Y} (hg : AEStronglyMeasurable g (Measure.map Φ μ)) :
    bochnerNorm (Measure.map Φ μ) q g = bochnerNorm μ q (g ∘ Φ) := by
  rw [bochnerNorm_def, bochnerNorm_def, MeasureTheory.eLpNorm_map_measure hg hΦ]

/-- In-distribution $L^2$ decoding-error pushforward identity:
$\|F - B_{\mathcal{Y}} \circ F\|_{L^2_\nu(\mathcal{X}; \mathcal{Y})} =
\|f - B_{\mathcal{Y}} \circ f\|_{L^2_\varrho(\mathbb{R}^{\mathbb{N}}; \mathcal{Y})}$. -/
theorem bochnerNorm_two_holoOp_sub_proj_eq {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ν : Measure X} {b : HilbertBasis ℕ ℝ X} {lam b_seq : ℕ → ℝ} {ε : ℝ}
    (hν : OplInDistAssump ν b lam) (hε : 0 < ε)
    {f : (ℕ → ℝ) → Y} (hf : f ∈ UnitHoloBall b_seq ε Y)
    {F : X → Y} (hF : ∀ u : X, F u = f (infEncoder b lam u))
    (B_Y : Y →L[ℝ] Y) :
    bochnerNorm ν 2 (fun u ↦ F u - B_Y (F u)) =
      bochnerNorm uniformProdMeasure 2 (fun x ↦ f x - B_Y (f x)) := by
  have hf_meas : AEStronglyMeasurable f uniformProdMeasure :=
    (memLp_two_of_mem_UnitHoloBall hε hf).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (fun x : ℕ → ℝ ↦ f x - B_Y (f x))
      (Measure.map (infEncoder b lam) ν) := by
    rw [hν.map_infEncoder]
    exact (ContinuousLinearMap.id ℝ Y - B_Y).continuous.comp_aestronglyMeasurable hf_meas
  have hcomp : (fun u : X ↦ F u - B_Y (F u)) =
      (fun x : ℕ → ℝ ↦ f x - B_Y (f x)) ∘ infEncoder b lam := by
    ext u; simp [hF u]
  rw [hcomp, ← bochnerNorm_map_eq (measurable_infEncoder b lam).aemeasurable 2 hg_meas,
    hν.map_infEncoder]

/-- Out-of-distribution $L^\infty$ pushforward identity:
$\|F - g \circ \mathcal{E}_{\mathcal{X}}\|_{L^\infty_\mu(\mathcal{X}; \mathcal{Y})} =
\|f - g\|_{L^\infty_{\mathcal{E}_{\mathcal{X}} \sharp \mu}(\mathbb{R}^{\mathbb{N}};
\mathcal{Y})}$. -/
theorem bochnerNorm_top_holoOp_sub_comp_infEncoder {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {μ : Measure X} {φ : ℕ → X} {lam ω b_seq : ℕ → ℝ} {ε p : ℝ}
    (hood : OplOODAssump μ φ lam ω) (hcond : ExtrapCondMain b_seq ω ε p)
    {f : (ℕ → ℝ) → Y} (hf : f ∈ UnitHoloBall b_seq ε Y)
    {F : X → Y} (hF : ∀ u : X, F u = f (infEncoder φ lam u))
    {g : (ℕ → ℝ) → Y} (hg : ContinuousOn g (hyperrectBox ω)) :
    bochnerNorm μ ⊤ (fun u ↦ F u - g (infEncoder φ lam u)) =
      bochnerNorm (Measure.map (infEncoder φ lam) μ) ⊤ (f - g) := by
  have hae_map : ∀ᵐ x ∂(Measure.map (infEncoder φ lam) μ), x ∈ hyperrectBox ω :=
    (oplOODAssump_iff_ae_map.mp hood).2
  have hf_cont : ContinuousOn f (hyperrectBox ω) :=
    continuousOn_hyperrectBox_of_mem_UnitHoloBall hcond hf
  have hdiff_meas : AEStronglyMeasurable (f - g) (Measure.map (infEncoder φ lam) μ) :=
    (Measure.restrict_eq_self_of_ae_mem hae_map) ▸
      (hf_cont.sub hg).aestronglyMeasurable_of_isCompact
        (μ := Measure.map (infEncoder φ lam) μ)
        (isCompact_hyperrectBox' ω) (measurableSet_hyperrectBox' ω)
  have hcomp : (fun u : X ↦ F u - g (infEncoder φ lam u)) = (f - g) ∘ infEncoder φ lam := by
    ext u; simp [hF u]
  rw [hcomp, ← bochnerNorm_map_eq (measurable_infEncoder φ lam).aemeasurable ⊤ hdiff_meas]

end OODAndHoloOperators

/-! ### 5. Rougher Test Distributions with Shared PCA Basis -/

section RougherTestDistributions

/-- **Eigenvalue Ratio Characterization for Rougher Test Distributions**: for a test Karhunen–Loève
law $\mu = \mathcal{D}_{\mathcal{X}}' \sharp \varrho$ with summable eigenvalues $\lambda'_i \ge 0$
sharing the PCA basis $b$ of $\nu$, `OplOODAssump (klLaw b lam') b lam ω` ($\bm{\omega} \ge \bm{1}$)
holds if and only if $\lambda'_i \le \omega_i^2 \lambda_i$ for all $i \in \mathbb{N}$. -/
theorem oplOODAssump_klLaw_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    (b : HilbertBasis ℕ ℝ X) {lam lam' ω : ℕ → ℝ} (hlam : ∀ i, 0 < lam i)
    (hlam' : ∀ i, 0 ≤ lam' i) (hsum' : Summable lam') (hω : ∀ i, 1 ≤ ω i) :
    OplOODAssump (klLaw b lam') b lam ω ↔ ∀ i : ℕ, lam' i ≤ (ω i) ^ 2 * lam i := by
  have hmeas_dec' : Measurable (infDecoder b lam') := measurable_infDecoder b hlam'
  have hmeas_enc : Measurable (infEncoder b lam) := measurable_infEncoder b lam
  have hcoord_cube : ∀ {x : ℕ → ℝ}, x ∈ unitCube → ∀ i : ℕ,
      infEncoder b lam (infDecoder b lam' x) i = Real.sqrt (lam' i / lam i) * x i := by
    intro x hx i
    have hx_sum := summable_lam_mul_sq_of_mem_unitCube hlam' hsum' hx
    rw [infEncoder_apply, inner_infDecoder_basis_of_summable b hlam' hx_sum i,
      mul_div_right_comm, ← Real.sqrt_div (by linarith [hlam' i])]
    congr 2
    field_simp
  rw [oplOODAssump_iff, and_iff_right hω, klLaw_def,
    ae_map_iff hmeas_dec'.aemeasurable ((measurableSet_hyperrectBox' ω).preimage hmeas_enc)]
  constructor
  · intro hae i
    by_contra hnot
    push Not at hnot
    let r : ℝ := Real.sqrt (lam' i / lam i)
    have hω_pos : 0 < ω i := zero_lt_one.trans_le (hω i)
    have hω_lt_r : ω i < r := by
      have hdiv : (ω i) ^ 2 < lam' i / lam i := (lt_div_iff₀ (hlam i)).mpr hnot
      calc ω i = Real.sqrt ((ω i) ^ 2) := (Real.sqrt_sq hω_pos.le).symm
        _ < Real.sqrt (lam' i / lam i) := Real.sqrt_lt_sqrt (sq_nonneg _) hdiv
    have hr_pos : 0 < r := hω_pos.trans hω_lt_r
    let θ : ℝ := ω i / r
    have hθ_lt1 : θ < 1 := (div_lt_one hr_pos).mpr hω_lt_r
    have hθ_pos : 0 < θ := div_pos hω_pos hr_pos
    let mid : ℝ := (θ + 1) / 2
    have hθ_lt_mid : θ < mid := by dsimp only [mid]; linarith
    have hmid_lt1 : mid < 1 := by dsimp only [mid]; linarith
    have hae_le : ∀ᵐ x ∂uniformProdMeasure, |x i| ≤ θ := by
      filter_upwards [ae_mem_unitCube_uniformProdMeasure, hae] with x hx hbox
      have hi : |infEncoder b lam (infDecoder b lam' x) i| ≤ ω i := hbox i
      rw [hcoord_cube hx i, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hi
      exact (le_div_iff₀' hr_pos).mpr hi
    have hmap_i : Measure.map (fun x : ℕ → ℝ ↦ x i) uniformProdMeasure =
        TauCeti.Probability.uniformMeasure (-1) 1 := by
      rw [uniformProdMeasure_def]
      exact Measure.infinitePi_map_eval
        (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure (-1) 1) i
    let E : Set ℝ := Set.Ici mid
    have hE_zero : TauCeti.Probability.uniformMeasure (-1) 1 E = 0 := by
      rw [← hmap_i, Measure.map_apply (measurable_pi_apply i) measurableSet_Ici]
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae_le)
      have hmid_le : mid ≤ x i := hx
      change ¬ |x i| ≤ θ
      have habs : mid ≤ |x i| := hmid_le.trans (le_abs_self _)
      linarith
    have hE_pos : TauCeti.Probability.uniformMeasure (-1) 1 E ≠ 0 := by
      rw [TauCeti.Probability.uniformMeasure_Ici (by norm_num : (-1 : ℝ) < 1) (by linarith)]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact hE_pos hE_zero
  · intro hbound
    refine ae_mem_unitCube_uniformProdMeasure.mono fun x hx i ↦ ?_
    rw [hcoord_cube hx i, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hrt_le : Real.sqrt (lam' i / lam i) ≤ ω i := by
      rw [← Real.sqrt_sq (zero_le_one.trans (hω i))]
      exact Real.sqrt_le_sqrt ((div_le_iff₀ (hlam i)).mpr (hbound i))
    calc Real.sqrt (lam' i / lam i) * |x i|
      _ ≤ ω i * 1 := mul_le_mul hrt_le (hx i) (abs_nonneg _) (zero_le_one.trans (hω i))
      _ = ω i := mul_one _

/-- Minimal hyperrectangle half-side lengths $\omega_i = \sqrt{\lambda'_i / \lambda_i}$ for a
rougher test distribution with eigenvalues $\lambda'_i \ge \lambda_i > 0$. -/
noncomputable def minRougherSide (lam lam' : ℕ → ℝ) (i : ℕ) : ℝ :=
  Real.sqrt (lam' i / lam i)

theorem minRougherSide_def (lam lam' : ℕ → ℝ) (i : ℕ) :
    minRougherSide lam lam' i = Real.sqrt (lam' i / lam i) := by rfl

@[simp]
theorem minRougherSide_apply (lam lam' : ℕ → ℝ) (i : ℕ) :
    minRougherSide lam lam' i = Real.sqrt (lam' i / lam i) := by rfl

theorem one_le_minRougherSide {lam lam' : ℕ → ℝ} (hlam : ∀ i, 0 < lam i)
    (hle : ∀ i, lam i ≤ lam' i) (i : ℕ) :
    1 ≤ minRougherSide lam lam' i := by
  rw [minRougherSide_apply]
  exact Real.one_le_sqrt.mpr ((one_le_div (hlam i)).mpr (hle i))

/-- Choosing $\omega_i = \sqrt{\lambda'_i / \lambda_i}$ satisfies `OplOODAssump` and is
componentwise minimal among all admissible side-length sequences. -/
theorem oplOODAssump_klLaw_minRougherSide {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    (b : HilbertBasis ℕ ℝ X) {lam lam' : ℕ → ℝ} (hlam : ∀ i, 0 < lam i)
    (hle : ∀ i, lam i ≤ lam' i) (hsum' : Summable lam') :
    OplOODAssump (klLaw b lam') b lam (minRougherSide lam lam') ∧
      ∀ ω : ℕ → ℝ, OplOODAssump (klLaw b lam') b lam ω →
        ∀ i : ℕ, minRougherSide lam lam' i ≤ ω i := by
  have hlam' : ∀ i, 0 ≤ lam' i := fun i ↦ (hlam i).le.trans (hle i)
  refine ⟨(oplOODAssump_klLaw_iff b hlam hlam' hsum'
      (one_le_minRougherSide hlam hle)).mpr fun i ↦ ?_, fun ω hω_ass i ↦ ?_⟩
  · rw [minRougherSide_apply, Real.sq_sqrt (div_nonneg (hlam' i) (hlam i).le),
      div_mul_cancel₀ _ (hlam i).ne']
  · have hω1 : ∀ j, 1 ≤ ω j := hω_ass.1
    have hbd := (oplOODAssump_klLaw_iff b hlam hlam' hsum' hω1).mp hω_ass i
    rw [minRougherSide_apply, ← Real.sqrt_sq (zero_le_one.trans (hω1 i))]
    exact Real.sqrt_le_sqrt ((div_le_iff₀ (hlam i)).mpr hbd)

/-- **Power-Law Eigenvalue Extrapolation**: for $\lambda_i = (i + 1)^{-v}$ and
$\lambda'_i = (i + 1)^{-u}$ with $1 < u \le v$, both `klLaw` measures satisfy `OplInDistAssump`,
`minRougherSide lam lam' = algSideSeq ((v - u) / 2)`, and whenever $a > 1 + (v - u) / 2$ and
$\varepsilon > 0$, there exist $p \in (0, 1)$ and $c > 0$ satisfying `ExtrapCondMonotone`. -/
theorem exists_extrapCondMonotone_rougher_alg {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    (b : HilbertBasis ℕ ℝ X) {u v a ε : ℝ} (hu : 1 < u) (huv : u ≤ v)
    (ha : 1 + (v - u) / 2 < a) (hε : 0 < ε) :
    let lam : ℕ → ℝ := fun i ↦ ((i + 1 : ℕ) : ℝ) ^ (-v)
    let lam' : ℕ → ℝ := fun i ↦ ((i + 1 : ℕ) : ℝ) ^ (-u)
    OplInDistAssump (klLaw b lam) b lam ∧
      OplInDistAssump (klLaw b lam') b lam' ∧
      minRougherSide lam lam' = algSideSeq ((v - u) / 2) ∧
      ∃ p c : ℝ, 0 < p ∧ p < 1 ∧ 0 < c ∧
        ExtrapCondMonotone (algDecaySeq c a) (minRougherSide lam lam') ε p := by
  intro lam lam'
  have hpseries : ∀ {s : ℝ}, 1 < s →
      Antitone (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ (-s)) ∧
        (∀ i : ℕ, 0 < ((i + 1 : ℕ) : ℝ) ^ (-s)) ∧
        Summable (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ) ^ (-s)) := by
    intro s hs
    refine ⟨fun i j hij ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hij 1) (by linarith),
      fun _ ↦ Real.rpow_pos_of_pos (by positivity) _,
      (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-s)) 1).mpr
        (Real.summable_nat_rpow.mpr (by linarith))⟩
  obtain ⟨hant_v, hpos_v, hsum_v⟩ := hpseries (hu.trans_le huv)
  obtain ⟨hant_u, hpos_u, hsum_u⟩ := hpseries hu
  have hside : minRougherSide lam lam' = algSideSeq ((v - u) / 2) := by
    ext i
    let t : ℝ := ((i + 1 : ℕ) : ℝ)
    have ht : 0 < t := by dsimp only [t]; positivity
    rw [minRougherSide_apply, algSideSeq_def]
    change Real.sqrt (t ^ (-u) / t ^ (-v)) = t ^ ((v - u) / 2)
    rw [← Real.rpow_sub ht, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    congr 1; ring
  refine ⟨oplInDistAssump_klLaw b hant_v hpos_v hsum_v,
    oplInDistAssump_klLaw b hant_u hpos_u hsum_u, hside, ?_⟩
  rw [hside]
  rcases lt_or_eq_of_le huv with hlt | rfl
  · exact exists_extrapCondMonotone_alg (by linarith) ha hε
  · have ha1 : 1 < a := by linarith
    have hside0 : algSideSeq ((u - u) / 2) = fun _ ↦ 1 := by
      ext i; simp [algSideSeq_def]
    rw [hside0]
    let p : ℝ := 2 / (a + 1)
    have hp0 : 0 < p := by dsimp only [p]; positivity
    have hp1 : p < 1 := by
      dsimp only [p]
      exact (div_lt_one (by linarith)).mpr (by linarith)
    refine ⟨p, 1, hp0, hp1, zero_lt_one, ?_⟩
    rw [extrapCondMonotone_const_one_iff]
    refine ⟨hp0, hp1, hε, fun i ↦ by rw [algDecaySeq_def]; positivity, ?_⟩
    rw [inMonotoneLp_algDecaySeq_iff zero_lt_one (zero_lt_one.trans ha1) hp0]
    dsimp only [p]
    rw [one_div_div]
    linarith

end RougherTestDistributions

/-! ### 6. Arbitrarily Rough Bounded Test Distributions and Sine vs. Piecewise-Constant Modes -/

section ArbitrarilyRoughTestDistributions

/-- **Bounded-Norm Sufficient Criterion for `OplOODAssump`**: if $\|u\|_{\mathcal{X}} \le c$ for
$\mu$-a.e. $u$, $\|\phi_i\|_{\mathcal{X}} \le 1$, and $\omega_i \ge c / \sqrt{3 \lambda_i}$, then
`OplOODAssump μ φ lam ω` holds regardless of sample smoothness or coordinate correlation. -/
theorem oplOODAssump_of_ae_norm_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] {μ : Measure X} {φ : ℕ → X} {lam ω : ℕ → ℝ} {c : ℝ}
    (hφ : ∀ i, ‖φ i‖ ≤ 1) (hc : 0 ≤ c) (hbd : ∀ᵐ u ∂μ, ‖u‖ ≤ c)
    (hlam : ∀ i, 0 < lam i) (hω : ∀ i, 1 ≤ ω i)
    (hω_bound : ∀ i, c / Real.sqrt (3 * lam i) ≤ ω i) :
    OplOODAssump μ φ lam ω := by
  refine ⟨hω, hbd.mono fun u hu i ↦ ?_⟩
  have hden : 0 < Real.sqrt (3 * lam i) := Real.sqrt_pos.mpr (by linarith [hlam i])
  rw [infEncoder_apply, abs_div, abs_of_pos hden]
  have hcs : |⟪u, φ i⟫| ≤ c :=
    (abs_real_inner_le_norm u (φ i)).trans
      (by calc ‖u‖ * ‖φ i‖ ≤ c * 1 := mul_le_mul hu (hφ i) (norm_nonneg _) hc
            _ = c := mul_one c)
  exact (div_le_div_of_nonneg_right hcs hden.le).trans (hω_bound i)

theorem oplOODAssump_of_orthonormal_ae_norm_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [MeasurableSpace X] {μ : Measure X} {φ : ℕ → X} {lam ω : ℕ → ℝ}
    {c : ℝ} (hφ : Orthonormal ℝ φ) (hc : 0 ≤ c) (hbd : ∀ᵐ u ∂μ, ‖u‖ ≤ c)
    (hlam : ∀ i, 0 < lam i) (hω : ∀ i, 1 ≤ ω i)
    (hω_bound : ∀ i, c / Real.sqrt (3 * lam i) ≤ ω i) :
    OplOODAssump μ φ lam ω :=
  oplOODAssump_of_ae_norm_le (fun i ↦ (hφ.norm_eq_one i).le) hc hbd hlam hω hω_bound

/-- Lebesgue measure restricted to $[0, 1]$ as the domain measure of $L^2([0, 1])$. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

/-- Restricted Lebesgue measure on $[0, 1]$ is a probability measure. -/
instance instIsProbabilityMeasureUnitInterval : IsProbabilityMeasure unitIntervalMeasure := by
  refine ⟨?_⟩
  rw [unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Borel measurable space on $L^2([0, 1])$. -/
noncomputable scoped instance instMeasurableSpaceLpUnitInterval :
    MeasurableSpace (Lp ℝ 2 unitIntervalMeasure) := borel _

/-- `Lp ℝ 2 unitIntervalMeasure` carries its Borel $\sigma$-algebra. -/
scoped instance instBorelSpaceLpUnitInterval : BorelSpace (Lp ℝ 2 unitIntervalMeasure) := ⟨rfl⟩

/-- Sine basis function $\phi_i(x) = \sqrt{2}\, \sin((i + 1) \pi x)$ on $[0, 1]$ ($0$-indexed shift
of $\sqrt{2}\, \sin(i \pi x)$ for $i \ge 1$). -/
noncomputable def sineFun (i : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * x)

theorem sineFun_def (i : ℕ) (x : ℝ) :
    sineFun i x = Real.sqrt 2 * Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * x) := by rfl

@[simp]
theorem sineFun_apply (i : ℕ) (x : ℝ) :
    sineFun i x = Real.sqrt 2 * Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * x) := by rfl

theorem continuous_sineFun (i : ℕ) : Continuous (sineFun i) := by
  rw [show sineFun i = fun x ↦ Real.sqrt 2 * Real.sin (((i + 1 : ℕ) : ℝ) * Real.pi * x) from
    funext (sineFun_apply i)]
  fun_prop

theorem memLp_sineFun (i : ℕ) : MemLp (sineFun i) 2 unitIntervalMeasure :=
  MemLp.of_bound (continuous_sineFun i).measurable.aestronglyMeasurable (Real.sqrt 2)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [sineFun_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _))

/-- Canonical $L^2([0, 1])$ element representing `sineFun i`. -/
noncomputable def sineModeLp (i : ℕ) : Lp ℝ 2 unitIntervalMeasure :=
  (memLp_sineFun i).toLp (sineFun i)

theorem sineModeLp_def (i : ℕ) :
    sineModeLp i = (memLp_sineFun i).toLp (sineFun i) := by rfl

private lemma intervalIntegral_cos_int_mul_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) = 0 := by
  let ω : ℝ := (k : ℝ) * Real.pi
  have hω_ne : ω ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_pos.ne'
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.sin (ω * t) / ω) (Real.cos (ω * x)) x := fun x _ ↦ by
    have hd := ((hasDerivAt_id x).const_mul ω).sin.div_const ω
    simpa [mul_comm, hω_ne] using hd
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos (ω * x)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [ω, Real.sin_int_mul_pi k]

/-- **Orthonormality of the Sine Modes in $L^2([0, 1])$**:
$\langle \phi_i, \phi_j \rangle_{L^2([0, 1])} = \delta_{i, j}$. -/
theorem orthonormal_sineModeLp : Orthonormal ℝ sineModeLp := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x : ℝ ↦ ⟪sineModeLp i x, sineModeLp j x⟫) =ᵐ[unitIntervalMeasure]
      fun x : ℝ ↦ sineFun i x * sineFun j x := by
    filter_upwards [(memLp_sineFun i).coeFn_toLp, (memLp_sineFun j).coeFn_toLp] with x hi hj
    simp [sineModeLp_def, hi, hj, mul_comm]
  rw [integral_congr_ae hae, unitIntervalMeasure_def, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le zero_le_one]
  let a : ℤ := (i : ℤ) + 1
  let b : ℤ := (j : ℤ) + 1
  have htrig : (fun x : ℝ ↦ sineFun i x * sineFun j x) = fun x : ℝ ↦
      Real.cos (((a - b : ℤ) : ℝ) * Real.pi * x) -
        Real.cos (((a + b : ℤ) : ℝ) * Real.pi * x) := by
    ext x
    rw [sineFun_apply, sineFun_apply]
    have ha_eq : ((i + 1 : ℕ) : ℝ) = (a : ℝ) := by dsimp only [a]; push_cast; rfl
    have hb_eq : ((j + 1 : ℕ) : ℝ) = (b : ℝ) := by dsimp only [b]; push_cast; rfl
    rw [ha_eq, hb_eq]
    have hsq : Real.sqrt 2 * Real.sin ((a : ℝ) * Real.pi * x) *
        (Real.sqrt 2 * Real.sin ((b : ℝ) * Real.pi * x)) =
        2 * Real.sin ((a : ℝ) * Real.pi * x) * Real.sin ((b : ℝ) * Real.pi * x) := by
      calc _ = (Real.sqrt 2 * Real.sqrt 2) *
            Real.sin ((a : ℝ) * Real.pi * x) * Real.sin ((b : ℝ) * Real.pi * x) := by ring
        _ = _ := by rw [Real.mul_self_sqrt zero_le_two]
    rw [hsq]; push_cast
    have h1 : ((a : ℝ) - (b : ℝ)) * Real.pi * x =
        (a : ℝ) * Real.pi * x - (b : ℝ) * Real.pi * x := by ring
    have h2 : ((a : ℝ) + (b : ℝ)) * Real.pi * x =
        (a : ℝ) * Real.pi * x + (b : ℝ) * Real.pi * x := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  have hint_sub : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (((a - b : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hint_add : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (((a + b : ℤ) : ℝ) * Real.pi * x)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [htrig, intervalIntegral.integral_sub hint_sub hint_add]
  have hsum_ne : a + b ≠ 0 := by dsimp only [a, b]; omega
  rw [intervalIntegral_cos_int_mul_pi hsum_ne, sub_zero]
  by_cases hij : i = j
  · subst hij
    have hdiff0 : a - b = 0 := by dsimp only [a, b]; omega
    simp [hdiff0]
  · have hdiff_ne : a - b ≠ 0 := by dsimp only [a, b]; omega
    rw [intervalIntegral_cos_int_mul_pi hdiff_ne, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]

/-- Piecewise-constant function $\sum_{k=0}^{d-1} (2 + \xi_k)\, \mathbf{1}_{[k/d, (k+1)/d)}$ on
$[0, 1]$. -/
noncomputable def piecewiseConstFun (d : ℕ) (ξ : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range d,
    (2 + ξ k) * (Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))).indicator 1 x

theorem piecewiseConstFun_def (d : ℕ) (ξ : ℕ → ℝ) (x : ℝ) :
    piecewiseConstFun d ξ x =
      ∑ k ∈ Finset.range d,
        (2 + ξ k) * (Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))).indicator 1 x := by
  rfl

private lemma memLp_subintervalIndicator (d k : ℕ) :
    MemLp ((Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))).indicator (1 : ℝ → ℝ))
      2 unitIntervalMeasure :=
  MemLp.of_bound (measurable_const.indicator measurableSet_Ico).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))
      · rw [Set.indicator_of_mem hx]; simp
      · rw [Set.indicator_of_notMem hx]; simp)

/-- Canonical $L^2([0, 1])$ element representing the subinterval indicator
$\mathbf{1}_{[k/d, (k+1)/d)}$. -/
noncomputable def subintervalIndicatorLp (d k : ℕ) : Lp ℝ 2 unitIntervalMeasure :=
  (memLp_subintervalIndicator d k).toLp
    ((Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))).indicator (1 : ℝ → ℝ))

/-- Canonical $L^2([0, 1])$ element representing the piecewise-constant sample field
$\sum_{k=0}^{d-1} (2 + \xi_k)\, \mathbf{1}_{[k/d, (k+1)/d)}$. -/
noncomputable def piecewiseConstLp (d : ℕ) (ξ : ℕ → ℝ) : Lp ℝ 2 unitIntervalMeasure :=
  ∑ k ∈ Finset.range d, (2 + ξ k) • subintervalIndicatorLp d k

theorem piecewiseConstLp_def (d : ℕ) (ξ : ℕ → ℝ) :
    piecewiseConstLp d ξ =
      ∑ k ∈ Finset.range d, (2 + ξ k) • subintervalIndicatorLp d k := by rfl

theorem continuous_piecewiseConstLp (d : ℕ) : Continuous (piecewiseConstLp d) := by
  rw [show piecewiseConstLp d =
      fun ξ : ℕ → ℝ ↦ ∑ k ∈ Finset.range d, (2 + ξ k) • subintervalIndicatorLp d k from
    funext (piecewiseConstLp_def d)]
  exact continuous_finsetSum _ fun k _ ↦
    (continuous_const.add (continuous_apply k)).smul continuous_const

theorem measurable_piecewiseConstLp (d : ℕ) : Measurable (piecewiseConstLp d) :=
  (continuous_piecewiseConstLp d).measurable

theorem coeFn_piecewiseConstLp (d : ℕ) (ξ : ℕ → ℝ) :
    (piecewiseConstLp d ξ : ℝ → ℝ) =ᵐ[unitIntervalMeasure] piecewiseConstFun d ξ := by
  rw [piecewiseConstLp_def]
  have hfin : ∀ s : Finset ℕ,
      ((∑ k ∈ s, (2 + ξ k) • subintervalIndicatorLp d k : Lp ℝ 2 unitIntervalMeasure) :
        ℝ → ℝ) =ᵐ[unitIntervalMeasure]
        fun x ↦ ∑ k ∈ s, (2 + ξ k) *
          (Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))).indicator 1 x := by
    intro s
    induction s using Finset.cons_induction with
    | empty => exact Lp.coeFn_zero ℝ 2 unitIntervalMeasure
    | cons k t _ iht =>
      have hadd := Lp.coeFn_add ((2 + ξ k) • subintervalIndicatorLp d k)
        (∑ j ∈ t, (2 + ξ j) • subintervalIndicatorLp d j)
      have hsmul := Lp.coeFn_smul (2 + ξ k) (subintervalIndicatorLp d k)
      have htoLp : (subintervalIndicatorLp d k : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
          (Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))).indicator (1 : ℝ → ℝ) :=
        (memLp_subintervalIndicator d k).coeFn_toLp
      filter_upwards [hadd, hsmul, htoLp, iht] with x hx_add hx_smul hx_ind hx_t
      rw [Finset.sum_cons, Finset.sum_cons]
      change ((2 + ξ k) • subintervalIndicatorLp d k +
        ∑ j ∈ t, (2 + ξ j) • subintervalIndicatorLp d j : Lp ℝ 2 unitIntervalMeasure) x = _
      rw [hx_add, Pi.add_apply, hx_smul, Pi.smul_apply, smul_eq_mul, hx_t, hx_ind]
  exact hfin (Finset.range d)

private lemma abs_piecewiseConstFun_le_three (d : ℕ) {ξ : ℕ → ℝ} (hξ : ξ ∈ unitCube) (x : ℝ) :
    |piecewiseConstFun d ξ x| ≤ 3 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [piecewiseConstFun_def]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  by_cases hex : ∃ k ∈ Finset.range d,
      x ∈ Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))
  · obtain ⟨k₀, hk₀, hxk₀⟩ := hex
    have heq : piecewiseConstFun d ξ x = (2 + ξ k₀) := by
      rw [piecewiseConstFun_def, Finset.sum_eq_single k₀]
      · rw [Set.indicator_of_mem hxk₀, Pi.one_apply, mul_one]
      · intro k _ hne
        have hnot : x ∉ Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ)) := by
          intro hxk
          rcases lt_trichotomy k k₀ with hlt | rfl | hgt
          · have hle : ((k + 1 : ℕ) : ℝ) / (d : ℝ) ≤ (k₀ : ℝ) / (d : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hlt) hd_pos.le
            linarith [hxk.2, hxk₀.1]
          · exact hne rfl
          · have hle : ((k₀ + 1 : ℕ) : ℝ) / (d : ℝ) ≤ (k : ℝ) / (d : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hgt) hd_pos.le
            linarith [hxk₀.2, hxk.1]
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · intro h; exact (h hk₀).elim
    rw [heq]
    have h1 := abs_le.mp (hξ k₀)
    rw [abs_le]; constructor <;> linarith
  · push Not at hex
    have h0 : piecewiseConstFun d ξ x = 0 := by
      rw [piecewiseConstFun_def]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Set.indicator_of_notMem (hex k hk), mul_zero]
    rw [h0]; norm_num

/-- Uniform $L^2([0, 1])$-norm bound $\|\text{piecewiseConstLp } d\, \xi\|_{L^2([0, 1])} \le 3$ for
every $\xi \in [-1, 1]^{\mathbb{N}}$. -/
theorem norm_piecewiseConstLp_le_three (d : ℕ) {ξ : ℕ → ℝ} (hξ : ξ ∈ unitCube) :
    ‖piecewiseConstLp d ξ‖ ≤ 3 := by
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
  have hae : ∀ᵐ x ∂unitIntervalMeasure, ‖(piecewiseConstLp d ξ : ℝ → ℝ) x‖ ≤ 3 :=
    (coeFn_piecewiseConstLp d ξ).mono fun x hx ↦ by
      rw [hx, Real.norm_eq_abs]; exact abs_piecewiseConstFun_le_three d hξ x
  simpa using eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable _) hae

/-- **Sharp Sine-Mode Inner-Product Bound for Piecewise-Constant Fields**: for every $d \in
\mathbb{N}$, $\xi \in [-1, 1]^{\mathbb{N}}$, and $i \in \mathbb{N}$,
$|\langle X, \phi_i \rangle_{L^2([0, 1])}| \le 6 \sqrt{2}\, d / (i + 1)$. -/
theorem abs_inner_piecewiseConstLp_sineModeLp_le (d : ℕ) {ξ : ℕ → ℝ} (hξ : ξ ∈ unitCube)
    (i : ℕ) :
    |⟪piecewiseConstLp d ξ, sineModeLp i⟫| ≤
      6 * Real.sqrt 2 * (d : ℝ) / ((i + 1 : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [piecewiseConstLp_def]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun x : ℝ ↦ ⟪(piecewiseConstLp d ξ : ℝ → ℝ) x, (sineModeLp i : ℝ → ℝ) x⟫)
      =ᵐ[unitIntervalMeasure] fun x : ℝ ↦ piecewiseConstFun d ξ x * sineFun i x := by
    filter_upwards [coeFn_piecewiseConstLp d ξ, (memLp_sineFun i).coeFn_toLp] with x hx hs
    simp [sineModeLp_def, hx, hs, mul_comm]
  rw [integral_congr_ae hae]
  have hsum_fn : (fun x : ℝ ↦ piecewiseConstFun d ξ x * sineFun i x) = fun x : ℝ ↦
      ∑ k ∈ Finset.range d, (2 + ξ k) *
        (Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))).indicator (sineFun i) x := by
    ext x
    rw [piecewiseConstFun_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hxk : x ∈ Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))
    · rw [Set.indicator_of_mem hxk, Set.indicator_of_mem hxk, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem hxk, Set.indicator_of_notMem hxk, mul_zero, zero_mul]
  have hint_k : ∀ k ∈ Finset.range d, Integrable (fun x : ℝ ↦ (2 + ξ k) *
      (Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))).indicator (sineFun i) x)
      unitIntervalMeasure := fun k _ ↦ by
    refine Integrable.const_mul ?_ (2 + ξ k)
    exact (memLp_one_iff_integrable.mp ((memLp_sineFun i).mono_exponent one_le_two)).indicator
      measurableSet_Ico
  rw [hsum_fn, integral_finsetSum (Finset.range d) hint_k]
  let ω : ℝ := ((i + 1 : ℕ) : ℝ) * Real.pi
  have hi1_pos : 0 < ((i + 1 : ℕ) : ℝ) := by positivity
  have hω_pos : 0 < ω := mul_pos hi1_pos Real.pi_pos
  have hsub_int : ∀ k ∈ Finset.range d,
      |∫ x : ℝ, (Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))).indicator
        (sineFun i) x ∂unitIntervalMeasure| ≤ 2 * Real.sqrt 2 / ((i + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_lt : k < d := Finset.mem_range.mp hk
    let a : ℝ := (k : ℝ) / (d : ℝ)
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / (d : ℝ)
    have hab : a ≤ b := div_le_div_of_nonneg_right (by norm_cast; omega) hd_pos.le
    have hsub : Set.Ico a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
      ⟨(div_nonneg (Nat.cast_nonneg k) hd_pos.le).trans hx.1,
        hx.2.le.trans ((div_le_one hd_pos).mpr (by exact_mod_cast hk_lt))⟩
    rw [integral_indicator measurableSet_Ico, unitIntervalMeasure_def,
      Measure.restrict_restrict measurableSet_Ico, Set.inter_eq_left.mpr hsub,
      MeasureTheory.restrict_Ico_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab]
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t : ℝ ↦ -Real.sqrt 2 * Real.cos (ω * t) / ω) (sineFun i x) x :=
      fun x _ ↦ by
        have hd1 := (((hasDerivAt_id x).const_mul ω).cos.const_mul (-Real.sqrt 2)).div_const ω
        refine hd1.congr_deriv ?_
        rw [sineFun_apply]; dsimp only [ω, id]; field_simp [hω_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_sineFun i).intervalIntegrable a b)]
    have hrew : -Real.sqrt 2 * Real.cos (ω * b) / ω - -Real.sqrt 2 * Real.cos (ω * a) / ω =
        Real.sqrt 2 * (Real.cos (ω * a) - Real.cos (ω * b)) / ω := by ring
    rw [hrew, abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hω_pos]
    have hcos_bd : |Real.cos (ω * a) - Real.cos (ω * b)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [Real.abs_cos_le_one (ω * a), Real.abs_cos_le_one (ω * b)])
    have hpi_ge1 : 1 ≤ Real.pi := by linarith [Real.two_le_pi]
    have hi_le_ω : ((i + 1 : ℕ) : ℝ) ≤ ω := by
      dsimp only [ω]; exact le_mul_of_one_le_right hi1_pos.le hpi_ge1
    calc Real.sqrt 2 * |Real.cos (ω * a) - Real.cos (ω * b)| / ω
      _ ≤ Real.sqrt 2 * 2 / ω :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcos_bd (Real.sqrt_nonneg _))
          hω_pos.le
      _ = (2 * Real.sqrt 2) / ω := by ring
      _ ≤ (2 * Real.sqrt 2) / ((i + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hi1_pos hi_le_ω
  calc |∑ k ∈ Finset.range d, ∫ x : ℝ, (2 + ξ k) *
        (Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))).indicator (sineFun i) x
        ∂unitIntervalMeasure|
    _ ≤ ∑ k ∈ Finset.range d, |∫ x : ℝ, (2 + ξ k) *
        (Set.Ico ((k : ℝ) / (d : ℝ)) (((k + 1 : ℕ) : ℝ) / (d : ℝ))).indicator (sineFun i) x
        ∂unitIntervalMeasure| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range d, 3 * (2 * Real.sqrt 2 / ((i + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [integral_const_mul, abs_mul]
      have hξk : |2 + ξ k| ≤ 3 := by
        have := abs_le.mp (hξ k)
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul hξk (hsub_int k hk) (abs_nonneg _) (by norm_num)
    _ = 6 * Real.sqrt 2 * (d : ℝ) / ((i + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Pushforward probability law on $L^2([0, 1])$ of the piecewise-constant random field
$\sum_{k=0}^{d-1} (2 + \xi_k)\, \mathbf{1}_{[k/d, (k+1)/d)}$ with $\bm{\xi} \sim \varrho$. -/
noncomputable def piecewiseConstLaw (d : ℕ) : Measure (Lp ℝ 2 unitIntervalMeasure) :=
  Measure.map (piecewiseConstLp d) uniformProdMeasure

theorem piecewiseConstLaw_def (d : ℕ) :
    piecewiseConstLaw d = Measure.map (piecewiseConstLp d) uniformProdMeasure := by rfl

/-- **Dual Admissible Side-Length Choices for Piecewise-Constant Test Laws**: for the training
eigenvalues $\lambda_i = \frac{1}{3} (i + 1)^{-v}$ ($v \ge 0$), `piecewiseConstLaw d` satisfies
`OplOODAssump` both with the $d$-independent sequence $\omega_i = 3 (i + 1)^{v/2}$ and with the
slower-growing sequence $\omega_i = \max\{1, 6 \sqrt{2}\, d\, (i + 1)^{v/2 - 1}\}$. -/
theorem oplOODAssump_piecewiseConstLaw (d : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    let lam : ℕ → ℝ := fun i ↦ ((i + 1 : ℕ) : ℝ) ^ (-v) / 3
    OplOODAssump (piecewiseConstLaw d) sineModeLp lam
        (fun i ↦ 3 * ((i + 1 : ℕ) : ℝ) ^ (v / 2)) ∧
      OplOODAssump (piecewiseConstLaw d) sineModeLp lam
        (fun i ↦ max 1 (6 * Real.sqrt 2 * (d : ℝ) * ((i + 1 : ℕ) : ℝ) ^ (v / 2 - 1))) := by
  intro lam
  have hsqrt_lam : ∀ i : ℕ, Real.sqrt (3 * lam i) = ((i + 1 : ℕ) : ℝ) ^ (-v / 2) := fun i ↦ by
    let t : ℝ := ((i + 1 : ℕ) : ℝ)
    have ht : 0 < t := by dsimp only [t]; positivity
    change Real.sqrt (3 * (t ^ (-v) / 3)) = t ^ (-v / 2)
    rw [mul_div_cancel₀ _ (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
    congr 1; ring
  have hlam_pos : ∀ i : ℕ, 0 < lam i := fun i ↦ div_pos (by positivity) (by norm_num)
  have hmeas : Measurable (piecewiseConstLp d) := measurable_piecewiseConstLp d
  constructor
  · refine oplOODAssump_of_orthonormal_ae_norm_le orthonormal_sineModeLp (by norm_num : (0 : ℝ) ≤ 3)
      ?_ hlam_pos (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [piecewiseConstLaw_def, ae_map_iff (p := fun u ↦ ‖u‖ ≤ 3) hmeas.aemeasurable
        (measurableSet_Iic.preimage continuous_norm.measurable)]
      exact ae_mem_unitCube_uniformProdMeasure.mono fun ξ hξ ↦ norm_piecewiseConstLp_le_three d hξ
    · have h1 : 1 ≤ ((i + 1 : ℕ) : ℝ) ^ (v / 2) :=
        Real.one_le_rpow (by norm_cast; omega) (by linarith)
      linarith
    · rw [hsqrt_lam i, div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_div, neg_neg]
  · refine ⟨fun _ ↦ le_max_left _ _, ?_⟩
    rw [piecewiseConstLaw_def, ae_map_iff
      (p := fun u ↦ infEncoder sineModeLp lam u ∈ hyperrectBox _) hmeas.aemeasurable
      ((measurableSet_hyperrectBox' _).preimage (measurable_infEncoder sineModeLp lam))]
    refine ae_mem_unitCube_uniformProdMeasure.mono fun ξ hξ i ↦ ?_
    let t : ℝ := ((i + 1 : ℕ) : ℝ)
    have ht : 0 < t := by dsimp only [t]; positivity
    rw [infEncoder_apply, hsqrt_lam i, abs_div, abs_of_pos (Real.rpow_pos_of_pos ht _)]
    refine le_trans ?_ (le_max_right 1 _)
    have hbd := abs_inner_piecewiseConstLp_sineModeLp_le d hξ i
    calc |⟪piecewiseConstLp d ξ, sineModeLp i⟫| / t ^ (-v / 2)
      _ ≤ (6 * Real.sqrt 2 * (d : ℝ) / t) / t ^ (-v / 2) :=
        div_le_div_of_nonneg_right hbd (Real.rpow_nonneg ht.le _)
      _ = 6 * Real.sqrt 2 * (d : ℝ) * (t ^ (-1 : ℝ) * (t ^ (-v / 2))⁻¹) := by
        rw [Real.rpow_neg_one]; ring
      _ = 6 * Real.sqrt 2 * (d : ℝ) * t ^ (v / 2 - 1) := by
        rw [← Real.rpow_neg ht.le, ← Real.rpow_add ht]
        congr 2; ring

end ArbitrarilyRoughTestDistributions

end

end Papers.arxiv_2609_36709
