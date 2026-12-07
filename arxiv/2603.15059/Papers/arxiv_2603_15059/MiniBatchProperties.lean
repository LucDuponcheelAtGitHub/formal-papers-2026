module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideaki Iiduka, "Muon Converges under
   Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization", arXiv:2603.15059
   (v2), https://arxiv.org/abs/2603.15059. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2603_15059.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Discrete Uniform Stochastic Gradients and Mini-Batch `p`-Variance Bounds

Formalizes the discrete uniform stochastic gradient example, the Hilbert-space `p`-moment
expansion inequality for `p ∈ [1, 2]`, and the unbiasedness and `p`-variance reduction bounds for
i.i.d. mini-batch gradients (together with conditional expectation and conditional `p`-variance
bridges along `StochasticBatchProcess` filtrations) from Hideaki Iiduka's *"Muon Converges under
Heavy-Tailed Noise: Nonconvex Hölder-Smooth Empirical Risk Minimization"* (`arXiv:2603.15059v2`):

- **Discrete uniform ERM sampling**: defines `exampleSigma` and proves that uniform sampling over
  `Fin N` (`Measure.uniformOfFinset Finset.univ`) yields an unbiased stochastic gradient whose
  `p`-variance is bounded by `(exampleSigma ν L fStar fStarStar) ^ p` whenever each loss `f i` is
  `(ν, L i)`-Hölder smooth with `L i < 2 * (L i) ^ ν` and bounded above by `fStarStar i`.
- **Hilbert-space `p`-moment inequality**: proves for any real inner product space `E`,
  `p ∈ [1, 2]`, and `u, v : E` (`u ≠ 0`) that
  `‖u + v‖ ^ p ≤ ‖u‖ ^ p + 2 ^ (2 - p) * ‖v‖ ^ p + p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ`, together with a
  zero-safe unified variant avoiding the `u = 0` singularity.
- **Mini-batch gradient unbiasedness and `p`-variance bound**: proves for `b ≥ 1` independent and
  identically distributed samples satisfying `StochasticGradAssumption` that `miniBatchGrad` is
  unbiased and satisfies
  `pVariance p μ (fun ω ↦ miniBatchGrad b g (ξ ω) W) ≤ 2 ^ (2 - p) * σ ^ p / (b : ℝ) ^ (p - 1)`,
  along with `L¹` noise and filtration-conditioned bounds for `StochasticBatchProcess`.

## Main declarations

- `rpow_one_add_le_sq`, `pVariance_le_rpow_second_moment`
- `exampleSigma`, `exampleSigma_nonneg`, `example_grad_norm_sq_le`,
  `example_discrete_uniform_unbiased`, `example_discrete_uniform_pVariance_le`,
  `example_discrete_uniform_assumption`
- `hilbert_norm_add_rpow_le`, `hilbert_norm_add_rpow_le_unified`
- `miniBatchGrad_integrable`, `miniBatchGrad_unbiased`, `miniBatchGrad_noise_rpow_integrable`,
  `miniBatchGrad_pVariance_le`, `miniBatchGrad_norm_noise_integral_le`
- `miniBatchGrad_condExp_eq`, `miniBatchGrad_condPVariance_le`, `miniBatchGrad_condNorm_le`,
  `miniBatchGrad_condExp_inner_noise_eq_zero`

## Source correspondence

- `\label{exp:1}`, `\eqref{descent}`, `\eqref{young}`, `\eqref{norm_nabla_f_i}`,
  `\eqref{p_variance_exp}`, `\eqref{expan_1}`, `\eqref{repeat_1}` in
  `iiduka2026_v1.tex` (`arXiv:2603.15059v2`, Section 2.2–2.3).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15059

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius
open scoped Papers.arxiv_2603_15059

private def frobeniusInnerBilin {m n : Type*} [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun B ↦ ⟪A, B⟫_ℝ
          map_add' := fun B₁ B₂ ↦ inner_add_right A B₁ B₂
          map_smul' := fun c B ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, frobenius_inner_smul_right] }
      map_add' := fun A₁ A₂ ↦ by
        ext B
        exact inner_add_left A₁ A₂ B
      map_smul' := fun c A ↦ by
        ext B
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, frobenius_inner_smul_left] }
    1 (fun A B ↦ by
      rw [Real.norm_eq_abs, one_mul]
      exact abs_real_inner_le_norm A B)

private theorem frobeniusInnerBilin_apply {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : frobeniusInnerBilin A B = ⟪A, B⟫_ℝ :=
  rfl

/-! ### Young's inequality, `p`-variance second-moment bound, and discrete uniform sampling -/

section DiscreteUniformExample

/-- Weighted Young inequality `r ^ (1 + ν) ≤ ((1 + ν) / 2) * r ^ 2 + (1 - ν) / 2` for `r ≥ 0` and
`ν ∈ [0, 1]`. -/
theorem rpow_one_add_le_sq {r ν : ℝ} (hr : 0 ≤ r) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    r ^ (1 + ν) ≤ (1 + ν) / 2 * r ^ 2 + (1 - ν) / 2 := by
  have hw1 : 0 ≤ (1 + ν) / 2 := by linarith
  have hw2 : 0 ≤ (1 - ν) / 2 := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (sq_nonneg r) zero_le_one (by ring)
  have hlhs : (r ^ 2) ^ ((1 + ν) / 2) * (1 : ℝ) ^ ((1 - ν) / 2) = r ^ (1 + ν) := by
    rw [Real.one_rpow, mul_one, ← Real.rpow_two r, ← Real.rpow_mul hr]
    congr 1
    ring
  rw [hlhs, mul_one] at hgm
  exact hgm

private theorem rpow_le_one_add_rpow_of_le {r q p : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hqp : q ≤ p) :
    r ^ q ≤ 1 + r ^ p := by
  by_cases hr1 : r ≤ 1
  · have hle1 : r ^ q ≤ 1 := Real.rpow_le_one hr hr1 hq
    linarith [Real.rpow_nonneg hr p]
  · have h1r : 1 ≤ r := le_of_not_ge hr1
    linarith [Real.rpow_le_rpow_of_exponent_le h1r hqp]

/-- On any probability space, for `p ∈ (0, 2]` and any square-integrable random matrix `X`, the
`p`-variance satisfies `pVariance p μ X ≤ (∫ ω, ‖X ω‖ ^ 2 ∂μ) ^ (p / 2)`. -/
theorem pVariance_le_rpow_second_moment {m n Ω : Type*} [Fintype m] [Fintype n]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ}
    (hp0 : 0 < p) (hp2 : p ≤ 2) {X : Ω → Matrix m n ℝ}
    (hX : Integrable X μ) (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    pVariance p μ X ≤ (∫ ω, ‖X ω‖ ^ 2 ∂μ) ^ (p / 2) := by
  set mean : Matrix m n ℝ := ∫ ω, X ω ∂μ
  let Y : Ω → ℝ := fun ω ↦ ‖X ω - mean‖ ^ 2
  have hinner_eq : (fun ω ↦ ⟪X ω, mean⟫_ℝ) = fun ω ↦ frobeniusInnerBilin mean (X ω) := by
    ext ω
    rw [frobeniusInnerBilin_apply, real_inner_comm]
  have hinner_int : Integrable (fun ω ↦ ⟪X ω, mean⟫_ℝ) μ := by
    rw [hinner_eq]
    exact (frobeniusInnerBilin mean).integrable_comp hX
  have hsub_int : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - 2 * ⟪X ω, mean⟫_ℝ) μ :=
    hX2.sub (hinner_int.const_mul 2)
  have hY_eq : Y = fun ω ↦ (‖X ω‖ ^ 2 - 2 * ⟪X ω, mean⟫_ℝ) + ‖mean‖ ^ 2 := by
    ext ω
    exact norm_sub_sq_real (X ω) mean
  have hY_int : Integrable Y μ := by
    rw [hY_eq]
    exact hsub_int.add (integrable_const _)
  have hY_int_le : ∫ ω, Y ω ∂μ ≤ ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
    have hinner_val : ∫ ω, ⟪X ω, mean⟫_ℝ ∂μ = ‖mean‖ ^ 2 := by
      rw [hinner_eq]
      refine ((frobeniusInnerBilin mean).integral_comp_comm hX).trans ?_
      change ⟪mean, mean⟫_ℝ = ‖mean‖ ^ 2
      exact real_inner_self_eq_norm_sq mean
    have hexp : ∫ ω, Y ω ∂μ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) - ‖mean‖ ^ 2 := by
      rw [hY_eq, integral_add hsub_int (integrable_const _),
        integral_sub hX2 (hinner_int.const_mul 2), integral_const_mul, hinner_val,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    linarith [sq_nonneg ‖mean‖]
  let g : ℝ → ℝ := fun t ↦ t ^ (p / 2)
  have hconc : ConcaveOn ℝ (Set.Ici 0) g :=
    Real.concaveOn_rpow (by positivity) (by linarith)
  have hcont : ContinuousOn g (Set.Ici 0) :=
    (Real.continuous_rpow_const (by positivity)).continuousOn
  have hgY_eq : (fun ω ↦ g (Y ω)) = fun ω ↦ ‖X ω - mean‖ ^ p := by
    ext ω
    dsimp only [g, Y]
    rw [← Real.rpow_two ‖X ω - mean‖, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  have hgY_int : Integrable (fun ω ↦ g (Y ω)) μ := by
    rw [hgY_eq]
    have hasm : AEStronglyMeasurable (fun ω ↦ ‖X ω - mean‖ ^ p) μ := by
      have hnorm : AEStronglyMeasurable (fun ω ↦ ‖X ω - mean‖) μ :=
        (hX.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
      exact (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable hnorm
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hY_int) hasm (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    change ‖X ω - mean‖ ^ p ≤ 1 + ‖X ω - mean‖ ^ 2
    rw [← Real.rpow_two]
    exact rpow_le_one_add_rpow_of_le (norm_nonneg (X ω - mean)) hp0.le hp2
  have hjensen : ∫ ω, g (Y ω) ∂μ ≤ g (∫ ω, Y ω ∂μ) :=
    hconc.le_map_integral hcont isClosed_Ici (ae_of_all μ fun _ ↦ sq_nonneg _) hY_int hgY_int
  rw [pVariance_apply, ← hgY_eq]
  exact hjensen.trans (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hY_int_le
    (by positivity))

/-- Noise scale constant $\sigma$ for uniform sampling over `Fin N` under per-sample
`(ν, L i)`-Hölder smoothness with `L i < 2 * (L i) ^ ν` and upper bounds `fStarStar i`. -/
def exampleSigma {N : ℕ} (ν : ℝ) (L fStar fStarStar : Fin N → ℝ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N,
    (2 * (L i) ^ (1 + ν) * (fStarStar i - fStar i) / (2 * (L i) ^ ν - L i) +
      (1 - ν) * L i / ((1 + ν) * (2 * (L i) ^ ν - L i))))

/-- Definitional unfolding of `exampleSigma`. -/
theorem exampleSigma_def {N : ℕ} (ν : ℝ) (L fStar fStarStar : Fin N → ℝ) :
    exampleSigma ν L fStar fStarStar =
      Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N,
        (2 * (L i) ^ (1 + ν) * (fStarStar i - fStar i) / (2 * (L i) ^ ν - L i) +
          (1 - ν) * L i / ((1 + ν) * (2 * (L i) ^ ν - L i)))) := by
  rfl

/-- Evaluation of `exampleSigma`. -/
@[simp, grind =]
theorem exampleSigma_apply {N : ℕ} (ν : ℝ) (L fStar fStarStar : Fin N → ℝ) :
    exampleSigma ν L fStar fStarStar =
      Real.sqrt ((N : ℝ)⁻¹ * ∑ i : Fin N,
        (2 * (L i) ^ (1 + ν) * (fStarStar i - fStar i) / (2 * (L i) ^ ν - L i) +
          (1 - ν) * L i / ((1 + ν) * (2 * (L i) ^ ν - L i)))) := by
  rfl

/-- Nonnegativity of `exampleSigma`. -/
theorem exampleSigma_nonneg {N : ℕ} (ν : ℝ) (L fStar fStarStar : Fin N → ℝ) :
    0 ≤ exampleSigma ν L fStar fStarStar :=
  Real.sqrt_nonneg _

/-- Per-component squared gradient norm bound under `(ν, L i)`-Hölder smoothness, upper bound
`f i W ≤ fStarStar i`, and `L i < 2 * (L i) ^ ν`. -/
theorem example_grad_norm_sq_le {m n : Type*} [Fintype m] [Fintype n] {N : ℕ} {ν : ℝ}
    {L : Fin N → ℝ} {f : Fin N → Matrix m n ℝ → ℝ}
    {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ} {fStar fStarStar : Fin N → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hUpper : ∀ i : Fin N, ∀ W : Matrix m n ℝ, f i W ≤ fStarStar i)
    (hL : ∀ i : Fin N, L i < 2 * (L i) ^ ν) (i : Fin N) (W : Matrix m n ℝ) :
    ‖grad i W‖ ^ 2 ≤
      2 * (L i) ^ (1 + ν) * (fStarStar i - fStar i) / (2 * (L i) ^ ν - L i) +
        (1 - ν) * L i / ((1 + ν) * (2 * (L i) ^ ν - L i)) := by
  set gW := grad i W
  have hLi : 0 < L i := hA.L_pos i
  have hν0 : 0 < ν := hA.nu_pos
  have hν1 : ν ≤ 1 := hA.nu_le_one
  have h1ν : 0 < 1 + ν := by linarith
  have hLnu_pos : 0 < (L i) ^ ν := Real.rpow_pos_of_pos hLi ν
  have hdenom : 0 < 2 * (L i) ^ ν - L i := sub_pos.mpr (hL i)
  let W₁ : Matrix m n ℝ := W - (L i)⁻¹ • gW
  have hsub : W₁ - W = (-(L i)⁻¹) • gW := by
    dsimp only [W₁]
    rw [sub_sub_cancel_left, neg_smul]
  have hdesc := holder_descent_ineq hA i W₁ W
  have hlow : fStar i ≤ f i W₁ := hA.lower_bound i W₁
  have hup : f i W ≤ fStarStar i := hUpper i W
  have hinner : ⟪gW, W₁ - W⟫_ℝ = -(L i)⁻¹ * ‖gW‖ ^ 2 := by
    rw [hsub, frobenius_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm_curv : (L i / (1 + ν)) * ‖W₁ - W‖ ^ (1 + ν) =
      1 / ((1 + ν) * (L i) ^ ν) * ‖gW‖ ^ (1 + ν) := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hLi),
      Real.mul_rpow (inv_nonneg.mpr hLi.le) (norm_nonneg gW), Real.inv_rpow hLi.le]
    have hpow : (L i) ^ (1 + ν) = L i * (L i) ^ ν := by
      rw [Real.rpow_add hLi, Real.rpow_one, mul_comm]
    rw [hpow]
    field_simp [hLi.ne', h1ν.ne', hLnu_pos.ne']
  have hyoung := rpow_one_add_le_sq (norm_nonneg gW) hν0.le hν1
  have hc_pos : 0 ≤ 1 / ((1 + ν) * (L i) ^ ν) := by positivity
  have hstep1 : fStar i ≤ fStarStar i - (L i)⁻¹ * ‖gW‖ ^ 2 +
      1 / ((1 + ν) * (L i) ^ ν) * ((1 + ν) / 2 * ‖gW‖ ^ 2 + (1 - ν) / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hyoung hc_pos
    rw [hinner, hnorm_curv] at hdesc
    linarith
  have hL1nu : (L i) ^ (1 + ν) = L i * (L i) ^ ν := by
    rw [Real.rpow_add hLi, Real.rpow_one, mul_comm]
  have hscale_pos : 0 ≤ 2 * (L i * (L i) ^ ν) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hstep1 hscale_pos
  have hrhs_simp : 2 * (L i * (L i) ^ ν) *
      (fStarStar i - (L i)⁻¹ * ‖gW‖ ^ 2 +
        1 / ((1 + ν) * (L i) ^ ν) * ((1 + ν) / 2 * ‖gW‖ ^ 2 + (1 - ν) / 2)) =
      2 * (L i) ^ (1 + ν) * fStarStar i - (2 * (L i) ^ ν - L i) * ‖gW‖ ^ 2 +
        (1 - ν) * L i / (1 + ν) := by
    rw [hL1nu]
    field_simp [hLi.ne', h1ν.ne', hLnu_pos.ne']
    ring
  rw [hrhs_simp, ← hL1nu] at hscaled
  have h_rearranged : (2 * (L i) ^ ν - L i) * ‖gW‖ ^ 2 ≤
      2 * (L i) ^ (1 + ν) * (fStarStar i - fStar i) + (1 - ν) * L i / (1 + ν) := by
    linarith
  rw [← le_div_iff₀' hdenom] at h_rearranged
  refine h_rearranged.trans_eq ?_
  field_simp [hdenom.ne', h1ν.ne']

/-- Under uniform sampling `Measure.uniformOfFinset Finset.univ` over `Fin N`, the component
gradient `i ↦ grad i W` has expectation `ermGrad grad W`. -/
theorem example_discrete_uniform_unbiased {m n : Type*} [Fintype m] [Fintype n] {N : ℕ}
    (grad : Fin N → Matrix m n ℝ → Matrix m n ℝ) (W : Matrix m n ℝ) :
    (∫ i, grad i W ∂Measure.uniformOfFinset (Finset.univ : Finset (Fin N))) =
      ermGrad grad W := by
  rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.integral_uniformOn_finset,
    Finset.card_univ, Fintype.card_fin, ermGrad_apply]

private theorem integrable_matrix_of_finite {m n α : Type*} [Fintype m] [Fintype n] [Finite α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (φ : α → Matrix m n ℝ) :
    Integrable φ μ := by
  let _ : Fintype α := Fintype.ofFinite α
  have hsm : StronglyMeasurable φ :=
    stronglyMeasurable_of_measurable_matrix (measurable_of_finite φ)
  have hg : Integrable (fun _ : α ↦ ∑ j : α, ‖φ j‖) μ := integrable_const _
  exact ⟨hsm.aestronglyMeasurable, hg.hasFiniteIntegral.mono'
    (ae_of_all μ fun i ↦ Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i))⟩

/-- Under `HolderErmAssumption`, upper bounds `f i W ≤ fStarStar i`, `L i < 2 * (L i) ^ ν`, and
`p ∈ (0, 2]`, the `p`-variance of `i ↦ grad i W` under uniform sampling over `Fin N` is bounded by
`(exampleSigma ν L fStar fStarStar) ^ p`. -/
theorem example_discrete_uniform_pVariance_le {m n : Type*} [Fintype m] [Fintype n] {N : ℕ}
    {ν p : ℝ} {L : Fin N → ℝ} {f : Fin N → Matrix m n ℝ → ℝ}
    {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ} {fStar fStarStar : Fin N → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hUpper : ∀ i : Fin N, ∀ W : Matrix m n ℝ, f i W ≤ fStarStar i)
    (hL : ∀ i : Fin N, L i < 2 * (L i) ^ ν) (hp0 : 0 < p) (hp2 : p ≤ 2)
    (W : Matrix m n ℝ) :
    pVariance p (Measure.uniformOfFinset (Finset.univ : Finset (Fin N))) (fun i ↦ grad i W) ≤
      (exampleSigma ν L fStar fStarStar) ^ p := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hA.N_pos
  set μDU : Measure (Fin N) := Measure.uniformOfFinset (Finset.univ : Finset (Fin N))
  have hInt1 : Integrable (fun i : Fin N ↦ grad i W) μDU :=
    integrable_matrix_of_finite (fun i ↦ grad i W)
  have hInt2 : Integrable (fun i : Fin N ↦ ‖grad i W‖ ^ 2) μDU := by
    rw [show μDU = uniformOn (Finset.univ : Finset (Fin N)) from
      (Finset.uniformOn_coe_finset_eq_uniformOfFinset _).symm]
    exact Finset.integrable_uniformOn_finset _ _
  have hpv := pVariance_le_rpow_second_moment hp0 hp2 hInt1 hInt2
  have hint_eq : ∫ i : Fin N, ‖grad i W‖ ^ 2 ∂μDU =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖grad i W‖ ^ 2 := by
    simp only [μDU, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Finset.integral_uniformOn_finset, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let B : Fin N → ℝ := fun i ↦
    2 * (L i) ^ (1 + ν) * (fStarStar i - fStar i) / (2 * (L i) ^ ν - L i) +
      (1 - ν) * L i / ((1 + ν) * (2 * (L i) ^ ν - L i))
  have hsum_le : (N : ℝ)⁻¹ * ∑ i : Fin N, ‖grad i W‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, B i :=
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ example_grad_norm_sq_le hA hUpper hL i W)
      (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hS_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, B i :=
    le_trans (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hsum_le
  have hsigma_pow : (exampleSigma ν L fStar fStarStar) ^ p =
      ((N : ℝ)⁻¹ * ∑ i : Fin N, B i) ^ (p / 2) := by
    rw [exampleSigma_apply, Real.sqrt_eq_rpow, ← Real.rpow_mul hS_nonneg]
    congr 1
    ring
  rw [hsigma_pow]
  refine hpv.trans ?_
  rw [hint_eq]
  exact Real.rpow_le_rpow
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    hsum_le (by positivity)

/-- Uniform sampling over `Fin N` satisfies `StochasticGradAssumption` with noise parameter
`exampleSigma ν L fStar fStarStar` whenever `HolderErmAssumption` holds with upper bounds
`fStarStar i` and `L i < 2 * (L i) ^ ν` for `p ∈ (1, 2]`. -/
theorem example_discrete_uniform_assumption {m n : Type*} [Fintype m] [Fintype n] {N : ℕ}
    {ν p : ℝ} {L : Fin N → ℝ} {f : Fin N → Matrix m n ℝ → ℝ}
    {grad : Fin N → Matrix m n ℝ → Matrix m n ℝ} {fStar fStarStar : Fin N → ℝ}
    (hA : HolderErmAssumption ν L f grad fStar)
    (hUpper : ∀ i : Fin N, ∀ W : Matrix m n ℝ, f i W ≤ fStarStar i)
    (hL : ∀ i : Fin N, L i < 2 * (L i) ^ ν) (hp1 : 1 < p) (hp2 : p ≤ 2) :
    StochasticGradAssumption (Measure.uniformOfFinset (Finset.univ : Finset (Fin N)))
      p (exampleSigma ν L fStar fStarStar) (ermGrad grad) (fun i W ↦ grad i W) id := by
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hA.N_pos
  refine
    { isProb := inferInstance
      one_lt_p := hp1
      p_le_two := hp2
      sigma_nonneg := exampleSigma_nonneg ν L fStar fStarStar
      measurable_xi := measurable_id
      measurable_g := fun W ↦ measurable_of_finite (fun i ↦ grad i W)
      integrable_g := fun W ↦ integrable_matrix_of_finite (fun i ↦ grad i W)
      integrable_noise_rpow := fun W ↦ by
        rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
        exact Finset.integrable_uniformOn_finset _ _
      unbiased := fun W ↦ example_discrete_uniform_unbiased grad W
      pVariance_le := fun W ↦
        example_discrete_uniform_pVariance_le hA hUpper hL (zero_lt_one.trans hp1) hp2 W }

end DiscreteUniformExample

/-! ### Hilbert-space `p`-moment inequality (`p ∈ [1, 2]`) -/

section HilbertPMoment

private theorem rpow_le_tangent {t t₀ q : ℝ} (ht : 0 ≤ t) (ht₀ : 0 < t₀)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    t ^ q ≤ t₀ ^ q + q * t₀ ^ (q - 1) * (t - t₀) := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hq0 (sub_nonneg.mpr hq1) ht ht₀.le (by ring)
  have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_nonneg ht₀.le (q - 1))
  have hlhs : t ^ q * t₀ ^ (1 - q) * t₀ ^ (q - 1) = t ^ q := by
    rw [mul_assoc, ← Real.rpow_add ht₀, show (1 - q) + (q - 1) = (0 : ℝ) by ring,
      Real.rpow_zero, mul_one]
  have ht0_pow : t₀ * t₀ ^ (q - 1) = t₀ ^ q := by
    have h1 : t₀ ^ (1 : ℝ) * t₀ ^ (q - 1) = t₀ ^ q := by
      rw [← Real.rpow_add ht₀]
      congr 1
      ring
    rwa [Real.rpow_one] at h1
  have hrhs : (q * t + (1 - q) * t₀) * t₀ ^ (q - 1) =
      t₀ ^ q + q * t₀ ^ (q - 1) * (t - t₀) := by
    set c : ℝ := t₀ ^ (q - 1)
    have hc : t₀ * c = t₀ ^ q := ht0_pow
    linear_combination hc
  rwa [hlhs, hrhs] at hmul

private theorem rpow_sub_one_add_mul_le {p r : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hr2 : 2 ≤ r) :
    (r - 1) ^ p + p * r ≤ 1 + 2 ^ (2 - p) * r ^ p := by
  let φ : ℝ → ℝ := fun x ↦ 1 + 2 ^ (2 - p) * x ^ p - (x - 1) ^ p - p * x
  let φ' : ℝ → ℝ := fun x ↦ p * (2 ^ (2 - p) * x ^ (p - 1) - (x - 1) ^ (p - 1) - 1)
  have hcont : ContinuousOn φ (Set.Ici 2) := by
    refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (continuousOn_const.mul continuousOn_id)
    · exact continuousOn_const.add
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
          Or.inl (by linarith [Set.mem_Ici.mp hx])))
    · exact ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun x hx ↦
        Or.inl (by linarith [Set.mem_Ici.mp hx])
  have hderiv : ∀ x ∈ interior (Set.Ici (2 : ℝ)),
      HasDerivWithinAt φ (φ' x) (interior (Set.Ici 2)) x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx_pos : (0 : ℝ) < x := by linarith [Set.mem_Ioi.mp hx]
    have hx1_pos : (0 : ℝ) < x - 1 := by linarith [Set.mem_Ioi.mp hx]
    have hd1 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx_pos.ne')).const_mul (2 ^ (2 - p))
    have hd2 := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx1_pos.ne')).comp x
      ((hasDerivAt_id x).sub_const 1)
    have hd3 := (hasDerivAt_id x).const_mul p
    have hd := ((hd1.const_add 1).sub hd2).sub hd3
    have hval : 2 ^ (2 - p) * (p * x ^ (p - 1)) - p * (x - 1) ^ (p - 1) * 1 - p * 1 = φ' x := by
      dsimp only [φ']
      ring
    rw [hval] at hd
    exact hd.hasDerivWithinAt
  have hderiv_nonneg : ∀ x ∈ interior (Set.Ici (2 : ℝ)), 0 ≤ φ' x := by
    intro x hx
    rw [interior_Ici] at hx
    have hx2 : (2 : ℝ) < x := Set.mem_Ioi.mp hx
    have hconc := Real.concaveOn_rpow (by linarith : 0 ≤ p - 1) (by linarith : p - 1 ≤ 1)
    have hj := hconc.2 (Set.mem_Ici.mpr (by linarith : 0 ≤ x - 1))
      (Set.mem_Ici.mpr zero_le_one) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at hj
    have hmid : 1 / 2 * (x - 1) + 1 / 2 = x / 2 := by ring
    rw [hmid, Real.div_rpow (by linarith) zero_le_two] at hj
    have hmul2 := mul_le_mul_of_nonneg_left hj zero_le_two
    have hrhs_eq : 2 * (x ^ (p - 1) / 2 ^ (p - 1)) = 2 ^ (2 - p) * x ^ (p - 1) := by
      have h2pow : (2 : ℝ) ^ (2 - p) * 2 ^ (p - 1) = 2 := by
        rw [← Real.rpow_add zero_lt_two, show (2 - p) + (p - 1) = (1 : ℝ) by ring, Real.rpow_one]
      have h2ne : (2 : ℝ) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
      calc 2 * (x ^ (p - 1) / 2 ^ (p - 1))
          = (2 ^ (2 - p) * 2 ^ (p - 1)) * (x ^ (p - 1) / 2 ^ (p - 1)) := by rw [h2pow]
        _ = 2 ^ (2 - p) * x ^ (p - 1) := by field_simp [h2ne]
    rw [hrhs_eq] at hmul2
    have hinner_ge : 0 ≤ 2 ^ (2 - p) * x ^ (p - 1) - (x - 1) ^ (p - 1) - 1 := by linarith
    exact mul_nonneg (by linarith) hinner_ge
  have hmono : MonotoneOn φ (Set.Ici 2) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 2) hcont hderiv hderiv_nonneg
  have hφ2 : 0 ≤ φ 2 := by
    dsimp only [φ]
    have h2p : (2 : ℝ) ^ (2 - p) * 2 ^ p = 4 := by
      rw [← Real.rpow_add zero_lt_two, show (2 - p) + p = (2 : ℝ) by ring]
      norm_num
    have h1p : (2 - 1 : ℝ) ^ p = 1 := by norm_num
    linarith
  have hφr : 0 ≤ φ r := hφ2.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr2) hr2)
  dsimp only [φ] at hφr
  linarith

private theorem hilbert_unit_norm_add_rpow_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {x : E} (hx : ‖x‖ = 1) (y : E) :
    ‖x + y‖ ^ p ≤ 1 + 2 ^ (2 - p) * ‖y‖ ^ p + p * ⟪x, y⟫_ℝ := by
  set r : ℝ := ‖y‖
  set c : ℝ := ⟪x, y⟫_ℝ
  have hr0 : 0 ≤ r := norm_nonneg y
  have hsq : ‖x + y‖ ^ 2 = 1 + 2 * c + r ^ 2 := by
    rw [norm_add_sq_real, hx]
    ring
  have ht_nonneg : 0 ≤ 1 + 2 * c + r ^ 2 := by
    rw [← hsq]
    exact sq_nonneg _
  have hlhs_eq : ‖x + y‖ ^ p = (1 + 2 * c + r ^ 2) ^ (p / 2) := by
    rw [← hsq, ← Real.rpow_two ‖x + y‖, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    ring
  rw [hlhs_eq]
  by_cases hr2 : r ≤ 2
  · have htan := rpow_le_tangent ht_nonneg zero_lt_one (q := p / 2) (by linarith) (by linarith)
    simp only [Real.one_rpow, mul_one] at htan
    have hquad_le : p / 2 * r ^ 2 ≤ 2 ^ (2 - p) * r ^ p := by
      rcases hr0.eq_or_lt with hr_zero | hr_pos
      · rw [← hr_zero, Real.zero_rpow (by linarith : p ≠ 0)]
        norm_num
      · have hp_half : p / 2 * r ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
        have hr_split : r ^ 2 = r ^ (2 - p) * r ^ p := by
          rw [← Real.rpow_two r, ← Real.rpow_add hr_pos]
          congr 1
          ring
        have hr_pow : r ^ (2 - p) ≤ 2 ^ (2 - p) :=
          Real.rpow_le_rpow hr_pos.le hr2 (by linarith)
        have hmul := mul_le_mul_of_nonneg_right hr_pow (Real.rpow_nonneg hr_pos.le p)
        linarith
    linarith
  · have hr2' : 2 ≤ r := le_of_not_ge hr2
    have hr1_pos : 0 < r - 1 := by linarith
    have ht0_pos : 0 < (r - 1) ^ 2 := sq_pos_of_pos hr1_pos
    have htan := rpow_le_tangent ht_nonneg ht0_pos (q := p / 2) (by linarith) (by linarith)
    have ht0_q : ((r - 1) ^ 2) ^ (p / 2) = (r - 1) ^ p := by
      rw [← Real.rpow_two (r - 1), ← Real.rpow_mul hr1_pos.le]
      congr 1
      ring
    have ht0_qm1 : ((r - 1) ^ 2) ^ (p / 2 - 1) = (r - 1) ^ (p - 2) := by
      rw [← Real.rpow_two (r - 1), ← Real.rpow_mul hr1_pos.le]
      congr 1
      ring
    have hdiff : 1 + 2 * c + r ^ 2 - (r - 1) ^ 2 = 2 * (c + r) := by ring
    rw [ht0_q, ht0_qm1, hdiff] at htan
    have hcs : -r ≤ c := by
      have habs : |c| ≤ 1 * r := by
        rw [← hx]
        exact abs_real_inner_le_norm x y
      linarith [neg_abs_le c]
    have hcr_nonneg : 0 ≤ c + r := by linarith
    have hr1_pow_le : (r - 1) ^ (p - 2) ≤ 1 := by
      have h1_le : 1 ≤ (r - 1) ^ (2 - p) := Real.one_le_rpow (by linarith) (by linarith)
      have hinv : ((r - 1) ^ (2 - p))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1_le
      rwa [← Real.rpow_neg hr1_pos.le, show -(2 - p) = p - 2 by ring] at hinv
    have hlin_le : p / 2 * (r - 1) ^ (p - 2) * (2 * (c + r)) ≤ p * c + p * r := by
      have h1 : p / 2 * (r - 1) ^ (p - 2) * (2 * (c + r)) =
          p * (c + r) * (r - 1) ^ (p - 2) := by ring
      have h2 := mul_le_mul_of_nonneg_left hr1_pow_le
        (mul_nonneg (by linarith : 0 ≤ p) hcr_nonneg)
      linarith
    have htail := rpow_sub_one_add_mul_le hp1 hp2 hr2'
    linarith

/-- Hilbert-space `p`-moment expansion inequality: for any real inner product space `E`,
`p ∈ [1, 2]`, and `u, v : E` with `u ≠ 0`,
`‖u + v‖ ^ p ≤ ‖u‖ ^ p + 2 ^ (2 - p) * ‖v‖ ^ p + p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ`. -/
theorem hilbert_norm_add_rpow_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {u v : E} (hu : u ≠ 0) :
    ‖u + v‖ ^ p ≤ ‖u‖ ^ p + 2 ^ (2 - p) * ‖v‖ ^ p + p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ := by
  set a : ℝ := ‖u‖
  have ha : 0 < a := norm_pos_iff.mpr hu
  let x : E := a⁻¹ • u
  let y : E := a⁻¹ • v
  have hx : ‖x‖ = 1 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne']
  have hunit := hilbert_unit_norm_add_rpow_le hp1 hp2 hx y
  have hap_pos : 0 ≤ a ^ p := Real.rpow_nonneg ha.le p
  have hmul := mul_le_mul_of_nonneg_left hunit hap_pos
  have hlhs : a ^ p * ‖x + y‖ ^ p = ‖u + v‖ ^ p := by
    have hxy : x + y = a⁻¹ • (u + v) := (smul_add a⁻¹ u v).symm
    rw [hxy, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      Real.mul_rpow (inv_nonneg.mpr ha.le) (norm_nonneg _), Real.inv_rpow ha.le, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos ha p).ne', one_mul]
  have hy_pow : a ^ p * ‖y‖ ^ p = ‖v‖ ^ p := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
      Real.mul_rpow (inv_nonneg.mpr ha.le) (norm_nonneg _), Real.inv_rpow ha.le, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos ha p).ne', one_mul]
  have hinner_pow : a ^ p * (p * ⟪x, y⟫_ℝ) = p * a ^ (p - 2) * ⟪u, v⟫_ℝ := by
    dsimp only [x, y]
    rw [real_inner_smul_left, real_inner_smul_right]
    have ha_split : a ^ p * (a⁻¹ * a⁻¹) = a ^ (p - 2) := by
      have ha2 : a ^ (p - 2) * a ^ (2 : ℝ) = a ^ p := by
        rw [← Real.rpow_add ha]
        congr 1
        ring
      rw [Real.rpow_two] at ha2
      rw [← ha2]
      field_simp [ha.ne']
    calc a ^ p * (p * (a⁻¹ * (a⁻¹ * ⟪u, v⟫_ℝ)))
        = p * (a ^ p * (a⁻¹ * a⁻¹)) * ⟪u, v⟫_ℝ := by ring
      _ = p * a ^ (p - 2) * ⟪u, v⟫_ℝ := by rw [ha_split]
  calc ‖u + v‖ ^ p
      = a ^ p * ‖x + y‖ ^ p := hlhs.symm
    _ ≤ a ^ p * (1 + 2 ^ (2 - p) * ‖y‖ ^ p + p * ⟪x, y⟫_ℝ) := hmul
    _ = a ^ p + 2 ^ (2 - p) * (a ^ p * ‖y‖ ^ p) + a ^ p * (p * ⟪x, y⟫_ℝ) := by ring
    _ = ‖u‖ ^ p + 2 ^ (2 - p) * ‖v‖ ^ p + p * ‖u‖ ^ (p - 2) * ⟪u, v⟫_ℝ := by
        rw [hy_pow, hinner_pow]

/-- Zero-safe Hilbert-space `p`-moment expansion inequality valid for all `u, v : E` without
requiring `u ≠ 0`: uses the guarded subgradient `if u = 0 then 0 else (p * ‖u‖ ^ (p - 2)) • u`. -/
theorem hilbert_norm_add_rpow_le_unified {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (u v : E) [Decidable (u = 0)] :
    ‖u + v‖ ^ p ≤
      ‖u‖ ^ p + 2 ^ (2 - p) * ‖v‖ ^ p +
        ⟪if u = 0 then 0 else (p * ‖u‖ ^ (p - 2)) • u, v⟫_ℝ := by
  split_ifs with hu
  · rw [hu, zero_add, norm_zero, Real.zero_rpow (by linarith : p ≠ 0), zero_add,
      inner_zero_left, add_zero]
    have h1 : (1 : ℝ) ≤ 2 ^ (2 - p) := Real.one_le_rpow (by norm_num) (by linarith)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg v) p)
  · rw [real_inner_smul_left]
    exact hilbert_norm_add_rpow_le hp1 hp2 hu

end HilbertPMoment

/-! ### Mini-batch gradient unbiasedness and `p`-variance reduction -/

section MiniBatchVariance

private theorem measurable_matrix_sub {m n α : Type*} [MeasurableSpace α]
    {f₁ f₂ : α → Matrix m n ℝ} (h₁ : Measurable f₁) (h₂ : Measurable f₂) :
    Measurable (fun x ↦ f₁ x - f₂ x) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ h₁.eval_matrix.sub h₂.eval_matrix

private theorem miniBatchGrad_sub_eq {m n Ξ : Type*} {b : ℕ} (hb : 0 < b)
    (g : Ξ → Matrix m n ℝ → Matrix m n ℝ) (gradF : Matrix m n ℝ → Matrix m n ℝ)
    (ξ : Fin b → Ξ) (W : Matrix m n ℝ) :
    miniBatchGrad b g ξ W - gradF W =
      (b : ℝ)⁻¹ • ∑ i : Fin b, (g (ξ i) W - gradF W) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [miniBatchGrad_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, ← mul_smul,
    inv_mul_cancel₀ hb_ne, one_smul]

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n]

private theorem stochasticGradAssumption_of_identDistrib {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} {p σ : ℝ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {ξ₀ ξ₁ : Ω → Ξ} (hS : StochasticGradAssumption μ p σ gradF g ξ₀)
    (hξ₁ : Measurable ξ₁) (hmap : μ.map ξ₁ = μ.map ξ₀) :
    StochasticGradAssumption μ p σ gradF g ξ₁ := by
  have hm0 : Measurable ξ₀ := hS.measurable_xi
  have hsm_g : ∀ W₀ : Matrix m n ℝ, StronglyMeasurable (fun x ↦ g x W₀) := fun W₀ ↦
    stronglyMeasurable_of_measurable_matrix (hS.measurable_g W₀)
  have hsm_rpow : ∀ W₀ : Matrix m n ℝ,
      StronglyMeasurable (fun x ↦ ‖g x W₀ - gradF W₀‖ ^ p) := fun W₀ ↦
    (((hsm_g W₀).sub stronglyMeasurable_const).norm.measurable.pow_const p).stronglyMeasurable
  have hint_g : ∀ W₀ : Matrix m n ℝ, Integrable (fun ω ↦ g (ξ₁ ω) W₀) μ := by
    intro W₀
    have h2 : Integrable (fun x ↦ g x W₀) (μ.map ξ₀) :=
      (integrable_map_measure (hsm_g W₀).aestronglyMeasurable hm0.aemeasurable).2
        (hS.integrable_g W₀)
    rw [← hmap] at h2
    exact (integrable_map_measure (hsm_g W₀).aestronglyMeasurable hξ₁.aemeasurable).1 h2
  have hint_rpow : ∀ W₀ : Matrix m n ℝ, Integrable (fun ω ↦ ‖g (ξ₁ ω) W₀ - gradF W₀‖ ^ p) μ := by
    intro W₀
    have h2 : Integrable (fun x ↦ ‖g x W₀ - gradF W₀‖ ^ p) (μ.map ξ₀) :=
      (integrable_map_measure (hsm_rpow W₀).aestronglyMeasurable hm0.aemeasurable).2
        (hS.integrable_noise_rpow W₀)
    rw [← hmap] at h2
    exact (integrable_map_measure (hsm_rpow W₀).aestronglyMeasurable hξ₁.aemeasurable).1 h2
  have hunb : ∀ W₀ : Matrix m n ℝ, (∫ ω, g (ξ₁ ω) W₀ ∂μ) = gradF W₀ := by
    intro W₀
    calc (∫ ω, g (ξ₁ ω) W₀ ∂μ)
        = ∫ x, g x W₀ ∂(μ.map ξ₁) :=
            (integral_map hξ₁.aemeasurable (hsm_g W₀).aestronglyMeasurable).symm
      _ = ∫ x, g x W₀ ∂(μ.map ξ₀) := by rw [hmap]
      _ = ∫ ω, g (ξ₀ ω) W₀ ∂μ := integral_map hm0.aemeasurable (hsm_g W₀).aestronglyMeasurable
      _ = gradF W₀ := hS.unbiased W₀
  refine ⟨hS.isProb, hS.one_lt_p, hS.p_le_two, hS.sigma_nonneg, hξ₁, hS.measurable_g,
    hint_g, hint_rpow, hunb, fun W₀ ↦ ?_⟩
  rw [pVariance_apply, hunb W₀]
  calc (∫ ω, ‖g (ξ₁ ω) W₀ - gradF W₀‖ ^ p ∂μ)
      = ∫ x, ‖g x W₀ - gradF W₀‖ ^ p ∂(μ.map ξ₁) :=
          (integral_map hξ₁.aemeasurable (hsm_rpow W₀).aestronglyMeasurable).symm
    _ = ∫ x, ‖g x W₀ - gradF W₀‖ ^ p ∂(μ.map ξ₀) := by rw [hmap]
    _ = ∫ ω, ‖g (ξ₀ ω) W₀ - gradF W₀‖ ^ p ∂μ :=
          integral_map hm0.aemeasurable (hsm_rpow W₀).aestronglyMeasurable
    _ = pVariance p μ (fun ω ↦ g (ξ₀ ω) W₀) := (hS.pVariance_eq_integral W₀).symm
    _ ≤ σ ^ p := hS.pVariance_le W₀

/-- Integrability of `miniBatchGrad b g (ξ ·) W` for identically distributed mini-batch samples
satisfying `StochasticGradAssumption`. -/
theorem miniBatchGrad_integrable {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {p σ : ℝ} {b : ℕ} (hb : 0 < b)
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {ξ : Ω → Fin b → Ξ} (hξ_meas : Measurable ξ)
    (hξ_ident : ∀ i : Fin b, μ.map (fun ω ↦ ξ ω i) = μ.map (fun ω ↦ ξ ω ⟨0, hb⟩))
    (hS : StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ ω ⟨0, hb⟩))
    (W : Matrix m n ℝ) :
    Integrable (fun ω ↦ miniBatchGrad b g (ξ ω) W) μ := by
  simp only [miniBatchGrad_apply]
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).smul (b : ℝ)⁻¹
  exact (stochasticGradAssumption_of_identDistrib hS
    ((measurable_pi_apply i).comp hξ_meas) (hξ_ident i)).integrable_g W

/-- Unbiasedness of `miniBatchGrad`: `∫ ω, miniBatchGrad b g (ξ ω) W ∂μ = gradF W` for `b ≥ 1`
identically distributed samples satisfying `StochasticGradAssumption`. -/
theorem miniBatchGrad_unbiased {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {p σ : ℝ} {b : ℕ} (hb : 0 < b)
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {ξ : Ω → Fin b → Ξ} (hξ_meas : Measurable ξ)
    (hξ_ident : ∀ i : Fin b, μ.map (fun ω ↦ ξ ω i) = μ.map (fun ω ↦ ξ ω ⟨0, hb⟩))
    (hS : StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ ω ⟨0, hb⟩))
    (W : Matrix m n ℝ) :
    (∫ ω, miniBatchGrad b g (ξ ω) W ∂μ) = gradF W := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hSi : ∀ i : Fin b, StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ ω i) := fun i ↦
    stochasticGradAssumption_of_identDistrib hS ((measurable_pi_apply i).comp hξ_meas) (hξ_ident i)
  simp only [miniBatchGrad_apply]
  rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦ (hSi i).integrable_g W]
  simp only [fun i ↦ (hSi i).unbiased W, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ← mul_smul]
  rw [inv_mul_cancel₀ hb_ne, one_smul]

private theorem norm_add_rpow_le_two_rpow {E : Type*} [SeminormedAddCommGroup E]
    {p : ℝ} (hp0 : 0 ≤ p) (u v : E) :
    ‖u + v‖ ^ p ≤ 2 ^ p * (‖u‖ ^ p + ‖v‖ ^ p) := by
  rcases le_total ‖u‖ ‖v‖ with huv | hvu
  · have h1 : ‖u + v‖ ≤ 2 * ‖v‖ := by linarith [norm_add_le u v]
    have h2 : ‖u + v‖ ^ p ≤ (2 * ‖v‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) h1 hp0
    rw [Real.mul_rpow zero_le_two (norm_nonneg _)] at h2
    linarith [mul_nonneg (Real.rpow_nonneg zero_le_two p) (Real.rpow_nonneg (norm_nonneg u) p)]
  · have h1 : ‖u + v‖ ≤ 2 * ‖u‖ := by linarith [norm_add_le u v]
    have h2 : ‖u + v‖ ^ p ≤ (2 * ‖u‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) h1 hp0
    rw [Real.mul_rpow zero_le_two (norm_nonneg _)] at h2
    linarith [mul_nonneg (Real.rpow_nonneg zero_le_two p) (Real.rpow_nonneg (norm_nonneg v) p)]

private theorem finset_sum_noise_rpow_bound {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {p σ : ℝ} {b : ℕ} (hb : 0 < b)
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {ξ : Ω → Fin b → Ξ} (hξ_meas : Measurable ξ)
    (hξ_indep : iIndepFun (fun i ω ↦ ξ ω i) μ)
    (hξ_ident : ∀ i : Fin b, μ.map (fun ω ↦ ξ ω i) = μ.map (fun ω ↦ ξ ω ⟨0, hb⟩))
    (hS : StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ ω ⟨0, hb⟩))
    (W : Matrix m n ℝ) (S : Finset (Fin b)) :
    Integrable (fun ω ↦ ‖∑ i ∈ S, (g (ξ ω i) W - gradF W)‖ ^ p) μ ∧
      (∫ ω, ‖∑ i ∈ S, (g (ξ ω i) W - gradF W)‖ ^ p ∂μ) ≤
        (S.card : ℝ) * 2 ^ (2 - p) * σ ^ p := by
  classical
  have _ : IsProbabilityMeasure μ := hS.isProb
  have hp1 : 1 < p := hS.one_lt_p
  have hp2 : p ≤ 2 := hS.p_le_two
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hSi : ∀ i : Fin b, StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ ω i) := fun i ↦
    stochasticGradAssumption_of_identDistrib hS ((measurable_pi_apply i).comp hξ_meas) (hξ_ident i)
  let Z : Fin b → Ω → Matrix m n ℝ := fun i ω ↦ g (ξ ω i) W - gradF W
  have hZ_meas : ∀ i : Fin b, Measurable (Z i) := fun i ↦
    measurable_matrix_sub ((hS.measurable_g W).comp ((measurable_pi_apply i).comp hξ_meas))
      measurable_const
  have hZ_int : ∀ i : Fin b, Integrable (Z i) μ := fun i ↦
    ((hSi i).integrable_g W).sub (integrable_const (gradF W))
  have hZ_mean : ∀ i : Fin b, (∫ ω, Z i ω ∂μ) = 0 := fun i ↦ by
    dsimp only [Z]
    rw [integral_sub ((hSi i).integrable_g W) (integrable_const _), (hSi i).unbiased W,
      integral_const, probReal_univ, one_smul, sub_self]
  have hZ_rpow_int : ∀ i : Fin b, Integrable (fun ω ↦ ‖Z i ω‖ ^ p) μ := fun i ↦
    (hSi i).integrable_noise_rpow W
  have hZ_rpow_le : ∀ i : Fin b, (∫ ω, ‖Z i ω‖ ^ p ∂μ) ≤ σ ^ p := fun i ↦ by
    rw [← (hSi i).pVariance_eq_integral W]
    exact (hSi i).pVariance_le W
  let Φ : Matrix m n ℝ → Matrix m n ℝ :=
    fun M ↦ if M = 0 then 0 else (p * ‖M‖ ^ (p - 2)) • M
  have hΦ_meas : Measurable Φ := by
    have hnorm_m : Measurable (fun M : Matrix m n ℝ ↦ ‖M‖) :=
      (stronglyMeasurable_of_measurable_matrix measurable_id).norm.measurable
    have hcoef_m : Measurable (fun M : Matrix m n ℝ ↦ p * ‖M‖ ^ (p - 2)) :=
      measurable_const.mul (hnorm_m.pow_const (p - 2))
    have hsmul_m : Measurable (fun M : Matrix m n ℝ ↦ (p * ‖M‖ ^ (p - 2)) • M) :=
      Measurable.of_eval_matrix _ fun a b' ↦ hcoef_m.mul Matrix.measurable_apply
    exact Measurable.ite isClosed_singleton.measurableSet measurable_const hsmul_m
  have hΦ_norm : ∀ M : Matrix m n ℝ, ‖Φ M‖ = p * ‖M‖ ^ (p - 1) := by
    intro M
    dsimp only [Φ]
    split_ifs with hM
    · rw [hM, norm_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero]
    · have hM_pos : 0 < ‖M‖ := norm_pos_iff.mpr hM
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
      congr 1
      have hpow : ‖M‖ ^ (p - 2) * ‖M‖ ^ (1 : ℝ) = ‖M‖ ^ (p - 1) := by
        rw [← Real.rpow_add hM_pos]
        congr 1
        ring
      rwa [Real.rpow_one] at hpow
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, norm_zero, Real.zero_rpow hp0.ne', Finset.card_empty,
      Nat.cast_zero, zero_mul, integral_zero]
    exact ⟨integrable_zero _ _ _, le_rfl⟩
  | @insert j S hj ih =>
    obtain ⟨hU_rpow_int, hU_rpow_le⟩ := ih
    let U : Ω → Matrix m n ℝ := fun ω ↦ ∑ i ∈ S, Z i ω
    change Integrable (fun ω ↦ ‖∑ i ∈ insert j S, Z i ω‖ ^ p) μ ∧
      (∫ ω, ‖∑ i ∈ insert j S, Z i ω‖ ^ p ∂μ) ≤ ((insert j S).card : ℝ) * 2 ^ (2 - p) * σ ^ p
    have hsum_eq : (fun ω ↦ ‖∑ i ∈ insert j S, Z i ω‖ ^ p) = fun ω ↦ ‖U ω + Z j ω‖ ^ p := by
      ext ω
      rw [Finset.sum_insert hj, add_comm]
    rw [hsum_eq]
    have hU_meas : Measurable U :=
      Measurable.of_eval_matrix _ fun a b' ↦ by
        have heq : (fun ω ↦ U ω a b') = fun ω ↦ ∑ i ∈ S, Z i ω a b' := by
          ext ω; simp [U, Matrix.sum_apply]
        rw [heq]
        exact Finset.measurable_fun_sum S fun i _ ↦ (hZ_meas i).eval_matrix
    have hUV_rpow_int : Integrable (fun ω ↦ ‖U ω + Z j ω‖ ^ p) μ := by
      have hUZ_meas : Measurable (fun ω ↦ U ω + Z j ω) :=
        Measurable.of_eval_matrix _ fun a b' ↦ hU_meas.eval_matrix.add (hZ_meas j).eval_matrix
      have hasm : AEStronglyMeasurable (fun ω ↦ ‖U ω + Z j ω‖ ^ p) μ :=
        (((stronglyMeasurable_of_measurable_matrix hUZ_meas).norm.measurable).pow_const
          p).stronglyMeasurable.aestronglyMeasurable
      refine Integrable.mono' ((hU_rpow_int.add (hZ_rpow_int j)).const_mul (2 ^ p)) hasm
        (ae_of_all μ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      exact norm_add_rpow_le_two_rpow hp0.le (U ω) (Z j ω)
    refine ⟨hUV_rpow_int, ?_⟩
    have hΦU_int : Integrable (fun ω ↦ Φ (U ω)) μ := by
      have hasm : AEStronglyMeasurable (fun ω ↦ Φ (U ω)) μ :=
        (stronglyMeasurable_of_measurable_matrix (hΦ_meas.comp hU_meas)).aestronglyMeasurable
      have hg : Integrable (fun ω ↦ p * ((1 : ℝ) + ‖U ω‖ ^ p)) μ :=
        ((integrable_const (1 : ℝ)).add hU_rpow_int).const_mul p
      refine ⟨hasm, hg.hasFiniteIntegral.mono' (ae_of_all μ fun ω ↦ ?_)⟩
      rw [hΦ_norm (U ω)]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_one_add_rpow_of_le (norm_nonneg (U ω)) (by linarith) (by linarith)) hp0.le
    have hindep_finset : IndepFun (fun ω (i : S) ↦ ξ ω i)
        (fun ω (i : ({j} : Finset (Fin b))) ↦ ξ ω i) μ :=
      hξ_indep.indepFun_finset S {j} (Finset.disjoint_singleton_right.mpr hj)
        (fun i ↦ (measurable_pi_apply i).comp hξ_meas)
    let fS : (S → Ξ) → Matrix m n ℝ := fun y ↦ Φ (∑ i : S, (g (y i) W - gradF W))
    let jSub : ({j} : Finset (Fin b)) := ⟨j, Finset.mem_singleton_self j⟩
    let fJ : (({j} : Finset (Fin b)) → Ξ) → Matrix m n ℝ :=
      fun y ↦ g (y jSub) W - gradF W
    have hfS_meas : Measurable fS := by
      refine hΦ_meas.comp (Measurable.of_eval_matrix _ fun a b' ↦ ?_)
      have heq : (fun y : S → Ξ ↦ (∑ i : S, (g (y i) W - gradF W)) a b') =
          fun y ↦ ∑ i : S, (g (y i) W - gradF W) a b' := by
        ext y; simp [Matrix.sum_apply]
      rw [heq]
      exact Finset.measurable_fun_sum Finset.univ fun i _ ↦
        (measurable_matrix_sub ((hS.measurable_g W).comp (measurable_pi_apply i))
          measurable_const).eval_matrix
    have hfJ_meas : Measurable fJ :=
      measurable_matrix_sub ((hS.measurable_g W).comp (measurable_pi_apply jSub)) measurable_const
    have hfS_comp : fS ∘ (fun ω (i : S) ↦ ξ ω i) = fun ω ↦ Φ (U ω) := by
      ext ω : 1
      dsimp only [Function.comp_def, fS, U, Z]
      congr 1
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach S fun i ↦ g (ξ ω i) W - gradF W
    have hfJ_comp : fJ ∘ (fun ω (i : ({j} : Finset (Fin b))) ↦ ξ ω i) = Z j := rfl
    have hindep_ΦZ : IndepFun (fun ω ↦ Φ (U ω)) (Z j) μ := by
      rw [← hfS_comp, ← hfJ_comp]
      exact hindep_finset.comp hfS_meas hfJ_meas
    have hentry_eq : ∀ (a : m) (b' : n) (M : Matrix m n ℝ),
        M a b' = frobeniusInnerBilin (Matrix.single a b' (1 : ℝ)) M := fun a b' M ↦ by
      change M a b' = ⟪Matrix.single a b' (1 : ℝ), M⟫_ℝ
      simp [Matrix.single_apply, ite_and]
    have hΦ_ab_int : ∀ (a : m) (b' : n), Integrable (fun ω ↦ Φ (U ω) a b') μ := fun a b' ↦ by
      simp_rw [hentry_eq a b']
      exact (frobeniusInnerBilin (Matrix.single a b' (1 : ℝ))).integrable_comp hΦU_int
    have hZ_ab_int : ∀ (a : m) (b' : n), Integrable (fun ω ↦ Z j ω a b') μ := fun a b' ↦ by
      simp_rw [hentry_eq a b']
      exact (frobeniusInnerBilin (Matrix.single a b' (1 : ℝ))).integrable_comp (hZ_int j)
    have hZ_ab_mean : ∀ (a : m) (b' : n), (∫ ω, Z j ω a b' ∂μ) = 0 := fun a b' ↦ by
      simp_rw [hentry_eq a b']
      refine ((frobeniusInnerBilin (Matrix.single a b' (1 : ℝ))).integral_comp_comm
        (hZ_int j)).trans ?_
      change ⟪Matrix.single a b' (1 : ℝ), ∫ ω, Z j ω ∂μ⟫_ℝ = 0
      rw [hZ_mean j, inner_zero_right]
    have hmul_ab_int : ∀ (a : m) (b' : n),
        Integrable (fun ω ↦ Φ (U ω) a b' * Z j ω a b') μ := fun a b' ↦
      (hindep_ΦZ.comp Matrix.measurable_apply Matrix.measurable_apply).integrable_mul
        (hΦ_ab_int a b') (hZ_ab_int a b')
    have hmul_ab_zero : ∀ (a : m) (b' : n),
        (∫ ω, Φ (U ω) a b' * Z j ω a b' ∂μ) = 0 := fun a b' ↦ by
      have hind := hindep_ΦZ.comp (Matrix.measurable_apply (i := a) (j := b'))
        (Matrix.measurable_apply (i := a) (j := b'))
      have hmul_eq := hind.integral_fun_mul_eq_mul_integral
        (hΦ_ab_int a b').aestronglyMeasurable (hZ_ab_int a b').aestronglyMeasurable
      change (∫ ω, Φ (U ω) a b' * Z j ω a b' ∂μ) =
        (∫ ω, Φ (U ω) a b' ∂μ) * (∫ ω, Z j ω a b' ∂μ) at hmul_eq
      rw [hmul_eq, hZ_ab_mean a b', mul_zero]
    have hinner_sum : (fun ω ↦ ⟪Φ (U ω), Z j ω⟫_ℝ) =
        fun ω ↦ ∑ a : m, ∑ b' : n, Φ (U ω) a b' * Z j ω a b' := by
      ext ω
      exact Matrix.frobenius_real_inner_eq_sum_mul (Φ (U ω)) (Z j ω)
    have hinner_int : Integrable (fun ω ↦ ⟪Φ (U ω), Z j ω⟫_ℝ) μ := by
      rw [hinner_sum]
      exact integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b' _ ↦ hmul_ab_int a b'
    have hinner_zero : (∫ ω, ⟪Φ (U ω), Z j ω⟫_ℝ ∂μ) = 0 := by
      rw [hinner_sum, integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b' _ ↦ hmul_ab_int a b']
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun b' _ ↦ hmul_ab_int a b']
      exact Finset.sum_eq_zero fun b' _ ↦ hmul_ab_zero a b'
    have hptwise : ∀ ω : Ω,
        ‖U ω + Z j ω‖ ^ p ≤
          ‖U ω‖ ^ p + 2 ^ (2 - p) * ‖Z j ω‖ ^ p + ⟪Φ (U ω), Z j ω⟫_ℝ := by
      intro ω
      dsimp only [Φ]
      split_ifs with hU0
      · rw [hU0, zero_add, norm_zero, Real.zero_rpow hp0.ne', zero_add, inner_zero_left, add_zero]
        have h1 : (1 : ℝ) ≤ 2 ^ (2 - p) := Real.one_le_rpow (by norm_num) (by linarith)
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg (Z j ω)) p)
      · rw [frobenius_inner_smul_left]
        exact hilbert_norm_add_rpow_le hp1.le hp2 hU0
    have h12_int : Integrable (fun ω ↦ ‖U ω‖ ^ p + 2 ^ (2 - p) * ‖Z j ω‖ ^ p) μ :=
      hU_rpow_int.add ((hZ_rpow_int j).const_mul (2 ^ (2 - p)))
    have hint_rhs : Integrable
        (fun ω ↦ (‖U ω‖ ^ p + 2 ^ (2 - p) * ‖Z j ω‖ ^ p) + ⟪Φ (U ω), Z j ω⟫_ℝ) μ :=
      h12_int.add hinner_int
    have hint_le := integral_mono hUV_rpow_int hint_rhs hptwise
    rw [integral_add h12_int hinner_int,
      integral_add hU_rpow_int ((hZ_rpow_int j).const_mul (2 ^ (2 - p))), integral_const_mul,
      hinner_zero, add_zero] at hint_le
    rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    have h2pos : 0 ≤ (2 : ℝ) ^ (2 - p) := Real.rpow_nonneg zero_le_two _
    have hZj_scaled := mul_le_mul_of_nonneg_left (hZ_rpow_le j) h2pos
    linarith

/-- `Lᵖ` moment integrability of the mini-batch gradient noise
`miniBatchGrad b g (ξ ω) W - gradF W` for `b ≥ 1` i.i.d. samples satisfying
`StochasticGradAssumption`. -/
theorem miniBatchGrad_noise_rpow_integrable {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {p σ : ℝ} {b : ℕ} (hb : 0 < b)
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {ξ : Ω → Fin b → Ξ} (hξ_meas : Measurable ξ)
    (hξ_indep : iIndepFun (fun i ω ↦ ξ ω i) μ)
    (hξ_ident : ∀ i : Fin b, μ.map (fun ω ↦ ξ ω i) = μ.map (fun ω ↦ ξ ω ⟨0, hb⟩))
    (hS : StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ ω ⟨0, hb⟩))
    (W : Matrix m n ℝ) :
    Integrable (fun ω ↦ ‖miniBatchGrad b g (ξ ω) W - gradF W‖ ^ p) μ := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsum := (finset_sum_noise_rpow_bound hb hξ_meas hξ_indep hξ_ident hS W Finset.univ).1
  have heq : (fun ω ↦ ‖miniBatchGrad b g (ξ ω) W - gradF W‖ ^ p) =
      fun ω ↦ ((b : ℝ) ^ p)⁻¹ * ‖∑ i : Fin b, (g (ξ ω i) W - gradF W)‖ ^ p := by
    ext ω
    rw [miniBatchGrad_sub_eq hb g gradF (ξ ω) W, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
      Real.mul_rpow (inv_nonneg.mpr hb_pos.le) (norm_nonneg _), Real.inv_rpow hb_pos.le]
  rw [heq]
  exact hsum.const_mul _

/-- Boundedness of the `p`-variance of `miniBatchGrad` for `b ≥ 1` i.i.d. samples satisfying
`StochasticGradAssumption`:
`pVariance p μ (fun ω ↦ miniBatchGrad b g (ξ ω) W) ≤ 2 ^ (2 - p) * σ ^ p / (b : ℝ) ^ (p - 1)`. -/
theorem miniBatchGrad_pVariance_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {p σ : ℝ} {b : ℕ} (hb : 0 < b)
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {ξ : Ω → Fin b → Ξ} (hξ_meas : Measurable ξ)
    (hξ_indep : iIndepFun (fun i ω ↦ ξ ω i) μ)
    (hξ_ident : ∀ i : Fin b, μ.map (fun ω ↦ ξ ω i) = μ.map (fun ω ↦ ξ ω ⟨0, hb⟩))
    (hS : StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ ω ⟨0, hb⟩))
    (W : Matrix m n ℝ) :
    pVariance p μ (fun ω ↦ miniBatchGrad b g (ξ ω) W) ≤
      2 ^ (2 - p) * σ ^ p / (b : ℝ) ^ (p - 1) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsum_le := (finset_sum_noise_rpow_bound hb hξ_meas hξ_indep hξ_ident hS W Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin] at hsum_le
  rw [pVariance_apply, miniBatchGrad_unbiased hb hξ_meas hξ_ident hS W]
  have heq : (fun ω ↦ ‖miniBatchGrad b g (ξ ω) W - gradF W‖ ^ p) =
      fun ω ↦ ((b : ℝ) ^ p)⁻¹ * ‖∑ i : Fin b, (g (ξ ω i) W - gradF W)‖ ^ p := by
    ext ω
    rw [miniBatchGrad_sub_eq hb g gradF (ξ ω) W, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
      Real.mul_rpow (inv_nonneg.mpr hb_pos.le) (norm_nonneg _), Real.inv_rpow hb_pos.le]
  rw [heq, integral_const_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Real.rpow_nonneg hb_pos.le p))
  refine hmul.trans_eq ?_
  have hb_split : (b : ℝ) ^ p = (b : ℝ) * (b : ℝ) ^ (p - 1) := by
    have h1 : (b : ℝ) ^ (1 : ℝ) * (b : ℝ) ^ (p - 1) = (b : ℝ) ^ p := by
      rw [← Real.rpow_add hb_pos]
      congr 1
      ring
    rw [Real.rpow_one] at h1
    exact h1.symm
  rw [hb_split]
  have hbp1_ne : (b : ℝ) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hb_pos _).ne'
  field_simp [hb_pos.ne', hbp1_ne]

/-- First-moment mini-batch noise bound obtained from `miniBatchGrad_pVariance_le` via Jensen's
inequality on `t ↦ t ^ (1 / p)`:
`∫ ω, ‖miniBatchGrad b g (ξ ω) W - gradF W‖ ∂μ ≤ 2 ^ ((2 - p) / p) * σ / (b : ℝ) ^ ((p - 1) / p)`.
-/
theorem miniBatchGrad_norm_noise_integral_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {p σ : ℝ} {b : ℕ} (hb : 0 < b)
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {ξ : Ω → Fin b → Ξ} (hξ_meas : Measurable ξ)
    (hξ_indep : iIndepFun (fun i ω ↦ ξ ω i) μ)
    (hξ_ident : ∀ i : Fin b, μ.map (fun ω ↦ ξ ω i) = μ.map (fun ω ↦ ξ ω ⟨0, hb⟩))
    (hS : StochasticGradAssumption μ p σ gradF g (fun ω ↦ ξ ω ⟨0, hb⟩))
    (W : Matrix m n ℝ) :
    (∫ ω, ‖miniBatchGrad b g (ξ ω) W - gradF W‖ ∂μ) ≤
      2 ^ ((2 - p) / p) * σ / (b : ℝ) ^ ((p - 1) / p) := by
  have _ : IsProbabilityMeasure μ := hS.isProb
  have hp1 : 1 < p := hS.one_lt_p
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hσ : 0 ≤ σ := hS.sigma_nonneg
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  let Y : Ω → ℝ := fun ω ↦ ‖miniBatchGrad b g (ξ ω) W - gradF W‖ ^ p
  have hY_int : Integrable Y μ :=
    miniBatchGrad_noise_rpow_integrable hb hξ_meas hξ_indep hξ_ident hS W
  let gpow : ℝ → ℝ := fun t ↦ t ^ (1 / p)
  have hconc : ConcaveOn ℝ (Set.Ici 0) gpow :=
    Real.concaveOn_rpow (by positivity) (div_le_one_of_le₀ hp1.le hp_pos.le)
  have hcont : ContinuousOn gpow (Set.Ici 0) :=
    (Real.continuous_rpow_const (by positivity)).continuousOn
  have hgY_eq : (fun ω ↦ gpow (Y ω)) = fun ω ↦ ‖miniBatchGrad b g (ξ ω) W - gradF W‖ := by
    ext ω
    dsimp only [gpow, Y]
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hgY_int : Integrable (fun ω ↦ gpow (Y ω)) μ := by
    rw [hgY_eq]
    exact ((miniBatchGrad_integrable hb hξ_meas hξ_ident hS W).sub
      (integrable_const (gradF W))).norm
  have hjensen : ∫ ω, gpow (Y ω) ∂μ ≤ gpow (∫ ω, Y ω ∂μ) :=
    hconc.le_map_integral hcont isClosed_Ici
      (ae_of_all μ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hY_int hgY_int
  have hpv : ∫ ω, Y ω ∂μ ≤ 2 ^ (2 - p) * σ ^ p / (b : ℝ) ^ (p - 1) := by
    simpa only [Y, pVariance_apply, miniBatchGrad_unbiased hb hξ_meas hξ_ident hS W] using
      miniBatchGrad_pVariance_le hb hξ_meas hξ_indep hξ_ident hS W
  rw [← hgY_eq]
  refine hjensen.trans ((Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hpv (by positivity)).trans_eq ?_)
  rw [Real.div_rpow (by positivity) (Real.rpow_nonneg hb_pos.le _),
    Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hσ p),
    ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hσ, ← Real.rpow_mul hb_pos.le,
    mul_one_div_cancel hp_pos.ne', Real.rpow_one, mul_one_div, mul_one_div]

end MiniBatchVariance

/-! ### Conditional expectation and conditional `p`-variance bridges for `StochasticBatchProcess` -/

section ConditionalProcessBridges

variable {m n Ω Ξ : Type*} [Fintype m] [Fintype n]

private theorem stronglyMeasurable_miniBatchNoise {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ) :
    StronglyMeasurable
      (fun q : Matrix m n ℝ × (Fin (b t) → Ξ) ↦ miniBatchGrad (b t) g q.2 q.1 - gradF q.1) := by
  let fstM : Matrix m n ℝ × (Fin (b t) → Ξ) → Matrix m n ℝ := Prod.fst
  let sndM : Matrix m n ℝ × (Fin (b t) → Ξ) → Fin (b t) → Ξ := Prod.snd
  refine stronglyMeasurable_of_measurable_matrix (measurable_matrix_sub ?_ ?_)
  · refine Measurable.of_eval_matrix _ fun a b' ↦ ?_
    have heq : (fun q : Matrix m n ℝ × (Fin (b t) → Ξ) ↦ miniBatchGrad (b t) g q.2 q.1 a b') =
        fun q ↦ (b t : ℝ)⁻¹ * ∑ i : Fin (b t), g (q.2 i) q.1 a b' := by
      ext q
      simp [miniBatchGrad_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [heq]
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦ ?_)
    have hg_comp : Measurable (fun q : Matrix m n ℝ × (Fin (b t) → Ξ) ↦ g (q.2 i) q.1) :=
      hP.measurable_g_uncurry.comp
        (((measurable_pi_apply i).comp (show Measurable sndM from measurable_snd)).prodMk
          (show Measurable fstM from measurable_fst))
    exact hg_comp.eval_matrix
  · exact hP.continuous_gradF.measurable.comp (show Measurable fstM from measurable_fst)

private theorem integrable_slice_bounded {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ)
    {E : Type*} [NormedAddCommGroup E]
    {φ : Matrix m n ℝ × (Fin (b t) → Ξ) → E} (hφ : StronglyMeasurable φ)
    (hint_y : ∀ x : Matrix m n ℝ, Integrable (fun ω' ↦ φ (x, ξ t ω')) μ)
    (C : ℝ) (hC : ∀ x : Matrix m n ℝ, (∫ ω', ‖φ (x, ξ t ω')‖ ∂μ) ≤ C) :
    Integrable (fun ω ↦ φ (W t ω, ξ t ω)) μ := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have hξ : Measurable (ξ t) := hP.measurable_xi_amb t
  have _ : IsProbabilityMeasure (μ.map (ξ t)) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr hP.isProb
  refine hP.integrable_comp_past t (hP.measurable_W_past t) hφ hint_y ?_
  let ψ : Matrix m n ℝ → ℝ := fun x ↦ ∫ y, ‖φ (x, y)‖ ∂(μ.map (ξ t))
  have hψ_sm : StronglyMeasurable ψ := hφ.norm.integral_prod_right'
  have hψ_eq : (fun ω ↦ ∫ ω', ‖φ (W t ω, ξ t ω')‖ ∂μ) = fun ω ↦ ψ (W t ω) := by
    ext ω
    have hsm : StronglyMeasurable (fun y : Fin (b t) → Ξ ↦ ‖φ (W t ω, y)‖) :=
      hφ.norm.comp_measurable (measurable_const.prodMk measurable_id)
    exact (integral_map hξ.aemeasurable hsm.aestronglyMeasurable).symm
  rw [hψ_eq]
  refine Integrable.mono' (integrable_const (max C 0))
    (hψ_sm.comp_measurable (hP.measurable_W t)).aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
  have hnn : 0 ≤ ψ (W t ω) := integral_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg hnn, ← congr_fun hψ_eq ω]
  exact (hC (W t ω)).trans (le_max_left C 0)

/-- Unconditional `L¹` integrability of the mini-batch noise
`miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)` at step `t` of a `StochasticBatchProcess`.
-/
theorem StochasticBatchProcess.integrable_miniBatchGrad_sub {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ) :
    Integrable (fun ω ↦ miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)) μ := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  exact integrable_slice_bounded hP t (stronglyMeasurable_miniBatchNoise hP t)
    (fun x ↦ (miniBatchGrad_integrable (hP.b_pos t) (hP.measurable_xi_amb t)
      (hP.xi_identDistrib t) (hP.coord_assum t) x).sub (integrable_const (gradF x)))
    (2 ^ ((2 - p) / p) * σ / (b t : ℝ) ^ ((p - 1) / p))
    (fun x ↦ miniBatchGrad_norm_noise_integral_le (hP.b_pos t) (hP.measurable_xi_amb t)
      (hP.xi_iIndepFun t) (hP.xi_identDistrib t) (hP.coord_assum t) x)

/-- Unconditional `Lᵖ` moment integrability of the mini-batch noise
`‖miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)‖ ^ p` at step `t` of a
`StochasticBatchProcess`. -/
theorem StochasticBatchProcess.integrable_miniBatchGrad_noise_rpow {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ) :
    Integrable (fun ω ↦ ‖miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)‖ ^ p) μ := by
  have hφ_sm : StronglyMeasurable
      (fun q : Matrix m n ℝ × (Fin (b t) → Ξ) ↦
        ‖miniBatchGrad (b t) g q.2 q.1 - gradF q.1‖ ^ p) :=
    (((stronglyMeasurable_miniBatchNoise hP t).norm.measurable).pow_const p).stronglyMeasurable
  refine integrable_slice_bounded hP t hφ_sm
    (fun x ↦ miniBatchGrad_noise_rpow_integrable (hP.b_pos t) (hP.measurable_xi_amb t)
      (hP.xi_iIndepFun t) (hP.xi_identDistrib t) (hP.coord_assum t) x)
    (2 ^ (2 - p) * σ ^ p / (b t : ℝ) ^ (p - 1))
    (fun x ↦ ?_)
  have heq : (fun ω' ↦ ‖‖miniBatchGrad (b t) g (ξ t ω') x - gradF x‖ ^ p‖) =
      fun ω' ↦ ‖miniBatchGrad (b t) g (ξ t ω') x - gradF x‖ ^ p := by
    ext ω'
    exact Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
  rw [heq]
  simpa only [pVariance_apply, miniBatchGrad_unbiased (hP.b_pos t) (hP.measurable_xi_amb t)
    (hP.xi_identDistrib t) (hP.coord_assum t) x] using
    miniBatchGrad_pVariance_le (hP.b_pos t) (hP.measurable_xi_amb t) (hP.xi_iIndepFun t)
      (hP.xi_identDistrib t) (hP.coord_assum t) x

/-- Conditional expectation of the mini-batch noise against `pastSigma ℱ t` vanishes almost
everywhere at every step `t` of a `StochasticBatchProcess`. -/
theorem StochasticBatchProcess.condExp_miniBatchGrad_sub {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ) :
    μ[fun ω ↦ miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω) | pastSigma ℱ t] =ᵐ[μ] 0 := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have hfrz := hP.condExp_comp_past_ae_eq t (hP.measurable_W_past t)
    (stronglyMeasurable_miniBatchNoise hP t) (hP.integrable_miniBatchGrad_sub t)
  refine hfrz.trans (ae_of_all μ fun ω ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [integral_sub
    (miniBatchGrad_integrable (hP.b_pos t) (hP.measurable_xi_amb t) (hP.xi_identDistrib t)
      (hP.coord_assum t) (W t ω))
    (integrable_const (gradF (W t ω))),
    miniBatchGrad_unbiased (hP.b_pos t) (hP.measurable_xi_amb t) (hP.xi_identDistrib t)
      (hP.coord_assum t) (W t ω),
    integral_const, probReal_univ, one_smul, sub_self]

/-- Conditional unbiasedness of `miniBatchGrad` given `pastSigma ℱ t` for a
`StochasticBatchProcess` whenever `gradF (W t ·)` is integrable:
`μ[fun ω ↦ miniBatchGrad (b t) g (ξ t ω) (W t ω) | pastSigma ℱ t] =ᵐ[μ] fun ω ↦ gradF (W t ω)`. -/
theorem miniBatchGrad_condExp_eq {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ)
    (hgrad_int : Integrable (fun ω ↦ gradF (W t ω)) μ) :
    μ[fun ω ↦ miniBatchGrad (b t) g (ξ t ω) (W t ω) | pastSigma ℱ t] =ᵐ[μ]
      fun ω ↦ gradF (W t ω) := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  have hdecomp : (fun ω ↦ miniBatchGrad (b t) g (ξ t ω) (W t ω)) =
      (fun ω ↦ miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)) +
        fun ω ↦ gradF (W t ω) := by
    ext ω
    exact (sub_add_cancel _ _).symm
  rw [hdecomp]
  have hsm_grad : StronglyMeasurable[pastSigma ℱ t] (fun ω ↦ gradF (W t ω)) :=
    stronglyMeasurable_of_measurable_matrix
      (hP.continuous_gradF.measurable.comp (hP.measurable_W_past t))
  have hadd := condExp_add (hP.integrable_miniBatchGrad_sub t) hgrad_int (pastSigma ℱ t)
  have hconst := condExp_of_stronglyMeasurable (pastSigma_le ℱ t) hsm_grad hgrad_int
  filter_upwards [hadd, hP.condExp_miniBatchGrad_sub t] with ω hω1 hω2
  rw [hω1]
  simp only [Pi.add_apply, Pi.zero_apply] at hω2 ⊢
  rw [hω2, hconst, zero_add]

/-- Conditional `p`-variance bound given `pastSigma ℱ t` at step `t` of a `StochasticBatchProcess`:
`μ[fun ω ↦ ‖miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)‖ ^ p | pastSigma ℱ t] ≤ᵐ[μ]
  fun _ ↦ 2 ^ (2 - p) * σ ^ p / (b t : ℝ) ^ (p - 1)`. -/
theorem miniBatchGrad_condPVariance_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ) :
    μ[fun ω ↦ ‖miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)‖ ^ p | pastSigma ℱ t] ≤ᵐ[μ]
      fun _ ↦ 2 ^ (2 - p) * σ ^ p / (b t : ℝ) ^ (p - 1) := by
  have hφ_sm : StronglyMeasurable
      (fun q : Matrix m n ℝ × (Fin (b t) → Ξ) ↦
        ‖miniBatchGrad (b t) g q.2 q.1 - gradF q.1‖ ^ p) :=
    (((stronglyMeasurable_miniBatchNoise hP t).norm.measurable).pow_const p).stronglyMeasurable
  have hfrz := hP.condExp_comp_past_ae_eq t (hP.measurable_W_past t) hφ_sm
    (hP.integrable_miniBatchGrad_noise_rpow t)
  filter_upwards [hfrz] with ω hω
  rw [hω]
  simpa only [pVariance_apply, miniBatchGrad_unbiased (hP.b_pos t) (hP.measurable_xi_amb t)
    (hP.xi_identDistrib t) (hP.coord_assum t) (W t ω)] using
    miniBatchGrad_pVariance_le (hP.b_pos t) (hP.measurable_xi_amb t) (hP.xi_iIndepFun t)
      (hP.xi_identDistrib t) (hP.coord_assum t) (W t ω)

/-- Conditional first-moment mini-batch noise bound given `pastSigma ℱ t` at step `t` of a
`StochasticBatchProcess`:
`μ[fun ω ↦ ‖miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)‖ | pastSigma ℱ t] ≤ᵐ[μ]
  fun _ ↦ 2 ^ ((2 - p) / p) * σ / (b t : ℝ) ^ ((p - 1) / p)`. -/
theorem miniBatchGrad_condNorm_le {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ) :
    μ[fun ω ↦ ‖miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)‖ | pastSigma ℱ t] ≤ᵐ[μ]
      fun _ ↦ 2 ^ ((2 - p) / p) * σ / (b t : ℝ) ^ ((p - 1) / p) := by
  have hfrz := hP.condExp_comp_past_ae_eq t (hP.measurable_W_past t)
    (stronglyMeasurable_miniBatchNoise hP t).norm (hP.integrable_miniBatchGrad_sub t).norm
  filter_upwards [hfrz] with ω hω
  rw [hω]
  exact miniBatchGrad_norm_noise_integral_le (hP.b_pos t) (hP.measurable_xi_amb t)
    (hP.xi_iIndepFun t) (hP.xi_identDistrib t) (hP.coord_assum t) (W t ω)

/-- Conditional expectation of the inner product
`⟪gradF (W t ω), miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)⟫_ℝ` given `pastSigma ℱ t`
vanishes almost everywhere whenever `gradF (W t ·)` is integrable. -/
theorem miniBatchGrad_condExp_inner_noise_eq_zero {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {p σ : ℝ} {b : ℕ → ℕ}
    {gradF : Matrix m n ℝ → Matrix m n ℝ} {g : Ξ → Matrix m n ℝ → Matrix m n ℝ}
    {W : ℕ → Ω → Matrix m n ℝ} {ξ : ∀ t : ℕ, Ω → Fin (b t) → Ξ}
    (hP : StochasticBatchProcess μ ℱ p σ b gradF g W ξ) (t : ℕ)
    (hgrad_int : Integrable (fun ω ↦ gradF (W t ω)) μ) :
    μ[fun ω ↦
      ⟪gradF (W t ω), miniBatchGrad (b t) g (ξ t ω) (W t ω) - gradF (W t ω)⟫_ℝ |
        pastSigma ℱ t] =ᵐ[μ] 0 := by
  have _ : IsProbabilityMeasure μ := hP.isProb
  let φ : Matrix m n ℝ × (Fin (b t) → Ξ) → ℝ :=
    fun q ↦ ⟪gradF q.1, miniBatchGrad (b t) g q.2 q.1 - gradF q.1⟫_ℝ
  have hφ_sm : StronglyMeasurable φ := by
    let fstM : Matrix m n ℝ × (Fin (b t) → Ξ) → Matrix m n ℝ := Prod.fst
    have h1 : StronglyMeasurable (fun q : Matrix m n ℝ × (Fin (b t) → Ξ) ↦ gradF q.1) :=
      stronglyMeasurable_of_measurable_matrix
        (hP.continuous_gradF.measurable.comp (show Measurable fstM from measurable_fst))
    exact h1.inner (stronglyMeasurable_miniBatchNoise hP t)
  have hint_y : ∀ x : Matrix m n ℝ, Integrable (fun ω' ↦ φ (x, ξ t ω')) μ := by
    intro x
    have hnoise := (miniBatchGrad_integrable (hP.b_pos t) (hP.measurable_xi_amb t)
      (hP.xi_identDistrib t) (hP.coord_assum t) x).sub (integrable_const (gradF x))
    exact (frobeniusInnerBilin (gradF x)).integrable_comp hnoise
  let C : ℝ := 2 ^ ((2 - p) / p) * σ / (b t : ℝ) ^ ((p - 1) / p)
  have hint_x : Integrable (fun ω ↦ ∫ ω', ‖φ (W t ω, ξ t ω')‖ ∂μ) μ := by
    have hξ : Measurable (ξ t) := hP.measurable_xi_amb t
    have _ : IsProbabilityMeasure (μ.map (ξ t)) :=
      (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).mpr hP.isProb
    let ψ : Matrix m n ℝ → ℝ := fun x ↦ ∫ y, ‖φ (x, y)‖ ∂(μ.map (ξ t))
    have hψ_sm : StronglyMeasurable ψ := hφ_sm.norm.integral_prod_right'
    have hψ_eq : (fun ω ↦ ∫ ω', ‖φ (W t ω, ξ t ω')‖ ∂μ) = fun ω ↦ ψ (W t ω) := by
      ext ω
      have hsm : StronglyMeasurable (fun y : Fin (b t) → Ξ ↦ ‖φ (W t ω, y)‖) :=
        hφ_sm.norm.comp_measurable (measurable_const.prodMk measurable_id)
      exact (integral_map hξ.aemeasurable hsm.aestronglyMeasurable).symm
    rw [hψ_eq]
    refine Integrable.mono' (hgrad_int.norm.const_mul (max C 0))
      (hψ_sm.comp_measurable (hP.measurable_W t)).aestronglyMeasurable (ae_of_all μ fun ω ↦ ?_)
    have hnn : 0 ≤ ψ (W t ω) := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnn, ← congr_fun hψ_eq ω]
    have hcs : ∀ ω', ‖φ (W t ω, ξ t ω')‖ ≤
        ‖gradF (W t ω)‖ * ‖miniBatchGrad (b t) g (ξ t ω') (W t ω) - gradF (W t ω)‖ := fun ω' ↦ by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
    have hnoise_int := ((miniBatchGrad_integrable (hP.b_pos t) (hP.measurable_xi_amb t)
      (hP.xi_identDistrib t) (hP.coord_assum t) (W t ω)).sub
        (integrable_const (gradF (W t ω)))).norm
    calc (∫ ω', ‖φ (W t ω, ξ t ω')‖ ∂μ)
        ≤ ∫ ω', ‖gradF (W t ω)‖ *
            ‖miniBatchGrad (b t) g (ξ t ω') (W t ω) - gradF (W t ω)‖ ∂μ :=
          integral_mono (hint_y (W t ω)).norm (hnoise_int.const_mul _) hcs
      _ = ‖gradF (W t ω)‖ *
            ∫ ω', ‖miniBatchGrad (b t) g (ξ t ω') (W t ω) - gradF (W t ω)‖ ∂μ :=
          integral_const_mul _ _
      _ ≤ ‖gradF (W t ω)‖ * C :=
          mul_le_mul_of_nonneg_left
            (miniBatchGrad_norm_noise_integral_le (hP.b_pos t) (hP.measurable_xi_amb t)
              (hP.xi_iIndepFun t) (hP.xi_identDistrib t) (hP.coord_assum t) (W t ω))
            (norm_nonneg _)
      _ ≤ max C 0 * ‖gradF (W t ω)‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
  have hint_φ : Integrable (fun ω ↦ φ (W t ω, ξ t ω)) μ :=
    hP.integrable_comp_past t (hP.measurable_W_past t) hφ_sm hint_y hint_x
  have hfrz := hP.condExp_comp_past_ae_eq t (hP.measurable_W_past t) hφ_sm hint_φ
  refine hfrz.trans (ae_of_all μ fun ω ↦ ?_)
  have hmin_int := miniBatchGrad_integrable (hP.b_pos t) (hP.measurable_xi_amb t)
    (hP.xi_identDistrib t) (hP.coord_assum t) (W t ω)
  have hnoise : Integrable (fun ω' ↦ miniBatchGrad (b t) g (ξ t ω') (W t ω) - gradF (W t ω)) μ :=
    hmin_int.sub (integrable_const (gradF (W t ω)))
  refine ((frobeniusInnerBilin (gradF (W t ω))).integral_comp_comm hnoise).trans ?_
  dsimp only [Pi.zero_apply]
  change ⟪gradF (W t ω),
    ∫ ω', (miniBatchGrad (b t) g (ξ t ω') (W t ω) - gradF (W t ω)) ∂μ⟫_ℝ = 0
  rw [integral_sub hmin_int (integrable_const _),
    miniBatchGrad_unbiased (hP.b_pos t) (hP.measurable_xi_amb t) (hP.xi_identDistrib t)
      (hP.coord_assum t) (W t ω),
    integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]

end ConditionalProcessBridges

end Papers.arxiv_2603_15059

end
