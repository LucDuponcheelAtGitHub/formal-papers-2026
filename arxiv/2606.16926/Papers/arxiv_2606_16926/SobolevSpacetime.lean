module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Csillag, Rodrigo Schuller, Pedro
   Dall'Antonia, Leonidas Guibas, Luiz Velho, Tiago Novello, "Functional Gradient Descent with
   Adaptive Representations", arXiv:2606.16926, https://arxiv.org/abs/2606.16926v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Analysis.Sobolev.FourierPlancherel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Density
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spacetime Hilbert Sobolev Space $H^2(\mathbb{R} \times \mathbb{R}^2)$ and Fourier Calculus

This module constructs the whole-space second-order real Hilbert Sobolev space
$H^2(\mathbb{R} \times \mathbb{R}^2)$ and develops its weak-derivative and angular-frequency
Bochner–Fourier calculus under standard Lean axioms, supporting the wave-equation functional
optimization problem in `arXiv:2606.16926v1`.

Over the Euclidean spacetime $\mathbb{R} \times \mathbb{R}^2$ (`WaveSpacetime`), we endow the
second-order weak-derivative Sobolev space `TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2`
with the complete real Hilbert-space inner product
$$\langle f, g \rangle_{H^2}
  = \int f g + \int \langle \nabla f, \nabla g \rangle
    + \sum_{j,k=0}^2 \int (\partial_{e_j} \partial_{e_k} f)(\partial_{e_j} \partial_{e_k} g),$$
prove its bi-continuous linear equivalence with `TauCeti.Wkp`, establish density of smooth
compactly supported test functions and the real Schwartz-space embedding `realSchwartzToH2`, and
prove the weighted $1 + \|\Xi\|^2 + \|\Xi\|^4$ Bochner–Fourier Parseval representation of the
$H^2(\mathbb{R} \times \mathbb{R}^2)$ inner product.

## Main declarations

* `Papers.arxiv_2606_16926.WavePlane`, `Papers.arxiv_2606_16926.WaveSpacetime`,
  `Papers.arxiv_2606_16926.spacetimeBasisVec`: spatial plane $\mathbb{R}^2$, Euclidean spacetime
  $\mathbb{R} \times \mathbb{R}^2$, and standard coordinate unit vectors.
* `Papers.arxiv_2606_16926.SobolevH2Spacetime`: complete real Hilbert Sobolev space
  $H^2(\mathbb{R} \times \mathbb{R}^2)$, bi-continuously linearly equivalent via
  `SobolevH2Spacetime.toWkpCLE` to `TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2`.
* `Papers.arxiv_2606_16926.realSchwartzToH2`: embedding of real Schwartz functions
  $\mathcal{S}(\mathbb{R} \times \mathbb{R}^2, \mathbb{R})$ into `SobolevH2Spacetime` compatible
  with `SchwartzMap.realToW1p`.
* `Papers.arxiv_2606_16926.fourierH2`,
  `Papers.arxiv_2606_16926.bochnerFourier_secondPartial_ae`,
  `Papers.arxiv_2606_16926.integral_weight_mul_inner_fourierH2`,
  `Papers.arxiv_2606_16926.inner_eq_integral_fourierH2`: angular-frequency Bochner–Plancherel
  transform on `SobolevH2Spacetime`, Fourier symbol of second weak partials, and the weighted
  $1 + \|\Xi\|^2 + \|\Xi\|^4$ Hilbert inner-product identity.

## Source correspondence

* `main.tex` (`arXiv:2606.16926v1`):
  * Section 4.2 (`main.tex:484`): ambient Hilbert Sobolev space
    $\mathcal{H} = H^2(\mathbb{R}^3)$ (`WavePlane`, `WaveSpacetime`, `SobolevH2Spacetime`).
  * Appendix A.1.3 (`main.tex:865–869`): Fourier representation of the $H^2(\mathbb{R}^3)$ inner
    product with weight $1 + \|\xi\|^2 + \|\xi\|^4$ (`integral_weight_mul_inner_fourierH2`,
    `inner_eq_integral_fourierH2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Real Set TopologicalSpace
open scoped ComplexInnerProductSpace ContDiff Distributions ENNReal FourierTransform Gradient
  InnerProductSpace LineDeriv SchwartzMap Topology

namespace Papers.arxiv_2606_16926

/-! ### Spacetime geometry and standard orthonormal basis -/

/-- Spatial plane $\mathbb{R}^2$ carrying the Euclidean $L^2$ inner product, with coordinates
`x 0` and `x 1`. -/
abbrev WavePlane : Type := EuclideanSpace ℝ (Fin 2)

/-- Euclidean spacetime $\mathbb{R} \times \mathbb{R}^2$ equipped with the product $L^2$ metric,
pairing time `t : ℝ` with spatial position `x : WavePlane`. -/
abbrev WaveSpacetime : Type := WithLp 2 (ℝ × WavePlane)

/-- Squared Euclidean norm of `WithLp.toLp 2 (τ, ξ_p)` in `WaveSpacetime`:
`‖(τ, ξ_p)‖² = τ² + (ξ_p 0)² + (ξ_p 1)²`. -/
theorem norm_toLp_waveSpacetime_sq (τ : ℝ) (ξ_p : WavePlane) :
    ‖(WithLp.toLp 2 (τ, ξ_p) : WaveSpacetime)‖ ^ 2 =
      τ ^ 2 + ξ_p 0 ^ 2 + ξ_p 1 ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- Squared Euclidean norm of `Ξ : WaveSpacetime` in terms of its time-frequency and spatial
components. -/
theorem norm_waveSpacetime_sq (Ξ : WaveSpacetime) :
    ‖Ξ‖ ^ 2 =
      (WithLp.ofLp Ξ).1 ^ 2 + (WithLp.ofLp Ξ).2 0 ^ 2 + (WithLp.ofLp Ξ).2 1 ^ 2 := by
  have h := norm_toLp_waveSpacetime_sq (WithLp.ofLp Ξ).1 (WithLp.ofLp Ξ).2
  rwa [Prod.mk.eta, WithLp.toLp_ofLp] at h

/-- Real dimension of `WavePlane` is `2`. -/
@[scoped grind =]
theorem finrank_wavePlane : Module.finrank ℝ WavePlane = 2 :=
  finrank_euclideanSpace_fin

/-- Real dimension of `WaveSpacetime` is `3`. -/
@[scoped simp, scoped grind =]
theorem finrank_waveSpacetime : Module.finrank ℝ WaveSpacetime = 3 := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ WavePlane).toLinearEquiv.finrank_eq,
    Module.finrank_prod, Module.finrank_self, finrank_wavePlane]

/-- Standard coordinate unit vectors `e_0 = (1, 0)`, `e_1 = (0, e_x)`, `e_2 = (0, e_y)` in
`WaveSpacetime`. -/
def spacetimeBasisVec : Fin 3 → WaveSpacetime
  | ⟨0, _⟩ => WithLp.toLp 2 (1, 0)
  | ⟨1, _⟩ => WithLp.toLp 2 (0, EuclideanSpace.single 0 1)
  | ⟨2, _⟩ => WithLp.toLp 2 (0, EuclideanSpace.single 1 1)

/-- Definitional unfolding of `spacetimeBasisVec` at index `0` (time direction). -/
@[simp, grind =]
theorem spacetimeBasisVec_zero :
    spacetimeBasisVec 0 = WithLp.toLp 2 (1, 0) := by
  unfold spacetimeBasisVec
  rfl

/-- Definitional unfolding of `spacetimeBasisVec` at index `1` (`x`-direction). -/
@[simp, grind =]
theorem spacetimeBasisVec_one :
    spacetimeBasisVec 1 = WithLp.toLp 2 (0, EuclideanSpace.single 0 1) := by
  unfold spacetimeBasisVec
  rfl

/-- Definitional unfolding of `spacetimeBasisVec` at index `2` (`y`-direction). -/
@[simp, grind =]
theorem spacetimeBasisVec_two :
    spacetimeBasisVec 2 = WithLp.toLp 2 (0, EuclideanSpace.single 1 1) := by
  unfold spacetimeBasisVec
  rfl

/-- Inner product of `Ξ : WaveSpacetime` with `spacetimeBasisVec 0` extracts the time coordinate. -/
@[grind =]
theorem inner_spacetimeBasisVec_zero (Ξ : WaveSpacetime) :
    ⟪Ξ, spacetimeBasisVec 0⟫_ℝ = (WithLp.ofLp Ξ).1 := by
  rw [spacetimeBasisVec_zero, WithLp.prod_inner_apply]
  simp [RCLike.inner_apply]

/-- Inner product of `Ξ : WaveSpacetime` with `spacetimeBasisVec 1` extracts the first spatial
coordinate. -/
@[grind =]
theorem inner_spacetimeBasisVec_one (Ξ : WaveSpacetime) :
    ⟪Ξ, spacetimeBasisVec 1⟫_ℝ = (WithLp.ofLp Ξ).2 0 := by
  rw [spacetimeBasisVec_one, WithLp.prod_inner_apply, EuclideanSpace.inner_single_right]
  simp

/-- Inner product of `Ξ : WaveSpacetime` with `spacetimeBasisVec 2` extracts the second spatial
coordinate. -/
@[grind =]
theorem inner_spacetimeBasisVec_two (Ξ : WaveSpacetime) :
    ⟪Ξ, spacetimeBasisVec 2⟫_ℝ = (WithLp.ofLp Ξ).2 1 := by
  rw [spacetimeBasisVec_two, WithLp.prod_inner_apply, EuclideanSpace.inner_single_right]
  simp

private theorem sum_sq_inner_spacetimeBasisVec (u : WaveSpacetime) :
    ∑ i : Fin 3, ⟪u, spacetimeBasisVec i⟫_ℝ ^ 2 = ‖u‖ ^ 2 := by
  rw [Fin.sum_univ_three, inner_spacetimeBasisVec_zero, inner_spacetimeBasisVec_one,
    inner_spacetimeBasisVec_two, norm_waveSpacetime_sq]

private theorem basis_decomposition_waveSpacetime (v : WaveSpacetime) :
    v = ∑ j : Fin 3, ⟪spacetimeBasisVec j, v⟫_ℝ • spacetimeBasisVec j := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ WavePlane).injective
  rw [Fin.sum_univ_three, real_inner_comm v (spacetimeBasisVec 0),
    real_inner_comm v (spacetimeBasisVec 1), real_inner_comm v (spacetimeBasisVec 2),
    inner_spacetimeBasisVec_zero, inner_spacetimeBasisVec_one, inner_spacetimeBasisVec_two,
    spacetimeBasisVec_zero, spacetimeBasisVec_one, spacetimeBasisVec_two]
  simp only [map_add, map_smul, WithLp.prodContinuousLinearEquiv_apply]
  apply Prod.ext
  · simp
  · ext i
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, EuclideanSpace.single]
    fin_cases i <;> simp

private theorem norm_spacetimeBasisVec_eq_one (j : Fin 3) :
    ‖spacetimeBasisVec j‖ = 1 := by
  have hsq : ‖spacetimeBasisVec j‖ ^ 2 = 1 := by
    rw [norm_waveSpacetime_sq]
    fin_cases j <;>
      simp [spacetimeBasisVec_zero, spacetimeBasisVec_one, spacetimeBasisVec_two,
        EuclideanSpace.single]
  nlinarith [norm_nonneg (spacetimeBasisVec j)]

/-! ### Directional weak derivatives on `W^{2,2}(WaveSpacetime)` -/

private lemma restrict_top_spacetime_eq :
    (volume : Measure WaveSpacetime).restrict ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime) =
      (volume : Measure WaveSpacetime) := by
  rw [Opens.coe_top, Measure.restrict_univ]

private def castSpacetimeLp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Lp F 2 ((volume : Measure WaveSpacetime).restrict
      ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime)) →L[ℝ]
      Lp F 2 (volume : Measure WaveSpacetime) :=
  (TauCeti.castLpₗᵢ (𝕜 := ℝ) (E := F) (p := 2)
    restrict_top_spacetime_eq).toLinearIsometry.toContinuousLinearMap

private def contractSpacetimeL (v : WaveSpacetime) :
    (WaveSpacetime →L[ℝ] WaveSpacetime) →L[ℝ] WaveSpacetime :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ContinuousLinearMap.adjoint A v
      map_add' := fun A B => by simp
      map_smul' := fun c A => by simp }

private lemma inner_contractSpacetimeL (v : WaveSpacetime)
    (A : WaveSpacetime →L[ℝ] WaveSpacetime) (u : WaveSpacetime) :
    ⟪contractSpacetimeL v A, u⟫_ℝ = ⟪v, A u⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left A u v

private def wkpDirValCLM (v : WaveSpacetime) :
    TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2 →L[ℝ]
      Lp ℝ 2 ((volume : Measure WaveSpacetime).restrict
        ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime)) :=
  ((innerSL ℝ v).compLpL 2 _).comp
    ((TauCeti.Wkp.iteratedGradientL 0).comp (TauCeti.Wkp.lowerOrderL 1))

private def wkpDirGradCLM (v : WaveSpacetime) :
    TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2 →L[ℝ]
      Lp WaveSpacetime 2 ((volume : Measure WaveSpacetime).restrict
        ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime)) :=
  ((contractSpacetimeL v).compLpL 2 _).comp (TauCeti.Wkp.iteratedGradientL 1)

private lemma hasWeakFDerivOn_wkp_dirDeriv (v : WaveSpacetime)
    (w : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2) :
    TauCeti.HasWeakFDerivOn (volume : Measure WaveSpacetime) ⊤
      (wkpDirValCLM v w)
      (fun x => innerSL ℝ (wkpDirGradCLM v w x)) := by
  have hH : TauCeti.HasWeakFDerivOn (volume : Measure WaveSpacetime) ⊤
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))
      (TauCeti.Wkp.iteratedGradient 1 w) :=
    TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 w
  refine ((hH.clm_comp (innerSL ℝ v)).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [(innerSL ℝ v).coeFn_compLpL
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))] with x hx
    dsimp only [wkpDirValCLM, ContinuousLinearMap.comp_apply]
    rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.iteratedGradientL_apply, hx]
  · filter_upwards [(contractSpacetimeL v).coeFn_compLpL
      (TauCeti.Wkp.iteratedGradient 1 w)] with x hx
    ext u
    dsimp only [wkpDirGradCLM, ContinuousLinearMap.comp_apply]
    rw [TauCeti.Wkp.iteratedGradientL_apply, hx, innerSL_apply_apply, innerSL_apply_apply,
      inner_contractSpacetimeL]

private def wkpDirDerivW1pFun (v : WaveSpacetime)
    (w : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2) :
    TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2 :=
  TauCeti.W1p.mk (wkpDirValCLM v w) (wkpDirGradCLM v w) (hasWeakFDerivOn_wkp_dirDeriv v w)

private lemma value_wkpDirDerivW1pFun (v : WaveSpacetime)
    (w : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2) :
    TauCeti.W1p.value (wkpDirDerivW1pFun v w) = wkpDirValCLM v w :=
  TauCeti.W1p.value_mk _ _ _

private lemma gradient_wkpDirDerivW1pFun (v : WaveSpacetime)
    (w : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2) :
    TauCeti.W1p.gradient (wkpDirDerivW1pFun v w) = wkpDirGradCLM v w :=
  TauCeti.W1p.gradient_mk _ _ _

private def wkpDirDerivW1pLinear (v : WaveSpacetime) :
    TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2 →ₗ[ℝ]
      TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2 where
  toFun := wkpDirDerivW1pFun v
  map_add' w₁ w₂ := by
    apply TauCeti.W1p.ext_value
    rw [← TauCeti.W1p.valueL_apply (wkpDirDerivW1pFun v w₁ + wkpDirDerivW1pFun v w₂), map_add,
      TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, value_wkpDirDerivW1pFun,
      value_wkpDirDerivW1pFun, value_wkpDirDerivW1pFun, map_add]
  map_smul' c w := by
    apply TauCeti.W1p.ext_value
    rw [RingHom.id_apply, ← TauCeti.W1p.valueL_apply (c • wkpDirDerivW1pFun v w), map_smul,
      TauCeti.W1p.valueL_apply, value_wkpDirDerivW1pFun, value_wkpDirDerivW1pFun, map_smul]

private def wkpDirDerivW1pL (v : WaveSpacetime) :
    TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2 →L[ℝ]
      TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2 :=
  (wkpDirDerivW1pLinear v).mkContinuous (‖wkpDirValCLM v‖ + ‖wkpDirGradCLM v‖) fun w => by
    change ‖wkpDirDerivW1pFun v w‖ ≤ _
    calc ‖wkpDirDerivW1pFun v w‖
        ≤ ‖TauCeti.W1p.value (wkpDirDerivW1pFun v w)‖ +
            ‖TauCeti.W1p.gradient (wkpDirDerivW1pFun v w)‖ :=
          TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
      _ = ‖wkpDirValCLM v w‖ + ‖wkpDirGradCLM v w‖ := by
          rw [value_wkpDirDerivW1pFun, gradient_wkpDirDerivW1pFun]
      _ ≤ ‖wkpDirValCLM v‖ * ‖w‖ + ‖wkpDirGradCLM v‖ * ‖w‖ :=
        add_le_add ((wkpDirValCLM v).le_opNorm w) ((wkpDirGradCLM v).le_opNorm w)
      _ = (‖wkpDirValCLM v‖ + ‖wkpDirGradCLM v‖) * ‖w‖ := by ring

private lemma value_wkpDirDerivW1pL (v : WaveSpacetime)
    (w : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2) :
    TauCeti.W1p.value (wkpDirDerivW1pL v w) =
      (innerSL ℝ v).compLpL 2 _ (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w)) := by
  unfold wkpDirDerivW1pL
  rw [LinearMap.mkContinuous_apply]
  change TauCeti.W1p.value (wkpDirDerivW1pFun v w) = _
  rw [value_wkpDirDerivW1pFun]
  dsimp only [wkpDirValCLM, ContinuousLinearMap.comp_apply]
  rw [TauCeti.Wkp.lowerOrderL_apply, TauCeti.Wkp.iteratedGradientL_apply,
    TauCeti.Wkp.firstOrder_one, TauCeti.Wkp.iteratedGradient_zero]

private lemma gradient_wkpDirDerivW1pL (v : WaveSpacetime)
    (w : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2) :
    TauCeti.W1p.gradient (wkpDirDerivW1pL v w) =
      (contractSpacetimeL v).compLpL 2 _ (TauCeti.Wkp.iteratedGradient 1 w) := by
  unfold wkpDirDerivW1pL
  rw [LinearMap.mkContinuous_apply]
  change TauCeti.W1p.gradient (wkpDirDerivW1pFun v w) = _
  rw [gradient_wkpDirDerivW1pFun]
  dsimp only [wkpDirGradCLM, ContinuousLinearMap.comp_apply]
  rw [TauCeti.Wkp.iteratedGradientL_apply]

private lemma toComplexLp_wkpDirDerivW1pL (v : WaveSpacetime)
    (w : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2) :
    TauCeti.W1p.toComplexLp (wkpDirDerivW1pL v w) =
      TauCeti.W1p.dirDerivComplexLp (TauCeti.Wkp.firstOrder 1 w) v := by
  apply Lp.ext
  have hμ : (volume : Measure WaveSpacetime) ≤
      (volume : Measure WaveSpacetime).restrict ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime) :=
    restrict_top_spacetime_eq.ge
  filter_upwards [TauCeti.W1p.coeFn_toComplexLp_ae (wkpDirDerivW1pL v w),
    TauCeti.W1p.coeFn_dirDerivComplexLp_ae (TauCeti.Wkp.firstOrder 1 w) v,
    ((innerSL ℝ v).coeFn_compLpL (p := 2)
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 w))).filter_mono (ae_mono hμ)]
    with x h1 h2 h3
  rw [h1, value_wkpDirDerivW1pL, h3, h2, innerSL_apply_apply]

private def w1pDirDerivLpL (u : WaveSpacetime) :
    TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure WaveSpacetime) :=
  castSpacetimeLp.comp (((innerSL ℝ u).compLpL 2 _).comp TauCeti.W1p.gradientL)

private def wkpSecondDerivLpL (u v : WaveSpacetime) :
    TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2 →L[ℝ]
      Lp ℝ 2 (volume : Measure WaveSpacetime) :=
  (w1pDirDerivLpL u).comp (wkpDirDerivW1pL v)

private lemma coeFn_wkpSecondDerivLpL_ae (u v : WaveSpacetime)
    (w : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2) :
    (⇑(wkpSecondDerivLpL u v w) : WaveSpacetime → ℝ) =ᵐ[volume]
      fun x => ⟪v, TauCeti.Wkp.iteratedGradient 1 w x u⟫_ℝ := by
  have hμ : (volume : Measure WaveSpacetime) ≤
      (volume : Measure WaveSpacetime).restrict ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime) :=
    restrict_top_spacetime_eq.ge
  have h1 := ((innerSL ℝ u).coeFn_compLpL (p := 2)
    (TauCeti.W1p.gradient (wkpDirDerivW1pL v w))).filter_mono (ae_mono hμ)
  have h2 := ((contractSpacetimeL v).coeFn_compLpL (p := 2)
    (TauCeti.Wkp.iteratedGradient 1 w)).filter_mono (ae_mono hμ)
  filter_upwards [h1, h2] with x hx1 hx2
  dsimp only [wkpSecondDerivLpL, w1pDirDerivLpL, castSpacetimeLp, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [TauCeti.coeFn_castLpₗᵢ, TauCeti.W1p.gradientL_apply, hx1, innerSL_apply_apply,
    gradient_wkpDirDerivW1pL, hx2, real_inner_comm, inner_contractSpacetimeL]

private lemma complex_wkpSecondDerivLpL (u v : WaveSpacetime)
    (w : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2) :
    Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) (wkpSecondDerivLpL u v w) =
      TauCeti.W1p.dirDerivComplexLp (wkpDirDerivW1pL v w) u := by
  apply Lp.ext
  have hμ : (volume : Measure WaveSpacetime) ≤
      (volume : Measure WaveSpacetime).restrict ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime) :=
    restrict_top_spacetime_eq.ge
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (wkpSecondDerivLpL u v w),
    TauCeti.W1p.coeFn_dirDerivComplexLp_ae (wkpDirDerivW1pL v w) u,
    ((innerSL ℝ u).coeFn_compLpL (p := 2)
      (TauCeti.W1p.gradient (wkpDirDerivW1pL v w))).filter_mono (ae_mono hμ)]
    with x h1 h2 h3
  rw [h1, h2, Complex.ofRealCLM_apply]
  congr 1
  dsimp only [wkpSecondDerivLpL, w1pDirDerivLpL, castSpacetimeLp, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [TauCeti.coeFn_castLpₗᵢ, TauCeti.W1p.gradientL_apply, h3, innerSL_apply_apply]

/-! ### Whole-space Hilbert Sobolev space $H^2(\mathbb{R} \times \mathbb{R}^2)$ -/

/-- Whole-space real Hilbert Sobolev space $H^2(\mathbb{R} \times \mathbb{R}^2)$ wrapping
`TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2` with the exact weak-derivative Hilbert inner
product
`⟪f, g⟫ = ∫ f g + ∫ ⟪∇f, ∇g⟫ + ∑ j, ∑ k, ∫ (∂_{e_j} ∂_{e_k} f) (∂_{e_j} ∂_{e_k} g)`. -/
@[ext]
structure SobolevH2Spacetime where
  /-- Underlying `W^{2,2}(ℝ × ℝ²)` weak Sobolev element. -/
  toWkp : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2

namespace SobolevH2Spacetime

instance : Zero SobolevH2Spacetime := ⟨⟨0⟩⟩
instance : Add SobolevH2Spacetime := ⟨fun f g => ⟨f.toWkp + g.toWkp⟩⟩
instance : Neg SobolevH2Spacetime := ⟨fun f => ⟨-f.toWkp⟩⟩
instance : Sub SobolevH2Spacetime := ⟨fun f g => ⟨f.toWkp - g.toWkp⟩⟩
instance : SMul ℕ SobolevH2Spacetime := ⟨fun n f => ⟨n • f.toWkp⟩⟩
instance : SMul ℤ SobolevH2Spacetime := ⟨fun n f => ⟨n • f.toWkp⟩⟩
instance : SMul ℝ SobolevH2Spacetime := ⟨fun c f => ⟨c • f.toWkp⟩⟩

@[simp, grind =] theorem toWkp_zero : (0 : SobolevH2Spacetime).toWkp = 0 := rfl
@[simp, grind =] theorem toWkp_add (f g : SobolevH2Spacetime) :
    (f + g).toWkp = f.toWkp + g.toWkp := rfl
@[simp, grind =] theorem toWkp_neg (f : SobolevH2Spacetime) : (-f).toWkp = -f.toWkp := rfl
@[simp, grind =] theorem toWkp_sub (f g : SobolevH2Spacetime) :
    (f - g).toWkp = f.toWkp - g.toWkp := rfl
@[simp, grind =] theorem toWkp_smul (c : ℝ) (f : SobolevH2Spacetime) :
    (c • f).toWkp = c • f.toWkp := rfl

instance : AddCommGroup SobolevH2Spacetime :=
  Function.Injective.addCommGroup toWkp (fun _ _ => SobolevH2Spacetime.ext)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Module ℝ SobolevH2Spacetime :=
  Function.Injective.module ℝ ⟨⟨toWkp, rfl⟩, fun _ _ => rfl⟩
    (fun _ _ => SobolevH2Spacetime.ext) (fun _ _ => rfl)

/-- Linear equivalence between `SobolevH2Spacetime` and
`TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2`. -/
def toWkpLinearEquiv :
    SobolevH2Spacetime ≃ₗ[ℝ] TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2 where
  toFun := toWkp
  invFun := SobolevH2Spacetime.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- First-order whole-space `W^{1,2}` projection of `f : SobolevH2Spacetime`. -/
def firstOrder (f : SobolevH2Spacetime) :
    TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2 :=
  TauCeti.Wkp.firstOrder 1 f.toWkp

/-- Whole-space `L²(ℝ × ℝ²)` value representative of `f : SobolevH2Spacetime`. -/
def valueLp (f : SobolevH2Spacetime) : Lp ℝ 2 (volume : Measure WaveSpacetime) :=
  castSpacetimeLp (TauCeti.W1p.value f.firstOrder)

/-- Whole-space `L²(ℝ × ℝ²; ℝ × ℝ²)` weak gradient representative of `f : SobolevH2Spacetime`. -/
def gradientLp (f : SobolevH2Spacetime) :
    Lp WaveSpacetime 2 (volume : Measure WaveSpacetime) :=
  castSpacetimeLp (TauCeti.W1p.gradient f.firstOrder)

/-- Second-order weak partial derivative $\partial_{e_j} \partial_{e_k} f$ in
$L^2(\mathbb{R} \times \mathbb{R}^2)$ along standard basis directions `j, k : Fin 3`. -/
def secondPartialLp (j k : Fin 3) (f : SobolevH2Spacetime) :
    Lp ℝ 2 (volume : Measure WaveSpacetime) :=
  wkpSecondDerivLpL (spacetimeBasisVec j) (spacetimeBasisVec k) f.toWkp

/-- Embed a smooth compactly supported test function `φ ∈ 𝓓(⊤, ℝ)` into `SobolevH2Spacetime`. -/
def ofTestFunction (φ : 𝓓((⊤ : Opens WaveSpacetime), ℝ)) : SobolevH2Spacetime :=
  ⟨TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure WaveSpacetime)) (p := 2) 2 φ⟩

/-- Explicit weak-derivative Hilbert inner product on `SobolevH2Spacetime`. -/
def innerVal (f g : SobolevH2Spacetime) : ℝ :=
  (∫ x : WaveSpacetime, f.valueLp x * g.valueLp x) +
    (∫ x : WaveSpacetime, ⟪f.gradientLp x, g.gradientLp x⟫_ℝ) +
    ∑ j : Fin 3, ∑ k : Fin 3,
      ∫ x : WaveSpacetime, f.secondPartialLp j k x * g.secondPartialLp j k x

end SobolevH2Spacetime

private lemma innerVal_eq_sum_inner (f g : SobolevH2Spacetime) :
    SobolevH2Spacetime.innerVal f g =
      ⟪f.firstOrder, g.firstOrder⟫_ℝ +
        ∑ j : Fin 3, ∑ k : Fin 3, ⟪f.secondPartialLp j k, g.secondPartialLp j k⟫_ℝ := by
  rw [SobolevH2Spacetime.innerVal, TauCeti.W1p.inner_eq_integral]
  have hval : ∫ x : WaveSpacetime, f.valueLp x * g.valueLp x =
      ∫ x : WaveSpacetime,
        TauCeti.W1p.value f.firstOrder x * TauCeti.W1p.value g.firstOrder x := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [SobolevH2Spacetime.valueLp, castSpacetimeLp,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [TauCeti.coeFn_castLpₗᵢ, TauCeti.coeFn_castLpₗᵢ]
  have hgrad : ∫ x : WaveSpacetime, ⟪f.gradientLp x, g.gradientLp x⟫_ℝ =
      ∫ x : WaveSpacetime,
        ⟪TauCeti.W1p.gradient f.firstOrder x, TauCeti.W1p.gradient g.firstOrder x⟫_ℝ := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [SobolevH2Spacetime.gradientLp, castSpacetimeLp,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [TauCeti.coeFn_castLpₗᵢ, TauCeti.coeFn_castLpₗᵢ]
  rw [hval, hgrad]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [L2.inner_def]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- `InnerProductSpace.Core` data inducing the Hilbert norm and inner product on
`SobolevH2Spacetime`. -/
@[instance_reducible]
def SobolevH2Spacetime.innerProductCore : InnerProductSpace.Core ℝ SobolevH2Spacetime where
  inner := SobolevH2Spacetime.innerVal
  conj_inner_symm f g := by
    simp only [conj_trivial, innerVal_eq_sum_inner, real_inner_comm]
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real, innerVal_eq_sum_inner]
    exact add_nonneg real_inner_self_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
  add_left f₁ f₂ g := by
    simp only [innerVal_eq_sum_inner, SobolevH2Spacetime.firstOrder,
      SobolevH2Spacetime.secondPartialLp, SobolevH2Spacetime.toWkp_add,
      ← TauCeti.Wkp.firstOrderL_apply, map_add, inner_add_left, Finset.sum_add_distrib]
    ring
  smul_left f g c := by
    simp only [conj_trivial, innerVal_eq_sum_inner, SobolevH2Spacetime.firstOrder,
      SobolevH2Spacetime.secondPartialLp, SobolevH2Spacetime.toWkp_smul,
      ← TauCeti.Wkp.firstOrderL_apply, map_smul, real_inner_smul_left]
    simp_rw [← Finset.mul_sum]
    ring
  definite f hf := by
    rw [innerVal_eq_sum_inner] at hf
    have h1 : 0 ≤ ⟪f.firstOrder, f.firstOrder⟫_ℝ := real_inner_self_nonneg
    have h2 : 0 ≤ ∑ j : Fin 3, ∑ k : Fin 3,
        ⟪f.secondPartialLp j k, f.secondPartialLp j k⟫_ℝ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => real_inner_self_nonneg
    have hf0 : ⟪f.firstOrder, f.firstOrder⟫_ℝ = 0 := by linarith
    have hfirst0 : f.firstOrder = 0 := inner_self_eq_zero.mp hf0
    have hlo0 : TauCeti.Wkp.lowerOrder 1 f.toWkp = TauCeti.Wkp.lowerOrder 1 0 := by
      rw [← TauCeti.Wkp.firstOrder_one f.toWkp, ← SobolevH2Spacetime.firstOrder, hfirst0,
        ← TauCeti.Wkp.lowerOrderL_apply, map_zero]
      rfl
    exact SobolevH2Spacetime.ext (TauCeti.Wkp.ext_lowerOrder 1 hlo0)

/-- Normed additive commutative group structure on `SobolevH2Spacetime` induced by the Hilbert
Sobolev inner product. -/
instance instNormedAddCommGroupSobolevH2Spacetime : NormedAddCommGroup SobolevH2Spacetime :=
  SobolevH2Spacetime.innerProductCore.toNormedAddCommGroup

/-- Real inner-product space structure on `SobolevH2Spacetime`. -/
instance instInnerProductSpaceSobolevH2Spacetime : InnerProductSpace ℝ SobolevH2Spacetime :=
  InnerProductSpace.ofCore SobolevH2Spacetime.innerProductCore.toCore

private lemma inner_sobolevH2_eq_innerVal (f g : SobolevH2Spacetime) :
    ⟪f, g⟫_ℝ = SobolevH2Spacetime.innerVal f g := by
  unfold instInnerProductSpaceSobolevH2Spacetime SobolevH2Spacetime.innerProductCore
  rfl

/-- Explicit weak-derivative integral formula for the Hilbert inner product on
`SobolevH2Spacetime`:
`⟪f, g⟫_ℝ = ∫ f g + ∫ ⟪∇f, ∇g⟫ + ∑ j, ∑ k, ∫ (∂_{e_j} ∂_{e_k} f) (∂_{e_j} ∂_{e_k} g)`. -/
theorem SobolevH2Spacetime.inner_eq_integral (f g : SobolevH2Spacetime) :
    ⟪f, g⟫_ℝ =
      (∫ x : WaveSpacetime, f.valueLp x * g.valueLp x) +
        (∫ x : WaveSpacetime, ⟪f.gradientLp x, g.gradientLp x⟫_ℝ) +
        ∑ j : Fin 3, ∑ k : Fin 3,
          ∫ x : WaveSpacetime, f.secondPartialLp j k x * g.secondPartialLp j k x := by
  rw [inner_sobolevH2_eq_innerVal]
  unfold SobolevH2Spacetime.innerVal
  rfl

/-- Hilbert inner product on `SobolevH2Spacetime` decomposed into first-order `W^{1,2}` and
second-order `L²` inner products. -/
theorem SobolevH2Spacetime.inner_eq_firstOrder_add_sum (f g : SobolevH2Spacetime) :
    ⟪f, g⟫_ℝ =
      ⟪f.firstOrder, g.firstOrder⟫_ℝ +
        ∑ j : Fin 3, ∑ k : Fin 3, ⟪f.secondPartialLp j k, g.secondPartialLp j k⟫_ℝ := by
  rw [inner_sobolevH2_eq_innerVal]
  exact innerVal_eq_sum_inner f g

/-- Squared Hilbert norm on `SobolevH2Spacetime`:
`‖f‖² = ‖f.firstOrder‖² + ∑ j, ∑ k, ‖f.secondPartialLp j k‖²`. -/
theorem SobolevH2Spacetime.norm_sq_eq (f : SobolevH2Spacetime) :
    ‖f‖ ^ 2 =
      ‖f.firstOrder‖ ^ 2 + ∑ j : Fin 3, ∑ k : Fin 3, ‖f.secondPartialLp j k‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, SobolevH2Spacetime.inner_eq_firstOrder_add_sum]
  simp_rw [real_inner_self_eq_norm_sq]

/-- The `W^{1,2}` norm of `f.firstOrder` is bounded by the `H²` norm `‖f‖`. -/
theorem SobolevH2Spacetime.norm_firstOrder_le (f : SobolevH2Spacetime) :
    ‖f.firstOrder‖ ≤ ‖f‖ := by
  have hsum : 0 ≤ ∑ j : Fin 3, ∑ k : Fin 3, ‖f.secondPartialLp j k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : ‖f.firstOrder‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [SobolevH2Spacetime.norm_sq_eq]
    linarith
  nlinarith [norm_nonneg f.firstOrder, norm_nonneg f]

private lemma opNorm_sq_le_three_mul_sum_basis_sq (A : WaveSpacetime →L[ℝ] WaveSpacetime) :
    ‖A‖ ^ 2 ≤
      3 * ∑ k : Fin 3, ∑ j : Fin 3,
        ⟪spacetimeBasisVec k, A (spacetimeBasisVec j)⟫_ℝ ^ 2 := by
  have hsum_j (j : Fin 3) :
      ∑ k : Fin 3, ⟪spacetimeBasisVec k, A (spacetimeBasisVec j)⟫_ℝ ^ 2 =
        ‖A (spacetimeBasisVec j)‖ ^ 2 := by
    simpa only [real_inner_comm (spacetimeBasisVec _)] using
      sum_sq_inner_spacetimeBasisVec (A (spacetimeBasisVec j))
  have hswap :
      (∑ k : Fin 3, ∑ j : Fin 3, ⟪spacetimeBasisVec k, A (spacetimeBasisVec j)⟫_ℝ ^ 2) =
        ∑ j : Fin 3, ‖A (spacetimeBasisVec j)‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => hsum_j j
  rw [hswap]
  have hop : ‖A‖ ≤ ∑ j : Fin 3, ‖A (spacetimeBasisVec j)‖ := by
    refine A.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
    have hv := basis_decomposition_waveSpacetime v
    conv_lhs => rw [hv, map_sum]
    calc ‖∑ j : Fin 3, A (⟪spacetimeBasisVec j, v⟫_ℝ • spacetimeBasisVec j)‖
        ≤ ∑ j : Fin 3, ‖A (⟪spacetimeBasisVec j, v⟫_ℝ • spacetimeBasisVec j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin 3, |⟪spacetimeBasisVec j, v⟫_ℝ| * ‖A (spacetimeBasisVec j)‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ j : Fin 3, ‖v‖ * ‖A (spacetimeBasisVec j)‖ := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have hnorm1 := norm_spacetimeBasisVec_eq_one j
          simpa [hnorm1] using abs_real_inner_le_norm (spacetimeBasisVec j) v
      _ = (∑ j : Fin 3, ‖A (spacetimeBasisVec j)‖) * ‖v‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h0 : 0 ≤ ‖A‖ := norm_nonneg A
  rw [Fin.sum_univ_three] at hop ⊢
  nlinarith [sq_nonneg (‖A (spacetimeBasisVec 0)‖ - ‖A (spacetimeBasisVec 1)‖),
    sq_nonneg (‖A (spacetimeBasisVec 1)‖ - ‖A (spacetimeBasisVec 2)‖),
    sq_nonneg (‖A (spacetimeBasisVec 2)‖ - ‖A (spacetimeBasisVec 0)‖)]

private lemma sum_basis_sq_le_three_mul_opNorm_sq (A : WaveSpacetime →L[ℝ] WaveSpacetime) :
    (∑ k : Fin 3, ∑ j : Fin 3, ⟪spacetimeBasisVec k, A (spacetimeBasisVec j)⟫_ℝ ^ 2) ≤
      3 * ‖A‖ ^ 2 := by
  have hsum_j (j : Fin 3) :
      ∑ k : Fin 3, ⟪spacetimeBasisVec k, A (spacetimeBasisVec j)⟫_ℝ ^ 2 =
        ‖A (spacetimeBasisVec j)‖ ^ 2 := by
    simpa only [real_inner_comm (spacetimeBasisVec _)] using
      sum_sq_inner_spacetimeBasisVec (A (spacetimeBasisVec j))
  rw [Finset.sum_comm]
  simp_rw [hsum_j]
  have hle (j : Fin 3) : ‖A (spacetimeBasisVec j)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have hnorm1 := norm_spacetimeBasisVec_eq_one j
    have hb : ‖A (spacetimeBasisVec j)‖ ≤ ‖A‖ := by
      simpa [hnorm1] using A.le_opNorm (spacetimeBasisVec j)
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [Fin.sum_univ_three]
  linarith [hle 0, hle 1, hle 2]

private lemma sum_norm_secondPartialLp_sq_bounds (f : SobolevH2Spacetime) :
    ‖TauCeti.Wkp.iteratedGradient 1 f.toWkp‖ ^ 2 ≤
        3 * ∑ j : Fin 3, ∑ k : Fin 3, ‖f.secondPartialLp j k‖ ^ 2 ∧
      (∑ j : Fin 3, ∑ k : Fin 3, ‖f.secondPartialLp j k‖ ^ 2) ≤
        3 * ‖TauCeti.Wkp.iteratedGradient 1 f.toWkp‖ ^ 2 := by
  let H := TauCeti.Wkp.iteratedGradient 1 f.toWkp
  let Hc : Lp (TauCeti.IteratedGradient WaveSpacetime 1) 2 (volume : Measure WaveSpacetime) :=
    castSpacetimeLp H
  have hH_norm : ‖H‖ ^ 2 = ∫ x : WaveSpacetime, ‖Hc x‖ ^ 2 := by
    have hn : ‖H‖ = ‖Hc‖ :=
      ((TauCeti.castLpₗᵢ (𝕜 := ℝ) (p := 2) restrict_top_spacetime_eq).norm_map H).symm
    rw [hn, ← Lp.integral_norm_sq_eq_norm_sq Hc]
  have hH_int : Integrable (fun x : WaveSpacetime => ‖Hc x‖ ^ 2) volume :=
    (Lp.memLp Hc).norm.integrable_sq
  have hae : ∀ j k : Fin 3,
      (fun x : WaveSpacetime => ‖f.secondPartialLp j k x‖ ^ 2) =ᵐ[volume]
        fun x => ⟪spacetimeBasisVec k, Hc x (spacetimeBasisVec j)⟫_ℝ ^ 2 := by
    intro j k
    filter_upwards [coeFn_wkpSecondDerivLpL_ae (spacetimeBasisVec j) (spacetimeBasisVec k) f.toWkp]
      with x hx
    dsimp only [SobolevH2Spacetime.secondPartialLp, Hc, castSpacetimeLp,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [hx, TauCeti.coeFn_castLpₗᵢ, Real.norm_eq_abs, sq_abs]
  have hpart_norm (j k : Fin 3) :
      ‖f.secondPartialLp j k‖ ^ 2 =
        ∫ x : WaveSpacetime, ⟪spacetimeBasisVec k, Hc x (spacetimeBasisVec j)⟫_ℝ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (f.secondPartialLp j k)]
    exact integral_congr_ae (hae j k)
  have hpart_int (j k : Fin 3) :
      Integrable (fun x : WaveSpacetime =>
        ⟪spacetimeBasisVec k, Hc x (spacetimeBasisVec j)⟫_ℝ ^ 2) volume :=
    ((Lp.memLp (f.secondPartialLp j k)).norm.integrable_sq).congr (hae j k)
  have hsum_eq :
      (∑ j : Fin 3, ∑ k : Fin 3, ‖f.secondPartialLp j k‖ ^ 2) =
        ∫ x : WaveSpacetime,
          ∑ k : Fin 3, ∑ j : Fin 3, ⟪spacetimeBasisVec k, Hc x (spacetimeBasisVec j)⟫_ℝ ^ 2 := by
    simp_rw [hpart_norm]
    rw [Finset.sum_comm]
    trans ∑ k : Fin 3, ∫ x : WaveSpacetime,
        ∑ j : Fin 3, ⟪spacetimeBasisVec k, Hc x (spacetimeBasisVec j)⟫_ℝ ^ 2
    · refine Finset.sum_congr rfl fun k _ => ?_
      exact (integral_finsetSum Finset.univ fun j _ => hpart_int j k).symm
    · exact (integral_finsetSum Finset.univ fun k _ =>
        integrable_finsetSum Finset.univ fun j _ => hpart_int j k).symm
  have hsum_int :
      Integrable (fun x : WaveSpacetime =>
        ∑ k : Fin 3, ∑ j : Fin 3, ⟪spacetimeBasisVec k, Hc x (spacetimeBasisVec j)⟫_ℝ ^ 2) volume :=
    integrable_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum Finset.univ fun j _ => hpart_int j k
  rw [hH_norm, hsum_eq]
  constructor
  · rw [← integral_const_mul]
    exact integral_mono hH_int (hsum_int.const_mul 3) fun x =>
      opNorm_sq_le_three_mul_sum_basis_sq (Hc x)
  · rw [← integral_const_mul]
    exact integral_mono hsum_int (hH_int.const_mul 3) fun x =>
      sum_basis_sq_le_three_mul_opNorm_sq (Hc x)

/-- Equivalence of squared norms between `SobolevH2Spacetime` and `TauCeti.Wkp`:
`‖f.toWkp‖² ≤ 3 * ‖f‖²` and `‖f‖² ≤ 3 * ‖f.toWkp‖²`. -/
theorem SobolevH2Spacetime.norm_sq_equiv_toWkp (f : SobolevH2Spacetime) :
    ‖f.toWkp‖ ^ 2 ≤ 3 * ‖f‖ ^ 2 ∧ ‖f‖ ^ 2 ≤ 3 * ‖f.toWkp‖ ^ 2 := by
  have hwkp :
      ‖f.toWkp‖ ^ 2 =
        ‖TauCeti.Wkp.lowerOrder 1 f.toWkp‖ ^ 2 + ‖TauCeti.Wkp.iteratedGradient 1 f.toWkp‖ ^ 2 :=
    TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 f.toWkp
  have hfo : TauCeti.Wkp.lowerOrder 1 f.toWkp = f.firstOrder :=
    (TauCeti.Wkp.firstOrder_one f.toWkp).symm
  rw [hfo] at hwkp
  obtain ⟨hb1, hb2⟩ := sum_norm_secondPartialLp_sq_bounds f
  set A := ‖f.firstOrder‖ ^ 2
  set B := ‖TauCeti.Wkp.iteratedGradient 1 f.toWkp‖ ^ 2
  set C := ∑ j : Fin 3, ∑ k : Fin 3, ‖f.secondPartialLp j k‖ ^ 2
  have hA : 0 ≤ A := sq_nonneg _
  have hB : 0 ≤ B := sq_nonneg _
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [SobolevH2Spacetime.norm_sq_eq, hwkp]
  change A + B ≤ 3 * (A + C) ∧ A + C ≤ 3 * (A + B)
  have hb1' : B ≤ 3 * C := hb1
  have hb2' : C ≤ 3 * B := hb2
  constructor <;> linarith

/-- Bi-continuous real-linear equivalence between `SobolevH2Spacetime` and
`TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2`. -/
def SobolevH2Spacetime.toWkpCLE :
    SobolevH2Spacetime ≃L[ℝ] TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 2 :=
  ContinuousLinearEquiv.equivOfInverse
    (SobolevH2Spacetime.toWkpLinearEquiv.toLinearMap.mkContinuous 2 fun f => by
      have h := (SobolevH2Spacetime.norm_sq_equiv_toWkp f).1
      have h0 : 0 ≤ 2 * ‖f‖ := by positivity
      have h1 : 0 ≤ ‖f.toWkp‖ := norm_nonneg _
      change ‖f.toWkp‖ ≤ 2 * ‖f‖
      nlinarith [sq_nonneg ‖f‖])
    (SobolevH2Spacetime.toWkpLinearEquiv.symm.toLinearMap.mkContinuous 2 fun w => by
      let f : SobolevH2Spacetime := ⟨w⟩
      have h := (SobolevH2Spacetime.norm_sq_equiv_toWkp f).2
      have h0 : 0 ≤ 2 * ‖w‖ := by positivity
      have h1 : 0 ≤ ‖f‖ := norm_nonneg _
      change ‖f‖ ≤ 2 * ‖w‖
      nlinarith [sq_nonneg ‖w‖])
    (fun f => by cases f; rfl)
    (fun _ => rfl)

/-- Evaluation of `SobolevH2Spacetime.toWkpCLE` recovers `toWkp`. -/
@[grind =]
theorem SobolevH2Spacetime.toWkpCLE_apply (f : SobolevH2Spacetime) :
    SobolevH2Spacetime.toWkpCLE f = f.toWkp := by
  unfold SobolevH2Spacetime.toWkpCLE SobolevH2Spacetime.toWkpLinearEquiv
  rfl

/-- `SobolevH2Spacetime` is a complete real Hilbert space. -/
instance instCompleteSpaceSobolevH2Spacetime : CompleteSpace SobolevH2Spacetime where
  complete {l} hl := by
    obtain ⟨w, hw⟩ := CompleteSpace.complete
      (hl.map SobolevH2Spacetime.toWkpCLE.toContinuousLinearMap.uniformContinuous)
    refine ⟨SobolevH2Spacetime.toWkpCLE.symm w, fun s hs => ?_⟩
    have hcomp := (SobolevH2Spacetime.toWkpCLE.symm.continuous.tendsto w).comp hw
    have himg : (SobolevH2Spacetime.toWkpCLE.symm ∘ SobolevH2Spacetime.toWkpCLE) ⁻¹' s ∈ l :=
      hcomp hs
    have hid : SobolevH2Spacetime.toWkpCLE.symm ∘ SobolevH2Spacetime.toWkpCLE = id :=
      funext SobolevH2Spacetime.toWkpCLE.symm_apply_apply
    rwa [hid, preimage_id] at himg

/-- Smooth compactly supported test functions are dense in `SobolevH2Spacetime`. -/
theorem SobolevH2Spacetime.denseRange_ofTestFunction :
    DenseRange SobolevH2Spacetime.ofTestFunction := by
  have heq : SobolevH2Spacetime.ofTestFunction =
      SobolevH2Spacetime.toWkpCLE.symm ∘
        TauCeti.Wkp.ofTestFunctionₗ (mu := (volume : Measure WaveSpacetime)) (p := 2) 2 := by
    unfold SobolevH2Spacetime.ofTestFunction SobolevH2Spacetime.toWkpCLE
      SobolevH2Spacetime.toWkpLinearEquiv
    rfl
  rw [heq]
  exact SobolevH2Spacetime.toWkpCLE.symm.surjective.denseRange.comp
    (TauCeti.Wkp.denseRange_ofTestFunctionₗ_top ENNReal.ofNat_ne_top 2)
    SobolevH2Spacetime.toWkpCLE.symm.continuous

/-- Continuous linear projection `f ↦ f.firstOrder` from `SobolevH2Spacetime` to
`W^{1,2}(ℝ × ℝ²)`. -/
def SobolevH2Spacetime.firstOrderCLM :
    SobolevH2Spacetime →L[ℝ] TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2 :=
  (TauCeti.Wkp.firstOrderL 1).comp SobolevH2Spacetime.toWkpCLE.toContinuousLinearMap

/-- Evaluation of `firstOrderCLM` yields `firstOrder`. -/
@[grind =]
theorem SobolevH2Spacetime.firstOrderCLM_apply (f : SobolevH2Spacetime) :
    SobolevH2Spacetime.firstOrderCLM f = f.firstOrder := by
  unfold SobolevH2Spacetime.firstOrderCLM SobolevH2Spacetime.firstOrder
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    SobolevH2Spacetime.toWkpCLE_apply, TauCeti.Wkp.firstOrderL_apply]

/-- Continuous linear directional first-order weak-derivative operator
`SobolevH2Spacetime →L[ℝ] W^{1,2}(ℝ × ℝ²)`. -/
def SobolevH2Spacetime.dirDerivW1pCLM (v : WaveSpacetime) :
    SobolevH2Spacetime →L[ℝ] TauCeti.W1p (volume : Measure WaveSpacetime) ⊤ 2 :=
  (wkpDirDerivW1pL v).comp SobolevH2Spacetime.toWkpCLE.toContinuousLinearMap

/-- Continuous linear second-order weak partial derivative operator
`SobolevH2Spacetime →L[ℝ] L²(ℝ × ℝ²)`. -/
def SobolevH2Spacetime.secondPartialCLM (j k : Fin 3) :
    SobolevH2Spacetime →L[ℝ] Lp ℝ 2 (volume : Measure WaveSpacetime) :=
  (wkpSecondDerivLpL (spacetimeBasisVec j) (spacetimeBasisVec k)).comp
    SobolevH2Spacetime.toWkpCLE.toContinuousLinearMap

/-- Evaluation of `secondPartialCLM` yields `secondPartialLp`. -/
@[simp, grind =]
theorem SobolevH2Spacetime.secondPartialCLM_apply (j k : Fin 3) (f : SobolevH2Spacetime) :
    SobolevH2Spacetime.secondPartialCLM j k f = f.secondPartialLp j k := by
  unfold SobolevH2Spacetime.secondPartialCLM SobolevH2Spacetime.secondPartialLp
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    SobolevH2Spacetime.toWkpCLE_apply]

/-- On a smooth compactly supported test function `φ`, `firstOrder` agrees with
`TauCeti.W1p.ofTestFunctionₗ`. -/
theorem SobolevH2Spacetime.firstOrder_ofTestFunction_eq
    (φ : 𝓓((⊤ : Opens WaveSpacetime), ℝ)) :
    (SobolevH2Spacetime.ofTestFunction φ).firstOrder =
      TauCeti.W1p.ofTestFunctionₗ (volume : Measure WaveSpacetime) ⊤ 2 φ := by
  apply TauCeti.W1p.ext_value
  rw [SobolevH2Spacetime.firstOrder, SobolevH2Spacetime.ofTestFunction,
    TauCeti.Wkp.value_firstOrder 1, TauCeti.Wkp.value_ofTestFunctionₗ,
    TauCeti.W1p.value_ofTestFunctionₗ]

/-- On a smooth compactly supported test function `φ`, `dirDerivW1pCLM v` agrees with the
classical directional derivative `TestFunction.lineDerivCLM ℝ v φ` embedded into `W^{1,2}`. -/
theorem SobolevH2Spacetime.dirDerivW1pCLM_ofTestFunction_eq (v : WaveSpacetime)
    (φ : 𝓓((⊤ : Opens WaveSpacetime), ℝ)) :
    SobolevH2Spacetime.dirDerivW1pCLM v (SobolevH2Spacetime.ofTestFunction φ) =
      TauCeti.W1p.ofTestFunctionₗ (volume : Measure WaveSpacetime) ⊤ 2
        (TestFunction.lineDerivCLM ℝ v φ) := by
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  have hdphi : ∀ x : WaveSpacetime,
      (TestFunction.lineDerivCLM ℝ v φ : 𝓓((⊤ : Opens WaveSpacetime), ℝ)) x =
        lineDeriv ℝ (φ : WaveSpacetime → ℝ) x v :=
    fun _ => TestFunction.lineDerivCLM_apply_of_le le_top
  unfold SobolevH2Spacetime.dirDerivW1pCLM
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    SobolevH2Spacetime.toWkpCLE_apply]
  dsimp only [SobolevH2Spacetime.ofTestFunction]
  rw [value_wkpDirDerivW1pL, TauCeti.W1p.value_ofTestFunctionₗ]
  have hfo : TauCeti.Wkp.firstOrder 1 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (p := 2) 2 φ) =
      TauCeti.W1p.ofTestFunctionₗ (volume : Measure WaveSpacetime) ⊤ 2 φ :=
    SobolevH2Spacetime.firstOrder_ofTestFunction_eq φ
  rw [hfo]
  have hφ1 : ContDiff ℝ 1 (φ : WaveSpacetime → ℝ) := φ.contDiff.of_le (by simp)
  filter_upwards [(innerSL ℝ v).coeFn_compLpL (p := 2)
      (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)),
    TauCeti.W1p.gradient_ofTestFunctionₗ (mu := volume) (p := 2) φ ▸
      TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
    TauCeti.testFunctionLp_apply_ae (mu := volume) 2 (TestFunction.lineDerivCLM ℝ v φ)]
    with x hx1 hx2 hx3
  rw [hx1, innerSL_apply_apply, hx2, hx3, hdphi x, gradient, real_inner_comm,
    InnerProductSpace.toDual_symm_apply,
    (hφ1.differentiable one_ne_zero x).lineDeriv_eq_fderiv]

/-- On a smooth compactly supported test function `φ`, `secondPartialLp j k` agrees almost
everywhere with the classical iterated directional derivative along `e_k` then `e_j`. -/
theorem SobolevH2Spacetime.secondPartial_ofTestFunction_ae (j k : Fin 3)
    (φ : 𝓓((⊤ : Opens WaveSpacetime), ℝ)) :
    (⇑((SobolevH2Spacetime.ofTestFunction φ).secondPartialLp j k) : WaveSpacetime → ℝ) =ᵐ[volume]
      fun p => lineDeriv ℝ (fun q => lineDeriv ℝ (φ : WaveSpacetime → ℝ) q (spacetimeBasisVec k))
        p (spacetimeBasisVec j) := by
  let u := SobolevH2Spacetime.ofTestFunction φ
  have hμ : (volume : Measure WaveSpacetime) ≤
      (volume : Measure WaveSpacetime).restrict ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime) :=
    restrict_top_spacetime_eq.ge
  have hval : (TauCeti.Wkp.value 2 u.toWkp : WaveSpacetime → ℝ) =ᵐ[
      (volume : Measure WaveSpacetime).restrict (⊤ : Opens WaveSpacetime)] φ := by
    dsimp only [u, SobolevH2Spacetime.ofTestFunction]
    rw [TauCeti.Wkp.value_ofTestFunctionₗ]
    exact TauCeti.testFunctionLp_apply_ae 2 φ
  have hchain := (TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 u.toWkp
    (φ.contDiff.of_le (by simp)).contDiffOn hval).filter_mono (ae_mono hμ)
  filter_upwards [coeFn_wkpSecondDerivLpL_ae (spacetimeBasisVec j) (spacetimeBasisVec k) u.toWkp,
    hchain] with p hp1 hp2
  dsimp only [SobolevH2Spacetime.secondPartialLp]
  rw [hp1, hp2, TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
  have hφ2 : ContDiff ℝ (1 + 1 : WithTop ℕ∞) (φ : WaveSpacetime → ℝ) :=
    φ.contDiff.of_le (by simp)
  have hgrad_diff : DifferentiableAt ℝ (_root_.gradient (φ : WaveSpacetime → ℝ)) p :=
    ((InnerProductSpace.toDual ℝ WaveSpacetime).symm.contDiff.comp
      (hφ2.fderiv_right (m := 1) le_rfl)).differentiable one_ne_zero p
  have hinner_fderiv :
      ⟪spacetimeBasisVec k, fderiv ℝ (_root_.gradient (φ : WaveSpacetime → ℝ)) p
        (spacetimeBasisVec j)⟫_ℝ =
        lineDeriv ℝ (fun q => ⟪spacetimeBasisVec k, _root_.gradient (φ : WaveSpacetime → ℝ) q⟫_ℝ)
          p (spacetimeBasisVec j) := by
    have hcomp := ((innerSL ℝ (spacetimeBasisVec k)).hasFDerivAt.comp p
      hgrad_diff.hasFDerivAt).hasLineDerivAt (spacetimeBasisVec j)
    exact hcomp.lineDeriv.symm
  rw [hinner_fderiv]
  congr 1
  ext q
  have hφ1 : ContDiff ℝ 1 (φ : WaveSpacetime → ℝ) := φ.contDiff.of_le (by simp)
  rw [gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply,
    (hφ1.differentiable one_ne_zero q).lineDeriv_eq_fderiv]

/-! ### Real Schwartz embedding into `SobolevH2Spacetime` -/

private def realSchwartzHessianLp (G : 𝓢(WaveSpacetime, ℝ)) :
    Lp (TauCeti.IteratedGradient WaveSpacetime 1) 2
      ((volume : Measure WaveSpacetime).restrict
        ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime)) :=
  let G_grad : 𝓢(WaveSpacetime, WaveSpacetime) :=
    (SchwartzMap.fderivCLM ℝ WaveSpacetime ℝ G).postcompCLM
      ((InnerProductSpace.toDual ℝ WaveSpacetime).symm.toContinuousLinearMap)
  let G_hess : 𝓢(WaveSpacetime, TauCeti.IteratedGradient WaveSpacetime 1) :=
    SchwartzMap.fderivCLM ℝ WaveSpacetime WaveSpacetime G_grad
  TauCeti.castLpₗᵢ (𝕜 := ℝ) (p := 2) restrict_top_spacetime_eq.symm (G_hess.toLp 2 volume)

private lemma hasWeakFDerivOn_realSchwartzHessianLp (G : 𝓢(WaveSpacetime, ℝ)) :
    TauCeti.HasWeakFDerivOn (volume : Measure WaveSpacetime) ⊤
      (TauCeti.Wkp.iteratedGradient 0
        (SchwartzMap.realToW1p G : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 1))
      (realSchwartzHessianLp G) := by
  let u1 : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 1 := SchwartzMap.realToW1p G
  let G_grad : 𝓢(WaveSpacetime, WaveSpacetime) :=
    (SchwartzMap.fderivCLM ℝ WaveSpacetime ℝ G).postcompCLM
      ((InnerProductSpace.toDual ℝ WaveSpacetime).symm.toContinuousLinearMap)
  let G_hess : 𝓢(WaveSpacetime, TauCeti.IteratedGradient WaveSpacetime 1) :=
    SchwartzMap.fderivCLM ℝ WaveSpacetime WaveSpacetime G_grad
  have hweak : TauCeti.HasWeakFDerivOn (volume : Measure WaveSpacetime) ⊤
      (G_grad : WaveSpacetime → WaveSpacetime)
      (fderiv ℝ (G_grad : WaveSpacetime → WaveSpacetime)) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn
      (((G_grad.smooth ⊤).continuous_fderiv (by simp)).locallyIntegrable.locallyIntegrableOn _)
      fun _ _ => G_grad.differentiableAt
  have hμ : (volume : Measure WaveSpacetime).restrict
      ((⊤ : Opens WaveSpacetime) : Set WaveSpacetime) ≤ volume :=
    restrict_top_spacetime_eq.le
  have hgrad_ae :
      (⇑(TauCeti.Wkp.iteratedGradient 0 u1) :
        WaveSpacetime → WaveSpacetime) =ᵐ[volume]
        (G_grad : WaveSpacetime → WaveSpacetime) := by
    rw [TauCeti.Wkp.iteratedGradient_zero u1]
    filter_upwards [SchwartzMap.coeFn_gradient_realToW1p_ae G] with x hx
    rw [hx]
    simp only [G_grad, SchwartzMap.postcompCLM_apply, SchwartzMap.fderivCLM_apply]
    rfl
  have hhess_ae :
      (⇑(realSchwartzHessianLp G) :
        WaveSpacetime → TauCeti.IteratedGradient WaveSpacetime 1) =ᵐ[volume]
        fderiv ℝ (G_grad : WaveSpacetime → WaveSpacetime) := by
    filter_upwards [G_hess.coeFn_toLp 2 volume] with x hx
    dsimp only [realSchwartzHessianLp]
    rw [TauCeti.coeFn_castLpₗᵢ, hx, SchwartzMap.fderivCLM_apply]
  exact (hweak.congr_ae (hgrad_ae.symm.filter_mono (ae_mono hμ))).congr_ae_deriv
    (hhess_ae.symm.filter_mono (ae_mono hμ))

/-- Embed a real Schwartz function `G ∈ 𝓢(WaveSpacetime, ℝ)` into `SobolevH2Spacetime`. -/
def realSchwartzToH2 (G : 𝓢(WaveSpacetime, ℝ)) : SobolevH2Spacetime :=
  ⟨TauCeti.Wkp.mk 0
    (SchwartzMap.realToW1p G : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 1)
    (realSchwartzHessianLp G) (hasWeakFDerivOn_realSchwartzHessianLp G)⟩

/-- The first-order `W^{1,2}` projection of `realSchwartzToH2 G` equals
`SchwartzMap.realToW1p G`. -/
@[simp, grind =]
theorem firstOrder_realSchwartzToH2 (G : 𝓢(WaveSpacetime, ℝ)) :
    (realSchwartzToH2 G).firstOrder = SchwartzMap.realToW1p G := by
  unfold realSchwartzToH2 SobolevH2Spacetime.firstOrder
  exact (TauCeti.Wkp.firstOrder_one _).trans
    (TauCeti.Wkp.lowerOrder_mk 0
      (SchwartzMap.realToW1p G : TauCeti.Wkp (volume : Measure WaveSpacetime) ⊤ 2 1)
      (realSchwartzHessianLp G) (hasWeakFDerivOn_realSchwartzHessianLp G))

/-- Almost everywhere on `WaveSpacetime`, `(realSchwartzToH2 G).valueLp` agrees with `G`. -/
theorem valueLp_realSchwartzToH2_ae (G : 𝓢(WaveSpacetime, ℝ)) :
    (⇑(realSchwartzToH2 G).valueLp : WaveSpacetime → ℝ) =ᵐ[volume] G := by
  unfold SobolevH2Spacetime.valueLp
  rw [firstOrder_realSchwartzToH2]
  filter_upwards [SchwartzMap.coeFn_value_realToW1p_ae G] with x hx
  dsimp only [castSpacetimeLp, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]
  rw [TauCeti.coeFn_castLpₗᵢ, hx]

/-! ### Unitary angular-frequency Fourier transform on `SobolevH2Spacetime` -/

/-- Unitary angular-frequency Bochner–Plancherel Fourier transform on `SobolevH2Spacetime`,
mapping `f` to `bochnerPlancherelEquiv WaveSpacetime ℂ (W1p.toComplexLp f.firstOrder)` in
`L²(ℝ × ℝ²; ℂ)`. -/
def fourierH2 : SobolevH2Spacetime →L[ℝ] Lp ℂ 2 (volume : Measure WaveSpacetime) :=
  ((MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ).toLinearIsometry.toContinuousLinearMap
    |>.restrictScalars ℝ).comp
    (TauCeti.W1p.toComplexLpL.comp SobolevH2Spacetime.firstOrderCLM)

/-- Definitional characterization of `fourierH2` on an element `f : SobolevH2Spacetime`. -/
theorem fourierH2_def (f : SobolevH2Spacetime) :
    fourierH2 f =
      MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ
        (TauCeti.W1p.toComplexLp f.firstOrder) := by
  unfold fourierH2
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, TauCeti.W1p.toComplexLpL_apply,
    SobolevH2Spacetime.firstOrderCLM_apply]

/-- Angular-frequency Bochner–Fourier transform of `SobolevH2Spacetime.dirDerivW1pCLM v f` equals
`(i ⟪Ξ, v⟫) * fourierH2 f Ξ` almost everywhere. -/
theorem SobolevH2Spacetime.bochnerFourier_dirDerivW1pCLM_ae (v : WaveSpacetime)
    (f : SobolevH2Spacetime) :
    (⇑(MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ
      (TauCeti.W1p.toComplexLp (SobolevH2Spacetime.dirDerivW1pCLM v f))) :
      WaveSpacetime → ℂ) =ᵐ[volume]
      fun Ξ => (Complex.I * (⟪Ξ, v⟫_ℝ : ℂ)) * fourierH2 f Ξ := by
  have hw_eq : TauCeti.W1p.toComplexLp (SobolevH2Spacetime.dirDerivW1pCLM v f) =
      TauCeti.W1p.dirDerivComplexLp f.firstOrder v := by
    unfold SobolevH2Spacetime.dirDerivW1pCLM SobolevH2Spacetime.firstOrder
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      SobolevH2Spacetime.toWkpCLE_apply, toComplexLp_wkpDirDerivW1pL]
  rw [hw_eq, fourierH2_def]
  exact TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae f.firstOrder v

/-- Angular-frequency Bochner–Fourier transform of the second weak partial derivative
`f.secondPartialLp j k` equals `-⟪Ξ, e_j⟫ ⟪Ξ, e_k⟫ fourierH2 f Ξ` almost everywhere. -/
theorem bochnerFourier_secondPartial_ae (j k : Fin 3) (f : SobolevH2Spacetime) :
    (⇑(MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ
      (Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime)
        (f.secondPartialLp j k))) : WaveSpacetime → ℂ) =ᵐ[volume]
      fun Ξ =>
        -((⟪Ξ, spacetimeBasisVec j⟫_ℝ * ⟪Ξ, spacetimeBasisVec k⟫_ℝ : ℝ) : ℂ) * fourierH2 f Ξ := by
  unfold SobolevH2Spacetime.secondPartialLp
  rw [complex_wkpSecondDerivLpL]
  have h1 := TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae
    (wkpDirDerivW1pL (spacetimeBasisVec k) f.toWkp) (spacetimeBasisVec j)
  have h2 :
      (⇑(MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ
        (TauCeti.W1p.toComplexLp (wkpDirDerivW1pL (spacetimeBasisVec k) f.toWkp))) :
        WaveSpacetime → ℂ) =ᵐ[volume]
        fun Ξ => (Complex.I * (⟪Ξ, spacetimeBasisVec k⟫_ℝ : ℂ)) * fourierH2 f Ξ := by
    rw [toComplexLp_wkpDirDerivW1pL, fourierH2_def]
    unfold SobolevH2Spacetime.firstOrder
    exact TauCeti.W1p.bochnerPlancherelEquiv_dirDerivComplexLp_ae
      (TauCeti.Wkp.firstOrder 1 f.toWkp) (spacetimeBasisVec k)
  filter_upwards [h1, h2] with Ξ hΞ1 hΞ2
  rw [hΞ1, hΞ2]
  push_cast
  linear_combination
    (⟪Ξ, spacetimeBasisVec j⟫_ℝ : ℂ) * (⟪Ξ, spacetimeBasisVec k⟫_ℝ : ℂ) *
      fourierH2 f Ξ * Complex.I_sq

private lemma integrable_secondPartial_fourier_term (j k : Fin 3)
    (f g : SobolevH2Spacetime) :
    Integrable (fun Ξ : WaveSpacetime =>
      (((⟪Ξ, spacetimeBasisVec j⟫_ℝ * ⟪Ξ, spacetimeBasisVec k⟫_ℝ) ^ 2 : ℝ) : ℂ) *
        ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) volume := by
  let Fjk := MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ
    (Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) (f.secondPartialLp j k))
  let Gjk := MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ
    (Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) (g.secondPartialLp j k))
  refine (L2.integrable_inner Fjk Gjk).congr ?_
  filter_upwards [bochnerFourier_secondPartial_ae j k f,
    bochnerFourier_secondPartial_ae j k g] with Ξ hfΞ hgΞ
  dsimp only [Fjk, Gjk]
  rw [hfΞ, hgΞ, RCLike.inner_apply, RCLike.inner_apply]
  simp only [map_mul, map_neg, Complex.conj_ofReal]
  push_cast
  ring

private lemma integrable_norm_pow_four_mul_inner_fourierH2 (f g : SobolevH2Spacetime) :
    Integrable (fun Ξ : WaveSpacetime =>
      ((‖Ξ‖ ^ 4 : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) volume := by
  have hsum :
      Integrable (fun Ξ : WaveSpacetime =>
        ∑ j : Fin 3, ∑ k : Fin 3,
          (((⟪Ξ, spacetimeBasisVec j⟫_ℝ * ⟪Ξ, spacetimeBasisVec k⟫_ℝ) ^ 2 : ℝ) : ℂ) *
            ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) volume :=
    integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun k _ => integrable_secondPartial_fourier_term j k f g
  refine hsum.congr (.of_forall fun Ξ => ?_)
  dsimp only
  simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  congr 1
  have hfactor :
      (∑ j : Fin 3, ∑ k : Fin 3,
        (⟪Ξ, spacetimeBasisVec j⟫_ℝ * ⟪Ξ, spacetimeBasisVec k⟫_ℝ) ^ 2) =
        (∑ j : Fin 3, ⟪Ξ, spacetimeBasisVec j⟫_ℝ ^ 2) *
          (∑ k : Fin 3, ⟪Ξ, spacetimeBasisVec k⟫_ℝ ^ 2) := by
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfactor, sum_sq_inner_spacetimeBasisVec]
  push_cast
  ring

/-- Integrability of the weighted Fourier inner-product integrand
`((1 + ‖Ξ‖² + ‖Ξ‖⁴ : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ` on `WaveSpacetime`. -/
theorem integrable_weight_mul_inner_fourierH2 (f g : SobolevH2Spacetime) :
    Integrable (fun Ξ : WaveSpacetime =>
      ((1 + ‖Ξ‖ ^ 2 + ‖Ξ‖ ^ 4 : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) volume := by
  have h12 :
      Integrable (fun Ξ : WaveSpacetime =>
        ((1 + ‖Ξ‖ ^ 2 : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) volume := by
    have hsplit :
        (fun Ξ : WaveSpacetime =>
          ((1 + ‖Ξ‖ ^ 2 : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) =
          fun Ξ => ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ +
            (‖Ξ‖ ^ 2 : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ := by
      ext Ξ; push_cast; ring
    rw [hsplit]
    refine (L2.integrable_inner (fourierH2 f) (fourierH2 g)).add ?_
    rw [fourierH2_def f, fourierH2_def g]
    exact TauCeti.W1p.integrable_norm_sq_mul_inner_bochnerFourier f.firstOrder g.firstOrder
  refine (h12.add (integrable_norm_pow_four_mul_inner_fourierH2 f g)).congr
    (.of_forall fun Ξ => ?_)
  dsimp only [Pi.add_apply]
  push_cast
  ring

/-- Complex Fourier Parseval identity for the Hilbert inner product on `SobolevH2Spacetime`:
`∫ Ξ, ((1 + ‖Ξ‖² + ‖Ξ‖⁴ : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ = (⟪f, g⟫_ℝ : ℂ)`. -/
theorem integral_weight_mul_inner_fourierH2 (f g : SobolevH2Spacetime) :
    (∫ Ξ : WaveSpacetime,
      ((1 + ‖Ξ‖ ^ 2 + ‖Ξ‖ ^ 4 : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) =
      (⟪f, g⟫_ℝ : ℂ) := by
  have h12 :
      Integrable (fun Ξ : WaveSpacetime =>
        ((1 + ‖Ξ‖ ^ 2 : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) volume := by
    have hsplit :
        (fun Ξ : WaveSpacetime =>
          ((1 + ‖Ξ‖ ^ 2 : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) =
          fun Ξ => ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ +
            (‖Ξ‖ ^ 2 : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ := by
      ext Ξ; push_cast; ring
    rw [hsplit]
    refine (L2.integrable_inner (fourierH2 f) (fourierH2 g)).add ?_
    rw [fourierH2_def f, fourierH2_def g]
    exact TauCeti.W1p.integrable_norm_sq_mul_inner_bochnerFourier f.firstOrder g.firstOrder
  have h4 := integrable_norm_pow_four_mul_inner_fourierH2 f g
  have hsplit_all :
      (fun Ξ : WaveSpacetime =>
        ((1 + ‖Ξ‖ ^ 2 + ‖Ξ‖ ^ 4 : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) =
        fun Ξ =>
          ((1 + ‖Ξ‖ ^ 2 : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ +
            ((‖Ξ‖ ^ 4 : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ := by
    ext Ξ; push_cast; ring
  have h12_eq :
      (∫ Ξ : WaveSpacetime,
        ((1 + ‖Ξ‖ ^ 2 : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) =
        (⟪f.firstOrder, g.firstOrder⟫_ℝ : ℂ) := by
    rw [fourierH2_def f, fourierH2_def g]
    exact TauCeti.W1p.integral_one_add_norm_sq_mul_inner_bochnerFourier f.firstOrder g.firstOrder
  rw [hsplit_all, integral_add h12 h4, h12_eq,
     SobolevH2Spacetime.inner_eq_firstOrder_add_sum, Complex.ofReal_add]
  congr 1
  rw [Complex.ofReal_sum]
  have hjk_eq (j k : Fin 3) :
      (∫ Ξ : WaveSpacetime,
        (((⟪Ξ, spacetimeBasisVec j⟫_ℝ * ⟪Ξ, spacetimeBasisVec k⟫_ℝ) ^ 2 : ℝ) : ℂ) *
          ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) =
        (⟪f.secondPartialLp j k, g.secondPartialLp j k⟫_ℝ : ℂ) := by
    let fc := Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) (f.secondPartialLp j k)
    let gc := Complex.ofRealCLM.compLpL 2 (volume : Measure WaveSpacetime) (g.secondPartialLp j k)
    have hparseval :
        ∫ Ξ : WaveSpacetime,
          ⟪MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ fc Ξ,
            MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ gc Ξ⟫_ℂ =
          (⟪f.secondPartialLp j k, g.secondPartialLp j k⟫_ℝ : ℂ) := by
      rw [← L2.inner_def, MeasureTheory.Lp.inner_bochnerPlancherelEquiv, L2.inner_def,
        L2.inner_def, ← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL (f.secondPartialLp j k),
        Complex.ofRealCLM.coeFn_compLpL (g.secondPartialLp j k)] with x hfx hgx
      rw [hfx, hgx, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, RCLike.inner_apply,
        RCLike.inner_apply, Complex.conj_ofReal, conj_trivial, Complex.ofReal_mul]
    rw [← hparseval]
    refine integral_congr_ae ?_
    filter_upwards [bochnerFourier_secondPartial_ae j k f,
      bochnerFourier_secondPartial_ae j k g] with Ξ hfΞ hgΞ
    dsimp only [fc, gc]
    rw [hfΞ, hgΞ, RCLike.inner_apply, RCLike.inner_apply]
    simp only [map_mul, map_neg, Complex.conj_ofReal]
    push_cast
    ring
  have h4_eq :
      (fun Ξ : WaveSpacetime =>
        ((‖Ξ‖ ^ 4 : ℝ) : ℂ) * ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ) =
        fun Ξ => ∑ j : Fin 3, ∑ k : Fin 3,
          (((⟪Ξ, spacetimeBasisVec j⟫_ℝ * ⟪Ξ, spacetimeBasisVec k⟫_ℝ) ^ 2 : ℝ) : ℂ) *
            ⟪fourierH2 f Ξ, fourierH2 g Ξ⟫_ℂ := by
    ext Ξ
    simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 1
    have hfactor :
        (∑ j : Fin 3, ∑ k : Fin 3,
          (⟪Ξ, spacetimeBasisVec j⟫_ℝ * ⟪Ξ, spacetimeBasisVec k⟫_ℝ) ^ 2) =
          (∑ j : Fin 3, ⟪Ξ, spacetimeBasisVec j⟫_ℝ ^ 2) *
            (∑ k : Fin 3, ⟪Ξ, spacetimeBasisVec k⟫_ℝ ^ 2) := by
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfactor, sum_sq_inner_spacetimeBasisVec]
    push_cast
    ring
  rw [h4_eq, integral_finsetSum Finset.univ fun j _ =>
    integrable_finsetSum Finset.univ fun k _ => integrable_secondPartial_fourier_term j k f g]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_sum, integral_finsetSum Finset.univ fun k _ =>
    integrable_secondPartial_fourier_term j k f g]
  exact Finset.sum_congr rfl fun k _ => hjk_eq j k

/-- Exact angular-frequency Fourier representation of the Hilbert inner product on
`SobolevH2Spacetime`:
`⟪f, g⟫_ℝ = ∫ Ξ, (1 + ‖Ξ‖² + ‖Ξ‖⁴) * (fourierH2 f Ξ * star (fourierH2 g Ξ)).re`. -/
theorem inner_eq_integral_fourierH2 (f g : SobolevH2Spacetime) :
    ⟪f, g⟫_ℝ =
      ∫ Ξ : WaveSpacetime,
        (1 + ‖Ξ‖ ^ 2 + ‖Ξ‖ ^ 4) * (fourierH2 f Ξ * star (fourierH2 g Ξ)).re := by
  have hint := integrable_weight_mul_inner_fourierH2 g f
  have hc1 := congrArg Complex.reCLM (integral_weight_mul_inner_fourierH2 g f)
  rw [← Complex.reCLM.integral_comp_comm hint, Complex.reCLM_apply, Complex.ofReal_re,
    real_inner_comm] at hc1
  rw [← hc1]
  refine integral_congr_ae (.of_forall fun Ξ => ?_)
  dsimp only [Function.comp_apply]
  rw [Complex.reCLM_apply, Complex.re_ofReal_mul, RCLike.inner_apply, RCLike.star_def]

/-- Integrability of `(1 + ‖Ξ‖² + ‖Ξ‖⁴) * ‖fourierH2 f Ξ‖²` on `WaveSpacetime`. -/
theorem integrable_weight_mul_norm_fourierH2_sq (f : SobolevH2Spacetime) :
    Integrable (fun Ξ : WaveSpacetime =>
      (1 + ‖Ξ‖ ^ 2 + ‖Ξ‖ ^ 4) * ‖fourierH2 f Ξ‖ ^ 2) volume := by
  refine (Complex.reCLM.integrable_comp (integrable_weight_mul_inner_fourierH2 f f)).congr
    (.of_forall fun Ξ => ?_)
  dsimp only [Function.comp_apply]
  rw [Complex.reCLM_apply, Complex.re_ofReal_mul]
  exact congrArg ((1 + ‖Ξ‖ ^ 2 + ‖Ξ‖ ^ 4) * ·)
    (inner_self_eq_norm_sq (𝕜 := ℂ) (fourierH2 f Ξ))

/-- Exact Parseval identity for the squared Hilbert norm on `SobolevH2Spacetime`:
`∫ Ξ, (1 + ‖Ξ‖² + ‖Ξ‖⁴) * ‖fourierH2 f Ξ‖² = ‖f‖²`. -/
theorem integral_weight_mul_norm_fourierH2_sq_eq (f : SobolevH2Spacetime) :
    ∫ Ξ : WaveSpacetime, (1 + ‖Ξ‖ ^ 2 + ‖Ξ‖ ^ 4) * ‖fourierH2 f Ξ‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_fourierH2]
  refine integral_congr_ae (.of_forall fun Ξ => ?_)
  dsimp only
  congr 1
  have h1 : (fourierH2 f Ξ * star (fourierH2 f Ξ)).re =
      RCLike.re ⟪fourierH2 f Ξ, fourierH2 f Ξ⟫_ℂ := by
    rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
    rfl
  rw [h1, inner_self_eq_norm_sq (𝕜 := ℂ) (fourierH2 f Ξ)]

/-- On `realSchwartzToH2 G`, `fourierH2` agrees almost everywhere with the classical
angular-frequency Bochner–Fourier transform of `x ↦ (G x : ℂ)`. -/
theorem fourierH2_realSchwartzToH2_ae (G : 𝓢(WaveSpacetime, ℝ)) :
    (⇑(fourierH2 (realSchwartzToH2 G)) : WaveSpacetime → ℂ) =ᵐ[volume]
      MeasureTheory.bochnerFourier (fun x : WaveSpacetime => (G x : ℂ)) := by
  let Gc : 𝓢(WaveSpacetime, ℂ) := G.postcompCLM Complex.ofRealCLM
  have htoLp : TauCeti.W1p.toComplexLp (realSchwartzToH2 G).firstOrder =
      (Gc.memLp 2 volume).toLp Gc := by
    apply Lp.ext
    rw [firstOrder_realSchwartzToH2]
    filter_upwards [SchwartzMap.toComplexLp_realToW1p_ae G,
      (Gc.memLp 2 volume).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  rw [fourierH2_def, htoLp]
  filter_upwards [Gc.integrable.coeFn_bochnerPlancherelEquiv_toLp (Gc.memLp 2 volume)] with Ξ hΞ
  rw [hΞ]
  rfl

private lemma exists_schwartz_bochnerFourier_spacetime (ψ : 𝓢(WaveSpacetime, ℂ)) :
    ∃ G : 𝓢(WaveSpacetime, ℂ),
      MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ (G.toLp 2 volume) =
        ψ.toLp 2 volume := by
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  let sc : WaveSpacetime ≃L[ℝ] WaveSpacetime :=
    (LinearEquiv.smulOfNeZero ℝ WaveSpacetime c hc).toContinuousLinearEquiv
  let G : 𝓢(WaveSpacetime, ℂ) :=
    ((2 * Real.pi) ^ (-(Module.finrank ℝ WaveSpacetime : ℝ) / 2) : ℝ) •
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ sc (𝓕 ψ))
  refine ⟨G, Lp.ext ?_⟩
  have hG_eq : (G : WaveSpacetime → ℂ) =
      fun ξ : WaveSpacetime => MeasureTheory.bochnerFourier (ψ : WaveSpacetime → ℂ) (-ξ) := by
    ext ξ
    rw [smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, MeasureTheory.bochnerFourier_eq_smul_fourier, SchwartzMap.fourier_coe]
    have hneg : (2 * Real.pi)⁻¹ • (-ξ) = c • ξ := by
      dsimp only [c]
      rw [smul_neg, neg_smul]
    rw [hneg]
    rfl
  have hGtoLp : G.toLp 2 volume = (G.memLp 2 volume).toLp G := rfl
  filter_upwards [G.integrable.coeFn_bochnerPlancherelEquiv_toLp (G.memLp 2 volume),
    ψ.coeFn_toLp 2 volume] with x hx1 hx2
  rw [hGtoLp, hx1, hx2, hG_eq]
  exact MeasureTheory.Lp.bochnerFourier_bochnerFourier_neg_schwartz ψ x

/-- Every complex Schwartz function `ψ ∈ 𝓢(WaveSpacetime, ℂ)` lies in the complexified Fourier
image `fourierH2 φ₁ + i • fourierH2 φ₂` of `SobolevH2Spacetime`. -/
theorem exists_fourierH2_add_I_smul_eq_schwartz (ψ : 𝓢(WaveSpacetime, ℂ)) :
    ∃ φ₁ φ₂ : SobolevH2Spacetime,
      fourierH2 φ₁ + Complex.I • fourierH2 φ₂ = ψ.toLp 2 volume := by
  obtain ⟨G, hG⟩ := exists_schwartz_bochnerFourier_spacetime ψ
  let G_re : 𝓢(WaveSpacetime, ℝ) := G.postcompCLM Complex.reCLM
  let G_im : 𝓢(WaveSpacetime, ℝ) := G.postcompCLM Complex.imCLM
  let φ₁ : SobolevH2Spacetime := realSchwartzToH2 G_re
  let φ₂ : SobolevH2Spacetime := realSchwartzToH2 G_im
  refine ⟨φ₁, φ₂, ?_⟩
  have hpre :
      TauCeti.W1p.toComplexLp φ₁.firstOrder + Complex.I • TauCeti.W1p.toComplexLp φ₂.firstOrder =
        G.toLp 2 volume := by
    apply Lp.ext
    have hf1 : φ₁.firstOrder = SchwartzMap.realToW1p G_re := firstOrder_realSchwartzToH2 G_re
    have hf2 : φ₂.firstOrder = SchwartzMap.realToW1p G_im := firstOrder_realSchwartzToH2 G_im
    rw [hf1, hf2]
    filter_upwards [
      Lp.coeFn_add (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p G_re))
        (Complex.I • TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p G_im)),
      Lp.coeFn_smul Complex.I (TauCeti.W1p.toComplexLp (SchwartzMap.realToW1p G_im)),
      SchwartzMap.toComplexLp_realToW1p_ae G_re,
      SchwartzMap.toComplexLp_realToW1p_ae G_im,
      G.coeFn_toLp 2 volume] with x ha hs hre him hGx
    rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hre, him, hGx]
    simp only [G_re, G_im, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply,
      Complex.imCLM_apply]
    rw [mul_comm Complex.I _]
    exact Complex.re_add_im (G x)
  rw [fourierH2_def, fourierH2_def, ← map_smul, ← map_add]
  change MeasureTheory.Lp.bochnerPlancherelEquiv WaveSpacetime ℂ
      (TauCeti.W1p.toComplexLp φ₁.firstOrder +
        Complex.I • TauCeti.W1p.toComplexLp φ₂.firstOrder) = ψ.toLp 2 volume
  rw [hpre, hG]

end Papers.arxiv_2606_16926
