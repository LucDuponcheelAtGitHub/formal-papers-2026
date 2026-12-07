module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Guvendi, Omar Mustafa Semra Gurtas
   Dogan, Hassan Hassanabadi, "Electromagnetic wave propagation in static black hole spacetimes:
   an effective refractive index description in Schwarzschild geometry", arXiv:2604.07371 (v2),
   https://arxiv.org/abs/2604.07371, DOI: https://doi.org/10.1088/1402-4896/ae8726. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07371.Spacetime

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Coordinate-Frame Bridge for Covariant Maxwell Divergence

Connects the intrinsic pseudo-Riemannian covariant divergence `covariantDivAntisymChart` of
`staticSphericalMetric f hf` on `staticSphericalDomain f hf.continuousOn` (evaluated in the chart
local frame induced by `Module.finBasis ℝ (Fin 4 → ℝ)`) to the explicit coordinate Maxwell
divergence `maxwellDensityDiv f A x.1 ν` and `SatisfiesMaxwellEquations f A x.1` (evaluated in the
standard coordinate basis `Pi.basisFun ℝ (Fin 4)`).

## Main declarations

* `frameToCoordMatrix`, `coordToFrameMatrix`, `frameToCoordMatrix_mul_coordToFrameMatrix`,
  `coordToFrameMatrix_mul_frameToCoordMatrix`: mutual inverse change-of-basis matrices between
  `Pi.basisFun ℝ (Fin 4)` and `Module.finBasis ℝ (Fin 4 → ℝ)`.
* `coordFrameJacobian`, `coordFrameJacobian_pos`: the positive Jacobian determinant relating the
  abstract model basis and standard coordinate basis.
* `chartVolumeDensity_staticSphericalMetric`: exact formula
  `(staticSphericalMetric f hf).chartVolumeDensity α z = coordFrameJacobian * (r^2 \sin\theta)`.
* `contravariantFieldInFrame`, `contravariantFieldInFrame_antisymm`: contravariant field strength
  components in `Module.finBasis ℝ (Fin 4 → ℝ)`.
* `differentiableAt_contravariantField_of_contDiffAt`: differentiability of `contravariantField`
  from $C^2$ regularity of the four-potential on `staticSphericalSet f`.
* `covariantDivAntisymChart_staticSphericalMetric_eq`,
  `satisfiesMaxwellEquations_iff_covariantDivAntisymChart`,
  `satisfiesMaxwellEquations_iff_covariantDivAntisymChart_of_contDiffAt`: exact equivalence
  between vanishing intrinsic covariant divergence and `SatisfiesMaxwellEquations`.

## Source correspondence

Bridges the intrinsic Levi-Civita divergence `covariantDivAntisymChart` and the coordinate
Maxwell operator `maxwellDensityDiv` of `Spacetime.lean` for Section 2 (`\label{sec:EM-settings}`,
Eq. (2.1)) of `arXiv:2604.07371v2`.

## Formalization Notes

None in this module (pure basis-change and volume-density bridge).
-/

public section

noncomputable section

open Bundle FiberBundle Matrix Set TopologicalSpace
open scoped BigOperators ContDiff Manifold Topology

namespace Papers.arxiv_2604_07371

/-! ### 1. Change-of-Basis Matrices and Jacobian -/

section FrameMatrices

/-- Change-of-basis matrix whose `(ν, a)` entry is the `ν`-th coordinate of the `a`-th vector of
`Module.finBasis ℝ (Fin 4 → ℝ)` in the standard coordinate basis `Pi.basisFun ℝ (Fin 4)`. -/
def frameToCoordMatrix :
    Matrix (Fin 4) (Fin (Module.finrank ℝ (Fin 4 → ℝ))) ℝ :=
  (Pi.basisFun ℝ (Fin 4)).toMatrix (Module.finBasis ℝ (Fin 4 → ℝ))

theorem frameToCoordMatrix_def :
    frameToCoordMatrix =
      (Pi.basisFun ℝ (Fin 4)).toMatrix (Module.finBasis ℝ (Fin 4 → ℝ)) := by rfl

/-- Inverse change-of-basis matrix expressing `Pi.basisFun ℝ (Fin 4)` in terms of
`Module.finBasis ℝ (Fin 4 → ℝ)`. -/
def coordToFrameMatrix :
    Matrix (Fin (Module.finrank ℝ (Fin 4 → ℝ))) (Fin 4) ℝ :=
  (Module.finBasis ℝ (Fin 4 → ℝ)).toMatrix (Pi.basisFun ℝ (Fin 4))

theorem coordToFrameMatrix_def :
    coordToFrameMatrix =
      (Module.finBasis ℝ (Fin 4 → ℝ)).toMatrix (Pi.basisFun ℝ (Fin 4)) := by rfl

/-- `frameToCoordMatrix` and `coordToFrameMatrix` multiply to the `4 × 4` identity matrix. -/
@[simp, grind =]
theorem frameToCoordMatrix_mul_coordToFrameMatrix :
    frameToCoordMatrix * coordToFrameMatrix = 1 := by
  rw [frameToCoordMatrix_def, coordToFrameMatrix_def, Module.Basis.toMatrix_mul_toMatrix_flip]

/-- `coordToFrameMatrix` and `frameToCoordMatrix` multiply to the identity matrix on the frame
index space. -/
@[simp, grind =]
theorem coordToFrameMatrix_mul_frameToCoordMatrix :
    coordToFrameMatrix * frameToCoordMatrix = 1 := by
  rw [coordToFrameMatrix_def, frameToCoordMatrix_def, Module.Basis.toMatrix_mul_toMatrix_flip]

private theorem sum_frameToCoordMatrix_mul_coordToFrameMatrix (μ ν : Fin 4) :
    ∑ a : Fin (Module.finrank ℝ (Fin 4 → ℝ)),
        (frameToCoordMatrix μ a : ℂ) * (coordToFrameMatrix a ν : ℂ) =
      if μ = ν then 1 else 0 := by
  have h := congrFun (congrFun frameToCoordMatrix_mul_coordToFrameMatrix μ) ν
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) h
  push_cast at hc
  simpa only [apply_ite (fun r : ℝ ↦ (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero] using hc

private theorem finBasis_eq_sum_frameToCoordMatrix
    (a : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
    Module.finBasis ℝ (Fin 4 → ℝ) a =
      ∑ μ : Fin 4, frameToCoordMatrix μ a • Pi.single μ (1 : ℝ) := by
  have h := ((Pi.basisFun ℝ (Fin 4)).sum_toMatrix_smul_self
    (Module.finBasis ℝ (Fin 4 → ℝ)) a).symm
  simpa only [frameToCoordMatrix_def, Pi.basisFun_apply] using h

private def coordFrameSquareMatrix :
    Matrix (Fin (Module.finrank ℝ (Fin 4 → ℝ))) (Fin (Module.finrank ℝ (Fin 4 → ℝ))) ℝ :=
  ((Pi.basisFun ℝ (Fin 4)).reindex
    (finCongr (Module.finrank_fin_fun ℝ (n := 4))).symm).toMatrix
    (Module.finBasis ℝ (Fin 4 → ℝ))

/-- Positive Jacobian determinant converting between the standard coordinate basis
`Pi.basisFun ℝ (Fin 4)` and `Module.finBasis ℝ (Fin 4 → ℝ)`. -/
def coordFrameJacobian : ℝ :=
  |coordFrameSquareMatrix.det|

theorem coordFrameJacobian_def :
    coordFrameJacobian =
      |(((Pi.basisFun ℝ (Fin 4)).reindex
        (finCongr (Module.finrank_fin_fun ℝ (n := 4))).symm).toMatrix
        (Module.finBasis ℝ (Fin 4 → ℝ))).det| := by rfl

/-- `coordFrameJacobian` is strictly positive because both bases span `Fin 4 → ℝ`. -/
theorem coordFrameJacobian_pos : 0 < coordFrameJacobian := by
  let b₁ := (Pi.basisFun ℝ (Fin 4)).reindex
    (finCongr (Module.finrank_fin_fun ℝ (n := 4))).symm
  let b₂ := Module.finBasis ℝ (Fin 4 → ℝ)
  have hmul : coordFrameSquareMatrix * b₂.toMatrix b₁ = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip b₁ b₂
  have hdet : coordFrameSquareMatrix.det ≠ 0 :=
    Matrix.det_ne_zero_of_right_inverse hmul
  rw [coordFrameJacobian]
  exact abs_pos.mpr hdet

private theorem coordFrameSquareMatrix_apply
    (k a : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
    coordFrameSquareMatrix k a =
      frameToCoordMatrix (finCongr (Module.finrank_fin_fun ℝ (n := 4)) k) a := by
  simp [coordFrameSquareMatrix, frameToCoordMatrix_def, Module.Basis.toMatrix_reindex]

end FrameMatrices

/-! ### 2. Chart Frame Identification and Volume Density on `staticSphericalDomain` -/

section ChartDensity

private theorem mem_chart_source_staticSphericalDomain {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (α z : staticSphericalDomain f hf.continuousOn) :
    z ∈ (chartAt (Fin 4 → ℝ) α).source := by
  simp [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]

private theorem mem_trivializationAt_baseSet_staticSphericalDomain {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (α z : staticSphericalDomain f hf.continuousOn) :
    z ∈ (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) α).baseSet := by
  simpa only [TangentBundle.trivializationAt_baseSet] using
    mem_chart_source_staticSphericalDomain hf α z

private theorem extChartAt_staticSphericalDomain_apply {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (α z : staticSphericalDomain f hf.continuousOn) :
    extChartAt 𝓘(ℝ, Fin 4 → ℝ) α z = z.1 := by
  simp [extChartAt, TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]

private theorem coe_comp_extChartAt_symm_eventuallyEq {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (α z : staticSphericalDomain f hf.continuousOn) :
    (fun w : Fin 4 → ℝ ↦ ((extChartAt 𝓘(ℝ, Fin 4 → ℝ) α).symm w : Fin 4 → ℝ)) =ᶠ[𝓝 z.1]
      id := by
  have hmem : (staticSphericalDomain f hf.continuousOn : Set (Fin 4 → ℝ)) ∈ 𝓝 z.1 :=
    (staticSphericalDomain f hf.continuousOn).isOpen.mem_nhds z.2
  filter_upwards [hmem] with w hw
  have htarget : w ∈ (extChartAt 𝓘(ℝ, Fin 4 → ℝ) α).target := by
    rwa [(staticSphericalDomain f hf.continuousOn).extChartAt_opens_target α]
  rw [(staticSphericalDomain f hf.continuousOn).coe_extChartAt_symm_apply α htarget]
  simp

private theorem mvfderiv_comp_subtype_val_chartLocalFrame {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (α z : staticSphericalDomain f hf.continuousOn)
    {Φ : (Fin 4 → ℝ) → ℝ} (hΦ : DifferentiableAt ℝ Φ z.1)
    (k : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ)
        (fun u : staticSphericalDomain f hf.continuousOn ↦ Φ u.1) z
        (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, Fin 4 → ℝ)) α k z) =
      fderiv ℝ Φ z.1 (Module.finBasis ℝ (Fin 4 → ℝ) k) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ)
      (fun u : staticSphericalDomain f hf.continuousOn ↦ Φ u.1) z :=
    hΦ.mdifferentiableAt.comp z (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)
  rw [Riemannian.Tensor.mvfderiv_chartLocalFrame α
      (mem_chart_source_staticSphericalDomain hf α z) hmd k,
    extChartAt_staticSphericalDomain_apply hf α z]
  have hev : (fun u : staticSphericalDomain f hf.continuousOn ↦ Φ u.1) ∘
      (extChartAt 𝓘(ℝ, Fin 4 → ℝ) α).symm =ᶠ[𝓝 z.1] Φ :=
    (coe_comp_extChartAt_symm_eventuallyEq hf α z).fun_comp Φ
  rw [hev.fderiv_eq]

private theorem fromTangentSpace_tangentSpaceOpenEquiv_chartLocalFrame {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (α z : staticSphericalDomain f hf.continuousOn)
    (k : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
    NormedSpace.fromTangentSpace z.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) z
          (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, Fin 4 → ℝ)) α k z)) =
      Module.finBasis ℝ (Fin 4 → ℝ) k := by
  ext i
  let p : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
  have h1 := mvfderiv_comp_subtype_val_chartLocalFrame hf α z p.differentiableAt k
  have hcomp : (fun u : staticSphericalDomain f hf.continuousOn ↦ p u.1) =
      p ∘ (Subtype.val : staticSphericalDomain f hf.continuousOn → Fin 4 → ℝ) := rfl
  rw [hcomp, p.mvfderiv_comp_apply
      ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ))).mdifferentiableAt one_ne_zero),
    p.fderiv] at h1
  dsimp only [p] at h1
  rw [ContinuousLinearMap.proj_apply, TauCeti.Manifold.mvfderiv_subtype_val_apply] at h1
  rw [NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  exact h1

private theorem chartLocalFrame_staticSphericalDomain_eq {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (α z : staticSphericalDomain f hf.continuousOn)
    (k : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
    Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, Fin 4 → ℝ)) α k z =
      ∑ μ : Fin 4, frameToCoordMatrix μ k •
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) z).symm
          ((NormedSpace.fromTangentSpace z.1).symm (Pi.single μ (1 : ℝ)))) := by
  let e := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) z).trans
    (NormedSpace.fromTangentSpace z.1)
  apply e.injective
  rw [map_sum]
  dsimp only [e]
  simp only [map_smul, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  exact (fromTangentSpace_tangentSpaceOpenEquiv_chartLocalFrame hf α z k).trans
    (finBasis_eq_sum_frameToCoordMatrix k)

private theorem chartGramMatrix_staticSphericalMetric {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (α z : staticSphericalDomain f hf.continuousOn) :
    (staticSphericalMetric f hf).chartGramMatrix α z =
      coordFrameSquareMatrixᵀ *
        ((staticMetricMatrix f z.1).submatrix
          (finCongr (Module.finrank_fin_fun ℝ (n := 4)))
          (finCongr (Module.finrank_fin_fun ℝ (n := 4)))) *
        coordFrameSquareMatrix := by
  let eσ := finCongr (Module.finrank_fin_fun ℝ (n := 4))
  ext i j
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.chartGramMatrix_apply,
    chartLocalFrame_staticSphericalDomain_eq hf α z i,
    chartLocalFrame_staticSphericalDomain_eq hf α z j]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    staticSphericalMetric_coordMatrix]
  simp_rw [Finset.mul_sum]
  symm
  rw [Matrix.mul_apply]
  calc
    ∑ l : Fin (Module.finrank ℝ (Fin 4 → ℝ)),
        (coordFrameSquareMatrixᵀ * (staticMetricMatrix f z.1).submatrix eσ eσ) i l *
          coordFrameSquareMatrix l j
        = ∑ l, ∑ k,
            coordFrameSquareMatrix l j *
              (coordFrameSquareMatrix k i * staticMetricMatrix f z.1 (eσ k) (eσ l)) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.transpose_apply, Matrix.submatrix_apply]
          ring
    _ = ∑ ν : Fin 4, ∑ μ : Fin 4,
          frameToCoordMatrix ν j * (frameToCoordMatrix μ i * staticMetricMatrix f z.1 μ ν) := by
          rw [← Fintype.sum_equiv eσ _ (fun ν ↦ ∑ μ : Fin 4,
            frameToCoordMatrix ν j * (frameToCoordMatrix μ i * staticMetricMatrix f z.1 μ ν))
            (fun l ↦ ?_)]
          refine Fintype.sum_equiv eσ _ _ fun k ↦ ?_
          rw [coordFrameSquareMatrix_apply l j, coordFrameSquareMatrix_apply k i]

/-- On `staticSphericalDomain f hf.continuousOn`, the intrinsic volume density of
`staticSphericalMetric f hf` equals `coordFrameJacobian * (r^2 * sin θ)`. -/
@[simp, grind =]
theorem chartVolumeDensity_staticSphericalMetric
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (α z : staticSphericalDomain f hf.continuousOn) :
    (staticSphericalMetric f hf).chartVolumeDensity α z =
      coordFrameJacobian * (z.1 1 ^ 2 * Real.sin (z.1 2)) := by
  obtain ⟨hr_pos, hf_pos, hθ⟩ := (mem_staticSphericalDomain_iff hf.continuousOn).1 z.2
  have hz_mem : z.1 ∈ staticSphericalSet f :=
    mem_staticSphericalSet_iff.2 ⟨hr_pos, hf_pos, hθ⟩
  have hf_ne : f (z.1 1) ≠ 0 := hf_pos.ne'
  have hdet_eq :
      ((staticSphericalMetric f hf).chartGramMatrix α z).det =
        coordFrameSquareMatrix.det ^ 2 * (staticMetricMatrix f z.1).det := by
    rw [chartGramMatrix_staticSphericalMetric hf α z, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose,
      Matrix.det_submatrix_equiv_self (finCongr (Module.finrank_fin_fun ℝ (n := 4)))]
    ring
  have hdet_neg : |(staticMetricMatrix f z.1).det| = -(staticMetricMatrix f z.1).det := by
    rw [det_staticMetricMatrix hf_ne, abs_neg, neg_neg, abs_of_nonneg (by positivity)]
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.chartVolumeDensity_def, hdet_eq, abs_mul,
    abs_pow, sq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, hdet_neg,
    sqrt_neg_det_staticMetricMatrix hz_mem, coordFrameJacobian]

end ChartDensity

/-! ### 3. Contravariant Field in Frame and Regularity -/

section FrameField

/-- Components of the contravariant electromagnetic field strength tensor in the basis
`Module.finBasis ℝ (Fin 4 → ℝ)` obtained by transforming from coordinate indices via
`coordToFrameMatrix`. -/
def contravariantFieldInFrame (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) (a b : Fin (Module.finrank ℝ (Fin 4 → ℝ))) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (coordToFrameMatrix a μ : ℂ) * (coordToFrameMatrix b ν : ℂ) *
      contravariantField f A x μ ν

theorem contravariantFieldInFrame_def (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) (a b : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
    contravariantFieldInFrame f A x a b =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (coordToFrameMatrix a μ : ℂ) * (coordToFrameMatrix b ν : ℂ) *
          contravariantField f A x μ ν := by rfl

/-- Antisymmetry of the frame-basis contravariant field strength tensor. -/
theorem contravariantFieldInFrame_antisymm (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) (a b : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
    contravariantFieldInFrame f A x a b = -contravariantFieldInFrame f A x b a := by
  rw [contravariantFieldInFrame_def, contravariantFieldInFrame_def, Finset.sum_comm,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [contravariantField_antisymm]
  ring

@[simp, grind =]
theorem contravariantFieldInFrame_self (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) (a : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
    contravariantFieldInFrame f A x a a = 0 := by
  have h := contravariantFieldInFrame_antisymm f A x a a
  linear_combination h / 2

/-- Smoothness of the lapse function and differentiability of the coordinate field strength yield
differentiability of every contravariant field-strength component on `staticSphericalSet f`. -/
theorem differentiableAt_contravariantField_of_fieldStrength
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {x : Fin 4 → ℝ} (hx : x ∈ staticSphericalSet f)
    (hfs : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ fieldStrength A y μ ν) x)
    (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ contravariantField f A y μ ν) x := by
  obtain ⟨hr_pos, hf_pos, hθ⟩ := mem_staticSphericalSet_iff.1 hx
  have hr_ne : x 1 ≠ 0 := hr_pos.ne'
  have hf_ne : f (x 1) ≠ 0 := hf_pos.ne'
  have hsin_ne : Real.sin (x 2) ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  have hx1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1) x := differentiableAt_apply 1 x
  have hx2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 2) x := differentiableAt_apply 2 x
  have hf_at : DifferentiableAt ℝ f (x 1) :=
    ((hf (x 1) hr_pos).contDiffAt (isOpen_Ioi.mem_nhds hr_pos)).differentiableAt (by simp)
  have hfx1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ f (y 1)) x := hf_at.comp x hx1
  have hinv0 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ staticInvMetricMatrix f y 0 0) x := by
    have heq : (fun y : Fin 4 → ℝ ↦ staticInvMetricMatrix f y 0 0) = fun y ↦ -(f (y 1))⁻¹ := by
      ext y; exact staticInvMetricMatrix_00 f y
    rw [heq]; exact (hfx1.inv hf_ne).neg
  have hinv1 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ staticInvMetricMatrix f y 1 1) x := by
    have heq : (fun y : Fin 4 → ℝ ↦ staticInvMetricMatrix f y 1 1) = fun y ↦ f (y 1) := by
      ext y; exact staticInvMetricMatrix_11 f y
    rw [heq]; exact hfx1
  have hinv2 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ staticInvMetricMatrix f y 2 2) x := by
    have heq : (fun y : Fin 4 → ℝ ↦ staticInvMetricMatrix f y 2 2) = fun y ↦ (y 1 ^ 2)⁻¹ := by
      ext y; exact staticInvMetricMatrix_22 f y
    rw [heq]; exact (hx1.pow 2).inv (pow_ne_zero 2 hr_ne)
  have hinv3 : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ staticInvMetricMatrix f y 3 3) x := by
    have heq : (fun y : Fin 4 → ℝ ↦ staticInvMetricMatrix f y 3 3) =
        fun y ↦ (y 1 ^ 2 * Real.sin (y 2) ^ 2)⁻¹ := by
      ext y; exact staticInvMetricMatrix_33 f y
    have hden : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1 ^ 2 * Real.sin (y 2) ^ 2) x :=
      (hx1.pow 2).mul ((Real.differentiableAt_sin.comp x hx2).pow 2)
    have hden_ne : x 1 ^ 2 * Real.sin (x 2) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hr_ne) (pow_ne_zero 2 hsin_ne)
    rw [heq]; exact hden.inv hden_ne
  have hinv_real (α : Fin 4) :
      DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ staticInvMetricMatrix f y α α) x := by
    fin_cases α
    · exact hinv0
    · exact hinv1
    · exact hinv2
    · exact hinv3
  have hinv (α : Fin 4) :
      DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ (staticInvMetricMatrix f y α α : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (hinv_real α)
  have hF : (fun y ↦ contravariantField f A y μ ν) =
      fun y ↦ (staticInvMetricMatrix f y μ μ : ℂ) *
        (staticInvMetricMatrix f y ν ν : ℂ) * fieldStrength A y μ ν := by
    ext y
    exact contravariantField_apply f A y μ ν
  rw [hF]
  exact ((hinv μ).mul (hinv ν)).mul (hfs μ ν)

/-- Smoothness of the lapse function and $C^2$ regularity of the four-potential yield
differentiability of every contravariant field-strength component on `staticSphericalSet f`. -/
theorem differentiableAt_contravariantField_of_contDiffAt
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {x : Fin 4 → ℝ} (hx : x ∈ staticSphericalSet f)
    (hA : ∀ α : Fin 4, ContDiffAt ℝ 2 (fun y ↦ A y α) x)
    (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ contravariantField f A y μ ν) x := by
  refine differentiableAt_contravariantField_of_fieldStrength hf hx (fun α β ↦ ?_) μ ν
  have hpart (γ δ : Fin 4) : DifferentiableAt ℝ (partialCoord (fun y ↦ A y γ) δ) x := by
    have h1 : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ A z γ) y) x :=
      (hA γ).fderiv_right (m := 1) le_rfl
    have heq : partialCoord (fun y ↦ A y γ) δ =
        (ContinuousLinearMap.apply ℝ ℂ (Pi.single δ (1 : ℝ))) ∘
          fun y ↦ fderiv ℝ (fun z ↦ A z γ) y := by
      ext y
      simp [partialCoord_apply]
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single δ (1 : ℝ))).contDiff.contDiffAt.comp x
      h1).differentiableAt one_ne_zero
  have heq : (fun y ↦ fieldStrength A y α β) =
      fun y ↦ partialCoord (fun z ↦ A z β) α y - partialCoord (fun z ↦ A z α) β y := by
    ext y
    exact fieldStrength_def A y α β
  rw [heq]
  exact (hpart β α).sub (hpart α β)

end FrameField

/-! ### 4. Covariant Divergence Bridge to Coordinate Maxwell Equations -/

section CovariantMaxwellBridge

private theorem differentiableAt_sphereDensity (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y 1 ^ 2 * Real.sin (y 2)) x :=
  ((differentiableAt_apply 1 x).pow 2).mul
    (Real.differentiableAt_sin.comp x (differentiableAt_apply 2 x))

private theorem differentiableAt_contravariantFieldInFrame {f : ℝ → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (hF : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ contravariantField f A y μ ν) x)
    (a b : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
    DifferentiableAt ℝ (fun y ↦ contravariantFieldInFrame f A y a b) x := by
  have heq : (fun y ↦ contravariantFieldInFrame f A y a b) =
      fun y ↦ ∑ μ : Fin 4, ∑ ν : Fin 4,
        ((coordToFrameMatrix a μ : ℂ) * (coordToFrameMatrix b ν : ℂ)) *
          contravariantField f A y μ ν := by
    ext y
    exact contravariantFieldInFrame_def f A y a b
  rw [heq]
  refine DifferentiableAt.fun_sum fun μ _ ↦ DifferentiableAt.fun_sum fun ν _ ↦ ?_
  exact (differentiableAt_const _).mul (hF μ ν)

private theorem partialCoord_finset_sum {ι : Type*} (s : Finset ι)
    (u : ι → (Fin 4 → ℝ) → ℂ) (μ : Fin 4) {x : Fin 4 → ℝ}
    (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) x) :
    partialCoord (fun y ↦ ∑ i ∈ s, u i y) μ x = ∑ i ∈ s, partialCoord (u i) μ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialCoord_apply]
  | insert i s hi ih =>
    have hui : DifferentiableAt ℝ (u i) x := hu i (Finset.mem_insert_self i s)
    have hus : ∀ j ∈ s, DifferentiableAt ℝ (u j) x := fun j hj ↦
      hu j (Finset.mem_insert_of_mem hj)
    have hsum : DifferentiableAt ℝ (fun y ↦ ∑ j ∈ s, u j y) x :=
      DifferentiableAt.fun_sum hus
    have hfn : (fun y ↦ ∑ j ∈ insert i s, u j y) =
        fun y ↦ u i y + ∑ j ∈ s, u j y := by
      ext y
      exact Finset.sum_insert hi
    rw [hfn, Finset.sum_insert hi, partialCoord_add hui hsum, ih hus]

private theorem mvfderiv_re_add_I_mul_im_chartLocalFrame {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (α x : staticSphericalDomain f hf.continuousOn)
    {u : (Fin 4 → ℝ) → ℂ} (hu : DifferentiableAt ℝ u x.1)
    (k : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
    (mvfderiv 𝓘(ℝ, Fin 4 → ℝ)
        (fun z : staticSphericalDomain f hf.continuousOn ↦ (u z.1).re) x
        (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, Fin 4 → ℝ)) α k x) : ℂ) +
      Complex.I *
        (mvfderiv 𝓘(ℝ, Fin 4 → ℝ)
          (fun z : staticSphericalDomain f hf.continuousOn ↦ (u z.1).im) x
          (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, Fin 4 → ℝ)) α k x) : ℂ) =
      ∑ μ : Fin 4, (frameToCoordMatrix μ k : ℂ) * partialCoord u μ x.1 := by
  have hu_re : DifferentiableAt ℝ (fun y ↦ (u y).re) x.1 :=
    Complex.reCLM.differentiableAt.comp x.1 hu
  have hu_im : DifferentiableAt ℝ (fun y ↦ (u y).im) x.1 :=
    Complex.imCLM.differentiableAt.comp x.1 hu
  rw [mvfderiv_comp_subtype_val_chartLocalFrame hf α x hu_re k,
    mvfderiv_comp_subtype_val_chartLocalFrame hf α x hu_im k]
  have hre : fderiv ℝ (fun y ↦ (u y).re) x.1 (Module.finBasis ℝ (Fin 4 → ℝ) k) =
      (fderiv ℝ u x.1 (Module.finBasis ℝ (Fin 4 → ℝ) k)).re := by
    have h := (Complex.reCLM.hasFDerivAt.comp x.1 hu.hasFDerivAt).fderiv
    simpa [Function.comp_def] using
      congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L (Module.finBasis ℝ (Fin 4 → ℝ) k)) h
  have him : fderiv ℝ (fun y ↦ (u y).im) x.1 (Module.finBasis ℝ (Fin 4 → ℝ) k) =
      (fderiv ℝ u x.1 (Module.finBasis ℝ (Fin 4 → ℝ) k)).im := by
    have h := (Complex.imCLM.hasFDerivAt.comp x.1 hu.hasFDerivAt).fderiv
    simpa [Function.comp_def] using
      congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] ℝ ↦ L (Module.finBasis ℝ (Fin 4 → ℝ) k)) h
  rw [hre, him, mul_comm Complex.I _, Complex.re_add_im,
    finBasis_eq_sum_frameToCoordMatrix k, map_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_smul, Complex.real_smul, partialCoord_apply]

private theorem partialCoord_density_mul_contravariantFieldInFrame
    {f : ℝ → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (hF : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ contravariantField f A y μ ν) x)
    (μ : Fin 4) (a b : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
    partialCoord (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) *
        contravariantFieldInFrame f A y a b) μ x =
      ∑ lam : Fin 4, ∑ sig : Fin 4,
        (coordToFrameMatrix a lam : ℂ) * (coordToFrameMatrix b sig : ℂ) *
          partialCoord (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) *
            contravariantField f A y lam sig) μ x := by
  have hρC : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_sphereDensity x)
  have heq : (fun y : Fin 4 → ℝ ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) *
        contravariantFieldInFrame f A y a b) =
      fun y ↦ ∑ lam : Fin 4, ∑ sig : Fin 4,
        ((coordToFrameMatrix a lam : ℂ) * (coordToFrameMatrix b sig : ℂ)) *
          (((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f A y lam sig) := by
    ext y
    rw [contravariantFieldInFrame_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun sig _ ↦ ?_
    ring
  rw [heq, partialCoord_finset_sum]
  · refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [partialCoord_finset_sum]
    · refine Finset.sum_congr rfl fun sig _ ↦ ?_
      exact partialCoord_const_mul _ μ x
    · intro sig _
      exact (differentiableAt_const _).mul (hρC.mul (hF lam sig))
  · intro lam _
    refine DifferentiableAt.fun_sum fun sig _ ↦ ?_
    exact (differentiableAt_const _).mul (hρC.mul (hF lam sig))

private theorem sum_frame_coord_contract
    (b : Fin (Module.finrank ℝ (Fin 4 → ℝ))) (D : Fin 4 → Fin 4 → Fin 4 → ℂ) :
    ∑ a : Fin (Module.finrank ℝ (Fin 4 → ℝ)), ∑ μ : Fin 4,
        (frameToCoordMatrix μ a : ℂ) *
          ∑ lam : Fin 4, ∑ sig : Fin 4,
            (coordToFrameMatrix a lam : ℂ) * (coordToFrameMatrix b sig : ℂ) * D μ lam sig =
      ∑ sig : Fin 4, (coordToFrameMatrix b sig : ℂ) * ∑ μ : Fin 4, D μ μ sig := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ μ : Fin 4,
      ∑ a : Fin (Module.finrank ℝ (Fin 4 → ℝ)), ∑ lam : Fin 4, ∑ sig : Fin 4,
          (frameToCoordMatrix μ a : ℂ) *
            ((coordToFrameMatrix a lam : ℂ) * (coordToFrameMatrix b sig : ℂ) * D μ lam sig) =
        ∑ sig : Fin 4, (coordToFrameMatrix b sig : ℂ) * D μ μ sig := by
    intro μ
    rw [Finset.sum_comm]
    have h2 : ∀ lam : Fin 4,
        ∑ a : Fin (Module.finrank ℝ (Fin 4 → ℝ)), ∑ sig : Fin 4,
            (frameToCoordMatrix μ a : ℂ) *
              ((coordToFrameMatrix a lam : ℂ) * (coordToFrameMatrix b sig : ℂ) * D μ lam sig) =
          (if μ = lam then 1 else 0) *
            ∑ sig : Fin 4, (coordToFrameMatrix b sig : ℂ) * D μ lam sig := by
      intro lam
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun sig _ ↦ ?_
      calc
        ∑ a : Fin (Module.finrank ℝ (Fin 4 → ℝ)),
            (frameToCoordMatrix μ a : ℂ) *
              ((coordToFrameMatrix a lam : ℂ) * (coordToFrameMatrix b sig : ℂ) * D μ lam sig)
            = (∑ a : Fin (Module.finrank ℝ (Fin 4 → ℝ)),
                (frameToCoordMatrix μ a : ℂ) * (coordToFrameMatrix a lam : ℂ)) *
              ((coordToFrameMatrix b sig : ℂ) * D μ lam sig) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              ring
        _ = (if μ = lam then 1 else 0) * ((coordToFrameMatrix b sig : ℂ) * D μ lam sig) := by
              rw [sum_frameToCoordMatrix_mul_coordToFrameMatrix]
    simp_rw [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [h1]
  rw [Finset.sum_comm]

/-- Frame-basis covariant divergence equals the `coordToFrameMatrix`-transform of
`maxwellDensityDiv`. -/
theorem covariantDivAntisymChart_staticSphericalMetric_apply
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    {A : (Fin 4 → ℝ) → Fin 4 → ℂ}
    (α x : staticSphericalDomain f hf.continuousOn)
    (hF : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ contravariantField f A y μ ν) x.1)
    (b : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
    covariantDivAntisymChart (staticSphericalMetric f hf) α
        (fun z ↦ contravariantFieldInFrame f A z.1) x b =
      ∑ ν : Fin 4, (coordToFrameMatrix b ν : ℂ) * maxwellDensityDiv f A x.1 ν := by
  have hJ_ne : (coordFrameJacobian : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr coordFrameJacobian_pos.ne'
  have hρC : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ)) x.1 :=
    Complex.ofRealCLM.differentiableAt.comp x.1 (differentiableAt_sphereDensity x.1)
  have hFframe_diff (a c : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
      MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ)
          (fun z : staticSphericalDomain f hf.continuousOn ↦
            (contravariantFieldInFrame f A z.1 a c).re) x ∧
        MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ)
          (fun z : staticSphericalDomain f hf.continuousOn ↦
            (contravariantFieldInFrame f A z.1 a c).im) x := by
    have hdiff := differentiableAt_contravariantFieldInFrame hF a c
    refine ⟨?_, ?_⟩
    · exact (Complex.reCLM.differentiableAt.comp x.1 hdiff).mdifferentiableAt.comp x
        ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ))).mdifferentiableAt one_ne_zero)
    · exact (Complex.imCLM.differentiableAt.comp x.1 hdiff).mdifferentiableAt.comp x
        ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin 4 → ℝ))).mdifferentiableAt one_ne_zero)
  rw [covariantDivAntisymChart_eq_density_div (staticSphericalMetric f hf) α
    (mem_trivializationAt_baseSet_staticSphericalDomain hf α x)
    (fun a c ↦ contravariantFieldInFrame_antisymm f A x.1 a c) hFframe_diff b]
  simp only [chartVolumeDensity_staticSphericalMetric hf α]
  have hterm (a : Fin (Module.finrank ℝ (Fin 4 → ℝ))) :
      (mvfderiv 𝓘(ℝ, Fin 4 → ℝ)
          (fun z : staticSphericalDomain f hf.continuousOn ↦
            coordFrameJacobian * (z.1 1 ^ 2 * Real.sin (z.1 2)) *
              (contravariantFieldInFrame f A z.1 a b).re) x
          (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, Fin 4 → ℝ)) α a x) : ℂ) +
        Complex.I *
          (mvfderiv 𝓘(ℝ, Fin 4 → ℝ)
            (fun z : staticSphericalDomain f hf.continuousOn ↦
              coordFrameJacobian * (z.1 1 ^ 2 * Real.sin (z.1 2)) *
                (contravariantFieldInFrame f A z.1 a b).im) x
            (Riemannian.Tensor.chartLocalFrame (I := 𝓘(ℝ, Fin 4 → ℝ)) α a x) : ℂ) =
      (coordFrameJacobian : ℂ) *
        ∑ μ : Fin 4, (frameToCoordMatrix μ a : ℂ) *
          partialCoord (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) *
            contravariantFieldInFrame f A y a b) μ x.1 := by
    have hfun_re :
        (fun z : staticSphericalDomain f hf.continuousOn ↦
            coordFrameJacobian * (z.1 1 ^ 2 * Real.sin (z.1 2)) *
              (contravariantFieldInFrame f A z.1 a b).re) =
          coordFrameJacobian •
            fun z : staticSphericalDomain f hf.continuousOn ↦
              (((z.1 1 ^ 2 * Real.sin (z.1 2) : ℝ) : ℂ) *
                contravariantFieldInFrame f A z.1 a b).re := by
      ext z
      simp only [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, mul_assoc]
    have hfun_im :
        (fun z : staticSphericalDomain f hf.continuousOn ↦
            coordFrameJacobian * (z.1 1 ^ 2 * Real.sin (z.1 2)) *
              (contravariantFieldInFrame f A z.1 a b).im) =
          coordFrameJacobian •
            fun z : staticSphericalDomain f hf.continuousOn ↦
              (((z.1 1 ^ 2 * Real.sin (z.1 2) : ℝ) : ℂ) *
                contravariantFieldInFrame f A z.1 a b).im := by
      ext z
      simp only [Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, mul_assoc]
    have hprod : DifferentiableAt ℝ
        (fun y : Fin 4 → ℝ ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) *
          contravariantFieldInFrame f A y a b) x.1 :=
      hρC.mul (differentiableAt_contravariantFieldInFrame hF a b)
    rw [hfun_re, hfun_im, TauCeti.mvfderiv_const_smul_field, TauCeti.mvfderiv_const_smul_field,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_mul]
    rw [mul_left_comm Complex.I (coordFrameJacobian : ℂ), ← mul_add]
    congr 1
    exact mvfderiv_re_add_I_mul_im_chartLocalFrame hf α x hprod a
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Complex.ofReal_mul, mul_inv, mul_assoc (coordFrameJacobian : ℂ)⁻¹,
    mul_left_comm ((x.1 1 ^ 2 * Real.sin (x.1 2) : ℝ) : ℂ)⁻¹ (coordFrameJacobian : ℂ),
    ← mul_assoc (coordFrameJacobian : ℂ)⁻¹, inv_mul_cancel₀ hJ_ne, one_mul]
  simp_rw [partialCoord_density_mul_contravariantFieldInFrame hF]
  rw [sum_frame_coord_contract b (fun μ lam sig ↦
    partialCoord (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) *
      contravariantField f A y lam sig) μ x.1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [maxwellDensityDiv_def]
  ring

/-- **Main coordinate-frame divergence bridge**: contracting the frame-basis covariant divergence
`covariantDivAntisymChart (staticSphericalMetric f hf)` against `frameToCoordMatrix ν b`
recovers the coordinate Maxwell divergence `maxwellDensityDiv f A x.1 ν`. -/
theorem covariantDivAntisymChart_staticSphericalMetric_eq
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    {A : (Fin 4 → ℝ) → Fin 4 → ℂ}
    (α x : staticSphericalDomain f hf.continuousOn)
    (hF : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ contravariantField f A y μ ν) x.1)
    (ν : Fin 4) :
    ∑ b, (frameToCoordMatrix ν b : ℂ) *
        covariantDivAntisymChart (staticSphericalMetric f hf) α
          (fun z ↦ contravariantFieldInFrame f A z.1) x b =
      maxwellDensityDiv f A x.1 ν := by
  simp_rw [covariantDivAntisymChart_staticSphericalMetric_apply hf α x hF, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcol : ∀ μ : Fin 4,
      ∑ b : Fin (Module.finrank ℝ (Fin 4 → ℝ)),
          (frameToCoordMatrix ν b : ℂ) *
            ((coordToFrameMatrix b μ : ℂ) * maxwellDensityDiv f A x.1 μ) =
        (if ν = μ then 1 else 0) * maxwellDensityDiv f A x.1 μ := by
    intro μ
    calc
      ∑ b, (frameToCoordMatrix ν b : ℂ) *
          ((coordToFrameMatrix b μ : ℂ) * maxwellDensityDiv f A x.1 μ)
          = (∑ b, (frameToCoordMatrix ν b : ℂ) * (coordToFrameMatrix b μ : ℂ)) *
            maxwellDensityDiv f A x.1 μ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            ring
      _ = (if ν = μ then 1 else 0) * maxwellDensityDiv f A x.1 μ := by
            rw [sum_frameToCoordMatrix_mul_coordToFrameMatrix]
  simp_rw [hcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Equivalence with intrinsic covariant Maxwell equations**: under differentiability of
`contravariantField`, `SatisfiesMaxwellEquations f A x.1` holds if and only if the frame-basis
covariant divergence `covariantDivAntisymChart (staticSphericalMetric f hf)` vanishes in every
frame direction. -/
theorem satisfiesMaxwellEquations_iff_covariantDivAntisymChart
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    {A : (Fin 4 → ℝ) → Fin 4 → ℂ}
    (α x : staticSphericalDomain f hf.continuousOn)
    (hF : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ contravariantField f A y μ ν) x.1) :
    SatisfiesMaxwellEquations f A x.1 ↔
      ∀ b, covariantDivAntisymChart (staticSphericalMetric f hf) α
        (fun z ↦ contravariantFieldInFrame f A z.1) x b = 0 := by
  constructor
  · intro hM b
    rw [covariantDivAntisymChart_staticSphericalMetric_apply hf α x hF b]
    refine Finset.sum_eq_zero fun ν _ ↦ ?_
    rw [(satisfiesMaxwellEquations_iff f A x.1).1 hM ν, mul_zero]
  · intro hdiv
    rw [satisfiesMaxwellEquations_iff]
    intro ν
    rw [← covariantDivAntisymChart_staticSphericalMetric_eq hf α x hF ν]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [hdiv b, mul_zero]

/-- Corollary of `satisfiesMaxwellEquations_iff_covariantDivAntisymChart` under $C^2$ regularity
of the four-potential `A`. -/
theorem satisfiesMaxwellEquations_iff_covariantDivAntisymChart_of_contDiffAt
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    {A : (Fin 4 → ℝ) → Fin 4 → ℂ}
    (α x : staticSphericalDomain f hf.continuousOn)
    (hA : ∀ μ : Fin 4, ContDiffAt ℝ 2 (fun y ↦ A y μ) x.1) :
    SatisfiesMaxwellEquations f A x.1 ↔
      ∀ b, covariantDivAntisymChart (staticSphericalMetric f hf) α
        (fun z ↦ contravariantFieldInFrame f A z.1) x b = 0 :=
  have hx : x.1 ∈ staticSphericalSet f :=
    (mem_staticSphericalSet_iff).2 ((mem_staticSphericalDomain_iff hf.continuousOn).1 x.2)
  satisfiesMaxwellEquations_iff_covariantDivAntisymChart hf α x
    (differentiableAt_contravariantField_of_contDiffAt hf hx hA)

end CovariantMaxwellBridge

end Papers.arxiv_2604_07371
