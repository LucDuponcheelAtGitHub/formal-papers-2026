module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shujiro Fujioka, Kumpei Tsuji, Naoto
   Mitsume, Mitsuteru Asai, "A generalized vertical coordinate transformation based on SPH(2)
   for efficient free surface flow simulations", arXiv:2607.28872,
   https://arxiv.org/abs/2607.28872, DOI: https://doi.org/10.1016/j.jcp.2025.114407. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28872.VerticalTransform

/-!
# VCT Differential Operators and Four Free-Surface Particle Specializations

This module formalizes the exact first-partial, gradient, divergence, and six-term Laplacian
chain rules under the generalized Vertical Coordinate Transformation (VCT), together with the four
concrete VCT specializations introduced for free-surface flow simulations:
ellipsoidal SPH (E-SPH), bottom boundary-fitted SPH (BF-SPH), bottom boundary-fitted ellipsoidal
SPH (BFE-SPH), and $\sigma$-coordinate SPH ($\sigma$-SPH).

## Main declarations

* `Papers.arxiv_2607_28872.coordinateDeriv_comp_vctMap`,
  `Papers.arxiv_2607_28872.gradient_comp_vctMap`, `Papers.arxiv_2607_28872.vctDiv`,
  `Papers.arxiv_2607_28872.physDiv_comp_vctMap`: exact first-partial, Euclidean gradient, and
  physical divergence chain rules under `vctMap`.
* `Papers.arxiv_2607_28872.projDerivVec`, `Papers.arxiv_2607_28872.vctLapCoeffVec`,
  `Papers.arxiv_2607_28872.laplacian_comp_vctMap`: six-component projected derivative operator
  $\widehat{D}\widehat{\phi}$, six-component transformation coefficient vector
  $c_{\mathrm{trans}}$, and the exact six-term Laplacian transformation identity
  $\nabla^2(\widehat{\phi} \circ \mathrm{vctMap}) = \langle c_{\mathrm{trans}},
  \widehat{D}\widehat{\phi} \rangle$.
* `Papers.arxiv_2607_28872.esphAlpha`, `Papers.arxiv_2607_28872.esphBeta`,
  `Papers.arxiv_2607_28872.esph_sphere_iff_ellipsoid`,
  `Papers.arxiv_2607_28872.vctLapCoeffVec_esph`: E-SPH specialization, spherical-to-ellipsoidal
  neighborhood equivalence, and Laplacian coefficient reduction.
* `Papers.arxiv_2607_28872.bfsphAlpha`, `Papers.arxiv_2607_28872.bfsphBeta`,
  `Papers.arxiv_2607_28872.bfsph_bottom_flattening`,
  `Papers.arxiv_2607_28872.det_vctJacobianMatrix_bfsph`: BF-SPH specialization, bottom boundary
  flattening, and unit Jacobian determinant.
* `Papers.arxiv_2607_28872.bfesphAlpha`, `Papers.arxiv_2607_28872.bfesphBeta`,
  `Papers.arxiv_2607_28872.bfesph_bottom_flattening`,
  `Papers.arxiv_2607_28872.det_vctJacobianMatrix_bfesph`: BFE-SPH specialization, bottom boundary
  flattening, flat-bottom surface scaling, and constant Jacobian determinant.
* `Papers.arxiv_2607_28872.sigmaSphAlpha`, `Papers.arxiv_2607_28872.sigmaSphBeta`,
  `Papers.arxiv_2607_28872.sigmaSph_bottom_flattening`,
  `Papers.arxiv_2607_28872.sigmaSph_surface_flattening`: $\sigma$-SPH specialization and
  simultaneous flattening of bottom and upper reference surfaces.

## Source correspondence

* Eq. (5) (`main.tex`, lines 338–345):
  `coordinateDeriv_comp_vctMap`, `gradient_comp_vctMap`, `vctDiv`, `physDiv_comp_vctMap`.
* Eq. (6) (`main.tex`, lines 346–372): `projDerivVec`, `vctLapCoeffVec`,
  `laplacian_comp_vctMap`.
* Section 2.2 (`main.tex`, lines 377–410): `esphAlpha`, `esphBeta`,
  `esph_sphere_iff_ellipsoid`, `bfsphAlpha`, `bfsphBeta`, `bfsph_bottom_flattening`,
  `bfesphAlpha`, `bfesphBeta`, `bfesph_bottom_flattening`, `sigmaSphAlpha`, `sigmaSphBeta`,
  `sigmaSph_bottom_flattening`, `sigmaSph_surface_flattening`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ContDiff ENNReal

namespace Papers.arxiv_2607_28872

private def coordCLM (K : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj K

@[simp]
private theorem coordCLM_apply (K : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    coordCLM K q = q K := by
  rfl

private def horizProjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := horizProj
      map_add' := fun r s ↦ by
        ext i
        fin_cases i <;> rfl
      map_smul' := fun c r ↦ by
        ext i
        fin_cases i <;> rfl }

private theorem horizProjCLM_single_castSucc (i : Fin 2) :
    horizProjCLM (EuclideanSpace.single (Fin.castSucc i) (1 : ℝ)) =
      EuclideanSpace.single i (1 : ℝ) := by
  ext j
  change horizProj (EuclideanSpace.single (Fin.castSucc i) (1 : ℝ)) j = _
  rw [horizProj_castSucc]
  simp [PiLp.single_apply, Fin.castSucc_inj]

private theorem horizProjCLM_single_two :
    horizProjCLM (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
  ext j
  change horizProj (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) j = 0
  fin_cases j <;> simp

private theorem hasFDerivAt_comp_horizProj {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g (horizProj r)) :
    HasFDerivAt (fun q ↦ g (horizProj q)) ((fderiv ℝ g (horizProj r)).comp horizProjCLM) r :=
  hg.hasFDerivAt.comp r horizProjCLM.hasFDerivAt

/-! ### Exact first-partial, gradient, divergence, and six-term Laplacian chain rules -/

/-- Coordinate evaluation of the Euclidean gradient in terms of `TauCeti.coordinateDeriv`. -/
@[simp]
theorem gradient_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3))
    (I : Fin 3) :
    gradient f r I = TauCeti.coordinateDeriv [I] f r := by
  have h : ∀ u : EuclideanSpace ℝ (Fin 3),
      inner ℝ u (EuclideanSpace.single I (1 : ℝ)) = u I := fun u ↦ by
    rw [PiLp.inner_apply]
    simp [PiLp.single_apply]
  rw [← h (gradient f r), inner_gradient_left, TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil]

/-- First-order partial derivative chain rule under `vctMap α β`:
`∂_I (φHat ∘ vctMap α β) r = ∑ K, J_{I, K}(r) * (∂̂_K φHat)(vctMap α β r)`. -/
theorem coordinateDeriv_comp_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φHat : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hα : DifferentiableAt ℝ α (horizProj r)) (hβ : DifferentiableAt ℝ β (horizProj r))
    (hφ : DifferentiableAt ℝ φHat (vctMap α β r)) (I : Fin 3) :
    TauCeti.coordinateDeriv [I] (φHat ∘ vctMap α β) r =
      ∑ K : Fin 3,
        vctJacobianMatrix α β r I K * TauCeti.coordinateDeriv [K] φHat (vctMap α β r) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    fderiv_comp r hφ (differentiableAt_vctMap hα hβ), ContinuousLinearMap.comp_apply,
    (fderiv ℝ φHat (vctMap α β r)).apply_eq_sum_single]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [fderiv_vctMap_apply hα hβ _ K, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    smul_eq_mul]
  congr 1
  simp [PiLp.single_apply]

/-- Exact Euclidean gradient transformation under `vctMap α β`:
`∇(φHat ∘ vctMap α β)(r) = J(r) * ∇̂ φHat (vctMap α β r)`. -/
theorem gradient_comp_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φHat : EuclideanSpace ℝ (Fin 3) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hα : DifferentiableAt ℝ α (horizProj r)) (hβ : DifferentiableAt ℝ β (horizProj r))
    (hφ : DifferentiableAt ℝ φHat (vctMap α β r)) :
    gradient (φHat ∘ vctMap α β) r =
      matMulEuclid (vctJacobianMatrix α β r) (gradient φHat (vctMap α β r)) := by
  ext I
  rw [gradient_apply, coordinateDeriv_comp_vctMap hα hβ hφ I, matMulEuclid_apply]
  simp

/-- Covariant physical divergence of a projected vector field `vHat` evaluated at physical position
`r`, given by `∑ I, ∑ K, J_{I, K}(r) * ∂̂_K (vHat_I)(vctMap α β r)`. -/
@[expose] def vctDiv (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (vHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ I : Fin 3, ∑ K : Fin 3,
    vctJacobianMatrix α β r I K *
      TauCeti.coordinateDeriv [K] (fun q ↦ vHat q I) (vctMap α β r)

/-- Definitional unfolding of `vctDiv`. -/
theorem vctDiv_def (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (vHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctDiv α β vHat r =
      ∑ I : Fin 3, ∑ K : Fin 3,
        vctJacobianMatrix α β r I K *
          TauCeti.coordinateDeriv [K] (fun q ↦ vHat q I) (vctMap α β r) := by
  rfl

/-- Exact physical divergence transformation under `vctMap α β`: the physical divergence of
`q ↦ vHat (vctMap α β q)` at `r` equals `vctDiv α β vHat r`. -/
theorem physDiv_comp_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {vHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {r : EuclideanSpace ℝ (Fin 3)}
    (hα : DifferentiableAt ℝ α (horizProj r)) (hβ : DifferentiableAt ℝ β (horizProj r))
    (hv : DifferentiableAt ℝ vHat (vctMap α β r)) :
    ∑ I : Fin 3, TauCeti.coordinateDeriv [I] (fun q ↦ vHat (vctMap α β q) I) r =
      vctDiv α β vHat r := by
  rw [vctDiv_def]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hvI : DifferentiableAt ℝ (coordCLM I ∘ vHat) (vctMap α β r) :=
    (coordCLM I).differentiableAt.comp (vctMap α β r) hv
  exact coordinateDeriv_comp_vctMap hα hβ hvI I

/-- Six-component projected derivative vector
`D̂ φHat = (∂φHat/∂ẑ, ∂²φHat/∂x̂², ∂²φHat/∂ŷ², ∂²φHat/∂ẑ², ∂²φHat/∂x̂∂ẑ, ∂²φHat/∂ŷ∂ẑ)ᵀ`
evaluated at projected position `rHat`. -/
@[expose] def projDerivVec (φHat : EuclideanSpace ℝ (Fin 3) → ℝ)
    (rHat : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![
    TauCeti.coordinateDeriv [2] φHat rHat,
    TauCeti.coordinateDeriv [0, 0] φHat rHat,
    TauCeti.coordinateDeriv [1, 1] φHat rHat,
    TauCeti.coordinateDeriv [2, 2] φHat rHat,
    TauCeti.coordinateDeriv [0, 2] φHat rHat,
    TauCeti.coordinateDeriv [1, 2] φHat rHat
  ]

/-- Definitional unfolding of `projDerivVec`. -/
theorem projDerivVec_def (φHat : EuclideanSpace ℝ (Fin 3) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    projDerivVec φHat rHat =
      WithLp.toLp 2 ![
        TauCeti.coordinateDeriv [2] φHat rHat,
        TauCeti.coordinateDeriv [0, 0] φHat rHat,
        TauCeti.coordinateDeriv [1, 1] φHat rHat,
        TauCeti.coordinateDeriv [2, 2] φHat rHat,
        TauCeti.coordinateDeriv [0, 2] φHat rHat,
        TauCeti.coordinateDeriv [1, 2] φHat rHat
      ] := by
  rfl

@[simp]
theorem projDerivVec_zero (φHat : EuclideanSpace ℝ (Fin 3) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    projDerivVec φHat rHat 0 = TauCeti.coordinateDeriv [2] φHat rHat := by
  rfl

@[simp]
theorem projDerivVec_one (φHat : EuclideanSpace ℝ (Fin 3) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    projDerivVec φHat rHat 1 = TauCeti.coordinateDeriv [0, 0] φHat rHat := by
  rfl

@[simp]
theorem projDerivVec_two (φHat : EuclideanSpace ℝ (Fin 3) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    projDerivVec φHat rHat 2 = TauCeti.coordinateDeriv [1, 1] φHat rHat := by
  rfl

@[simp]
theorem projDerivVec_three (φHat : EuclideanSpace ℝ (Fin 3) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    projDerivVec φHat rHat 3 = TauCeti.coordinateDeriv [2, 2] φHat rHat := by
  rfl

@[simp]
theorem projDerivVec_four (φHat : EuclideanSpace ℝ (Fin 3) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    projDerivVec φHat rHat 4 = TauCeti.coordinateDeriv [0, 2] φHat rHat := by
  rfl

@[simp]
theorem projDerivVec_five (φHat : EuclideanSpace ℝ (Fin 3) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    projDerivVec φHat rHat 5 = TauCeti.coordinateDeriv [1, 2] φHat rHat := by
  rfl

/-- Six-component VCT Laplacian transformation coefficient vector `c_trans` at physical position
`r = (x, y, z)`, pairing via the Euclidean inner product with `projDerivVec`. -/
@[expose] def vctLapCoeffVec (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 6) :=
  let p := horizProj r
  let sx := TauCeti.coordinateDeriv [0] α p * (r 2 + β p) +
    α p * TauCeti.coordinateDeriv [0] β p
  let sy := TauCeti.coordinateDeriv [1] α p * (r 2 + β p) +
    α p * TauCeti.coordinateDeriv [1] β p
  WithLp.toLp 2 ![
    (TauCeti.coordinateDeriv [0, 0] α p + TauCeti.coordinateDeriv [1, 1] α p) * (r 2 + β p) +
      2 * (TauCeti.coordinateDeriv [0] α p * TauCeti.coordinateDeriv [0] β p +
        TauCeti.coordinateDeriv [1] α p * TauCeti.coordinateDeriv [1] β p) +
      α p * (TauCeti.coordinateDeriv [0, 0] β p + TauCeti.coordinateDeriv [1, 1] β p),
    1,
    1,
    α p ^ 2 + sx ^ 2 + sy ^ 2,
    2 * sx,
    2 * sy
  ]

/-- Definitional unfolding of `vctLapCoeffVec`. -/
theorem vctLapCoeffVec_def (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctLapCoeffVec α β r =
      WithLp.toLp 2 ![
        (TauCeti.coordinateDeriv [0, 0] α (horizProj r) +
            TauCeti.coordinateDeriv [1, 1] α (horizProj r)) * (r 2 + β (horizProj r)) +
          2 * (TauCeti.coordinateDeriv [0] α (horizProj r) *
              TauCeti.coordinateDeriv [0] β (horizProj r) +
            TauCeti.coordinateDeriv [1] α (horizProj r) *
              TauCeti.coordinateDeriv [1] β (horizProj r)) +
          α (horizProj r) * (TauCeti.coordinateDeriv [0, 0] β (horizProj r) +
            TauCeti.coordinateDeriv [1, 1] β (horizProj r)),
        1,
        1,
        α (horizProj r) ^ 2 + vctJacobianMatrix α β r 0 2 ^ 2 +
          vctJacobianMatrix α β r 1 2 ^ 2,
        2 * vctJacobianMatrix α β r 0 2,
        2 * vctJacobianMatrix α β r 1 2
      ] := by
  rfl

@[simp]
theorem vctLapCoeffVec_zero (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctLapCoeffVec α β r 0 =
      (TauCeti.coordinateDeriv [0, 0] α (horizProj r) +
          TauCeti.coordinateDeriv [1, 1] α (horizProj r)) * (r 2 + β (horizProj r)) +
        2 * (TauCeti.coordinateDeriv [0] α (horizProj r) *
            TauCeti.coordinateDeriv [0] β (horizProj r) +
          TauCeti.coordinateDeriv [1] α (horizProj r) *
            TauCeti.coordinateDeriv [1] β (horizProj r)) +
        α (horizProj r) * (TauCeti.coordinateDeriv [0, 0] β (horizProj r) +
          TauCeti.coordinateDeriv [1, 1] β (horizProj r)) := by
  rfl

@[simp]
theorem vctLapCoeffVec_one (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctLapCoeffVec α β r 1 = 1 := by
  rfl

@[simp]
theorem vctLapCoeffVec_two (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctLapCoeffVec α β r 2 = 1 := by
  rfl

@[simp]
theorem vctLapCoeffVec_three (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctLapCoeffVec α β r 3 =
      α (horizProj r) ^ 2 +
        (TauCeti.coordinateDeriv [0] α (horizProj r) * (r 2 + β (horizProj r)) +
          α (horizProj r) * TauCeti.coordinateDeriv [0] β (horizProj r)) ^ 2 +
        (TauCeti.coordinateDeriv [1] α (horizProj r) * (r 2 + β (horizProj r)) +
          α (horizProj r) * TauCeti.coordinateDeriv [1] β (horizProj r)) ^ 2 := by
  rfl

@[simp]
theorem vctLapCoeffVec_four (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctLapCoeffVec α β r 4 =
      2 * (TauCeti.coordinateDeriv [0] α (horizProj r) * (r 2 + β (horizProj r)) +
        α (horizProj r) * TauCeti.coordinateDeriv [0] β (horizProj r)) := by
  rfl

@[simp]
theorem vctLapCoeffVec_five (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctLapCoeffVec α β r 5 =
      2 * (TauCeti.coordinateDeriv [1] α (horizProj r) * (r 2 + β (horizProj r)) +
        α (horizProj r) * TauCeti.coordinateDeriv [1] β (horizProj r)) := by
  rfl

/-! ### Helper lemmas for second-order VCT partial derivatives -/

private lemma coordinateDeriv_castSucc_comp_horizProj {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g (horizProj r)) (i : Fin 2) :
    TauCeti.coordinateDeriv [Fin.castSucc i] (fun q ↦ g (horizProj q)) r =
      TauCeti.coordinateDeriv [i] g (horizProj r) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    (hasFDerivAt_comp_horizProj hg).fderiv, ContinuousLinearMap.comp_apply,
    horizProjCLM_single_castSucc, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

private lemma coordinateDeriv_two_comp_horizProj {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g (horizProj r)) :
    TauCeti.coordinateDeriv [2] (fun q ↦ g (horizProj q)) r = 0 := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
    (hasFDerivAt_comp_horizProj hg).fderiv, ContinuousLinearMap.comp_apply,
    horizProjCLM_single_two, map_zero]

private lemma coordinateDeriv_singleton_add {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (I : Fin n) :
    TauCeti.coordinateDeriv [I] (fun y ↦ f y + g y) x =
      TauCeti.coordinateDeriv [I] f x + TauCeti.coordinateDeriv [I] g x := by
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single I 1)) (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv
  simpa [TauCeti.coordinateDeriv_cons] using h

private lemma coordinateDeriv_singleton_mul {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (I : Fin n) :
    TauCeti.coordinateDeriv [I] (fun y ↦ f y * g y) x =
      TauCeti.coordinateDeriv [I] f x * g x + f x * TauCeti.coordinateDeriv [I] g x := by
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single I 1)) (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [add_apply, smul_apply, smul_eq_mul] at h
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  convert h using 1
  simp only [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  ring

private lemma coordinateDeriv_horiz_slope {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) (r : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    TauCeti.coordinateDeriv [Fin.castSucc i]
      (fun q ↦ TauCeti.coordinateDeriv [i] α (horizProj q) * (q 2 + β (horizProj q)) +
        α (horizProj q) * TauCeti.coordinateDeriv [i] β (horizProj q)) r =
      TauCeti.coordinateDeriv [i, i] α (horizProj r) * (r 2 + β (horizProj r)) +
        2 * (TauCeti.coordinateDeriv [i] α (horizProj r) *
          TauCeti.coordinateDeriv [i] β (horizProj r)) +
        α (horizProj r) * TauCeti.coordinateDeriv [i, i] β (horizProj r) := by
  have hle : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hα_d : Differentiable ℝ α := hα.differentiable (by decide)
  have hβ_d : Differentiable ℝ β := hβ.differentiable (by decide)
  have hαi_d : Differentiable ℝ (TauCeti.coordinateDeriv [i] α) :=
    (hα.coordinateDeriv_of_le [i] hle).differentiable one_ne_zero
  have hβi_d : Differentiable ℝ (TauCeti.coordinateDeriv [i] β) :=
    (hβ.coordinateDeriv_of_le [i] hle).differentiable one_ne_zero
  have hd_αi : DifferentiableAt ℝ (fun q ↦ TauCeti.coordinateDeriv [i] α (horizProj q)) r :=
    (hαi_d (horizProj r)).comp r horizProjCLM.differentiableAt
  have hd_βi : DifferentiableAt ℝ (fun q ↦ TauCeti.coordinateDeriv [i] β (horizProj q)) r :=
    (hβi_d (horizProj r)).comp r horizProjCLM.differentiableAt
  have hd_α : DifferentiableAt ℝ (fun q ↦ α (horizProj q)) r :=
    (hα_d (horizProj r)).comp r horizProjCLM.differentiableAt
  have hd_β : DifferentiableAt ℝ (fun q ↦ β (horizProj q)) r :=
    (hβ_d (horizProj r)).comp r horizProjCLM.differentiableAt
  have hd_z : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) r :=
    (coordCLM 2).differentiableAt
  have hz_deriv : TauCeti.coordinateDeriv [Fin.castSucc i]
      (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) r = 0 := by
    have hz_eq : (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 2) = coordCLM 2 := by rfl
    rw [hz_eq, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, (coordCLM 2).fderiv]
    fin_cases i <;> simp
  rw [coordinateDeriv_singleton_add (hd_αi.fun_mul (hd_z.fun_add hd_β)) (hd_α.fun_mul hd_βi),
    coordinateDeriv_singleton_mul hd_αi (hd_z.fun_add hd_β),
    coordinateDeriv_singleton_add hd_z hd_β,
    coordinateDeriv_singleton_mul hd_α hd_βi,
    coordinateDeriv_castSucc_comp_horizProj (hαi_d (horizProj r)) i,
    coordinateDeriv_castSucc_comp_horizProj (hβ_d (horizProj r)) i,
    coordinateDeriv_castSucc_comp_horizProj (hα_d (horizProj r)) i,
    coordinateDeriv_castSucc_comp_horizProj (hβi_d (horizProj r)) i,
    hz_deriv, ← TauCeti.coordinateDeriv_append [i] [i] α,
    ← TauCeti.coordinateDeriv_append [i] [i] β]
  simp only [List.singleton_append]
  ring

private lemma coordinateDeriv_castSucc_sq_comp_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φHat : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) (hφ : ContDiff ℝ 2 φHat)
    (r : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    TauCeti.coordinateDeriv [Fin.castSucc i, Fin.castSucc i] (φHat ∘ vctMap α β) r =
      let p := horizProj r
      let rHat := vctMap α β r
      let si := TauCeti.coordinateDeriv [i] α p * (r 2 + β p) +
        α p * TauCeti.coordinateDeriv [i] β p
      TauCeti.coordinateDeriv [Fin.castSucc i, Fin.castSucc i] φHat rHat +
        2 * si * TauCeti.coordinateDeriv [Fin.castSucc i, 2] φHat rHat +
        si ^ 2 * TauCeti.coordinateDeriv [2, 2] φHat rHat +
        (TauCeti.coordinateDeriv [i, i] α p * (r 2 + β p) +
          2 * (TauCeti.coordinateDeriv [i] α p * TauCeti.coordinateDeriv [i] β p) +
          α p * TauCeti.coordinateDeriv [i, i] β p) *
          TauCeti.coordinateDeriv [2] φHat rHat := by
  have hle : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hα_d : Differentiable ℝ α := hα.differentiable (by decide)
  have hβ_d : Differentiable ℝ β := hβ.differentiable (by decide)
  have hφ_d : Differentiable ℝ φHat := hφ.differentiable (by decide)
  let sFun : EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦
    TauCeti.coordinateDeriv [i] α (horizProj q) * (q 2 + β (horizProj q)) +
      α (horizProj q) * TauCeti.coordinateDeriv [i] β (horizProj q)
  have hfirst : TauCeti.coordinateDeriv [Fin.castSucc i] (φHat ∘ vctMap α β) = fun q ↦
      TauCeti.coordinateDeriv [Fin.castSucc i] φHat (vctMap α β q) +
        sFun q * TauCeti.coordinateDeriv [2] φHat (vctMap α β q) := by
    funext q
    rw [coordinateDeriv_comp_vctMap (hα_d _) (hβ_d _) (hφ_d _), Fin.sum_univ_three]
    dsimp only [sFun]
    revert i
    rw [Fin.forall_fin_two]
    constructor <;> simp only [Fin.castSucc_zero, Fin.castSucc_one, vctJacobianMatrix_zero_zero,
      vctJacobianMatrix_zero_one, vctJacobianMatrix_zero_two, vctJacobianMatrix_one_zero,
      vctJacobianMatrix_one_one, vctJacobianMatrix_one_two] <;> ring
  have hφI_d : Differentiable ℝ (TauCeti.coordinateDeriv [Fin.castSucc i] φHat) :=
    (hφ.coordinateDeriv_of_le [Fin.castSucc i] hle).differentiable one_ne_zero
  have hφ2_d : Differentiable ℝ (TauCeti.coordinateDeriv [2] φHat) :=
    (hφ.coordinateDeriv_of_le [2] hle).differentiable one_ne_zero
  have hd_vct : DifferentiableAt ℝ (vctMap α β) r :=
    differentiableAt_vctMap (hα_d _) (hβ_d _)
  have hd_φI : DifferentiableAt ℝ
      (fun q ↦ TauCeti.coordinateDeriv [Fin.castSucc i] φHat (vctMap α β q)) r :=
    (hφI_d (vctMap α β r)).comp r hd_vct
  have hd_φ2 : DifferentiableAt ℝ
      (fun q ↦ TauCeti.coordinateDeriv [2] φHat (vctMap α β q)) r :=
    (hφ2_d (vctMap α β r)).comp r hd_vct
  have hd_s : DifferentiableAt ℝ sFun r := by
    have hαi_c : ContDiff ℝ 1 (TauCeti.coordinateDeriv [i] α) :=
      hα.coordinateDeriv_of_le [i] hle
    have hβi_c : ContDiff ℝ 1 (TauCeti.coordinateDeriv [i] β) :=
      hβ.coordinateDeriv_of_le [i] hle
    have hs_c : ContDiff ℝ 1 sFun :=
      ((hαi_c.comp contDiff_horizProj).mul
        ((coordCLM 2).contDiff.add ((hβ.of_le (by decide)).comp contDiff_horizProj))).add
        (((hα.of_le (by decide)).comp contDiff_horizProj).mul (hβi_c.comp contDiff_horizProj))
    exact hs_c.differentiable one_ne_zero r
  have h1 := coordinateDeriv_comp_vctMap (hα_d (horizProj r)) (hβ_d (horizProj r))
    (hφI_d (vctMap α β r)) (Fin.castSucc i)
  have h2 := coordinateDeriv_comp_vctMap (hα_d (horizProj r)) (hβ_d (horizProj r))
    (hφ2_d (vctMap α β r)) (Fin.castSucc i)
  have hcomm : TauCeti.coordinateDeriv [2, Fin.castSucc i] φHat (vctMap α β r) =
      TauCeti.coordinateDeriv [Fin.castSucc i, 2] φHat (vctMap α β r) :=
    TauCeti.coordinateDeriv_pair_comm hφ 2 (Fin.castSucc i) (vctMap α β r)
  have happ : ([Fin.castSucc i, Fin.castSucc i] : List (Fin 3)) =
      [Fin.castSucc i] ++ [Fin.castSucc i] := by rfl
  rw [happ, TauCeti.coordinateDeriv_append, hfirst,
    coordinateDeriv_singleton_add hd_φI (hd_s.fun_mul hd_φ2),
    coordinateDeriv_singleton_mul hd_s hd_φ2]
  change TauCeti.coordinateDeriv [Fin.castSucc i]
      (TauCeti.coordinateDeriv [Fin.castSucc i] φHat ∘ vctMap α β) r +
    (TauCeti.coordinateDeriv [Fin.castSucc i] sFun r *
        TauCeti.coordinateDeriv [2] φHat (vctMap α β r) +
      sFun r * TauCeti.coordinateDeriv [Fin.castSucc i]
        (TauCeti.coordinateDeriv [2] φHat ∘ vctMap α β) r) = _
  rw [h1, h2, coordinateDeriv_horiz_slope hα hβ r i, Fin.sum_univ_three, Fin.sum_univ_three]
  simp_rw [← TauCeti.coordinateDeriv_append [_] [_] φHat, List.singleton_append]
  dsimp only [sFun]
  clear hφI_d hd_φI hd_s h1 h2 happ hfirst sFun
  revert i hcomm
  rw [Fin.forall_fin_two]
  constructor
  · intro hcomm
    simp only [Fin.castSucc_zero, vctJacobianMatrix_zero_zero, vctJacobianMatrix_zero_one,
      vctJacobianMatrix_zero_two] at hcomm ⊢
    rw [hcomm]
    ring
  · intro hcomm
    simp only [Fin.castSucc_one, vctJacobianMatrix_one_zero, vctJacobianMatrix_one_one,
      vctJacobianMatrix_one_two] at hcomm ⊢
    rw [hcomm]
    ring

private lemma coordinateDeriv_two_sq_comp_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φHat : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) (hφ : ContDiff ℝ 2 φHat)
    (r : EuclideanSpace ℝ (Fin 3)) :
    TauCeti.coordinateDeriv [2, 2] (φHat ∘ vctMap α β) r =
      α (horizProj r) ^ 2 * TauCeti.coordinateDeriv [2, 2] φHat (vctMap α β r) := by
  have hle : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hα_d : Differentiable ℝ α := hα.differentiable (by decide)
  have hβ_d : Differentiable ℝ β := hβ.differentiable (by decide)
  have hφ_d : Differentiable ℝ φHat := hφ.differentiable (by decide)
  have hφ2_d : Differentiable ℝ (TauCeti.coordinateDeriv [2] φHat) :=
    (hφ.coordinateDeriv_of_le [2] hle).differentiable one_ne_zero
  have hfirst : TauCeti.coordinateDeriv [2] (φHat ∘ vctMap α β) = fun q ↦
      α (horizProj q) * TauCeti.coordinateDeriv [2] φHat (vctMap α β q) := by
    funext q
    rw [coordinateDeriv_comp_vctMap (hα_d _) (hβ_d _) (hφ_d _), Fin.sum_univ_three]
    simp
  have hd_α : DifferentiableAt ℝ (fun q ↦ α (horizProj q)) r :=
    (hα_d (horizProj r)).comp r horizProjCLM.differentiableAt
  have hd_φ2 : DifferentiableAt ℝ
      (fun q ↦ TauCeti.coordinateDeriv [2] φHat (vctMap α β q)) r :=
    (hφ2_d (vctMap α β r)).comp r (differentiableAt_vctMap (hα_d _) (hβ_d _))
  have h2 := coordinateDeriv_comp_vctMap (hα_d (horizProj r)) (hβ_d (horizProj r))
    (hφ2_d (vctMap α β r)) 2
  have happ : ([2, 2] : List (Fin 3)) = [2] ++ [2] := by rfl
  rw [happ, TauCeti.coordinateDeriv_append, hfirst, coordinateDeriv_singleton_mul hd_α hd_φ2,
    coordinateDeriv_two_comp_horizProj (hα_d (horizProj r))]
  change 0 * _ + α (horizProj r) *
    TauCeti.coordinateDeriv [2] (TauCeti.coordinateDeriv [2] φHat ∘ vctMap α β) r = _
  rw [h2, Fin.sum_univ_three]
  simp_rw [← TauCeti.coordinateDeriv_append [_] [2] φHat, List.singleton_append]
  simp only [vctJacobianMatrix_two_zero, vctJacobianMatrix_two_one, vctJacobianMatrix_two_two]
  ring

/-- Exact six-term Laplacian transformation theorem under `vctMap α β`: for $C^2$ vertical scale
and shift functions `α`, `β` and any $C^2$ projected scalar field `φHat`,
`∑ I : Fin 3, ∂²(φHat ∘ vctMap α β)/∂(r^I)²` equals
`⟨vctLapCoeffVec α β r, projDerivVec φHat (vctMap α β r)⟩`. -/
theorem laplacian_comp_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {φHat : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hα : ContDiff ℝ 2 α) (hβ : ContDiff ℝ 2 β) (hφ : ContDiff ℝ 2 φHat)
    (r : EuclideanSpace ℝ (Fin 3)) :
    ∑ I : Fin 3, TauCeti.coordinateDeriv [I, I] (φHat ∘ vctMap α β) r =
      inner ℝ (vctLapCoeffVec α β r) (projDerivVec φHat (vctMap α β r)) := by
  have h0 := coordinateDeriv_castSucc_sq_comp_vctMap hα hβ hφ r 0
  have h1 := coordinateDeriv_castSucc_sq_comp_vctMap hα hβ hφ r 1
  have h2 := coordinateDeriv_two_sq_comp_vctMap hα hβ hφ r
  simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
  rw [Fin.sum_univ_three, h0, h1, h2, PiLp.inner_apply]
  have hsum6 : ∀ f : Fin 6 → ℝ, ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
    intro f
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5
    ring
  rw [hsum6]
  simp only [RCLike.inner_apply, conj_trivial, vctLapCoeffVec_zero, vctLapCoeffVec_one,
    vctLapCoeffVec_two, vctLapCoeffVec_three, vctLapCoeffVec_four, vctLapCoeffVec_five,
    projDerivVec_zero, projDerivVec_one, projDerivVec_two, projDerivVec_three,
    projDerivVec_four, projDerivVec_five]
  ring

/-! ### Concrete VCT specializations: E-SPH, BF-SPH, BFE-SPH, and $\sigma$-SPH -/

/-- Constant vertical scale factor `α(x, y) = c` for the ellipsoidal particle method (E-SPH). -/
@[expose] def esphAlpha (c : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ ↦ c

/-- Definitional unfolding of `esphAlpha`. -/
theorem esphAlpha_def (c : ℝ) : esphAlpha c = fun _ ↦ c := by
  rfl

@[simp]
theorem esphAlpha_apply (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : esphAlpha c p = c := by
  rfl

/-- Zero vertical height correction `β(x, y) = 0` for the ellipsoidal particle method (E-SPH). -/
@[expose] def esphBeta : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ ↦ 0

/-- Definitional unfolding of `esphBeta`. -/
theorem esphBeta_def : esphBeta = fun _ ↦ 0 := by
  rfl

@[simp]
theorem esphBeta_apply (p : EuclideanSpace ℝ (Fin 2)) : esphBeta p = 0 := by
  rfl

theorem vctMap_esph_two (c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctMap (esphAlpha c) esphBeta r 2 = c * r 2 := by
  simp

/-- Spherical-to-ellipsoidal neighborhood equivalence for E-SPH: for nonnegative cutoff radius
`0 ≤ r_e`, a Euclidean closed ball of radius `r_e` in projected space corresponds to an
axis-aligned ellipsoid `(x - x₀)² + (y - y₀)² + c² (z - z₀)² ≤ r_e²` in physical space. -/
theorem esph_sphere_iff_ellipsoid (c : ℝ) (r r₀ : EuclideanSpace ℝ (Fin 3)) {r_e : ℝ}
    (hr_e : 0 ≤ r_e) :
    ‖vctMap (esphAlpha c) esphBeta r - vctMap (esphAlpha c) esphBeta r₀‖ ≤ r_e ↔
      (r 0 - r₀ 0) ^ 2 + (r 1 - r₀ 1) ^ 2 + c ^ 2 * (r 2 - r₀ 2) ^ 2 ≤ r_e ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) hr_e, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, vctMap_zero, vctMap_one, vctMap_esph_two]
  constructor <;> intro h <;> linarith [show (c * r 2 - c * r₀ 2) ^ 2 = c ^ 2 * (r 2 - r₀ 2) ^ 2
    by ring]

/-- Simplification of the six-component Laplacian coefficient vector `vctLapCoeffVec` under E-SPH
to `(0, 1, 1, c², 0, 0)`. -/
theorem vctLapCoeffVec_esph (c : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctLapCoeffVec (esphAlpha c) esphBeta r = WithLp.toLp 2 ![0, 1, 1, c ^ 2, 0, 0] := by
  have hc1 : ∀ j : Fin 2, TauCeti.coordinateDeriv [j] (esphAlpha c) (horizProj r) = 0 := fun j ↦
    congrFun (TauCeti.coordinateDeriv_const c (by simp)) (horizProj r)
  have hc2 : ∀ j : Fin 2, TauCeti.coordinateDeriv [j, j] (esphAlpha c) (horizProj r) = 0 := fun j ↦
    congrFun (TauCeti.coordinateDeriv_const c (by simp)) (horizProj r)
  have hb1 : ∀ j : Fin 2, TauCeti.coordinateDeriv [j] esphBeta (horizProj r) = 0 := fun j ↦
    congrFun (TauCeti.coordinateDeriv_const (0 : ℝ) (by simp)) (horizProj r)
  have hb2 : ∀ j : Fin 2, TauCeti.coordinateDeriv [j, j] esphBeta (horizProj r) = 0 := fun j ↦
    congrFun (TauCeti.coordinateDeriv_const (0 : ℝ) (by simp)) (horizProj r)
  ext k
  fin_cases k <;> simp [hc1, hc2, hb1, hb2]

/-- Unit vertical scale factor `α(x, y) = 1` for the bottom boundary-fitted particle method
(BF-SPH). -/
@[expose] def bfsphAlpha : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ ↦ 1

/-- Definitional unfolding of `bfsphAlpha`. -/
theorem bfsphAlpha_def : bfsphAlpha = fun _ ↦ 1 := by
  rfl

@[simp]
theorem bfsphAlpha_apply (p : EuclideanSpace ℝ (Fin 2)) : bfsphAlpha p = 1 := by
  rfl

/-- Negated bottom elevation shift `β(x, y) = -h(x, y)` for the bottom boundary-fitted particle
method (BF-SPH). -/
@[expose] def bfsphBeta (h : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun p ↦ -h p

/-- Definitional unfolding of `bfsphBeta`. -/
theorem bfsphBeta_def (h : EuclideanSpace ℝ (Fin 2) → ℝ) : bfsphBeta h = fun p ↦ -h p := by
  rfl

@[simp]
theorem bfsphBeta_apply (h : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    bfsphBeta h p = -h p := by
  rfl

theorem vctMap_bfsph_two (h : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctMap bfsphAlpha (bfsphBeta h) r 2 = r 2 - h (horizProj r) := by
  simp [sub_eq_add_neg]

/-- Bottom boundary flattening under BF-SPH: a physical point `r = (x, y, z)` lies on the bottom
surface `z = h(x, y)` if and only if its projected vertical coordinate is `ẑ = 0`. -/
theorem bfsph_bottom_flattening (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    r 2 = h (horizProj r) ↔ vctMap bfsphAlpha (bfsphBeta h) r 2 = 0 := by
  rw [vctMap_bfsph_two, sub_eq_zero]

/-- Exact unit Jacobian determinant `det J = 1` for BF-SPH at every physical point `r`. -/
theorem det_vctJacobianMatrix_bfsph (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vctJacobianMatrix bfsphAlpha (bfsphBeta h) r).det = 1 := by
  simp

/-- Constant vertical scale factor `α(x, y) = c` for the bottom boundary-fitted ellipsoidal
particle method (BFE-SPH). -/
@[expose] def bfesphAlpha (c : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ ↦ c

/-- Definitional unfolding of `bfesphAlpha`. -/
theorem bfesphAlpha_def (c : ℝ) : bfesphAlpha c = fun _ ↦ c := by
  rfl

@[simp]
theorem bfesphAlpha_apply (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : bfesphAlpha c p = c := by
  rfl

/-- Negated bottom elevation shift `β(x, y) = -h(x, y)` for the bottom boundary-fitted ellipsoidal
particle method (BFE-SPH). -/
@[expose] def bfesphBeta (h : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun p ↦ -h p

/-- Definitional unfolding of `bfesphBeta`. -/
theorem bfesphBeta_def (h : EuclideanSpace ℝ (Fin 2) → ℝ) : bfesphBeta h = fun p ↦ -h p := by
  rfl

@[simp]
theorem bfesphBeta_apply (h : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    bfesphBeta h p = -h p := by
  rfl

theorem vctMap_bfesph_two (c : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctMap (bfesphAlpha c) (bfesphBeta h) r 2 = c * (r 2 - h (horizProj r)) := by
  simp [sub_eq_add_neg]

/-- Bottom boundary flattening under BFE-SPH: for any nonzero vertical scale factor `c ≠ 0`, a
physical point `r` lies on `z = h(x, y)` if and only if its projected vertical coordinate
vanishes. -/
theorem bfesph_bottom_flattening {c : ℝ} (hc : c ≠ 0) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    r 2 = h (horizProj r) ↔ vctMap (bfesphAlpha c) (bfesphBeta h) r 2 = 0 := by
  rw [vctMap_bfesph_two, mul_eq_zero, or_iff_right hc, sub_eq_zero]

/-- Flat-bottom surface scaling under BFE-SPH: when the bottom elevation vanishes (`h = 0`) and
`c = HHat / H` with `H ≠ 0`, the physical plane `z = H` maps to the projected plane `ẑ = HHat`. -/
theorem bfesph_flat_surface {HHat H : ℝ} (hH : H ≠ 0) {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r 2 = H) :
    vctMap (bfesphAlpha (HHat / H)) (bfesphBeta 0) r 2 = HHat := by
  rw [vctMap_bfesph_two, Pi.zero_apply, sub_zero, hr, div_mul_cancel₀ HHat hH]

/-- Constant Jacobian determinant `det J = c` for BFE-SPH at every physical point `r`. -/
theorem det_vctJacobianMatrix_bfesph (c : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vctJacobianMatrix (bfesphAlpha c) (bfesphBeta h) r).det = c := by
  simp

/-- Depth-dependent vertical scale factor `α(x, y) = HHat / (H(x, y) - h(x, y))` for the
$\sigma$-SPH method. -/
@[expose] def sigmaSphAlpha (HHat : ℝ) (H h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun p ↦ HHat / (H p - h p)

/-- Definitional unfolding of `sigmaSphAlpha`. -/
theorem sigmaSphAlpha_def (HHat : ℝ) (H h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    sigmaSphAlpha HHat H h = fun p ↦ HHat / (H p - h p) := by
  rfl

@[simp]
theorem sigmaSphAlpha_apply (HHat : ℝ) (H h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    sigmaSphAlpha HHat H h p = HHat / (H p - h p) := by
  rfl

/-- Negated bottom elevation shift `β(x, y) = -h(x, y)` for the $\sigma$-SPH method. -/
@[expose] def sigmaSphBeta (h : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun p ↦ -h p

/-- Definitional unfolding of `sigmaSphBeta`. -/
theorem sigmaSphBeta_def (h : EuclideanSpace ℝ (Fin 2) → ℝ) : sigmaSphBeta h = fun p ↦ -h p := by
  rfl

@[simp]
theorem sigmaSphBeta_apply (h : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sigmaSphBeta h p = -h p := by
  rfl

theorem vctMap_sigmaSph_two (HHat : ℝ) (H h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctMap (sigmaSphAlpha HHat H h) (sigmaSphBeta h) r 2 =
      HHat / (H (horizProj r) - h (horizProj r)) * (r 2 - h (horizProj r)) := by
  simp [sub_eq_add_neg]

/-- Bottom boundary flattening under $\sigma$-SPH: every physical point `r` on the bottom surface
`z = h(x, y)` maps to `ẑ = 0`, and when `HHat ≠ 0` and `H(x, y) - h(x, y) ≠ 0` this characterizes
`z = h(x, y)`. -/
theorem sigmaSph_bottom_flattening {HHat : ℝ} {H h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hHHat : HHat ≠ 0)
    (hdepth : H (horizProj r) - h (horizProj r) ≠ 0) :
    r 2 = h (horizProj r) ↔
      vctMap (sigmaSphAlpha HHat H h) (sigmaSphBeta h) r 2 = 0 := by
  rw [vctMap_sigmaSph_two, mul_eq_zero, or_iff_right (div_ne_zero hHHat hdepth), sub_eq_zero]

/-- Upper reference surface flattening under $\sigma$-SPH: whenever `H(x, y) - h(x, y) ≠ 0` and
`HHat ≠ 0`, a physical point `r` lies on the upper reference surface `z = H(x, y)` if and only if
its projected vertical coordinate equals `HHat`. -/
theorem sigmaSph_surface_flattening {HHat : ℝ} {H h : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hHHat : HHat ≠ 0)
    (hdepth : H (horizProj r) - h (horizProj r) ≠ 0) :
    r 2 = H (horizProj r) ↔
      vctMap (sigmaSphAlpha HHat H h) (sigmaSphBeta h) r 2 = HHat := by
  rw [vctMap_sigmaSph_two]
  constructor
  · intro hr
    rw [hr, div_mul_cancel₀ HHat hdepth]
  · intro hz
    have hmul : (r 2 - h (horizProj r)) = H (horizProj r) - h (horizProj r) := by
      apply mul_left_cancel₀ (div_ne_zero hHHat hdepth)
      rw [hz, div_mul_cancel₀ HHat hdepth]
    linarith

/-- Spatially varying Jacobian determinant `det J = HHat / (H(x, y) - h(x, y))` for $\sigma$-SPH. -/
theorem det_vctJacobianMatrix_sigmaSph (HHat : ℝ) (H h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vctJacobianMatrix (sigmaSphAlpha HHat H h) (sigmaSphBeta h) r).det =
      HHat / (H (horizProj r) - h (horizProj r)) := by
  simp

end Papers.arxiv_2607_28872
