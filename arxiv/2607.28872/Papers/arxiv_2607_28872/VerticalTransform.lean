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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Generalized Vertical Coordinate Transformation Geometry and Jacobian

This module formalizes the generalized Vertical Coordinate Transformation (VCT) between
three-dimensional physical space $\mathbb{R}^3$ and three-dimensional projected space
$\mathbb{R}^3$, its global bijection and homeomorphism for nowhere-vanishing vertical scale
factor $\alpha$, preservation of $C^k$ regularity, the covariant $3 \times 3$ Jacobian matrix
and its explicit inverse, the Jacobian determinant identity $\det \mathbf{J} = \alpha$, the
Fréchet derivative realization, and Lebesgue volume transformation laws.

In physical coordinates $r = (x, y, z) \in \mathbb{R}^3$ with horizontal projection
$p = (x, y) \in \mathbb{R}^2$, a VCT parameterized by a vertical scale factor
$\alpha : \mathbb{R}^2 \to \mathbb{R}$ and a vertical height correction
$\beta : \mathbb{R}^2 \to \mathbb{R}$ maps $r$ to the projected position
$\widehat{r} = (x, y, \alpha(x, y)(z + \beta(x, y)))$.

## Main declarations

* `Papers.arxiv_2607_28872.horizProj`: horizontal coordinate projection
  $\mathbb{R}^3 \to \mathbb{R}^2$ sending $(x, y, z) \mapsto (x, y)$.
* `Papers.arxiv_2607_28872.matMulEuclid`: matrix-vector action of `Matrix (Fin d) (Fin d) ℝ` on
  `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2607_28872.vctMap`, `Papers.arxiv_2607_28872.vctInvMap`: forward and inverse
  generalized vertical coordinate transformations on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2607_28872.vctEquiv`, `Papers.arxiv_2607_28872.vctHomeomorph`: global bijection
  and global homeomorphism induced by `vctMap` when $\alpha$ is nowhere vanishing.
* `Papers.arxiv_2607_28872.contDiff_vctMap`, `Papers.arxiv_2607_28872.contDiff_vctInvMap`:
  preservation of $C^k$ smoothness by the forward and inverse VCT maps.
* `Papers.arxiv_2607_28872.vctJacobianMatrix`, `Papers.arxiv_2607_28872.vctInvJacobianMatrix`:
  covariant $3 \times 3$ Jacobian matrix $J_{I, K} = \partial \widehat{r}^K / \partial r^I$ and its
  explicit inverse.
* `Papers.arxiv_2607_28872.det_vctJacobianMatrix`: exact Jacobian determinant identity
  $\det J = \alpha$.
* `Papers.arxiv_2607_28872.hasFDerivAt_vctMap`, `Papers.arxiv_2607_28872.fderiv_vctMap_apply`:
  Fréchet derivative of `vctMap` realized by the transpose of `vctJacobianMatrix`.
* `Papers.arxiv_2607_28872.volume_image_vctMap`,
  `Papers.arxiv_2607_28872.volume_real_image_vctMap_const`: Lebesgue volume transformation under
  `vctMap` and linear volume scaling for constant $\alpha$.

## Source correspondence

* Section 2.1 (`main.tex`, lines 284–336): generalized VCT map, Jacobian matrix, and Jacobian
  determinant.
* Eq. (1) (`main.tex`, lines 287–310): `vctMap`, `vctInvMap`, `vctEquiv`,
  `vctHomeomorph`, `contDiff_vctMap`, `contDiff_vctInvMap`.
* Eq. (2) (`main.tex`, lines 312–330): `vctJacobianMatrix`, `vctInvJacobianMatrix`,
  `hasFDerivAt_vctMap`, `fderiv_vctMap_apply`, `coordinateDeriv_vctMap_coord`.
* Eq. (4) (`main.tex`, lines 332–336): `det_vctJacobianMatrix`,
  `volume_image_vctMap`, `volume_real_image_vctMap_const`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ContDiff ENNReal

namespace Papers.arxiv_2607_28872

/-! ### Horizontal projection and Euclidean matrix-vector multiplication -/

/-- Projection of a three-dimensional Euclidean vector `(x, y, z)` onto its horizontal coordinates
`(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def horizProj (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r 0, r 1]

/-- Definitional unfolding of `horizProj`. -/
theorem horizProj_def (r : EuclideanSpace ℝ (Fin 3)) :
    horizProj r = WithLp.toLp 2 ![r 0, r 1] := by
  rfl

theorem horizProj_zero (r : EuclideanSpace ℝ (Fin 3)) : horizProj r 0 = r 0 := by
  rfl

theorem horizProj_one (r : EuclideanSpace ℝ (Fin 3)) : horizProj r 1 = r 1 := by
  rfl

@[simp]
theorem horizProj_castSucc (r : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    horizProj r i = r (Fin.castSucc i) := by
  fin_cases i <;> rfl

/-- Continuous linear functional extracting the `K`-th coordinate of `EuclideanSpace ℝ (Fin 3)`. -/
private def coordCLM (K : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj K

@[simp]
private theorem coordCLM_apply (K : Fin 3) (q : EuclideanSpace ℝ (Fin 3)) :
    coordCLM K q = q K := by
  rfl

/-- Continuous linear map underlying `horizProj`. -/
private def horizProjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := horizProj
      map_add' := fun r s ↦ by
        ext i
        fin_cases i <;> rfl
      map_smul' := fun c r ↦ by
        ext i
        fin_cases i <;> rfl }

private theorem coe_horizProjCLM : (horizProjCLM : EuclideanSpace ℝ (Fin 3) → _) = horizProj := by
  rfl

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

/-- Smoothness of the horizontal coordinate projection `horizProj` at every regularity order. -/
theorem contDiff_horizProj {k : WithTop ℕ∞} : ContDiff ℝ k horizProj :=
  horizProjCLM.contDiff

/-- Continuity of the horizontal coordinate projection `horizProj`. -/
theorem continuous_horizProj : Continuous horizProj :=
  horizProjCLM.continuous

/-- Action of a `d × d` real matrix on `EuclideanSpace ℝ (Fin d)` via standard matrix-vector
multiplication. -/
@[expose] def matMulEuclid {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (M.mulVec v.ofLp)

/-- Definitional unfolding of `matMulEuclid`. -/
theorem matMulEuclid_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    matMulEuclid M v = WithLp.toLp 2 (M.mulVec v.ofLp) := by
  rfl

@[simp]
theorem matMulEuclid_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    matMulEuclid M v i = ∑ j : Fin d, M i j * v j := by
  simp [matMulEuclid_def, Matrix.mulVec, dotProduct]

@[simp]
theorem matMulEuclid_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    matMulEuclid M 0 = 0 := by
  ext i
  simp

/-- Additivity of `matMulEuclid` in the Euclidean vector argument. -/
theorem matMulEuclid_add {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    matMulEuclid M (u + v) = matMulEuclid M u + matMulEuclid M v := by
  ext i
  simp [mul_add, Finset.sum_add_distrib]

/-- Real scalar homogeneity of `matMulEuclid` in the Euclidean vector argument. -/
theorem matMulEuclid_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matMulEuclid M (c • v) = c • matMulEuclid M v := by
  ext i
  simp [Finset.mul_sum, mul_left_comm]

@[simp]
theorem matMulEuclid_one {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    matMulEuclid 1 v = v := by
  ext i
  simp [Matrix.one_apply]

/-- Associativity of `matMulEuclid` with matrix multiplication. -/
theorem matMulEuclid_mul {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matMulEuclid (M * N) v = matMulEuclid M (matMulEuclid N v) := by
  ext i
  simp only [matMulEuclid_def, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec]

/-! ### Generalized vertical coordinate transformation -/

/-- Forward generalized vertical coordinate transformation mapping physical coordinates
`r = (x, y, z)` to projected coordinates `(x, y, α(x, y) * (z + β(x, y)))`. -/
@[expose] def vctMap (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r 0, r 1, α (horizProj r) * (r 2 + β (horizProj r))]

/-- Definitional unfolding of `vctMap`. -/
theorem vctMap_def (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctMap α β r = WithLp.toLp 2 ![r 0, r 1, α (horizProj r) * (r 2 + β (horizProj r))] := by
  rfl

@[simp]
theorem vctMap_zero (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctMap α β r 0 = r 0 := by
  rfl

@[simp]
theorem vctMap_one (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctMap α β r 1 = r 1 := by
  rfl

@[simp]
theorem vctMap_two (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctMap α β r 2 = α (horizProj r) * (r 2 + β (horizProj r)) := by
  rfl

@[simp]
theorem horizProj_vctMap (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    horizProj (vctMap α β r) = horizProj r := by
  ext i
  fin_cases i <;> rfl

/-- Inverse generalized vertical coordinate transformation mapping projected coordinates
`rHat = (x̂, ŷ, ẑ)` back to physical coordinates `(x̂, ŷ, ẑ / α(x̂, ŷ) - β(x̂, ŷ))`. -/
@[expose] def vctInvMap (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![rHat 0, rHat 1, rHat 2 / α (horizProj rHat) - β (horizProj rHat)]

/-- Definitional unfolding of `vctInvMap`. -/
theorem vctInvMap_def (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    vctInvMap α β rHat =
      WithLp.toLp 2 ![rHat 0, rHat 1, rHat 2 / α (horizProj rHat) - β (horizProj rHat)] := by
  rfl

@[simp]
theorem vctInvMap_zero (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    vctInvMap α β rHat 0 = rHat 0 := by
  rfl

@[simp]
theorem vctInvMap_one (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    vctInvMap α β rHat 1 = rHat 1 := by
  rfl

@[simp]
theorem vctInvMap_two (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    vctInvMap α β rHat 2 = rHat 2 / α (horizProj rHat) - β (horizProj rHat) := by
  rfl

@[simp]
theorem horizProj_vctInvMap (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (rHat : EuclideanSpace ℝ (Fin 3)) :
    horizProj (vctInvMap α β rHat) = horizProj rHat := by
  ext i
  fin_cases i <;> rfl

/-- Pointwise left-inverse identity `vctInvMap α β (vctMap α β r) = r` whenever the vertical scale
factor `α (horizProj r)` is nonzero. -/
theorem vctInvMap_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hα : α (horizProj r) ≠ 0) :
    vctInvMap α β (vctMap α β r) = r := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · simp [mul_div_cancel_left₀ _ hα]

/-- Pointwise right-inverse identity `vctMap α β (vctInvMap α β rHat) = rHat` whenever the vertical
scale factor `α (horizProj rHat)` is nonzero. -/
theorem vctMap_vctInvMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ} {rHat : EuclideanSpace ℝ (Fin 3)}
    (hα : α (horizProj rHat) ≠ 0) :
    vctMap α β (vctInvMap α β rHat) = rHat := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · simp [sub_add_cancel, mul_div_cancel₀ _ hα]

/-- Global bijection on `EuclideanSpace ℝ (Fin 3)` induced by `vctMap α β` and `vctInvMap α β` when
`α` is everywhere nonzero on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def vctEquiv (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (hα : ∀ p, α p ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ EuclideanSpace ℝ (Fin 3) where
  toFun := vctMap α β
  invFun := vctInvMap α β
  left_inv r := vctInvMap_vctMap (hα (horizProj r))
  right_inv rHat := vctMap_vctInvMap (hα (horizProj rHat))

/-- Definitional unfolding of `vctEquiv`. -/
theorem vctEquiv_def (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (hα : ∀ p, α p ≠ 0) :
    vctEquiv α β hα =
      { toFun := vctMap α β
        invFun := vctInvMap α β
        left_inv := fun r ↦ vctInvMap_vctMap (hα (horizProj r))
        right_inv := fun rHat ↦ vctMap_vctInvMap (hα (horizProj rHat)) } := by
  rfl

@[simp]
theorem vctEquiv_apply (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (hα : ∀ p, α p ≠ 0)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctEquiv α β hα r = vctMap α β r := by
  rfl

@[simp]
theorem vctEquiv_symm_apply (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (hα : ∀ p, α p ≠ 0)
    (rHat : EuclideanSpace ℝ (Fin 3)) :
    (vctEquiv α β hα).symm rHat = vctInvMap α β rHat := by
  rfl

/-- Global injectivity of `vctMap α β` when `α` is nowhere zero. -/
theorem vctMap_injective {α β : EuclideanSpace ℝ (Fin 2) → ℝ} (hα : ∀ p, α p ≠ 0) :
    Function.Injective (vctMap α β) :=
  (vctEquiv α β hα).injective

/-- Continuity of `vctMap α β` when `α` and `β` are continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : Continuous α) (hβ : Continuous β) :
    Continuous (vctMap α β) := by
  have heq : vctMap α β =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
        fun r : EuclideanSpace ℝ (Fin 3) ↦ (vctMap α β r).ofLp := by
    rfl
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (coordCLM 0).continuous
  · exact (coordCLM 1).continuous
  · exact (hα.comp continuous_horizProj).mul
      ((coordCLM 2).continuous.add (hβ.comp continuous_horizProj))

/-- Continuity of `vctInvMap α β` when `α` and `β` are continuous and `α` is nowhere zero. -/
theorem continuous_vctInvMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα_cont : Continuous α) (hβ_cont : Continuous β) (hα : ∀ p, α p ≠ 0) :
    Continuous (vctInvMap α β) := by
  have heq : vctInvMap α β =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
        fun rHat : EuclideanSpace ℝ (Fin 3) ↦ (vctInvMap α β rHat).ofLp := by
    rfl
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (coordCLM 0).continuous
  · exact (coordCLM 1).continuous
  · exact ((coordCLM 2).continuous.div (hα_cont.comp continuous_horizProj)
      fun rHat ↦ hα (horizProj rHat)).sub (hβ_cont.comp continuous_horizProj)

/-- Global homeomorphism on `EuclideanSpace ℝ (Fin 3)` induced by `vctMap α β` for continuous `α`,
`β` with `α` nowhere vanishing. -/
@[expose] def vctHomeomorph (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hα_cont : Continuous α) (hβ_cont : Continuous β) (hα : ∀ p, α p ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toEquiv := vctEquiv α β hα
  continuous_toFun := by
    change Continuous (vctMap α β)
    exact continuous_vctMap hα_cont hβ_cont
  continuous_invFun := by
    change Continuous (vctInvMap α β)
    exact continuous_vctInvMap hα_cont hβ_cont hα

/-- Definitional unfolding of `vctHomeomorph`. -/
theorem vctHomeomorph_def (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hα_cont : Continuous α) (hβ_cont : Continuous β) (hα : ∀ p, α p ≠ 0) :
    (vctHomeomorph α β hα_cont hβ_cont hα).toEquiv = vctEquiv α β hα := by
  rfl

@[simp]
theorem vctHomeomorph_apply (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hα_cont : Continuous α) (hβ_cont : Continuous β) (hα : ∀ p, α p ≠ 0)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctHomeomorph α β hα_cont hβ_cont hα r = vctMap α β r := by
  rfl

@[simp]
theorem vctHomeomorph_symm_apply (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hα_cont : Continuous α) (hβ_cont : Continuous β) (hα : ∀ p, α p ≠ 0)
    (rHat : EuclideanSpace ℝ (Fin 3)) :
    (vctHomeomorph α β hα_cont hβ_cont hα).symm rHat = vctInvMap α β rHat := by
  rfl

/-- Preservation of $C^k$ smoothness under the forward generalized vertical coordinate
transformation `vctMap α β`. -/
theorem contDiff_vctMap {k : WithTop ℕ∞} {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : ContDiff ℝ k α) (hβ : ContDiff ℝ k β) :
    ContDiff ℝ k (vctMap α β) := by
  have heq : vctMap α β =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
        fun r : EuclideanSpace ℝ (Fin 3) ↦ (vctMap α β r).ofLp := by
    rfl
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i
  · exact (coordCLM 0).contDiff
  · exact (coordCLM 1).contDiff
  · exact (hα.comp contDiff_horizProj).mul
      ((coordCLM 2).contDiff.add (hβ.comp contDiff_horizProj))

/-- Preservation of $C^k$ smoothness under the inverse generalized vertical coordinate
transformation `vctInvMap α β` when `α` is nowhere zero. -/
theorem contDiff_vctInvMap {k : WithTop ℕ∞} {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα : ContDiff ℝ k α) (hβ : ContDiff ℝ k β) (hα_ne : ∀ p, α p ≠ 0) :
    ContDiff ℝ k (vctInvMap α β) := by
  have heq : vctInvMap α β =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm ∘
        fun rHat : EuclideanSpace ℝ (Fin 3) ↦ (vctInvMap α β rHat).ofLp := by
    rfl
  rw [heq]
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.2 fun i ↦ ?_)
  fin_cases i
  · exact (coordCLM 0).contDiff
  · exact (coordCLM 1).contDiff
  · exact ((coordCLM 2).contDiff.div (hα.comp contDiff_horizProj)
      fun rHat ↦ hα_ne (horizProj rHat)).sub (hβ.comp contDiff_horizProj)

/-! ### Covariant Jacobian matrix, inverse, Fréchet derivative, and volume transformation -/

/-- Covariant $3 \times 3$ Jacobian matrix $J_{I, K} = \partial \widehat{r}^K / \partial r^I$ of
`vctMap α β` at physical position `r = (x, y, z)`. -/
@[expose] def vctJacobianMatrix (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 =>
      TauCeti.coordinateDeriv [0] α (horizProj r) * (r 2 + β (horizProj r)) +
        α (horizProj r) * TauCeti.coordinateDeriv [0] β (horizProj r)
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 =>
      TauCeti.coordinateDeriv [1] α (horizProj r) * (r 2 + β (horizProj r)) +
        α (horizProj r) * TauCeti.coordinateDeriv [1] β (horizProj r)
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => α (horizProj r)

/-- Definitional unfolding of `vctJacobianMatrix`. -/
theorem vctJacobianMatrix_def (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctJacobianMatrix α β r =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 0
        | 0, 2 =>
          TauCeti.coordinateDeriv [0] α (horizProj r) * (r 2 + β (horizProj r)) +
            α (horizProj r) * TauCeti.coordinateDeriv [0] β (horizProj r)
        | 1, 0 => 0
        | 1, 1 => 1
        | 1, 2 =>
          TauCeti.coordinateDeriv [1] α (horizProj r) * (r 2 + β (horizProj r)) +
            α (horizProj r) * TauCeti.coordinateDeriv [1] β (horizProj r)
        | 2, 0 => 0
        | 2, 1 => 0
        | 2, 2 => α (horizProj r) := by
  rfl

@[simp]
theorem vctJacobianMatrix_zero_zero (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctJacobianMatrix α β r 0 0 = 1 := by
  rfl

@[simp]
theorem vctJacobianMatrix_zero_one (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctJacobianMatrix α β r 0 1 = 0 := by
  rfl

@[simp]
theorem vctJacobianMatrix_zero_two (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctJacobianMatrix α β r 0 2 =
      TauCeti.coordinateDeriv [0] α (horizProj r) * (r 2 + β (horizProj r)) +
        α (horizProj r) * TauCeti.coordinateDeriv [0] β (horizProj r) := by
  rfl

@[simp]
theorem vctJacobianMatrix_one_zero (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctJacobianMatrix α β r 1 0 = 0 := by
  rfl

@[simp]
theorem vctJacobianMatrix_one_one (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctJacobianMatrix α β r 1 1 = 1 := by
  rfl

@[simp]
theorem vctJacobianMatrix_one_two (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctJacobianMatrix α β r 1 2 =
      TauCeti.coordinateDeriv [1] α (horizProj r) * (r 2 + β (horizProj r)) +
        α (horizProj r) * TauCeti.coordinateDeriv [1] β (horizProj r) := by
  rfl

@[simp]
theorem vctJacobianMatrix_two_zero (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctJacobianMatrix α β r 2 0 = 0 := by
  rfl

@[simp]
theorem vctJacobianMatrix_two_one (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctJacobianMatrix α β r 2 1 = 0 := by
  rfl

@[simp]
theorem vctJacobianMatrix_two_two (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctJacobianMatrix α β r 2 2 = α (horizProj r) := by
  rfl

/-- Exact determinant of the covariant VCT Jacobian matrix: `det (vctJacobianMatrix α β r)` equals
the vertical scale factor `α (horizProj r)`. -/
@[simp]
theorem det_vctJacobianMatrix (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    (vctJacobianMatrix α β r).det = α (horizProj r) := by
  rw [Matrix.det_fin_three]
  simp

/-- Explicit $3 \times 3$ inverse matrix of `vctJacobianMatrix α β r`. -/
@[expose] def vctInvJacobianMatrix (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => -(vctJacobianMatrix α β r 0 2) / α (horizProj r)
    | 1, 0 => 0
    | 1, 1 => 1
    | 1, 2 => -(vctJacobianMatrix α β r 1 2) / α (horizProj r)
    | 2, 0 => 0
    | 2, 1 => 0
    | 2, 2 => 1 / α (horizProj r)

/-- Definitional unfolding of `vctInvJacobianMatrix`. -/
theorem vctInvJacobianMatrix_def (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctInvJacobianMatrix α β r =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => 0
        | 0, 2 => -(vctJacobianMatrix α β r 0 2) / α (horizProj r)
        | 1, 0 => 0
        | 1, 1 => 1
        | 1, 2 => -(vctJacobianMatrix α β r 1 2) / α (horizProj r)
        | 2, 0 => 0
        | 2, 1 => 0
        | 2, 2 => 1 / α (horizProj r) := by
  rfl

@[simp]
theorem vctInvJacobianMatrix_zero_zero (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctInvJacobianMatrix α β r 0 0 = 1 := by
  rfl

@[simp]
theorem vctInvJacobianMatrix_zero_one (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctInvJacobianMatrix α β r 0 1 = 0 := by
  rfl

@[simp]
theorem vctInvJacobianMatrix_zero_two (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctInvJacobianMatrix α β r 0 2 = -(vctJacobianMatrix α β r 0 2) / α (horizProj r) := by
  rfl

@[simp]
theorem vctInvJacobianMatrix_one_zero (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctInvJacobianMatrix α β r 1 0 = 0 := by
  rfl

@[simp]
theorem vctInvJacobianMatrix_one_one (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctInvJacobianMatrix α β r 1 1 = 1 := by
  rfl

@[simp]
theorem vctInvJacobianMatrix_one_two (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctInvJacobianMatrix α β r 1 2 = -(vctJacobianMatrix α β r 1 2) / α (horizProj r) := by
  rfl

@[simp]
theorem vctInvJacobianMatrix_two_zero (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctInvJacobianMatrix α β r 2 0 = 0 := by
  rfl

@[simp]
theorem vctInvJacobianMatrix_two_one (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctInvJacobianMatrix α β r 2 1 = 0 := by
  rfl

@[simp]
theorem vctInvJacobianMatrix_two_two (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    vctInvJacobianMatrix α β r 2 2 = 1 / α (horizProj r) := by
  rfl

/-- Right-inverse identity `vctJacobianMatrix α β r * vctInvJacobianMatrix α β r = 1` when
`α (horizProj r) ≠ 0`. -/
theorem vctJacobianMatrix_mul_inv {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hα : α (horizProj r) ≠ 0) :
    vctJacobianMatrix α β r * vctInvJacobianMatrix α β r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · simp
  · simp
  · simp only [Fin.zero_eta, Fin.isValue, vctJacobianMatrix_zero_zero, Fin.reduceFinMk,
      vctInvJacobianMatrix_zero_two, vctJacobianMatrix_zero_two, neg_add_rev, one_mul,
      vctJacobianMatrix_zero_one, vctInvJacobianMatrix_one_two, vctJacobianMatrix_one_two,
      zero_mul, add_zero, vctInvJacobianMatrix_two_two, one_div, ne_eq, Fin.reduceEq,
      not_false_eq_true, Matrix.one_apply_ne]
    field_simp
    ring
  · simp
  · simp
  · simp only [Fin.mk_one, Fin.isValue, vctJacobianMatrix_one_zero, Fin.reduceFinMk,
      vctInvJacobianMatrix_zero_two, vctJacobianMatrix_zero_two, neg_add_rev, zero_mul,
      vctJacobianMatrix_one_one, vctInvJacobianMatrix_one_two, vctJacobianMatrix_one_two,
      one_mul, zero_add, vctInvJacobianMatrix_two_two, one_div, ne_eq, Fin.reduceEq,
      not_false_eq_true, Matrix.one_apply_ne]
    field_simp
    ring
  · simp
  · simp
  · simp [hα]

/-- Left-inverse identity `vctInvJacobianMatrix α β r * vctJacobianMatrix α β r = 1` when
`α (horizProj r) ≠ 0`. -/
theorem inv_mul_vctJacobianMatrix {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hα : α (horizProj r) ≠ 0) :
    vctInvJacobianMatrix α β r * vctJacobianMatrix α β r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [hα]

/-- Continuous linear map representing the Fréchet derivative of `vctMap α β` at `r`, given by the
transpose of `vctJacobianMatrix α β r` acting on `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def vctFDerivCLM (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Matrix.toEuclideanLin (vctJacobianMatrix α β r).transpose).toContinuousLinearMap

/-- Definitional unfolding of `vctFDerivCLM`. -/
theorem vctFDerivCLM_def (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    vctFDerivCLM α β r =
      (Matrix.toEuclideanLin (vctJacobianMatrix α β r).transpose).toContinuousLinearMap := by
  rfl

@[simp]
theorem vctFDerivCLM_apply (α β : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    vctFDerivCLM α β r v = matMulEuclid (vctJacobianMatrix α β r).transpose v := by
  rfl

private theorem fderiv_comp_horizProj_apply (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r v : EuclideanSpace ℝ (Fin 3)) :
    ((fderiv ℝ g (horizProj r)).comp horizProjCLM) v =
      v 0 * TauCeti.coordinateDeriv [0] g (horizProj r) +
        v 1 * TauCeti.coordinateDeriv [1] g (horizProj r) := by
  rw [ContinuousLinearMap.comp_apply,
    (fderiv ℝ g (horizProj r)).apply_eq_sum_single (horizProjCLM v), Fin.sum_univ_two]
  simp [coe_horizProjCLM, TauCeti.coordinateDeriv_cons]

private theorem hasFDerivAt_comp_horizProj {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g (horizProj r)) :
    HasFDerivAt (fun q ↦ g (horizProj q)) ((fderiv ℝ g (horizProj r)).comp horizProjCLM) r :=
  hg.hasFDerivAt.comp r horizProjCLM.hasFDerivAt

/-- Fréchet derivative of `vctMap α β` at `r` when `α` and `β` are differentiable at
`horizProj r`. -/
theorem hasFDerivAt_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hα : DifferentiableAt ℝ α (horizProj r)) (hβ : DifferentiableAt ℝ β (horizProj r)) :
    HasFDerivAt (vctMap α β) (vctFDerivCLM α β r) r := by
  let e := PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ
  have hpi : HasFDerivAt (fun (q : EuclideanSpace ℝ (Fin 3)) (K : Fin 3) ↦ vctMap α β q K)
      (ContinuousLinearMap.pi fun K ↦ (coordCLM K).comp (vctFDerivCLM α β r)) r := by
    refine hasFDerivAt_pi.2 fun K ↦ ?_
    fin_cases K
    · exact ((coordCLM 0).hasFDerivAt (x := r)).congr_fderiv (by
        ext v
        simp [Fin.sum_univ_three])
    · exact ((coordCLM 1).hasFDerivAt (x := r)).congr_fderiv (by
        ext v
        simp [Fin.sum_univ_three])
    · have h2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦
          α (horizProj q) * (q 2 + β (horizProj q))) _ r :=
        (hasFDerivAt_comp_horizProj hα).fun_mul
          (((coordCLM 2).hasFDerivAt (x := r)).fun_add (hasFDerivAt_comp_horizProj hβ))
      exact h2.congr_fderiv (by
        ext v
        simp only [ContinuousLinearMap.comp_apply, vctFDerivCLM_apply, matMulEuclid_apply,
          Matrix.transpose_apply, Fin.sum_univ_three, add_apply, smul_apply,
          smul_eq_mul, coordCLM_apply]
        rw [← ContinuousLinearMap.comp_apply, fderiv_comp_horizProj_apply,
          ← ContinuousLinearMap.comp_apply, fderiv_comp_horizProj_apply]
        dsimp [vctJacobianMatrix]
        ring)
  have hsymm := e.symm.hasFDerivAt (x := fun K : Fin 3 ↦ vctMap α β r K)
  have hcomp : HasFDerivAt (vctMap α β)
      (e.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun K ↦ (coordCLM K).comp (vctFDerivCLM α β r))) r :=
    hsymm.comp r hpi
  exact hcomp.congr_fderiv (by
    ext v K
    simp [e])

/-- Differentiability of `vctMap α β` at `r` when `α` and `β` are differentiable at
`horizProj r`. -/
theorem differentiableAt_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hα : DifferentiableAt ℝ α (horizProj r)) (hβ : DifferentiableAt ℝ β (horizProj r)) :
    DifferentiableAt ℝ (vctMap α β) r :=
  (hasFDerivAt_vctMap hα hβ).differentiableAt

/-- Coordinate evaluation of the Fréchet derivative of `vctMap α β` at `r`: the `K`-th coordinate of
`fderiv ℝ (vctMap α β) r v` equals `∑ I : Fin 3, vctJacobianMatrix α β r I K * v I`. -/
theorem fderiv_vctMap_apply {α β : EuclideanSpace ℝ (Fin 2) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hα : DifferentiableAt ℝ α (horizProj r)) (hβ : DifferentiableAt ℝ β (horizProj r))
    (v : EuclideanSpace ℝ (Fin 3)) (K : Fin 3) :
    (fderiv ℝ (vctMap α β) r v) K = ∑ I : Fin 3, vctJacobianMatrix α β r I K * v I := by
  rw [(hasFDerivAt_vctMap hα hβ).fderiv]
  simp

/-- Each entry `(I, K)` of `vctJacobianMatrix α β r` equals the partial coordinate derivative
`∂_I (r̂^K)` at `r`. -/
theorem coordinateDeriv_vctMap_coord {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hα : DifferentiableAt ℝ α (horizProj r))
    (hβ : DifferentiableAt ℝ β (horizProj r)) (I K : Fin 3) :
    TauCeti.coordinateDeriv [I] (fun q ↦ vctMap α β q K) r = vctJacobianMatrix α β r I K := by
  have hcoord : HasFDerivAt (coordCLM K ∘ vctMap α β)
      ((coordCLM K).comp (vctFDerivCLM α β r)) r :=
    (coordCLM K).hasFDerivAt.comp r (hasFDerivAt_vctMap hα hβ)
  have hcd : (fun q ↦ vctMap α β q K) = coordCLM K ∘ vctMap α β := by rfl
  rw [hcd, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hcoord.fderiv]
  simp [PiLp.single_apply]

/-- Determinant of the continuous linear map `vctFDerivCLM α β r` equals `α (horizProj r)`. -/
@[simp]
theorem det_vctFDerivCLM (α β : EuclideanSpace ℝ (Fin 2) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    (vctFDerivCLM α β r).det = α (horizProj r) := by
  change LinearMap.det (Matrix.toEuclideanLin (vctJacobianMatrix α β r).transpose) = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin, Matrix.det_transpose,
    det_vctJacobianMatrix]

/-- Determinant of `fderiv ℝ (vctMap α β) r` equals `α (horizProj r)` when `α` and `β` are
differentiable at `horizProj r`. -/
theorem det_fderiv_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ} {r : EuclideanSpace ℝ (Fin 3)}
    (hα : DifferentiableAt ℝ α (horizProj r)) (hβ : DifferentiableAt ℝ β (horizProj r)) :
    (fderiv ℝ (vctMap α β) r).det = α (horizProj r) := by
  rw [(hasFDerivAt_vctMap hα hβ).fderiv, det_vctFDerivCLM]

/-- Exact Lebesgue volume transformation under `vctMap α β`: for differentiable `α`, `β` with
`0 < α p` everywhere and any measurable set `s` in physical space, the Lebesgue volume of the
projected image `vctMap α β '' s` equals `∫⁻ r in s, ENNReal.ofReal (α (horizProj r))`. -/
theorem volume_image_vctMap {α β : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hα_diff : Differentiable ℝ α) (hβ_diff : Differentiable ℝ β) (hα_pos : ∀ p, 0 < α p)
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : MeasurableSet s) :
    MeasureTheory.volume (vctMap α β '' s) =
      ∫⁻ r in s, ENNReal.ofReal (α (horizProj r)) ∂MeasureTheory.volume := by
  have hinj : Set.InjOn (vctMap α β) s :=
    (vctMap_injective fun p ↦ (hα_pos p).ne').injOn
  have hf' : ∀ r ∈ s, HasFDerivWithinAt (vctMap α β) (vctFDerivCLM α β r) s r := fun r _ ↦
    (hasFDerivAt_vctMap (hα_diff (horizProj r)) (hβ_diff (horizProj r))).hasFDerivWithinAt
  rw [← MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image MeasureTheory.volume hs hf' hinj]
  refine MeasureTheory.setLIntegral_congr_fun hs fun r _ ↦ ?_
  rw [det_vctFDerivCLM, abs_of_pos (hα_pos (horizProj r))]

/-- Linear scaling of finite real Lebesgue volume under `vctMap` with constant positive vertical
scale factor `c`. -/
theorem volume_real_image_vctMap_const {c : ℝ} {β : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc : 0 < c) (hβ_diff : Differentiable ℝ β)
    {s : Set (EuclideanSpace ℝ (Fin 3))} (hs : MeasurableSet s) :
    MeasureTheory.volume.real (vctMap (fun _ ↦ c) β '' s) = c * MeasureTheory.volume.real s := by
  simp only [MeasureTheory.measureReal_def]
  rw [volume_image_vctMap (differentiable_const c) hβ_diff (fun _ ↦ hc) hs,
    MeasureTheory.setLIntegral_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]

end Papers.arxiv_2607_28872
