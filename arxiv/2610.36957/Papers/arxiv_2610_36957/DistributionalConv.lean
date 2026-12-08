module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.TemperedPointSupport
public import Papers.arxiv_2610_36957.DeltaConvolution

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import PaperLib.Analysis.Distribution.TemperedSupport
import PaperLib.Analysis.SequenceSpace.FrechetShift
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Distributional Derivatives, Hilbert Basis Convergence, and Product Subalgebra `S₁`

Multi-index differentiation on Hilbert-valued Schwartz functions and tempered distributions,
convergence of partial Hilbert-basis expansions in `𝓢(EuclideanSpace ℝ (Fin n), H)` with
orthogonal-complement point-support collapse, and the product subalgebra `S₁` together with the
Section 3 Step 1 product identities from `Fourier_Char.tex`
(`arXiv:2610.36957v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36957.schwartzMultiDeriv`, `Papers.arxiv_2610_36957.distMultiDeriv`:
  multi-index partial differentiation `D^α` on `S_H` and `S_H'`.
* `Papers.arxiv_2610_36957.tendsto_sum_tensorVec_innerProj`,
  `Papers.arxiv_2610_36957.apply_eq_apply_proj_of_isOrthoTo`,
  `Papers.arxiv_2610_36957.exists_eq_sum_distMultiDeriv_deltaCoord_of_dsupport_subset`,
  `Papers.arxiv_2610_36957.linearIndependent_distMultiDeriv_deltaCoord`,
  `Papers.arxiv_2610_36957.dsupport_sum_distMultiDeriv_deltaCoord`:
  orthonormal-basis convergence in `S_H` and point-support structure in `S_H'`.
* `Papers.arxiv_2610_36957.InProdSubalgebra`, `Papers.arxiv_2610_36957.prodSubalgebraElem`,
  `Papers.arxiv_2610_36957.distProdTripleOp`, `Papers.arxiv_2610_36957.distProdTripleOpEk`,
  `Papers.arxiv_2610_36957.eq_T_ONB_1`, `Papers.arxiv_2610_36957.eq_T_ONB_2`:
  product subalgebra `S₁` and Section 3 Step 1 associativity identities.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1):
  Section 1 (`L167-172`), Section 2 (`L322-323`), and Section 3 (`L538-565`, `L704-706`).

## Formalization Notes

None in this module.
-/

public section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped BigOperators ContDiff Convolution FourierTransform RealInnerProductSpace SchwartzMap
  Topology

namespace Papers.arxiv_2610_36957

/-! ### Multi-Index Derivatives and Multilinearity -/

section MultiIndexAndMultilinearity

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Multi-index partial derivative `D^α` on `𝓢(EuclideanSpace ℝ (Fin n), H)`. -/
noncomputable def schwartzMultiDeriv (α : Fin n → ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  SchwartzMap.multiIndexDeriv α

/-- Definitional unfolding of `schwartzMultiDeriv`. -/
theorem schwartzMultiDeriv_def (α : Fin n → ℕ) :
    schwartzMultiDeriv (n := n) (H := H) α = SchwartzMap.multiIndexDeriv α := by rfl

/-- Evaluation of `schwartzMultiDeriv` on a Schwartz function. -/
@[simp]
theorem schwartzMultiDeriv_apply (α : Fin n → ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    schwartzMultiDeriv α φ = SchwartzMap.multiIndexDeriv α φ := by rfl

/-- Zeroth multi-index derivative on `S_H` is the identity. -/
theorem schwartzMultiDeriv_zero :
    schwartzMultiDeriv (n := n) (H := H) 0 = ContinuousLinearMap.id ℂ _ := by
  rw [schwartzMultiDeriv_def, SchwartzMap.multiIndexDeriv_zero]

/-- Multi-index derivatives on `S_H` compose additively. -/
theorem schwartzMultiDeriv_add (α β : Fin n → ℕ) :
    schwartzMultiDeriv (n := n) (H := H) (α + β) =
      (schwartzMultiDeriv α).comp (schwartzMultiDeriv β) := by
  rw [schwartzMultiDeriv_def, schwartzMultiDeriv_def, schwartzMultiDeriv_def,
    SchwartzMap.multiIndexDeriv_add]

/-- Multi-index differentiation does not enlarge topological support. -/
theorem tsupport_schwartzMultiDeriv_subset (α : Fin n → ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    tsupport (schwartzMultiDeriv α φ : EuclideanSpace ℝ (Fin n) → H) ⊆ tsupport φ := by
  rw [schwartzMultiDeriv_apply]
  exact SchwartzMap.tsupport_multiIndexDeriv_subset α φ

private theorem multiIndexDeriv_postcompCLM_real {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : F →L[ℝ] G) (α : Fin n → ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), F)) :
    SchwartzMap.multiIndexDeriv α (φ.postcompCLM (𝕜 := ℝ) L) =
      (SchwartzMap.multiIndexDeriv α φ).postcompCLM (𝕜 := ℝ) L := by
  classical
  have hstep : ∀ (j : Fin n) (k : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), F)),
      SchwartzMap.multiIndexDeriv (Pi.single j k) (g.postcompCLM (𝕜 := ℝ) L) =
        (SchwartzMap.multiIndexDeriv (Pi.single j k) g).postcompCLM (𝕜 := ℝ) L := by
    intro j k g
    rw [SchwartzMap.multiIndexDeriv_single_apply, SchwartzMap.multiIndexDeriv_single_apply]
    induction k generalizing g with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        TauCeti.lineDerivOp_postcompCLM]
  suffices h : ∀ s : Finset (Fin n),
      SchwartzMap.multiIndexDeriv (∑ j ∈ s, Pi.single j (α j)) (φ.postcompCLM (𝕜 := ℝ) L) =
        (SchwartzMap.multiIndexDeriv (∑ j ∈ s, Pi.single j (α j)) φ).postcompCLM (𝕜 := ℝ) L by
    have hα : (∑ j : Fin n, Pi.single j (α j)) = α := by ext j; simp
    simpa [hα] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, SchwartzMap.multiIndexDeriv_add, SchwartzMap.multiIndexDeriv_add,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ih, hstep]

private theorem lineDerivOp_reflectCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (v : E) (φ : 𝓢(E, F)) :
    ∂_{v} (reflectCLM E F φ) = -reflectCLM E F (∂_{v} φ) := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, neg_apply, reflectCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hcomp : ((reflectCLM E F φ : 𝓢(E, F)) : E → F) = fun y : E ↦ φ (-y) := rfl
  have hf : HasFDerivAt (fun y : E ↦ φ (-y))
      ((fderiv ℝ (φ : E → F) (-x)).comp (-ContinuousLinearMap.id ℝ E)) x :=
    (((φ.smooth ⊤).contDiffAt.differentiableAt (by decide)).hasFDerivAt).comp x
      (hasFDerivAt_id x).neg
  rw [hcomp, hf.fderiv]; simp

/-- Multi-index derivative of a reflected Schwartz function introduces `(-1)^{|α|}`. -/
theorem schwartzMultiDeriv_reflectCLM (α : Fin n → ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    schwartzMultiDeriv α (reflectCLM _ H φ) =
      (-1 : ℂ) ^ (∑ j : Fin n, α j) • reflectCLM _ H (schwartzMultiDeriv α φ) := by
  classical
  rw [schwartzMultiDeriv_apply, schwartzMultiDeriv_apply]
  have hstep : ∀ (j : Fin n) (k : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), H)),
      SchwartzMap.multiIndexDeriv (Pi.single j k) (reflectCLM _ H g) =
        (-1 : ℂ) ^ k • reflectCLM _ H (SchwartzMap.multiIndexDeriv (Pi.single j k) g) := by
    intro j k g
    rw [SchwartzMap.multiIndexDeriv_single_apply, SchwartzMap.multiIndexDeriv_single_apply]
    induction k generalizing g with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      change (LineDeriv.lineDerivOpCLM ℂ _ (EuclideanSpace.single j (1 : ℝ)))
          ((-1 : ℂ) ^ k • reflectCLM _ H
            ((LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))^[k] g)) = _
      rw [map_smul, LineDeriv.lineDerivOpCLM_apply, lineDerivOp_reflectCLM, smul_neg, pow_succ',
        neg_one_mul, neg_smul]
  suffices h : ∀ s : Finset (Fin n),
      SchwartzMap.multiIndexDeriv (∑ j ∈ s, Pi.single j (α j)) (reflectCLM _ H φ) =
        (-1 : ℂ) ^ (∑ j ∈ s, α j) •
          reflectCLM _ H (SchwartzMap.multiIndexDeriv (∑ j ∈ s, Pi.single j (α j)) φ) by
    have hα : (∑ j : Fin n, Pi.single j (α j)) = α := by ext j; simp
    simpa [hα] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, SchwartzMap.multiIndexDeriv_add,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ih, map_smul, hstep,
      smul_smul, ← pow_add, add_comm _ (α j)]

/-- Multi-index differentiation commutes with `tensorVec`. -/
theorem schwartzMultiDeriv_tensorVec (α : Fin n → ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (v : H) :
    schwartzMultiDeriv α (tensorVec φ v) = tensorVec (SchwartzMap.multiIndexDeriv α φ) v := by
  have heq : tensorVec φ v =
      φ.postcompCLM (𝕜 := ℝ) ((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ) := by
    ext x; rfl
  rw [schwartzMultiDeriv_apply, heq, multiIndexDeriv_postcompCLM_real]; ext x; rfl

/-- Multi-index differentiation commutes with `innerProj`. -/
theorem schwartzMultiDeriv_innerProj (α : Fin n → ℕ) (u : H)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    SchwartzMap.multiIndexDeriv α (innerProj u φ) = innerProj u (schwartzMultiDeriv α φ) := by
  have heq : innerProj u φ = φ.postcompCLM (𝕜 := ℝ) ((innerSL ℂ u).restrictScalars ℝ) := by
    ext x; rfl
  rw [heq, multiIndexDeriv_postcompCLM_real]; ext x; rfl

/-- Distributional multi-index derivative `D^α` on `SchwartzDual n H`. -/
noncomputable def distMultiDeriv (α : Fin n → ℕ) : SchwartzDual n H →L[ℂ] SchwartzDual n H :=
  ((-1 : ℂ) ^ (∑ j : Fin n, α j)) • ContinuousLinearMap.precomp ℂ (schwartzMultiDeriv α)

/-- Definitional unfolding of `distMultiDeriv`. -/
theorem distMultiDeriv_def (α : Fin n → ℕ) :
    distMultiDeriv (n := n) (H := H) α =
      ((-1 : ℂ) ^ (∑ j : Fin n, α j)) • ContinuousLinearMap.precomp ℂ (schwartzMultiDeriv α) := by
  rfl

/-- Evaluation of `distMultiDeriv α Λ` on a test function `φ`. -/
@[simp]
theorem distMultiDeriv_apply (α : Fin n → ℕ) (Λ : SchwartzDual n H)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distMultiDeriv α Λ φ =
      (-1 : ℂ) ^ (∑ j : Fin n, α j) * Λ (SchwartzMap.multiIndexDeriv α φ) := by rfl

/-- Zeroth distributional derivative is the identity. -/
@[simp]
theorem distMultiDeriv_zero (Λ : SchwartzDual n H) : distMultiDeriv 0 Λ = Λ := by ext φ; simp

/-- Distributional multi-index derivatives compose additively. -/
theorem distMultiDeriv_add (α β : Fin n → ℕ) (Λ : SchwartzDual n H) :
    distMultiDeriv (α + β) Λ = distMultiDeriv α (distMultiDeriv β Λ) := by
  ext φ
  have hcomm : α + β = β + α := add_comm α β
  rw [hcomm]
  simp only [distMultiDeriv_apply, Pi.add_apply, Finset.sum_add_distrib, pow_add,
    SchwartzMap.multiIndexDeriv_add, ContinuousLinearMap.comp_apply]
  ring

/-- Evaluation of `distMultiDeriv α (deltaCoord e y k)`. -/
theorem distMultiDeriv_deltaCoord (e : HilbertBasis ℕ ℂ H) (α : Fin n → ℕ)
    (y : EuclideanSpace ℝ (Fin n)) (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distMultiDeriv α (deltaCoord e y k) φ =
      (-1 : ℂ) ^ (∑ j : Fin n, α j) * inner ℂ (e k) (schwartzMultiDeriv α φ y) := by rfl

/-- Multi-index differentiation preserves orthogonality `IsOrthoTo Λ v`. -/
theorem distMultiDeriv_isOrthoTo {Λ : SchwartzDual n H} {v : H} (α : Fin n → ℕ)
    (hΛ : IsOrthoTo Λ v) : IsOrthoTo (distMultiDeriv α Λ) v := fun φ ↦ by
  rw [distMultiDeriv_apply, ← schwartzMultiDeriv_apply, schwartzMultiDeriv_tensorVec,
    hΛ (SchwartzMap.multiIndexDeriv α φ), mul_zero]

/-- `embedSchwartz` maps `0` to `0`. -/
@[simp]
theorem embedSchwartz_zero : embedSchwartz (0 : 𝓢(EuclideanSpace ℝ (Fin n), H)) = 0 := by
  ext φ; simp

/-- `embedSchwartz` is additive. -/
theorem embedSchwartz_add (f₁ f₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    embedSchwartz (f₁ + f₂) = embedSchwartz f₁ + embedSchwartz f₂ := by
  ext φ
  have h₁ := (SchwartzMap.pairing (bilinInnerRev H) φ f₁).integrable (μ := volume)
  have h₂ := (SchwartzMap.pairing (bilinInnerRev H) φ f₂).integrable (μ := volume)
  simp only [embedSchwartz_apply, add_apply, inner_add_left]
  exact integral_add h₁ h₂

/-- `embedSchwartz` is conjugate-linear under `ℂ`-scalar multiplication. -/
theorem embedSchwartz_smul (c : ℂ) (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    embedSchwartz (c • f) = starRingEnd ℂ c • embedSchwartz f := by
  ext φ
  simp only [embedSchwartz_apply, smul_apply, inner_smul_left, smul_eq_mul, integral_const_mul]

private theorem hilbertConv_add_right (f g₁ g₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    hilbertConv f (g₁ + g₂) = hilbertConv f g₁ + hilbertConv f g₂ := by
  have hf : 𝓕 (g₁ + g₂) = 𝓕 g₁ + 𝓕 g₂ :=
    (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), H)).map_add g₁ g₂
  rw [hilbertConv_def, hilbertConv_def, hilbertConv_def, hf]
  have hp : hilbertProd (𝓕 f) (𝓕 g₁ + 𝓕 g₂) =
      hilbertProd (𝓕 f) (𝓕 g₁) + hilbertProd (𝓕 f) (𝓕 g₂) := by
    ext ξ; simp [inner_add_left]
  rw [hp]
  exact (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).map_add _ _

private theorem hilbertConv_smul_right (c : ℂ) (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    hilbertConv f (c • g) = starRingEnd ℂ c • hilbertConv f g := by
  have hf : 𝓕 (c • g) = c • 𝓕 g :=
    (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), H)).map_smul c g
  rw [hilbertConv_def, hilbertConv_def, hf]
  have hp : hilbertProd (𝓕 f) (c • 𝓕 g) = starRingEnd ℂ c • hilbertProd (𝓕 f) (𝓕 g) := by
    ext ξ; simp [inner_smul_left]
  rw [hp]
  exact (FourierTransform.fourierInvCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)).map_smul _ _

/-- Additivity of `distTripleConv` in the left distribution argument. -/
theorem distTripleConv_add_left (Λ₁ Λ₂ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (Λ₁ + Λ₂) g h = distTripleConv Λ₁ g h + distTripleConv Λ₂ g h := by ext φ; simp

/-- `ℂ`-linearity of `distTripleConv` in the left distribution argument. -/
theorem distTripleConv_smul_left (c : ℂ) (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (c • Λ) g h = c • distTripleConv Λ g h := by ext φ; simp

/-- Additivity of `distTripleConv` in the middle Schwartz argument. -/
theorem distTripleConv_add_middle (Λ : SchwartzDual n H)
    (g₁ g₂ h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv Λ (g₁ + g₂) h = distTripleConv Λ g₁ h + distTripleConv Λ g₂ h := by
  ext φ; rw [distTripleConv_apply, map_add, ← scalarVecConvRightCLM_apply, map_add, map_add]; rfl

/-- `ℂ`-linearity of `distTripleConv` in the middle Schwartz argument. -/
theorem distTripleConv_smul_middle (c : ℂ) (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv Λ (c • g) h = c • distTripleConv Λ g h := by
  ext φ; rw [distTripleConv_apply, map_smul, ← scalarVecConvRightCLM_apply, map_smul, map_smul]; rfl

/-- Additivity of `distTripleConv` in the right Schwartz argument. -/
theorem distTripleConv_add_right (Λ : SchwartzDual n H)
    (g h₁ h₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv Λ g (h₁ + h₂) = distTripleConv Λ g h₁ + distTripleConv Λ g h₂ := by
  ext φ
  rw [distTripleConv_apply, map_add, hilbertConv_add_right, ← scalarVecConvLeftCLM_apply, map_add,
    map_add]; rfl

/-- Conjugate-linearity of `distTripleConv` in the right Schwartz argument. -/
theorem distTripleConv_smul_right (c : ℂ) (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv Λ g (c • h) = starRingEnd ℂ c • distTripleConv Λ g h := by
  ext φ
  rw [distTripleConv_apply, map_smul, hilbertConv_smul_right, ← scalarVecConvLeftCLM_apply,
    map_smul, map_smul]; rfl

/-- Additivity of `distTripleProd` in the left distribution argument. -/
theorem distTripleProd_add_left (Λ₁ Λ₂ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleProd (Λ₁ + Λ₂) g h = distTripleProd Λ₁ g h + distTripleProd Λ₂ g h := by ext φ; simp

/-- `ℂ`-linearity of `distTripleProd` in the left distribution argument. -/
theorem distTripleProd_smul_left (c : ℂ) (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleProd (c • Λ) g h = c • distTripleProd Λ g h := by ext φ; simp

/-- Additivity of `distTripleProd` in the middle Schwartz argument. -/
theorem distTripleProd_add_middle (Λ : SchwartzDual n H)
    (g₁ g₂ h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleProd Λ (g₁ + g₂) h = distTripleProd Λ g₁ h + distTripleProd Λ g₂ h := by
  ext φ
  have hsm : scalarVecMul (hilbertProd φ (reflectCLM (EuclideanSpace ℝ (Fin n)) H h))
      (reflectCLM (EuclideanSpace ℝ (Fin n)) H (g₁ + g₂)) =
      scalarVecMul (hilbertProd φ (reflectCLM _ H h)) (reflectCLM _ H g₁) +
        scalarVecMul (hilbertProd φ (reflectCLM _ H h)) (reflectCLM _ H g₂) := by
    ext x; simp [smul_add]
  rw [distTripleProd_apply, hsm, map_add]; simp [distTripleProd_apply]

/-- `ℂ`-linearity of `distTripleProd` in the middle Schwartz argument. -/
theorem distTripleProd_smul_middle (c : ℂ) (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleProd Λ (c • g) h = c • distTripleProd Λ g h := by
  ext φ
  have hsm : scalarVecMul (hilbertProd φ (reflectCLM (EuclideanSpace ℝ (Fin n)) H h))
      (reflectCLM (EuclideanSpace ℝ (Fin n)) H (c • g)) =
      c • scalarVecMul (hilbertProd φ (reflectCLM _ H h)) (reflectCLM _ H g) := by
    ext x; simp [smul_smul, mul_comm]
  rw [distTripleProd_apply, hsm, map_smul]; simp [distTripleProd_apply]

/-- Additivity of `distTripleProd` in the right Schwartz argument. -/
theorem distTripleProd_add_right (Λ : SchwartzDual n H)
    (g h₁ h₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleProd Λ g (h₁ + h₂) = distTripleProd Λ g h₁ + distTripleProd Λ g h₂ := by
  ext φ
  have hp : hilbertProd φ (reflectCLM (EuclideanSpace ℝ (Fin n)) H (h₁ + h₂)) =
      hilbertProd φ (reflectCLM _ H h₁) + hilbertProd φ (reflectCLM _ H h₂) := by
    ext x; simp [inner_add_left]
  rw [distTripleProd_apply, hp, ← scalarVecMulLeftCLM_apply, map_add, map_add]
  simp [distTripleProd_apply]

/-- Conjugate-linearity of `distTripleProd` in the right Schwartz argument. -/
theorem distTripleProd_smul_right (c : ℂ) (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleProd Λ g (c • h) = starRingEnd ℂ c • distTripleProd Λ g h := by
  ext φ
  have hp : hilbertProd φ (reflectCLM (EuclideanSpace ℝ (Fin n)) H (c • h)) =
      starRingEnd ℂ c • hilbertProd φ (reflectCLM _ H h) := by
    ext x; simp [inner_smul_left]
  rw [distTripleProd_apply, hp, ← scalarVecMulLeftCLM_apply, map_smul, map_smul]
  simp [distTripleProd_apply]

private theorem fourier_inj_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f g : 𝓢(EuclideanSpace ℝ (Fin n), F)} (h : 𝓕 f = 𝓕 g) : f = g := by
  simpa only [FourierTransform.fourierInv_fourier_eq] using congrArg 𝓕⁻ h

/-- Multi-index derivative of `hilbertConv f g` differentiates the left argument. -/
theorem schwartzMultiDeriv_hilbertConv_left (α : Fin n → ℕ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    SchwartzMap.multiIndexDeriv α (hilbertConv f g) = hilbertConv (schwartzMultiDeriv α f) g := by
  apply fourier_inj_local; ext ξ
  rw [SchwartzMap.fourier_multiIndexDeriv_apply, fourier_hilbertConv, fourier_hilbertConv,
    hilbertProd_apply, hilbertProd_apply, schwartzMultiDeriv_apply,
    SchwartzMap.fourier_multiIndexDeriv_apply, inner_smul_right, smul_eq_mul]

/-- Multi-index derivative of `hilbertConv f g` differentiates the right argument. -/
theorem schwartzMultiDeriv_hilbertConv_right (α : Fin n → ℕ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    SchwartzMap.multiIndexDeriv α (hilbertConv f g) = hilbertConv f (schwartzMultiDeriv α g) := by
  apply fourier_inj_local; ext ξ
  rw [SchwartzMap.fourier_multiIndexDeriv_apply, fourier_hilbertConv, fourier_hilbertConv,
    hilbertProd_apply, hilbertProd_apply, schwartzMultiDeriv_apply,
    SchwartzMap.fourier_multiIndexDeriv_apply, inner_smul_left, smul_eq_mul]
  congr 1; rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_pow]; congr 1
  simp only [PiLp.neg_apply, Complex.ofReal_neg, map_mul, map_neg, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_ofNat]
  ring

section ConvDerivatives

variable [CompleteSpace H]

/-- Multi-index derivative of `scalarVecConv f g` differentiates the left scalar argument. -/
theorem schwartzMultiDeriv_scalarVecConv_left (α : Fin n → ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    schwartzMultiDeriv α (scalarVecConv f g) =
      scalarVecConv (SchwartzMap.multiIndexDeriv α f) g := by
  apply fourier_inj_local; ext ξ
  rw [schwartzMultiDeriv_apply, SchwartzMap.fourier_multiIndexDeriv_apply, fourier_scalarVecConv,
    fourier_scalarVecConv, scalarVecMul_apply, scalarVecMul_apply,
    SchwartzMap.fourier_multiIndexDeriv_apply, smul_eq_mul, smul_smul]

/-- Multi-index derivative of `scalarVecConv f g` differentiates the right vector argument. -/
theorem schwartzMultiDeriv_scalarVecConv_right (α : Fin n → ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    schwartzMultiDeriv α (scalarVecConv f g) =
      scalarVecConv f (schwartzMultiDeriv α g) := by
  apply fourier_inj_local; ext ξ
  rw [schwartzMultiDeriv_apply, SchwartzMap.fourier_multiIndexDeriv_apply, fourier_scalarVecConv,
    fourier_scalarVecConv, scalarVecMul_apply, scalarVecMul_apply, schwartzMultiDeriv_apply,
    SchwartzMap.fourier_multiIndexDeriv_apply, smul_comm]

/-- Distributional derivative of `distTripleConv Λ g h` differentiates `Λ`. -/
theorem distMultiDeriv_distTripleConv_eq (α : Fin n → ℕ) (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distMultiDeriv α (distTripleConv Λ g h) = distTripleConv (distMultiDeriv α Λ) g h := by
  ext φ
  rw [distMultiDeriv_apply, distTripleConv_apply, distTripleConv_apply, distMultiDeriv_apply,
    ← schwartzMultiDeriv_apply, ← schwartzMultiDeriv_hilbertConv_left,
    ← schwartzMultiDeriv_scalarVecConv_left, schwartzMultiDeriv_apply]

/-- Distributional derivative of `distTripleConv` commutes with the middle Schwartz factor. -/
theorem distTripleConv_schwartzMultiDeriv_middle (α : Fin n → ℕ) (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv Λ (schwartzMultiDeriv α g) h = distTripleConv (distMultiDeriv α Λ) g h := by
  ext φ
  have hrefl : reflectCLM _ H (schwartzMultiDeriv α g) =
      (-1 : ℂ) ^ (∑ j : Fin n, α j) • schwartzMultiDeriv α (reflectCLM _ H g) := by
    rw [schwartzMultiDeriv_reflectCLM α g, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_smul]
  rw [distTripleConv_apply, hrefl, ← scalarVecConvRightCLM_apply, map_smul,
    scalarVecConvRightCLM_apply, ← schwartzMultiDeriv_scalarVecConv_right, map_smul, smul_eq_mul,
    schwartzMultiDeriv_apply, ← distMultiDeriv_apply, ← distTripleConv_apply]

/-- Distributional derivative of `distTripleConv` commutes with the right Schwartz factor. -/
theorem distTripleConv_schwartzMultiDeriv_right (α : Fin n → ℕ) (Λ : SchwartzDual n H)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv Λ g (schwartzMultiDeriv α h) = distTripleConv (distMultiDeriv α Λ) g h := by
  ext φ
  have hrefl : reflectCLM _ H (schwartzMultiDeriv α h) =
      (-1 : ℂ) ^ (∑ j : Fin n, α j) • schwartzMultiDeriv α (reflectCLM _ H h) := by
    rw [schwartzMultiDeriv_reflectCLM α h, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_smul]
  have hc : starRingEnd ℂ ((-1 : ℂ) ^ (∑ j : Fin n, α j)) = (-1 : ℂ) ^ (∑ j : Fin n, α j) := by
    simp
  rw [distTripleConv_apply, hrefl, hilbertConv_smul_right, hc,
    ← schwartzMultiDeriv_hilbertConv_right, ← scalarVecConvLeftCLM_apply, map_smul,
    scalarVecConvLeftCLM_apply, ← schwartzMultiDeriv_scalarVecConv_left, map_smul, smul_eq_mul,
    schwartzMultiDeriv_apply, ← distMultiDeriv_apply, ← distTripleConv_apply]

end ConvDerivatives

end MultiIndexAndMultilinearity

/-! ### Hilbert-Basis Schwartz Expansion and Point-Supported Structure -/

section HilbertBasisSchwartz

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def projComplCLM (e : HilbertBasis ℕ ℂ H) (N : ℕ) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H -
    ∑ l ∈ Finset.range N, (ContinuousLinearMap.toSpanSingleton ℂ (e l)).comp (innerSL ℂ (e l))

private theorem projComplCLM_apply (e : HilbertBasis ℕ ℂ H) (N : ℕ) (v : H) :
    projComplCLM e N v = v - ∑ l ∈ Finset.range N, inner ℂ (e l) v • e l := by simp [projComplCLM]

private theorem inner_basis_projComplCLM_of_lt (e : HilbertBasis ℕ ℂ H) {N m : ℕ}
    (hm : m < N) (v : H) : inner ℂ (e m) (projComplCLM e N v) = 0 := by
  rw [projComplCLM_apply, inner_sub_right, inner_sum]
  have hsum : ∑ l ∈ Finset.range N, inner ℂ (e m) (inner ℂ (e l) v • e l) = inner ℂ (e m) v := by
    rw [Finset.sum_eq_single m]
    · simp [inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 m]
    · intro l _ hlm; rw [inner_smul_right, e.orthonormal.2 hlm.symm, mul_zero]
    · intro hmN; exact absurd (Finset.mem_range.mpr hm) hmN
  rw [hsum, sub_self]

private theorem norm_projComplCLM_antitone (e : HilbertBasis ℕ ℂ H) (v : H) :
    Antitone (fun N : ℕ ↦ ‖projComplCLM e N v‖) := by
  refine antitone_nat_of_succ_le fun N ↦ ?_
  have hsplit : projComplCLM e N v = projComplCLM e (N + 1) v + inner ℂ (e N) v • e N := by
    rw [projComplCLM_apply, projComplCLM_apply, Finset.sum_range_succ, sub_add_eq_sub_sub,
      sub_add_cancel]
  have hortho : inner ℂ (projComplCLM e (N + 1) v) (inner ℂ (e N) v • e N) = 0 := by
    rw [inner_smul_right, ← inner_conj_symm (projComplCLM e (N + 1) v) (e N),
      inner_basis_projComplCLM_of_lt e (Nat.lt_succ_self N) v, map_zero, mul_zero]
  have hsq : ‖projComplCLM e N v‖ ^ 2 =
      ‖projComplCLM e (N + 1) v‖ ^ 2 + ‖inner ℂ (e N) v • e N‖ ^ 2 := by
    rw [hsplit, @norm_add_sq ℂ, hortho]; simp
  nlinarith [sq_nonneg ‖inner ℂ (e N) v • e N‖, norm_nonneg (projComplCLM e N v),
    norm_nonneg (projComplCLM e (N + 1) v)]

private theorem norm_projComplCLM_le (e : HilbertBasis ℕ ℂ H) (N : ℕ) (v : H) :
    ‖projComplCLM e N v‖ ≤ ‖v‖ := by
  simpa [projComplCLM_apply] using norm_projComplCLM_antitone e v (Nat.zero_le N)

private theorem tendsto_norm_projComplCLM (e : HilbertBasis ℕ ℂ H) (v : H) :
    Tendsto (fun N : ℕ ↦ ‖projComplCLM e N v‖) atTop (𝓝 0) := by
  have hhas : HasSum (fun l : ℕ ↦ inner ℂ (e l) v • e l) v := by
    simpa [e.repr_apply_apply] using e.hasSum_repr v
  have htend : Tendsto (fun N : ℕ ↦ projComplCLM e N v) atTop (𝓝 (v - v)) := by
    simpa only [projComplCLM_apply] using tendsto_const_nhds.sub hhas.tendsto_sum_nat
  rw [sub_self] at htend; simpa using htend.norm

private theorem tendsto_postcompCLM_zero_of_antitone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (Q : ℕ → H →L[ℂ] H) (hQ0 : ∀ v, ‖Q 0 v‖ ≤ ‖v‖)
    (hanti : ∀ v, Antitone fun N ↦ ‖Q N v‖)
    (htend0 : ∀ v, Tendsto (fun N ↦ ‖Q N v‖) atTop (𝓝 0)) (f : 𝓢(E, H)) :
    Tendsto (fun N : ℕ ↦ f.postcompCLM (𝕜 := ℂ) (Q N)) atTop (𝓝 0) := by
  rw [(schwartz_withSeminorms ℝ E H).tendsto_nhds _ 0]
  rintro ⟨k, m⟩ ε hε
  have hfderiv : ∀ (N : ℕ) (x : E),
      iteratedFDeriv ℝ m (f.postcompCLM (𝕜 := ℂ) (Q N)) x =
        ((Q N).restrictScalars ℝ).compContinuousMultilinearMap (iteratedFDeriv ℝ m f x) :=
    fun N x ↦ ((Q N).restrictScalars ℝ).iteratedFDeriv_comp_left
      (f.smooth ⊤).contDiffAt (mod_cast le_top)
  have hop_le : ∀ N : ℕ, ‖(Q N).restrictScalars ℝ‖ ≤ 1 := fun N ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      change ‖Q N v‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact (hanti v (Nat.zero_le N)).trans (hQ0 v)
  let S : ℝ := SchwartzMap.seminorm ℝ (k + 1) m f
  let R : ℝ := max 1 (2 * S / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hRk_pos : 0 < R ^ k := pow_pos hR_pos k
  let δ : ℝ := ε / (2 * R ^ k)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let K : Set (E × (Fin m → E)) :=
    Metric.closedBall (0 : E) R ×ˢ Metric.closedBall (0 : Fin m → E) 1
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : E) R).prod (isCompact_closedBall (0 : Fin m → E) 1)
  have hcont_eval : Continuous (fun p : E × (Fin m → E) ↦ iteratedFDeriv ℝ m f p.1 p.2) := by
    let M := iteratedFDeriv ℝ m (f : E → H)
    have hM : Continuous M := (f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)
    rw [continuous_iff_continuousAt]; rintro ⟨x₀, u₀⟩
    change Tendsto (fun p : E × (Fin m → E) ↦ M p.1 p.2) (𝓝 (x₀, u₀)) (𝓝 (M x₀ u₀))
    have h1 : Tendsto (fun p : E × (Fin m → E) ↦ (M p.1 - M x₀) p.2) (𝓝 (x₀, u₀)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun p ↦ ContinuousMultilinearMap.le_opNorm (M p.1 - M x₀) p.2) ?_
      have hfst : Continuous (fun p : E × (Fin m → E) ↦ ‖M p.1 - M x₀‖) :=
        ((hM.comp continuous_fst).sub continuous_const).norm
      have hsnd : Continuous (fun p : E × (Fin m → E) ↦ ∏ i : Fin m, ‖p.2 i‖) := by fun_prop
      have hmul : Tendsto (fun p : E × (Fin m → E) ↦ ‖M p.1 - M x₀‖ * ∏ i : Fin m, ‖p.2 i‖)
          (𝓝 (x₀, u₀)) (𝓝 (‖M x₀ - M x₀‖ * ∏ i : Fin m, ‖u₀ i‖)) :=
        (hfst.mul hsnd).continuousAt.tendsto
      simpa [sub_self] using hmul
    have h2 : Tendsto (fun p : E × (Fin m → E) ↦ M x₀ p.2) (𝓝 (x₀, u₀)) (𝓝 (M x₀ u₀)) :=
      ((M x₀).cont.comp continuous_snd).continuousAt.tendsto
    simpa [sub_apply] using h1.add h2
  let U : ℕ → Set (E × (Fin m → E)) :=
    fun N ↦ {p | ‖Q N (iteratedFDeriv ℝ m f p.1 p.2)‖ < δ}
  have hU_open : ∀ N : ℕ, IsOpen (U N) := fun N ↦
    isOpen_lt (continuous_norm.comp ((Q N).continuous.comp hcont_eval)) continuous_const
  have hU_mono : Monotone U := fun _ _ hle _ hp ↦ lt_of_le_of_lt (hanti _ hle) hp
  have hU_cov : K ⊆ ⋃ N : ℕ, U N := fun p _ ↦ mem_iUnion.mpr
    (((htend0 (iteratedFDeriv ℝ m f p.1 p.2)).eventually (gt_mem_nhds hδ_pos)).exists)
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover hK_comp U hU_open hU_cov
  refine Filter.eventually_atTop.mpr ⟨t.sup id, fun N hN ↦ ?_⟩
  rw [SchwartzMap.schwartzSeminormFamily_apply, sub_zero]
  have hbound : SchwartzMap.seminorm ℝ k m (f.postcompCLM (𝕜 := ℂ) (Q N)) ≤ ε / 2 := by
    refine SchwartzMap.seminorm_le_bound ℝ k m _ (by positivity) fun x ↦ ?_
    by_cases hx : x ∈ Metric.closedBall (0 : E) R
    · have hM_le : ‖iteratedFDeriv ℝ m (f.postcompCLM (𝕜 := ℂ) (Q N)) x‖ ≤ δ := by
        rw [hfderiv N x]
        refine ContinuousMultilinearMap.opNorm_le_bound hδ_pos.le fun u ↦ ?_
        by_cases hu0 : ∃ i : Fin m, u i = 0
        · obtain ⟨i, hi⟩ := hu0
          have hprod0 : (∏ j : Fin m, ‖u j‖) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
          rw [ContinuousMultilinearMap.map_coord_zero _ i hi, norm_zero, hprod0, mul_zero]
        · push Not at hu0
          let u' : Fin m → E := fun i ↦ ‖u i‖⁻¹ • u i
          have hu'_mem : u' ∈ Metric.closedBall (0 : Fin m → E) 1 := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
              le_of_eq (norm_smul_inv_norm (hu0 i))
          have hmemK : (x, u') ∈ K := ⟨hx, hu'_mem⟩
          obtain ⟨i₀, hi₀, hpU⟩ := mem_iUnion₂.mp (ht hmemK)
          have hpN : ‖Q N (iteratedFDeriv ℝ m f x u')‖ ≤ δ :=
            le_of_lt (hU_mono (le_trans (Finset.le_sup (f := id) hi₀) hN) hpU)
          have hu_eq : u = fun i ↦ ‖u i‖ • u' i := by
            ext1 i; dsimp [u']
            rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hu0 i)), one_smul]
          conv_lhs => rw [hu_eq]
          rw [ContinuousMultilinearMap.map_smul_univ, norm_smul,
            Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), mul_comm]
          exact mul_le_mul_of_nonneg_right hpN (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall] using hx
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (f.postcompCLM (𝕜 := ℂ) (Q N)) x‖
          ≤ R ^ k * δ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) hx_norm k) hM_le
              (norm_nonneg _) (by positivity)
        _ = ε / 2 := by dsimp [δ]; field_simp [hRk_pos.ne']
    · have hx_gt : R < ‖x‖ := by simpa [Metric.mem_closedBall, not_le] using hx
      have hM_le : ‖iteratedFDeriv ℝ m (f.postcompCLM (𝕜 := ℂ) (Q N)) x‖ ≤
          ‖iteratedFDeriv ℝ m f x‖ := by
        rw [hfderiv N x]
        exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
          ((mul_le_mul_of_nonneg_right (hop_le N) (norm_nonneg _)).trans (le_of_eq (one_mul _)))
      have hdiv : ‖x‖ ^ k * ‖iteratedFDeriv ℝ m f x‖ ≤ S / R := by
        rw [le_div_iff₀ hR_pos]
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m f x‖ * R
            ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ m f x‖ * ‖x‖ :=
              mul_le_mul_of_nonneg_left hx_gt.le (by positivity)
          _ = ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ m f x‖ := by rw [pow_succ]; ring
          _ ≤ S := SchwartzMap.le_seminorm ℝ (k + 1) m f x
      have hSR : S / R ≤ ε / 2 := by
        have hR2 : 2 * S / ε ≤ R := le_max_right 1 (2 * S / ε)
        rw [div_le_iff₀ hε] at hR2; rw [div_le_div_iff₀ hR_pos two_pos]; linarith
      exact (mul_le_mul_of_nonneg_left hM_le (by positivity)).trans (hdiv.trans hSR)
  linarith

/-- Partial orthonormal-basis expansions converge to `f` in `𝓢(EuclideanSpace ℝ (Fin n), H)`. -/
theorem tendsto_sum_tensorVec_innerProj (e : HilbertBasis ℕ ℂ H)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    Tendsto (fun N : ℕ ↦ ∑ l ∈ Finset.range N, tensorVec (innerProj (e l) f) (e l))
      atTop (𝓝 f) := by
  have ht := tendsto_const_nhds (x := f).sub
    (tendsto_postcompCLM_zero_of_antitone (projComplCLM e)
      (fun v ↦ norm_projComplCLM_le e 0 v) (norm_projComplCLM_antitone e)
      (tendsto_norm_projComplCLM e) f)
  rw [sub_zero] at ht
  refine ht.congr fun N ↦ ?_
  ext x; simp [projComplCLM_apply]

/-- Orthogonal-complement collapse: if `Λ ∈ S_H'` is orthogonal to `e l` for all `l ≠ k`,
then `Λ φ = Λ (tensorVec (innerProj (e k) φ) (e k))`. -/
theorem apply_eq_apply_proj_of_isOrthoTo (e : HilbertBasis ℕ ℂ H)
    {Λ : SchwartzDual n H} {k : ℕ} (hΛ : ∀ l, l ≠ k → IsOrthoTo Λ (e l))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    Λ φ = Λ (tensorVec (innerProj (e k) φ) (e k)) := by
  have htend := Λ.continuous.continuousAt.tendsto.comp (tendsto_sum_tensorVec_innerProj e φ)
  have hev : (fun N : ℕ ↦ Λ (∑ l ∈ Finset.range N, tensorVec (innerProj (e l) φ) (e l))) =ᶠ[atTop]
      fun _ ↦ Λ (tensorVec (innerProj (e k) φ) (e k)) := by
    filter_upwards [Filter.eventually_gt_atTop k] with N hN
    rw [map_sum, Finset.sum_eq_single k]
    · intro l _ hlk; exact hΛ l hlk (innerProj (e l) φ)
    · intro hkN; exact absurd (Finset.mem_range.mpr hN) hkN
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' hev.symm)

/-- Distributional support of `Λ` coincides with that of its `k`-th scalar coordinate slice
when `Λ` is orthogonal to `e l` for all `l ≠ k`. -/
theorem dsupport_eq_dsupport_proj_of_isOrthoTo (e : HilbertBasis ℕ ℂ H)
    {Λ : SchwartzDual n H} {k : ℕ} (hΛ : ∀ l, l ≠ k → IsOrthoTo Λ (e l)) :
    Distribution.dsupport ⇑Λ = Distribution.dsupport ⇑(Λ.comp (tensorVecCLM n (e k))) := by
  ext x
  rw [← not_iff_not, Distribution.notMem_dsupport_iff, Distribution.notMem_dsupport_iff]
  refine ⟨fun ⟨U, hvan, hU, hx⟩ ↦ ⟨U, fun ψ hψ ↦ hvan (tensorVec ψ (e k))
      ((tsupport_smul_subset_left (ψ : EuclideanSpace ℝ (Fin n) → ℂ) (fun _ ↦ e k)).trans hψ),
      hU, hx⟩,
    fun ⟨U, hvan, hU, hx⟩ ↦ ⟨U, fun φ hφ ↦ ?_, hU, hx⟩⟩
  rw [apply_eq_apply_proj_of_isOrthoTo e hΛ φ]
  exact hvan (innerProj (e k) φ)
    ((tsupport_comp_subset (inner_zero_right (e k)) (φ : EuclideanSpace ℝ (Fin n) → H)).trans hφ)

/-- `deltaCoord e p k` is orthogonal to `e l` for every `l ≠ k`. -/
theorem isOrthoTo_deltaCoord (e : HilbertBasis ℕ ℂ H) (p : EuclideanSpace ℝ (Fin n))
    {k l : ℕ} (hkl : l ≠ k) : IsOrthoTo (deltaCoord e p k) (e l) := fun φ ↦ by
  simp [deltaCoord_apply, tensorVec_apply, inner_smul_right, e.orthonormal.2 hkl.symm]

/-- Point-support structure theorem for `S_H'`: if `dsupport Λ ⊆ {p}` and `Λ ⊥ e l` for all
`l ≠ k`, then `Λ` is a finite linear combination of `distMultiDeriv α (deltaCoord e p k)`. -/
theorem exists_eq_sum_distMultiDeriv_deltaCoord_of_dsupport_subset
    (e : HilbertBasis ℕ ℂ H) {Λ : SchwartzDual n H} {p : EuclideanSpace ℝ (Fin n)} {k : ℕ}
    (hsupp : Distribution.dsupport ⇑Λ ⊆ {p}) (hΛ : ∀ l, l ≠ k → IsOrthoTo Λ (e l)) :
    ∃ (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ),
      Λ = ∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e p k) := by
  let T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
    ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ
      (Λ.comp (tensorVecCLM n (e k)))
  have hT_supp : Distribution.dsupport T ⊆ {p} := by
    change Distribution.dsupport ⇑(Λ.comp (tensorVecCLM n (e k))) ⊆ {p}
    rwa [← dsupport_eq_dsupport_proj_of_isOrthoTo e hΛ]
  obtain ⟨s, c, hT_eq⟩ := (TemperedDistribution.dsupport_subset_singleton_iff T p).mp hT_supp
  refine ⟨s, c, ?_⟩
  ext φ
  rw [apply_eq_apply_proj_of_isOrthoTo e hΛ φ]
  change T (innerProj (e k) φ) = (∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e p k)) φ
  rw [hT_eq]
  simp only [sum_apply, smul_apply, smul_eq_mul, TemperedDistribution.multiIndexDeriv_apply_apply,
    TemperedDistribution.delta_apply, schwartzMultiDeriv_innerProj, innerProj_apply,
    distMultiDeriv_deltaCoord]

/-- Coefficients of a vanishing linear combination of `distMultiDeriv α (deltaCoord e p k)`
are zero. -/
theorem eq_zero_of_sum_smul_distMultiDeriv_deltaCoord_eq_zero (e : HilbertBasis ℕ ℂ H)
    {p : EuclideanSpace ℝ (Fin n)} {k : ℕ} {s : Finset (Fin n → ℕ)} {c : (Fin n → ℕ) → ℂ}
    (h : ∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e p k) = 0) {α : Fin n → ℕ} (hα : α ∈ s) :
    c α = 0 := by
  have hek : inner ℂ (e k) (e k) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]; norm_num
  have hT : ∑ γ ∈ s, c γ •
      TemperedDistribution.multiIndexDeriv γ (TemperedDistribution.delta p) = 0 := by
    ext ψ
    have heval := congrArg (fun Λ : SchwartzDual n H ↦ Λ (tensorVec ψ (e k))) h
    simpa only [sum_apply, smul_apply, zero_apply, smul_eq_mul,
      TemperedDistribution.multiIndexDeriv_apply_apply, TemperedDistribution.delta_apply,
      distMultiDeriv_apply, deltaCoord_apply, ← schwartzMultiDeriv_apply,
      schwartzMultiDeriv_tensorVec, tensorVec_apply, inner_smul_right, hek, mul_one] using heval
  exact TemperedDistribution.eq_zero_of_sum_smul_multiIndexDeriv_delta_eq_zero hT hα

/-- Linear independence of `α ↦ distMultiDeriv α (deltaCoord e p k)`. -/
theorem linearIndependent_distMultiDeriv_deltaCoord (e : HilbertBasis ℕ ℂ H)
    (p : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    LinearIndependent ℂ (fun α : Fin n → ℕ ↦ distMultiDeriv α (deltaCoord e p k)) :=
  linearIndependent_iff'.mpr fun _ _ h _ hα ↦
    eq_zero_of_sum_smul_distMultiDeriv_deltaCoord_eq_zero e h hα

/-- Exact distributional support of a nontrivial finite linear combination of
`distMultiDeriv α (deltaCoord e p k)`. -/
theorem dsupport_sum_distMultiDeriv_deltaCoord (e : HilbertBasis ℕ ℂ H)
    (p : EuclideanSpace ℝ (Fin n)) (k : ℕ) {s : Finset (Fin n → ℕ)} {c : (Fin n → ℕ) → ℂ}
    {α₀ : Fin n → ℕ} (hα₀ : α₀ ∈ s) (hc₀ : c α₀ ≠ 0) :
    Distribution.dsupport ⇑(∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e p k)) = {p} := by
  let Λ : SchwartzDual n H := ∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e p k)
  have hΛ_ortho : ∀ l, l ≠ k → IsOrthoTo Λ (e l) := fun l hlk φ ↦ by
    simp only [Λ, sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun α _ ↦ by
      rw [distMultiDeriv_isOrthoTo α (isOrthoTo_deltaCoord e p hlk) φ, mul_zero]
  have hek : inner ℂ (e k) (e k) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]; norm_num
  let T : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
    ∑ α ∈ s, c α • TemperedDistribution.multiIndexDeriv α (TemperedDistribution.delta p)
  have hT_coe : ⇑(Λ.comp (tensorVecCLM n (e k))) = ⇑T := by
    ext ψ
    simp only [Λ, T, ContinuousLinearMap.coe_comp, Function.comp_apply, tensorVecCLM_apply,
      sum_apply, smul_apply, smul_eq_mul, TemperedDistribution.multiIndexDeriv_apply_apply,
      TemperedDistribution.delta_apply, distMultiDeriv_apply, deltaCoord_apply,
      ← schwartzMultiDeriv_apply, schwartzMultiDeriv_tensorVec, tensorVec_apply, inner_smul_right,
      hek, mul_one]
  change Distribution.dsupport ⇑Λ = {p}
  rw [dsupport_eq_dsupport_proj_of_isOrthoTo e hΛ_ortho, hT_coe]
  have hsub : Distribution.dsupport T ⊆ {p} :=
    (TemperedDistribution.dsupport_subset_singleton_iff T p).mpr ⟨s, c, rfl⟩
  refine Subset.antisymm hsub ?_
  rw [singleton_subset_iff]; by_contra hp
  have hemp : Distribution.dsupport T = ∅ :=
    Subset.antisymm (fun x hx ↦ False.elim (hp ((mem_singleton_iff.mp (hsub hx)) ▸ hx)))
      (empty_subset _)
  exact hc₀ (TemperedDistribution.eq_zero_of_sum_smul_multiIndexDeriv_delta_eq_zero
    ((TemperedDistribution.dsupport_eq_empty_iff T).mp hemp) hα₀)

end HilbertBasisSchwartz

/-! ### Product Subalgebra `S₁` and Step 1 Identities -/

section SubalgebraS1

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pointwise complex conjugation on `𝓢(EuclideanSpace ℝ (Fin n), ℂ)`. -/
noncomputable def conjSchwartz (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  g.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap

/-- Definitional unfolding of `conjSchwartz`. -/
theorem conjSchwartz_def (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    conjSchwartz g = g.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap := by rfl

/-- Pointwise evaluation of `conjSchwartz`. -/
@[simp]
theorem conjSchwartz_apply (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    conjSchwartz g x = starRingEnd ℂ (g x) := by rfl

private theorem continuous_of_embedSchwartz_continuous [CompleteSpace H]
    (T : 𝓢(EuclideanSpace ℝ (Fin n), H) →ₗ[ℝ] 𝓢(EuclideanSpace ℝ (Fin n), H))
    (hT : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), H), Continuous fun f ↦ embedSchwartz (T f) ψ) :
    Continuous T := by
  have : IsFrechetSpace ℝ 𝓢(EuclideanSpace ℝ (Fin n), H) := SchwartzMap.isFrechetSpace
  let ev : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℝ] ℂ :=
    fun ψ ↦ Complex.conjCLE.toContinuousLinearMap.comp ((embedSchwartz ψ).restrictScalars ℝ)
  have hev : ∀ s ψ : 𝓢(EuclideanSpace ℝ (Fin n), H), ev ψ s = embedSchwartz s ψ := fun s ψ ↦ by
    change starRingEnd ℂ (∫ x, inner ℂ (ψ x) (s x)) = ∫ x, inner ℂ (s x) (ψ x)
    rw [← integral_conj]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ inner_conj_symm _ _)
  have hinj : Function.Injective (fun s ψ ↦ ev ψ s) := fun s₁ s₂ h ↦
    embedSchwartz_injective (by ext ψ; simpa only [← hev] using congrFun h ψ)
  exact IsFrechetSpace.continuous_of_pointwise_coord_continuous (𝕜 := ℝ) ev hinj T fun ψ ↦ by
    simpa only [hev] using hT ψ

private theorem continuous_hilbertProd_right (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    Continuous (fun f : 𝓢(EuclideanSpace ℝ (Fin n), H) ↦ hilbertProd φ (reflectCLM _ H f)) := by
  have hEq : (fun f : 𝓢(EuclideanSpace ℝ (Fin n), H) ↦ hilbertProd φ (reflectCLM _ H f)) =
      fun f ↦ conjSchwartz (hilbertProdLeftCLM (reflectCLM _ H φ) f) := by
    ext f x; simp [conjSchwartz_apply, hilbertProd_apply, inner_conj_symm]
  rw [hEq]
  exact (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap).continuous.comp
    (hilbertProdLeftCLM (reflectCLM _ H φ)).continuous

/-- Membership in the product subalgebra `S₁`: `(Λ ■ g) ⊗ h` lies in `S_H` for all `g, h`. -/
def InProdSubalgebra (Λ : SchwartzDual n H) : Prop :=
  ∀ g h : 𝓢(EuclideanSpace ℝ (Fin n), H),
    ∃ s : 𝓢(EuclideanSpace ℝ (Fin n), H), distTripleProd Λ g h = embedSchwartz s

/-- Definitional unfolding of `InProdSubalgebra`. -/
@[simp]
theorem inProdSubalgebra_iff (Λ : SchwartzDual n H) :
    InProdSubalgebra Λ ↔ ∀ g h : 𝓢(EuclideanSpace ℝ (Fin n), H),
      ∃ s : 𝓢(EuclideanSpace ℝ (Fin n), H), distTripleProd Λ g h = embedSchwartz s := Iff.rfl

/-- Unique Schwartz representative of `distTripleProd Λ g h` for `Λ ∈ S₁`. -/
noncomputable def prodSubalgebraElem {Λ : SchwartzDual n H} (hΛ : InProdSubalgebra Λ)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) : 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  Classical.choose (hΛ g h)

/-- `embedSchwartz` of `prodSubalgebraElem hΛ g h` recovers `distTripleProd Λ g h`. -/
@[simp]
theorem embedSchwartz_prodSubalgebraElem {Λ : SchwartzDual n H} (hΛ : InProdSubalgebra Λ)
    (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    embedSchwartz (prodSubalgebraElem hΛ g h) = distTripleProd Λ g h := by
  exact (Classical.choose_spec (hΛ g h)).symm

private noncomputable def prodSubalgebraElemRightCLM [CompleteSpace H] {Δ' : SchwartzDual n H}
    (hΔ' : InProdSubalgebra Δ') (g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), H) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
  let L : 𝓢(EuclideanSpace ℝ (Fin n), H) →ₗ[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), H) :=
    { toFun := fun f ↦ prodSubalgebraElem hΔ' g f
      map_add' := fun f₁ f₂ ↦ embedSchwartz_injective (by
        rw [embedSchwartz_prodSubalgebraElem, embedSchwartz_add, embedSchwartz_prodSubalgebraElem,
          embedSchwartz_prodSubalgebraElem, distTripleProd_add_right])
      map_smul' := fun c f ↦ embedSchwartz_injective (by
        rw [RingHom.id_apply, embedSchwartz_prodSubalgebraElem, embedSchwartz_smul,
          embedSchwartz_prodSubalgebraElem, distTripleProd_smul_right]) }
  { toLinearMap := L
    cont := continuous_of_embedSchwartz_continuous (L.restrictScalars ℝ) fun ψ ↦ by
      change Continuous fun f ↦ embedSchwartz (prodSubalgebraElem hΔ' g f) ψ
      have hEq : (fun f ↦ embedSchwartz (prodSubalgebraElem hΔ' g f) ψ) =
          fun f ↦ Δ' (scalarVecMulLeftCLM (reflectCLM _ H g)
            (hilbertProd ψ (reflectCLM _ H f))) := by
        ext f; simp [embedSchwartz_prodSubalgebraElem, distTripleProd_apply]
      rw [hEq]
      exact Δ'.continuous.comp ((scalarVecMulLeftCLM _).continuous.comp
        (continuous_hilbertProd_right ψ)) }

/-- Extended triple product `(Δ ⊗ φ) ■ Δ'` for `Δ' ∈ S₁`. -/
noncomputable def distProdTripleOp [CompleteSpace H] (Δ : SchwartzDual n H)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) {Δ' : SchwartzDual n H}
    (hΔ' : InProdSubalgebra Δ') : SchwartzDual n H :=
  Δ.comp (prodSubalgebraElemRightCLM hΔ' (reflectCLM _ H φ))

/-- Evaluation of `distProdTripleOp Δ φ hΔ'` on `f`. -/
@[simp]
theorem distProdTripleOp_apply [CompleteSpace H] (Δ : SchwartzDual n H)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) {Δ' : SchwartzDual n H} (hΔ' : InProdSubalgebra Δ')
    (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distProdTripleOp Δ φ hΔ' f = Δ (prodSubalgebraElem hΔ' (reflectCLM _ H φ) f) := by rfl

/-- Every constant vector distribution `constDist v` belongs to `S₁`. -/
theorem constDist_mem_inProdSubalgebra (v : H) : InProdSubalgebra (constDist (n := n) v) := by
  intro g h
  refine ⟨scalarVecMul (conjSchwartz (innerProj v (reflectCLM _ H g))) h, ?_⟩
  ext ψ
  rw [distTripleProd_apply, constDist_apply, embedSchwartz_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [scalarVecMul_apply, hilbertProd_apply, reflectCLM_apply, neg_neg, conjSchwartz_apply,
    innerProj_apply, inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]

/-- Explicit evaluation of `prodSubalgebraElem` for `constDist v`. -/
theorem prodSubalgebraElem_constDist_eq (v : H) (g h : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    prodSubalgebraElem (constDist_mem_inProdSubalgebra v) g h =
      scalarVecMul (conjSchwartz (innerProj v (reflectCLM _ H g))) h := by
  apply embedSchwartz_injective
  rw [embedSchwartz_prodSubalgebraElem]
  ext ψ
  rw [distTripleProd_apply, constDist_apply, embedSchwartz_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [scalarVecMul_apply, hilbertProd_apply, reflectCLM_apply, neg_neg, conjSchwartz_apply,
    innerProj_apply, inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]

/-- Explicit evaluation of `(constDist u ⊗ φ) ■ constDist v`. -/
theorem distProdTripleOp_constDist_eq [CompleteSpace H] (u v : H)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distProdTripleOp (constDist u) φ (constDist_mem_inProdSubalgebra v) =
      embedSchwartz (tensorVec (innerProj v φ) u) := by
  ext f
  rw [distProdTripleOp_apply, prodSubalgebraElem_constDist_eq, constDist_apply,
    embedSchwartz_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [scalarVecMul_apply, conjSchwartz_apply, innerProj_apply, reflectCLM_apply, neg_neg,
    tensorVec_apply, inner_smul_right, inner_smul_left, inner_conj_symm]

/-- Orthonormal-basis projection formula `(e_k ⊗ φ) ■ e_k = ⟨φ, e_k⟩ e_k`. -/
theorem distProdTripleOp_constDist_ek [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distProdTripleOp (constDist (e k)) φ (constDist_mem_inProdSubalgebra (e k)) =
      embedSchwartz (tensorVec (innerProj (e k) φ) (e k)) :=
  distProdTripleOp_constDist_eq (e k) (e k) φ

/-- Extended product `(Δ ⊗ constDist u) ■ constDist v` acting via `φ ↦ Δ (⟨φ, v⟩ u)`. -/
noncomputable def distProdTripleOpEk (Δ : SchwartzDual n H) (u v : H) : SchwartzDual n H :=
  Δ.comp ((tensorVecCLM n u).comp (SchwartzMap.postcompCLM (𝕜 := ℂ) (innerSL ℂ v)))

/-- Evaluation of `distProdTripleOpEk Δ u v` on `φ`. -/
@[simp]
theorem distProdTripleOp_ek_apply (Δ : SchwartzDual n H) (u v : H)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distProdTripleOpEk Δ u v φ = Δ (tensorVec (innerProj v φ) u) := by rfl

/-- Scaling identity `((c • e_k) ⊗ e_k) ■ e_k = c • e_k` and `(e_k ⊗ e_k) ■ e_k = e_k`. -/
theorem distProdTripleOp_ek_smul_self (e : HilbertBasis ℕ ℂ H) (k : ℕ) (c : ℂ) :
    distProdTripleOpEk (c • constDist (n := n) (e k)) (e k) (e k) =
      c • constDist (n := n) (e k) := by
  ext φ
  simp [distProdTripleOp_ek_apply, constDist_apply, tensorVec_apply, innerProj_apply,
    inner_smul_right, e.orthonormal.1 k]

/-- Cubic scaling `((constDist (α • e_k) ⊗ α • e_k) ■ α • e_k) = ‖α‖^2 • constDist (α • e_k)`. -/
theorem distProdTripleOp_ek_constDist_smul (e : HilbertBasis ℕ ℂ H) (k : ℕ) (α : ℂ) :
    distProdTripleOpEk (constDist (n := n) (α • e k)) (α • e k) (α • e k) =
      (‖α‖ ^ 2 : ℂ) • constDist (n := n) (α • e k) := by
  have hek : inner ℂ (e k) (e k) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]; norm_num
  ext φ
  simp only [distProdTripleOp_ek_apply, smul_apply, constDist_apply, tensorVec_apply,
    innerProj_apply, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [inner_smul_left, inner_smul_right, hek, mul_one, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- Step 1 associativity `(((u ⊗ ψ₁) ■ v) × f) ■ g = (u ■ ((v ■ ψ₁) ⊗ f)) ⊗ g`. -/
theorem eq_T_ONB_1 (u v : H) (ψ₁ f g : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    embedSchwartz (scalarVecMul (hilbertProd (tensorVec (innerProj v ψ₁) u) f) g) =
      distTripleProd (constDist u)
        (prodSubalgebraElem (constDist_mem_inProdSubalgebra v) ψ₁ f) g := by
  rw [prodSubalgebraElem_constDist_eq]
  ext φ
  rw [embedSchwartz_apply, distTripleProd_apply, constDist_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [scalarVecMul_apply, hilbertProd_apply, tensorVec_apply, innerProj_apply,
    reflectCLM_apply, neg_neg, conjSchwartz_apply, inner_smul_left, inner_smul_right,
    map_mul, inner_conj_symm]
  ring

/-- Step 1 triple-product associativity `(((Δ ⊗ u) ■ v) ■ ψ₁) ⊗ ψ₂ = (Δ ■ ((u ⊗ ψ₁) ■ v)) ⊗ ψ₂`. -/
theorem eq_T_ONB_2 (Δ : SchwartzDual n H) (u v : H)
    (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleProd (distProdTripleOpEk Δ u v) ψ₁ ψ₂ =
      distTripleProd Δ (tensorVec (innerProj v ψ₁) u) ψ₂ := by
  ext φ
  rw [distTripleProd_apply, distProdTripleOp_ek_apply, distTripleProd_apply]
  congr 1; ext x
  simp [tensorVec_apply, innerProj_apply, scalarVecMul_apply, hilbertProd_apply, reflectCLM_apply,
    inner_smul_right, smul_smul]

end SubalgebraS1

end Papers.arxiv_2610_36957
