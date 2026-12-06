module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2607_17407.MechanicalPolynomial
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Liouville Riemannian Metric and Coordinate Connection Setup (Section 7)

This module sets up the Liouville metric definitions (`IsLiouvilleMetricForm`,
`IsLocalLiouvilleMetric`), open domains `liouvilleOpen` and `halfPlaneOpen`, coordinate
diffeomorphism `Φ(x, y) = (x + y, x - y)`, pulled-back metric `g_M' = (u / 2)(du² + dv²)`,
potential `V' = 2 u² + v²`, mechanical Hamiltonian `H`, Christoffel symbols, and `covDerivOneForm`
for Section 7 (lines 1534–1551) of `ReebCosy.tex` (`arXiv:2607.17407v2`). The
obstruction equations live in `LiouvilleFouling.lean`, and the fouling map, first integrals,
functional independence, and Section 7 formalization notes live in `LiouvilleExamples.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti TopologicalSpace VectorField
open SmoothForm (degreeOneEquiv degreeOneEquiv_mextDeriv_ofFunction evalVectorField
  evalVectorField_apply degreeOneEquiv_apply_apply_vec isClosed_iff_mextDerivₗ_eq_zero
  isClosed_mextDerivₗ)
open ContravariantTensor (ext_evalForms isSymmetric_iff isSymmetric_iff_evalForms
  isSymmetric_of_le_one ofMultilinearForms)
open ContMDiffSection (vectorFieldDerivation_apply_apply)
open scoped ContDiff Manifold Topology

/-! ### Section 7.1: Liouville metrics, open manifolds, diffeomorphism, and Hamiltonian -/

section LiouvilleSetup

/-- A metric `g` on an open subset `U ⊆ ℝ²` is in **Liouville form** (`ReebCosy.tex`,
eq. (7.1), lines 1538–1540) if `g(x, y) = (f(x) + h(y)) (dx² + dy²)` for smooth coordinate
functions `f` and `h`. -/
def IsLiouvilleMetricForm {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (g : Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := U)) : Prop :=
  ∃ f h : ℝ → ℝ,
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (fun q : U ↦ f (q.1 0)) ∧
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (fun q : U ↦ h (q.1 1)) ∧
    ∀ (q : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q),
      g q v w = (f (q.1 0) + h (q.1 1)) * (v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1)

theorem isLiouvilleMetricForm_def {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (g : Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := U)) :
    IsLiouvilleMetricForm g =
      (∃ f h : ℝ → ℝ,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (fun q : U ↦ f (q.1 0)) ∧
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (fun q : U ↦ h (q.1 1)) ∧
        ∀ (q : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q),
          g q v w = (f (q.1 0) + h (q.1 1)) * (v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1)) := by
  rfl

theorem isLiouvilleMetricForm_iff {U : Opens (EuclideanSpace ℝ (Fin 2))}
    (g : Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := U)) :
    IsLiouvilleMetricForm g ↔
      ∃ f h : ℝ → ℝ,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (fun q : U ↦ f (q.1 0)) ∧
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (fun q : U ↦ h (q.1 1)) ∧
        ∀ (q : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q),
          g q v w = (f (q.1 0) + h (q.1 1)) * (v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1) := by
  rfl

/-- A `2`-dimensional smooth Riemannian manifold `(Q, g)` is locally a **Liouville metric**
(`ReebCosy.tex`, lines 1537–1540) if every point has an open neighborhood diffeomorphic to an
open set `U ⊆ ℝ²` where the metric pushes forward to Liouville form. -/
def IsLocalLiouvilleMetric {E H Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Q] [ChartedSpace H Q]
    [IsManifold I ∞ Q] (g : Manifold.ContMDiffNondegenerateMetric (I := I) (M := Q)) : Prop :=
  ∀ q₀ : Q, ∃ (V : Opens Q) (_ : q₀ ∈ V) (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (Φ : V ≃ₘ^∞⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ U)
    (gU : Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := U)),
    IsLiouvilleMetricForm gU ∧
    ∀ (x : V) (v w : TangentSpace I x),
      g x (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x w) =
        gU (Φ x) (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ x v)
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ x w)

/-- The open half-plane `M = {(x, y) ∈ ℝ² | x + y > 0}` (`ReebCosy.tex`, line 1541). -/
def liouvilleOpen : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{q : EuclideanSpace ℝ (Fin 2) | 0 < q 0 + q 1},
    isOpen_lt continuous_const
      ((EuclideanSpace.proj 0).continuous.add (EuclideanSpace.proj 1).continuous)⟩

@[simp]
theorem mem_liouvilleOpen_iff (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ liouvilleOpen ↔ 0 < q 0 + q 1 := by rfl

/-- The right half-plane `M' = {(u, v) ∈ ℝ² | u > 0}` (`ReebCosy.tex`, lines 1543–1544). -/
def halfPlaneOpen : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{q : EuclideanSpace ℝ (Fin 2) | 0 < q 0},
    isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous⟩

@[simp]
theorem mem_halfPlaneOpen_iff (q : EuclideanSpace ℝ (Fin 2)) :
    q ∈ halfPlaneOpen ↔ 0 < q 0 := by rfl

/-- Linear coordinate equivalence `(x, y) ↦ (x + y, x - y)` on `ℝ²` (`ReebCosy.tex`,
line 1543). -/
def liouvilleCoordCLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q ↦ !₂[q 0 + q 1, q 0 - q 1]
      map_add' := fun q₁ q₂ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c q ↦ by ext i; fin_cases i <;> simp <;> ring
      invFun := fun p ↦ !₂[(p 0 + p 1) / 2, (p 0 - p 1) / 2]
      left_inv := fun q ↦ by ext i; fin_cases i <;> simp
      right_inv := fun p ↦ by ext i; fin_cases i <;> simp <;> ring }

@[simp]
theorem liouvilleCoordCLE_apply (q : EuclideanSpace ℝ (Fin 2)) :
    liouvilleCoordCLE q = !₂[q 0 + q 1, q 0 - q 1] := by rfl

@[simp]
theorem liouvilleCoordCLE_symm_apply (p : EuclideanSpace ℝ (Fin 2)) :
    liouvilleCoordCLE.symm p = !₂[(p 0 + p 1) / 2, (p 0 - p 1) / 2] := by rfl

private theorem contMDiff_to_opens {U V : Opens (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ ∞ f) (hmap : ∀ q : U, f q.1 ∈ V) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun q : U ↦ (⟨f q.1, hmap q⟩ : V)) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff V]
  exact hf.contMDiff.comp contMDiff_subtype_val

/-- Smooth diffeomorphism `Φ : M ≃ₘ^∞ M'` given by `(x, y) ↦ (x + y, x - y)`
(`ReebCosy.tex`, line 1543). -/
def liouvilleDiffeomorph :
    liouvilleOpen ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ halfPlaneOpen where
  toFun q := ⟨liouvilleCoordCLE q.1, by
    change 0 < (liouvilleCoordCLE q.1) 0
    rw [liouvilleCoordCLE_apply]
    exact q.2⟩
  invFun p := ⟨liouvilleCoordCLE.symm p.1, by
    change 0 < (liouvilleCoordCLE.symm p.1) 0 + (liouvilleCoordCLE.symm p.1) 1
    rw [liouvilleCoordCLE_symm_apply]
    have hp : 0 < p.1 0 := p.2
    change 0 < (p.1 0 + p.1 1) / 2 + (p.1 0 - p.1 1) / 2
    linarith⟩
  left_inv q := Subtype.ext (liouvilleCoordCLE.left_inv q.1)
  right_inv p := Subtype.ext (liouvilleCoordCLE.right_inv p.1)
  contMDiff_toFun := contMDiff_to_opens liouvilleCoordCLE.contDiff fun q ↦ by
    change 0 < (liouvilleCoordCLE q.1) 0
    rw [liouvilleCoordCLE_apply]
    exact q.2
  contMDiff_invFun := contMDiff_to_opens liouvilleCoordCLE.symm.contDiff fun p ↦ by
    change 0 < (liouvilleCoordCLE.symm p.1) 0 + (liouvilleCoordCLE.symm p.1) 1
    rw [liouvilleCoordCLE_symm_apply]
    have hp : 0 < p.1 0 := p.2
    change 0 < (p.1 0 + p.1 1) / 2 + (p.1 0 - p.1 1) / 2
    linarith

@[simp]
theorem liouvilleDiffeomorph_apply (q : liouvilleOpen) :
    (liouvilleDiffeomorph q : EuclideanSpace ℝ (Fin 2)) = liouvilleCoordCLE q.1 := by rfl

@[simp]
theorem liouvilleDiffeomorph_symm_apply (p : halfPlaneOpen) :
    (liouvilleDiffeomorph.symm p : EuclideanSpace ℝ (Fin 2)) =
      liouvilleCoordCLE.symm p.1 := by rfl

theorem mfderiv_liouvilleDiffeomorph_symm_apply (p : halfPlaneOpen)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        liouvilleDiffeomorph.symm p v =
      liouvilleCoordCLE.symm (v : EuclideanSpace ℝ (Fin 2)) := by
  have hsub : MDiffAt (Subtype.val : liouvilleOpen → EuclideanSpace ℝ (Fin 2))
      (liouvilleDiffeomorph.symm p) :=
    contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _
  have hsymm : MDiffAt (liouvilleDiffeomorph.symm : halfPlaneOpen → liouvilleOpen) p :=
    liouvilleDiffeomorph.symm.contMDiff.mdifferentiable (by simp) p
  have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Subtype.val ∘ (liouvilleDiffeomorph.symm : halfPlaneOpen → liouvilleOpen)) p
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        Subtype.val (liouvilleDiffeomorph.symm p)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          liouvilleDiffeomorph.symm p)) :=
    hsub.hasMFDerivAt.comp p hsymm.hasMFDerivAt
  have heq : (Subtype.val ∘ (liouvilleDiffeomorph.symm : halfPlaneOpen → liouvilleOpen)) =
      (liouvilleCoordCLE.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∘
        Subtype.val := rfl
  have hsubp : MDiffAt (Subtype.val : halfPlaneOpen → EuclideanSpace ℝ (Fin 2)) p :=
    contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) p
  have h2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ((liouvilleCoordCLE.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ∘
        Subtype.val) p
      ((liouvilleCoordCLE.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          Subtype.val p)) :=
    (liouvilleCoordCLE.symm.toContinuousLinearMap.hasMFDerivAt).comp p hsubp.hasMFDerivAt
  rw [heq] at h1
  have hv := DFunLike.congr_fun (h1.mfderiv.symm.trans h2.mfderiv) v
  change (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      Subtype.val (liouvilleDiffeomorph.symm p))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        liouvilleDiffeomorph.symm p v) =
    liouvilleCoordCLE.symm
      ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        Subtype.val p) v) at hv
  rw [TauCeti.Manifold.mfderiv_subtype_val, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply] at hv
  exact hv

private theorem contMDiff_coord_proj (i : Fin 2) {U : Opens (EuclideanSpace ℝ (Fin 2))} :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (fun q : U ↦ q.1 i) :=
  ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    ℝ).contDiff.contMDiff).comp contMDiff_subtype_val

/-- Flat Euclidean Riemannian metric on any open subset `U ⊆ ℝ²`. -/
private def openFlatRiemannianMetric (U : Opens (EuclideanSpace ℝ (Fin 2))) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :=
  (TauCeti.Manifold.contMDiffRiemannianMetricOpen (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (n := ω) U).ofLE le_top

private theorem openFlatRiemannianMetric_inner (U : Opens (EuclideanSpace ℝ (Fin 2)))
    (q : U) (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    (openFlatRiemannianMetric U).inner q v w = v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1 := by
  rw [openFlatRiemannianMetric, Bundle.ContMDiffRiemannianMetric.ofLE_inner,
    TauCeti.Manifold.contMDiffRiemannianMetricOpen_inner,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  let vE : EuclideanSpace ℝ (Fin 2) := v
  let wE : EuclideanSpace ℝ (Fin 2) := w
  change innerSL ℝ vE wE = _
  rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm, vE, wE]

/-- Liouville Riemannian metric `g_M = (x + y) (dx² + dy²)` on `M = {x + y > 0}`
(`ReebCosy.tex`, line 1542). -/
def liouvilleRiemannianMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun q : liouvilleOpen ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :=
  (openFlatRiemannianMetric liouvilleOpen).rescale (fun q ↦ q.1 0 + q.1 1)
    ((contMDiff_coord_proj 0).add (contMDiff_coord_proj 1))
    (fun q ↦ (mem_liouvilleOpen_iff q.1).mp q.2)

@[simp]
theorem liouvilleRiemannianMetric_inner (q : liouvilleOpen)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    liouvilleRiemannianMetric.inner q v w =
      (q.1 0 + q.1 1) * (v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1) :=
  (Bundle.ContMDiffRiemannianMetric.rescale_inner
    (openFlatRiemannianMetric liouvilleOpen) (fun q : liouvilleOpen ↦ q.1 0 + q.1 1)
    ((contMDiff_coord_proj 0).add (contMDiff_coord_proj 1))
    (fun q ↦ (mem_liouvilleOpen_iff q.1).mp q.2) q v w).trans
    (congrArg (_ * ·) (openFlatRiemannianMetric_inner liouvilleOpen q v w))

/-- Nondegenerate Liouville metric `g_M = (x + y) (dx² + dy²)` on `M`. -/
def liouvilleMetric :
    Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := liouvilleOpen) :=
  liouvilleRiemannianMetric.toNondegenerateMetric

@[simp]
theorem liouvilleMetric_apply (q : liouvilleOpen)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    liouvilleMetric q v w =
      (q.1 0 + q.1 1) * (v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1) := by
  rw [liouvilleMetric, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    liouvilleRiemannianMetric_inner]

theorem isLiouvilleMetricForm_liouvilleMetric :
    IsLiouvilleMetricForm liouvilleMetric :=
  ⟨id, id, contMDiff_coord_proj 0, contMDiff_coord_proj 1, liouvilleMetric_apply⟩

theorem isLocalLiouvilleMetric_liouvilleMetric :
    IsLocalLiouvilleMetric liouvilleMetric := by
  intro _
  let V : Opens liouvilleOpen := ⊤
  let Φ : V ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ liouvilleOpen :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := by
        rw [← TauCeti.ContMDiff.subtypeVal_comp_iff V]
        exact contMDiff_id }
  refine ⟨V, trivial, liouvilleOpen, Φ, liouvilleMetric,
    isLiouvilleMetricForm_liouvilleMetric, fun x v w ↦ ?_⟩
  have hmf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ x =
      (TauCeti.Manifold.tangentSpaceOpenEquiv
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x).toContinuousLinearMap :=
    TauCeti.Manifold.mfderiv_subtype_val x
  rw [hmf, ContinuousLinearEquiv.coe_coe]
  rfl

/-- Pulled-back Liouville Riemannian metric `g_M' = (u / 2) (du² + dv²)` on `M' = {u > 0}`
(`ReebCosy.tex`, line 1544). -/
def halfPlaneRiemannianMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (EuclideanSpace ℝ (Fin 2))
      (fun p : halfPlaneOpen ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :=
  (openFlatRiemannianMetric halfPlaneOpen).rescale (fun p ↦ p.1 0 / 2)
    ((contMDiff_coord_proj 0).div_const 2) (fun p ↦ half_pos p.2)

@[simp]
theorem halfPlaneRiemannianMetric_inner (p : halfPlaneOpen)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    halfPlaneRiemannianMetric.inner p v w =
      (p.1 0 / 2) * (v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1) :=
  (Bundle.ContMDiffRiemannianMetric.rescale_inner
    (openFlatRiemannianMetric halfPlaneOpen) (fun p : halfPlaneOpen ↦ p.1 0 / 2)
    ((contMDiff_coord_proj 0).div_const 2) (fun p ↦ half_pos p.2) p v w).trans
    (congrArg (_ * ·) (openFlatRiemannianMetric_inner halfPlaneOpen p v w))

/-- Nondegenerate metric `g_M' = (u / 2) (du² + dv²)` on `M'`. -/
def halfPlaneMetric :
    Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := halfPlaneOpen) :=
  halfPlaneRiemannianMetric.toNondegenerateMetric

@[simp]
theorem halfPlaneMetric_apply (p : halfPlaneOpen)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    halfPlaneMetric p v w =
      (p.1 0 / 2) * (v.ofLp 0 * w.ofLp 0 + v.ofLp 1 * w.ofLp 1) := by
  rw [halfPlaneMetric, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    halfPlaneRiemannianMetric_inner]

theorem isLiouvilleMetricForm_halfPlaneMetric :
    IsLiouvilleMetricForm halfPlaneMetric :=
  ⟨(· / 2), fun _ ↦ 0, (contMDiff_coord_proj 0).div_const 2, contMDiff_const,
    fun q v w ↦ by rw [halfPlaneMetric_apply, add_zero]⟩

theorem injective_mfderiv_liouvilleDiffeomorph_symm (p : halfPlaneOpen) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) liouvilleDiffeomorph.symm p) := by
  intro v w hvw
  let vE : EuclideanSpace ℝ (Fin 2) := v
  let wE : EuclideanSpace ℝ (Fin 2) := w
  have h := congrArg liouvilleCoordCLE hvw
  rw [mfderiv_liouvilleDiffeomorph_symm_apply, mfderiv_liouvilleDiffeomorph_symm_apply] at h
  change liouvilleCoordCLE (liouvilleCoordCLE.symm vE) =
    liouvilleCoordCLE (liouvilleCoordCLE.symm wE) at h
  rw [liouvilleCoordCLE.apply_symm_apply, liouvilleCoordCLE.apply_symm_apply] at h
  exact h

theorem pullback_liouvilleRiemannianMetric_eq_halfPlaneRiemannianMetric :
    liouvilleRiemannianMetric.pullback liouvilleDiffeomorph.symm
        (liouvilleDiffeomorph.symm.contMDiff.of_le (by simp))
        injective_mfderiv_liouvilleDiffeomorph_symm =
      halfPlaneRiemannianMetric := by
  ext p v w
  let vE : EuclideanSpace ℝ (Fin 2) := v
  let wE : EuclideanSpace ℝ (Fin 2) := w
  have hv : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      liouvilleDiffeomorph.symm p v).ofLp = (liouvilleCoordCLE.symm vE).ofLp :=
    congrArg WithLp.ofLp (mfderiv_liouvilleDiffeomorph_symm_apply p v)
  have hw : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      liouvilleDiffeomorph.symm p w).ofLp = (liouvilleCoordCLE.symm wE).ofLp :=
    congrArg WithLp.ofLp (mfderiv_liouvilleDiffeomorph_symm_apply p w)
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner, liouvilleRiemannianMetric_inner,
    halfPlaneRiemannianMetric_inner, hv, hw, liouvilleDiffeomorph_symm_apply,
    liouvilleCoordCLE_symm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change ((p.1 0 + p.1 1) / 2 + (p.1 0 - p.1 1) / 2) *
      (((vE.ofLp 0 + vE.ofLp 1) / 2) * ((wE.ofLp 0 + wE.ofLp 1) / 2) +
       ((vE.ofLp 0 - vE.ofLp 1) / 2) * ((wE.ofLp 0 - wE.ofLp 1) / 2)) =
    (p.1 0 / 2) * (vE.ofLp 0 * wE.ofLp 0 + vE.ofLp 1 * wE.ofLp 1)
  ring

/-- Potential function `V(x, y) = 3 x² + 2 x y + 3 y²` on `M` (`ReebCosy.tex`, line 1543). -/
def liouvillePotential : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), liouvilleOpen; ℝ⟯ :=
  ⟨fun q ↦ 3 * q.1 0 ^ 2 + 2 * q.1 0 * q.1 1 + 3 * q.1 1 ^ 2,
    (((contMDiff_const.mul ((contMDiff_coord_proj 0).pow 2)).add
      ((contMDiff_const.mul (contMDiff_coord_proj 0)).mul (contMDiff_coord_proj 1))).add
      (contMDiff_const.mul ((contMDiff_coord_proj 1).pow 2)))⟩

@[simp]
theorem liouvillePotential_apply (q : liouvilleOpen) :
    liouvillePotential q = 3 * q.1 0 ^ 2 + 2 * q.1 0 * q.1 1 + 3 * q.1 1 ^ 2 := by rfl

/-- Pulled-back potential `V'(u, v) = 2 u² + v²` on `M'` (`ReebCosy.tex`, line 1549). -/
def halfPlanePotential : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), halfPlaneOpen; ℝ⟯ :=
  ⟨fun p ↦ 2 * p.1 0 ^ 2 + p.1 1 ^ 2,
    (contMDiff_const.mul ((contMDiff_coord_proj 0).pow 2)).add
      ((contMDiff_coord_proj 1).pow 2)⟩

@[simp]
theorem halfPlanePotential_apply (p : halfPlaneOpen) :
    halfPlanePotential p = 2 * p.1 0 ^ 2 + p.1 1 ^ 2 := by rfl

theorem liouvillePotential_comp_symm (p : halfPlaneOpen) :
    liouvillePotential (liouvilleDiffeomorph.symm p) = halfPlanePotential p := by
  rw [liouvillePotential_apply, halfPlanePotential_apply]
  change 3 * (liouvilleCoordCLE.symm p.1) 0 ^ 2 +
      2 * (liouvilleCoordCLE.symm p.1) 0 * (liouvilleCoordCLE.symm p.1) 1 +
      3 * (liouvilleCoordCLE.symm p.1) 1 ^ 2 =
    2 * p.1 0 ^ 2 + p.1 1 ^ 2
  rw [liouvilleCoordCLE_symm_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- First coordinate function `u` on `M' = {u > 0}`. -/
def coordU : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), halfPlaneOpen; ℝ⟯ :=
  ⟨fun p ↦ p.1 0, contMDiff_coord_proj 0⟩

/-- Second coordinate function `v` on `M' = {u > 0}`. -/
def coordV : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), halfPlaneOpen; ℝ⟯ :=
  ⟨fun p ↦ p.1 1, contMDiff_coord_proj 1⟩

@[simp] theorem coordU_apply (p : halfPlaneOpen) : coordU p = p.1 0 := by rfl
@[simp] theorem coordV_apply (p : halfPlaneOpen) : coordV p = p.1 1 := by rfl

/-- Coordinate `1`-form `du` on `M'`. -/
def coordFormU : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) halfPlaneOpen ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 (SmoothForm.ofFunction coordU)

/-- Coordinate `1`-form `dv` on `M'`. -/
def coordFormV : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) halfPlaneOpen ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 (SmoothForm.ofFunction coordV)

theorem isClosed_coordFormU : coordFormU.IsClosed := isClosed_mextDerivₗ _
theorem isClosed_coordFormV : coordFormV.IsClosed := isClosed_mextDerivₗ _

private theorem mvfderiv_coord_proj (i : Fin 2) (p : halfPlaneOpen)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun q : halfPlaneOpen ↦ q.1 i) p v = v.ofLp i := by
  have heq : (fun q : halfPlaneOpen ↦ q.1 i) =
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) ∘ Subtype.val := rfl
  have hsub : MDiffAt (Subtype.val : halfPlaneOpen → EuclideanSpace ℝ (Fin 2)) p :=
    contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) p
  have hd : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ)
      (fun q : halfPlaneOpen ↦ q.1 i) p
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          Subtype.val p)) :=
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      ℝ).hasFDerivAt.hasMFDerivAt).comp p hsub.hasMFDerivAt
  rw [mvfderiv_apply_eq_mfderiv_apply, hd.mfderiv]
  change (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        Subtype.val p v) = v.ofLp i
  rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

theorem degreeOneEquiv_coordFormU (p : halfPlaneOpen)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    degreeOneEquiv coordFormU p v = v.ofLp 0 := by
  rw [coordFormU, degreeOneEquiv_mextDeriv_ofFunction]
  exact mvfderiv_coord_proj 0 p v

theorem degreeOneEquiv_coordFormV (p : halfPlaneOpen)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    degreeOneEquiv coordFormV p v = v.ofLp 1 := by
  rw [coordFormV, degreeOneEquiv_mextDeriv_ofFunction]
  exact mvfderiv_coord_proj 1 p v

@[simp]
theorem coordFormU_apply_vec (p : halfPlaneOpen)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    coordFormU.1 p ![v] = v.ofLp 0 := by
  rw [← degreeOneEquiv_apply_apply_vec, degreeOneEquiv_coordFormU]

@[simp]
theorem coordFormV_apply_vec (p : halfPlaneOpen)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    coordFormV.1 p ![v] = v.ofLp 1 := by
  rw [← degreeOneEquiv_apply_apply_vec, degreeOneEquiv_coordFormV]

/-- Coordinate vector field `∂_u` on `M'`. -/
def coordVecU :
    Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); EuclideanSpace ℝ (Fin 2),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : halfPlaneOpen → Type _)⟯ :=
  sharpOneForm halfPlaneMetric (((2⁻¹ : ℝ) • coordU) • coordFormU)

/-- Coordinate vector field `∂_v` on `M'`. -/
def coordVecV :
    Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); EuclideanSpace ℝ (Fin 2),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : halfPlaneOpen → Type _)⟯ :=
  sharpOneForm halfPlaneMetric (((2⁻¹ : ℝ) • coordU) • coordFormV)

theorem coordVecU_eq (p : halfPlaneOpen) :
    (coordVecU p : EuclideanSpace ℝ (Fin 2)) = !₂[1, 0] := by
  let eU : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
    (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
  change coordVecU p = eU
  rw [coordVecU, sharpOneForm_apply]
  apply (halfPlaneMetric.isInvertible p).injective
  rw [(halfPlaneMetric.isInvertible p).self_apply_inverse]
  ext v
  rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
    halfPlaneMetric_apply]
  change (2⁻¹ * p.1 0) * degreeOneEquiv coordFormU p v =
    (p.1 0 / 2) * (eU.ofLp 0 * v.ofLp 0 + eU.ofLp 1 * v.ofLp 1)
  rw [degreeOneEquiv_coordFormU]
  simp only [eU, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
  ring

theorem coordVecV_eq (p : halfPlaneOpen) :
    (coordVecV p : EuclideanSpace ℝ (Fin 2)) = !₂[0, 1] := by
  let eV : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
    (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))
  change coordVecV p = eV
  rw [coordVecV, sharpOneForm_apply]
  apply (halfPlaneMetric.isInvertible p).injective
  rw [(halfPlaneMetric.isInvertible p).self_apply_inverse]
  ext v
  rw [SmoothForm.degreeOneEquiv_smul_contMDiffMap, ContMDiffSection.smul_apply,
    halfPlaneMetric_apply]
  change (2⁻¹ * p.1 0) * degreeOneEquiv coordFormV p v =
    (p.1 0 / 2) * (eV.ofLp 0 * v.ofLp 0 + eV.ofLp 1 * v.ofLp 1)
  rw [degreeOneEquiv_coordFormV]
  simp only [eV, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add]
  ring

@[simp] theorem coordVecU_ofLp_zero (p : halfPlaneOpen) : (coordVecU p).ofLp 0 = 1 := by
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (coordVecU_eq p)

@[simp] theorem coordVecU_ofLp_one (p : halfPlaneOpen) : (coordVecU p).ofLp 1 = 0 := by
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (coordVecU_eq p)

@[simp] theorem coordVecV_ofLp_zero (p : halfPlaneOpen) : (coordVecV p).ofLp 0 = 0 := by
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) (coordVecV_eq p)

@[simp] theorem coordVecV_ofLp_one (p : halfPlaneOpen) : (coordVecV p).ofLp 1 = 1 := by
  simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) (coordVecV_eq p)

@[simp]
theorem flatVectorField_coordVecU :
    flatVectorField halfPlaneMetric coordVecU = ((2⁻¹ : ℝ) • coordU) • coordFormU := by
  simp [coordVecU]

@[simp]
theorem flatVectorField_coordVecV :
    flatVectorField halfPlaneMetric coordVecV = ((2⁻¹ : ℝ) • coordU) • coordFormV := by
  simp [coordVecV]

theorem evalVectorField_coordFormU_coordVecU (p : halfPlaneOpen) :
    evalVectorField coordFormU coordVecU p = 1 := by
  rw [evalVectorField_apply, degreeOneEquiv_coordFormU, coordVecU_ofLp_zero]

theorem evalVectorField_coordFormU_coordVecV (p : halfPlaneOpen) :
    evalVectorField coordFormU coordVecV p = 0 := by
  rw [evalVectorField_apply, degreeOneEquiv_coordFormU, coordVecV_ofLp_zero]

theorem evalVectorField_coordFormV_coordVecU (p : halfPlaneOpen) :
    evalVectorField coordFormV coordVecU p = 0 := by
  rw [evalVectorField_apply, degreeOneEquiv_coordFormV, coordVecU_ofLp_one]

theorem evalVectorField_coordFormV_coordVecV (p : halfPlaneOpen) :
    evalVectorField coordFormV coordVecV p = 1 := by
  rw [evalVectorField_apply, degreeOneEquiv_coordFormV, coordVecV_ofLp_one]

theorem sharpOneForm_coordFormU_apply (p : halfPlaneOpen) :
    sharpOneForm halfPlaneMetric coordFormU p = (2 / p.1 0) • coordVecU p := by
  rw [sharpOneForm_apply]
  apply (halfPlaneMetric.isInvertible p).injective
  rw [(halfPlaneMetric.isInvertible p).self_apply_inverse, map_smul]
  ext v
  rw [degreeOneEquiv_coordFormU, smul_apply, halfPlaneMetric_apply]
  have hp : 0 < p.1 0 := p.2
  simp only [coordVecU_ofLp_zero, coordVecU_ofLp_one, one_mul, zero_mul, add_zero, smul_eq_mul]
  field_simp [hp.ne']

theorem sharpOneForm_coordFormV_apply (p : halfPlaneOpen) :
    sharpOneForm halfPlaneMetric coordFormV p = (2 / p.1 0) • coordVecV p := by
  rw [sharpOneForm_apply]
  apply (halfPlaneMetric.isInvertible p).injective
  rw [(halfPlaneMetric.isInvertible p).self_apply_inverse, map_smul]
  ext v
  rw [degreeOneEquiv_coordFormV, smul_apply, halfPlaneMetric_apply]
  have hp : 0 < p.1 0 := p.2
  simp only [coordVecV_ofLp_zero, coordVecV_ofLp_one, zero_mul, one_mul, zero_add, smul_eq_mul]
  field_simp [hp.ne']

private theorem tangentSpace_halfPlane_decomp (p : halfPlaneOpen)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    v = v.ofLp 0 • coordVecU p + v.ofLp 1 • coordVecV p := by
  apply WithLp.equiv 2 (Fin 2 → ℝ) |>.injective
  ext i
  change v.ofLp i = v.ofLp 0 * (coordVecU p).ofLp i + v.ofLp 1 * (coordVecV p).ofLp i
  fin_cases i <;> simp

/-- Coordinate partial derivative `∂_u f` on `M'`. -/
def partialU (f : halfPlaneOpen → ℝ) (p : halfPlaneOpen) : ℝ :=
  mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p (coordVecU p)

/-- Coordinate partial derivative `∂_v f` on `M'`. -/
def partialV (f : halfPlaneOpen → ℝ) (p : halfPlaneOpen) : ℝ :=
  mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p (coordVecV p)

theorem partialU_eq (f : halfPlaneOpen → ℝ) (p : halfPlaneOpen) :
    partialU f p = mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p (coordVecU p) := by rfl

theorem partialV_eq (f : halfPlaneOpen → ℝ) (p : halfPlaneOpen) :
    partialV f p = mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p (coordVecV p) := by rfl

theorem mextDeriv_ofFunction_halfPlane
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), halfPlaneOpen; ℝ⟯)
    (p : halfPlaneOpen) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f p v =
      v.ofLp 0 * partialU f p + v.ofLp 1 * partialV f p := by
  conv_lhs => rw [tangentSpace_halfPlane_decomp p v, map_add, map_smul, map_smul]
  rfl

theorem dualMetric_halfPlaneMetric_apply (p : halfPlaneOpen)
    (α β : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p →L[ℝ] ℝ) :
    dualMetric halfPlaneMetric p α β =
      (2 / p.1 0) * (α (coordVecU p) * β (coordVecU p) + α (coordVecV p) * β (coordVecV p)) := by
  let u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p :=
    ((2 / p.1 0) * α (coordVecU p)) • coordVecU p +
      ((2 / p.1 0) * α (coordVecV p)) • coordVecV p
  have hinv : (halfPlaneMetric p).inverse α = u := by
    apply (halfPlaneMetric.isInvertible p).injective
    rw [(halfPlaneMetric.isInvertible p).self_apply_inverse]
    ext v
    rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
      halfPlaneMetric_apply, halfPlaneMetric_apply]
    have hp : 0 < p.1 0 := p.2
    simp only [coordVecU_ofLp_zero, coordVecU_ofLp_one, coordVecV_ofLp_zero, coordVecV_ofLp_one,
      one_mul, zero_mul, add_zero, zero_add, smul_eq_mul]
    conv_lhs => rw [tangentSpace_halfPlane_decomp p v, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    field_simp [hp.ne']
  rw [dualMetric_def, hinv, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

theorem evalForms_dualMetricTensor_uu (p : halfPlaneOpen) :
    evalForms (dualMetricTensor halfPlaneMetric) ![coordFormU, coordFormU] p = 2 / p.1 0 := by
  simp [dualMetric_halfPlaneMetric_apply]

theorem evalForms_dualMetricTensor_uv (p : halfPlaneOpen) :
    evalForms (dualMetricTensor halfPlaneMetric) ![coordFormU, coordFormV] p = 0 := by
  simp [dualMetric_halfPlaneMetric_apply]

theorem evalForms_dualMetricTensor_vu (p : halfPlaneOpen) :
    evalForms (dualMetricTensor halfPlaneMetric) ![coordFormV, coordFormU] p = 0 := by
  simp [dualMetric_halfPlaneMetric_apply]

theorem evalForms_dualMetricTensor_vv (p : halfPlaneOpen) :
    evalForms (dualMetricTensor halfPlaneMetric) ![coordFormV, coordFormV] p = 2 / p.1 0 := by
  simp [dualMetric_halfPlaneMetric_apply]

/-- Mechanical Hamiltonian `H(u, v, p_u, p_v) = (p_u² + p_v²) / u + 2 u² + v²` on `T*M'`
(`ReebCosy.tex`, line 1585). -/
def halfPlaneHamiltonian :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) halfPlaneOpen; ℝ⟯ :=
  mechanicalHamiltonian halfPlaneMetric halfPlanePotential

theorem halfPlaneHamiltonian_apply
    (α : CotangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) halfPlaneOpen) :
    halfPlaneHamiltonian α =
      (α.2 (coordVecU α.proj) ^ 2 + α.2 (coordVecV α.proj) ^ 2) / α.proj.1 0 +
        2 * α.proj.1 0 ^ 2 + α.proj.1 1 ^ 2 := by
  rw [halfPlaneHamiltonian, mechanicalHamiltonian_apply, dualMetric_halfPlaneMetric_apply,
    halfPlanePotential_apply]
  ring

end LiouvilleSetup

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-! ### Section 7.2: Levi-Civita connection, Christoffel symbols, and `covDerivOneForm` on `M'` -/

section LeviCivitaAndCovDeriv

theorem mlieBracket_coordVecU_coordVecV (p : halfPlaneOpen) :
    mlieBracket I2 coordVecU coordVecV p = 0 := by
  have hU : (mextDerivₗ I2 1 coordFormU).1 p ![coordVecU p, coordVecV p] = 0 := by
    rw [(isClosed_iff_mextDerivₗ_eq_zero _).mp isClosed_coordFormU]; rfl
  have hV : (mextDerivₗ I2 1 coordFormV).1 p ![coordVecU p, coordVecV p] = 0 := by
    rw [(isClosed_iff_mextDerivₗ_eq_zero _).mp isClosed_coordFormV]; rfl
  rw [mextDerivₗ_apply, SmoothForm.mextDeriv_apply_one
      (coordVecU.contMDiff.mdifferentiableAt (by simp))
      (coordVecV.contMDiff.mdifferentiableAt (by simp))] at hU hV
  have hUV0 : (fun y : halfPlaneOpen ↦ coordFormU.1 y ![coordVecV y]) = fun _ ↦ (0 : ℝ) := by
    ext y; simp
  have hUU1 : (fun y : halfPlaneOpen ↦ coordFormU.1 y ![coordVecU y]) = fun _ ↦ (1 : ℝ) := by
    ext y; simp
  have hVV1 : (fun y : halfPlaneOpen ↦ coordFormV.1 y ![coordVecV y]) = fun _ ↦ (1 : ℝ) := by
    ext y; simp
  have hVU0 : (fun y : halfPlaneOpen ↦ coordFormV.1 y ![coordVecU y]) = fun _ ↦ (0 : ℝ) := by
    ext y; simp
  rw [hUV0, hUU1, mvfderiv_const (0 : ℝ), mvfderiv_const (1 : ℝ)] at hU
  rw [hVV1, hVU0, mvfderiv_const (1 : ℝ), mvfderiv_const (0 : ℝ)] at hV
  simp only [zero_apply, sub_zero, zero_sub, neg_eq_zero] at hU hV
  rw [← degreeOneEquiv_apply_apply_vec, degreeOneEquiv_coordFormU] at hU
  rw [← degreeOneEquiv_apply_apply_vec, degreeOneEquiv_coordFormV] at hV
  apply WithLp.equiv 2 (Fin 2 → ℝ) |>.injective
  ext i
  change (mlieBracket I2 coordVecU coordVecV p).ofLp i = 0
  fin_cases i <;> [exact hU; exact hV]

private def openFlatMetric :
    Manifold.ContMDiffNondegenerateMetric (I := I2) (M := halfPlaneOpen) :=
  (openFlatRiemannianMetric halfPlaneOpen).toNondegenerateMetric

private theorem openFlatMetric_apply (q : halfPlaneOpen) (a b : TangentSpace I2 q) :
    openFlatMetric q a b = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 := by
  rw [openFlatMetric, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    openFlatRiemannianMetric_inner]

private theorem openFlat_leviCivita_zero
    (Y : Cₛ^∞⟮I2; E2, (TangentSpace I2 : halfPlaneOpen → Type _)⟯)
    (hY : Y = coordVecU ∨ Y = coordVecV) (p : halfPlaneOpen) (v : TangentSpace I2 p) :
    let _ : RiemannianBundle (fun q : halfPlaneOpen ↦ TangentSpace I2 q) :=
      ⟨(openFlatRiemannianMetric halfPlaneOpen).toRiemannianMetric⟩
    let _ : IsContMDiffRiemannianBundle I2 1 E2 (fun q : halfPlaneOpen ↦ TangentSpace I2 q) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    CovariantDerivative.leviCivitaConnection I2 halfPlaneOpen Y p v = 0 := by
  intro _ _
  have hflat : ∀ (q : halfPlaneOpen) (a b : TangentSpace I2 q),
      openFlatMetric q a b = inner ℝ a b := fun q a b ↦
    Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply
      (openFlatRiemannianMetric halfPlaneOpen) q a b
  rw [← openFlatMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner hflat
    (Y.contMDiff.mdifferentiableAt (by simp)) v]
  let w := openFlatMetric.leviCivitaConnection Y p v
  have hpair (A B C : Cₛ^∞⟮I2; E2, (TangentSpace I2 : halfPlaneOpen → Type _)⟯)
      (hA : A = coordVecU ∨ A = coordVecV) (hB : B = coordVecU ∨ B = coordVecV)
      (hC : C = coordVecU ∨ C = coordVecV) :
      openFlatMetric p (openFlatMetric.leviCivitaConnection B p (A p)) (C p) = 0 := by
    have hk := openFlatMetric.two_apply_leviCivitaConnection_eq_koszul
      (A.contMDiff.mdifferentiableAt (by simp))
      (B.contMDiff.mdifferentiableAt (by simp))
      (C.contMDiff.mdifferentiableAt (by simp)) (x := p)
    rw [openFlatMetric.koszul_apply] at hk
    have hconst : ∀ (P Q : Cₛ^∞⟮I2; E2, (TangentSpace I2 : halfPlaneOpen → Type _)⟯),
        (P = coordVecU ∨ P = coordVecV) → (Q = coordVecU ∨ Q = coordVecV) →
          ∃ c : ℝ, (fun y : halfPlaneOpen ↦ openFlatMetric y (P y) (Q y)) = fun _ ↦ c := by
      rintro P Q (rfl | rfl) (rfl | rfl)
      · exact ⟨1, funext fun y ↦ by rw [openFlatMetric_apply]; simp⟩
      · exact ⟨0, funext fun y ↦ by rw [openFlatMetric_apply]; simp⟩
      · exact ⟨0, funext fun y ↦ by rw [openFlatMetric_apply]; simp⟩
      · exact ⟨1, funext fun y ↦ by rw [openFlatMetric_apply]; simp⟩
    have hbr : ∀ (P Q : Cₛ^∞⟮I2; E2, (TangentSpace I2 : halfPlaneOpen → Type _)⟯),
        (P = coordVecU ∨ P = coordVecV) → (Q = coordVecU ∨ Q = coordVecV) →
          mlieBracket I2 P Q p = 0 := by
      rintro P Q (rfl | rfl) (rfl | rfl)
      · simp [mlieBracket_self]
      · exact mlieBracket_coordVecU_coordVecV p
      · rw [VectorField.mlieBracket_swap, Pi.neg_apply, mlieBracket_coordVecU_coordVecV, neg_zero]
      · simp [mlieBracket_self]
    obtain ⟨c1, hc1⟩ := hconst B C hB hC
    obtain ⟨c2, hc2⟩ := hconst C A hC hA
    obtain ⟨c3, hc3⟩ := hconst A B hA hB
    have hd1 : mvfderiv I2 (fun y : halfPlaneOpen ↦ openFlatMetric y (B y) (C y)) p (A p) = 0 := by
      rw [hc1, mvfderiv_const c1, zero_apply]
    have hd2 : mvfderiv I2 (fun y : halfPlaneOpen ↦ openFlatMetric y (C y) (A y)) p (B p) = 0 := by
      rw [hc2, mvfderiv_const c2, zero_apply]
    have hd3 : mvfderiv I2 (fun y : halfPlaneOpen ↦ openFlatMetric y (A y) (B y)) p (C p) = 0 := by
      rw [hc3, mvfderiv_const c3, zero_apply]
    rw [hd1, hd2, hd3, hbr A B hA hB, hbr A C hA hC, hbr B C hB hC] at hk
    simp only [ContinuousLinearMap.map_zero, zero_apply, add_zero, sub_zero] at hk
    linarith
  have hvw : ∀ C : Cₛ^∞⟮I2; E2, (TangentSpace I2 : halfPlaneOpen → Type _)⟯,
      (C = coordVecU ∨ C = coordVecV) → openFlatMetric p w (C p) = 0 := fun C hC ↦ by
    have hv_eq : v = v.ofLp 0 • coordVecU p + v.ofLp 1 • coordVecV p :=
      tangentSpace_halfPlane_decomp p v
    change openFlatMetric p (openFlatMetric.leviCivitaConnection Y p v) (C p) = 0
    rw [hv_eq, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hpair coordVecU Y C (Or.inl rfl) hY hC, hpair coordVecV Y C (Or.inr rfl) hY hC]
    ring
  have hwU := hvw coordVecU (Or.inl rfl)
  have hwV := hvw coordVecV (Or.inr rfl)
  rw [openFlatMetric_apply] at hwU hwV
  simp only [coordVecU_ofLp_zero, coordVecU_ofLp_one, coordVecV_ofLp_zero, coordVecV_ofLp_one,
    mul_one, mul_zero, add_zero, zero_add] at hwU hwV
  apply WithLp.equiv 2 (Fin 2 → ℝ) |>.injective
  ext i
  change w.ofLp i = 0
  fin_cases i <;> [exact hwU; exact hwV]

private theorem halfPlaneMetric_leviCivita_coord_aux
    (Y : Cₛ^∞⟮I2; E2, (TangentSpace I2 : halfPlaneOpen → Type _)⟯)
    (hY : Y = coordVecU ∨ Y = coordVecV) (p : halfPlaneOpen) (v : TangentSpace I2 p) :
    halfPlaneMetric.leviCivitaConnection Y p v =
      (1 / (2 * p.1 0)) • (v.ofLp 0 • Y p + (Y p).ofLp 0 • v -
        ((Y p).ofLp 0 * v.ofLp 0 + (Y p).ofLp 1 * v.ofLp 1) • coordVecU p) := by
  let _ : RiemannianBundle (fun q : halfPlaneOpen ↦ TangentSpace I2 q) :=
    ⟨halfPlaneRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I2 ∞ E2 (fun q : halfPlaneOpen ↦ TangentSpace I2 q) :=
    Bundle.instIsContMDiffRiemannianBundle halfPlaneRiemannianMetric
  let _ : IsContMDiffRiemannianBundle I2 1 E2 (fun q : halfPlaneOpen ↦ TangentSpace I2 q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hg : ∀ (q : halfPlaneOpen) (a b : TangentSpace I2 q),
      halfPlaneMetric q a b = inner ℝ a b := fun q a b ↦
    (halfPlaneMetric_apply q a b).trans (halfPlaneRiemannianMetric_inner q a b).symm
  have hres := Bundle.ContMDiffRiemannianMetric.leviCivitaConnection_rescale_apply
    (openFlatRiemannianMetric halfPlaneOpen) (by simp)
    ((contMDiff_coord_proj 0).div_const 2) (fun q ↦ half_pos q.2)
    (Y.contMDiff.mdifferentiableAt (by simp)) v
  rw [halfPlaneMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner hg
    (Y.contMDiff.mdifferentiableAt (by simp)) v,
    show CovariantDerivative.leviCivitaConnection I2 halfPlaneOpen Y p v = _ from hres,
    openFlat_leviCivita_zero Y hY p v, zero_add]
  let _ : RiemannianBundle (fun q : halfPlaneOpen ↦ TangentSpace I2 q) :=
    ⟨(openFlatRiemannianMetric halfPlaneOpen).toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I2 1 E2 (fun q : halfPlaneOpen ↦ TangentSpace I2 q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hflat (a b : TangentSpace I2 p) :
      inner ℝ a b = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 :=
    openFlatRiemannianMetric_inner halfPlaneOpen p a b
  have hdf (w : TangentSpace I2 p) :
      mvfderiv I2 (fun q : halfPlaneOpen ↦ q.1 0 / 2) p w = w.ofLp 0 / 2 := by
    have hsm : (fun q : halfPlaneOpen ↦ q.1 0 / 2) = (2⁻¹ : ℝ) • fun q : halfPlaneOpen ↦ q.1 0 :=
      funext fun q ↦ by simp [Pi.smul_apply, div_eq_inv_mul]
    rw [hsm, mvfderiv_const_smul_field, smul_apply, mvfderiv_coord_proj, smul_eq_mul]; ring
  have hgrad : TauCeti.Manifold.mgradient I2 (fun q : halfPlaneOpen ↦ q.1 0 / 2) p =
      (2⁻¹ : ℝ) • coordVecU p := by
    symm; rw [TauCeti.Manifold.eq_mgradient_iff]; intro w
    rw [real_inner_smul_left, hflat]; simp [hdf w]; ring
  rw [TauCeti.Manifold.conformalConnectionTensor_apply, hgrad, hdf v, hdf (Y p), hflat (Y p) v]
  have hp : 0 < p.1 0 := p.2
  apply WithLp.equiv 2 (Fin 2 → ℝ) |>.injective; ext i
  change (2 * (p.1 0 / 2))⁻¹ * ((v.ofLp 0 / 2) * (Y p).ofLp i + ((Y p).ofLp 0 / 2) * v.ofLp i -
      ((Y p).ofLp 0 * v.ofLp 0 + (Y p).ofLp 1 * v.ofLp 1) * (2⁻¹ * (coordVecU p).ofLp i)) =
    (1 / (2 * p.1 0)) * (v.ofLp 0 * (Y p).ofLp i + (Y p).ofLp 0 * v.ofLp i -
      ((Y p).ofLp 0 * v.ofLp 0 + (Y p).ofLp 1 * v.ofLp 1) * (coordVecU p).ofLp i)
  field_simp [hp.ne']

/-- Explicit Levi-Civita covariant derivative of `∂_u` on `(M', g_M')` (`ReebCosy.tex`,
Section 7): `∇_v ∂_u = (1 / (2 u)) v`. -/
theorem halfPlaneMetric_leviCivita_coordVecU (p : halfPlaneOpen) (v : TangentSpace I2 p) :
    halfPlaneMetric.leviCivitaConnection coordVecU p v = (1 / (2 * p.1 0)) • v := by
  rw [halfPlaneMetric_leviCivita_coord_aux coordVecU (Or.inl rfl) p v]
  simp only [coordVecU_ofLp_zero, coordVecU_ofLp_one, one_smul, one_mul, zero_mul, add_zero]
  rw [add_sub_cancel_left]

/-- Explicit Levi-Civita covariant derivative of `∂_v` on `(M', g_M')` (`ReebCosy.tex`,
Section 7): `∇_v ∂_v = (1 / (2 u)) (v_u ∂_v - v_v ∂_u)`. -/
theorem halfPlaneMetric_leviCivita_coordVecV (p : halfPlaneOpen) (v : TangentSpace I2 p) :
    halfPlaneMetric.leviCivitaConnection coordVecV p v =
      (1 / (2 * p.1 0)) • (v.ofLp 0 • coordVecV p - v.ofLp 1 • coordVecU p) := by
  rw [halfPlaneMetric_leviCivita_coord_aux coordVecV (Or.inr rfl) p v]
  simp only [coordVecV_ofLp_zero, coordVecV_ofLp_one, zero_smul, add_zero, zero_mul, one_mul,
    zero_add]

@[simp]
theorem christoffel_uu (p : halfPlaneOpen) :
    halfPlaneMetric.leviCivitaConnection coordVecU p (coordVecU p) =
      (1 / (2 * p.1 0)) • coordVecU p :=
  halfPlaneMetric_leviCivita_coordVecU p (coordVecU p)

@[simp]
theorem christoffel_vu (p : halfPlaneOpen) :
    halfPlaneMetric.leviCivitaConnection coordVecU p (coordVecV p) =
      (1 / (2 * p.1 0)) • coordVecV p :=
  halfPlaneMetric_leviCivita_coordVecU p (coordVecV p)

@[simp]
theorem christoffel_uv (p : halfPlaneOpen) :
    halfPlaneMetric.leviCivitaConnection coordVecV p (coordVecU p) =
      (1 / (2 * p.1 0)) • coordVecV p := by
  rw [halfPlaneMetric_leviCivita_coordVecV]
  simp

@[simp]
theorem christoffel_vv (p : halfPlaneOpen) :
    halfPlaneMetric.leviCivitaConnection coordVecV p (coordVecV p) =
      -(1 / (2 * p.1 0)) • coordVecU p := by
  rw [halfPlaneMetric_leviCivita_coordVecV]
  simp [neg_smul]

/-- Smooth scalar function `1 / (2 u)` on `M'`. -/
def invTwoU : C^∞⟮I2, halfPlaneOpen; ℝ⟯ :=
  ⟨fun p ↦ (2 * p.1 0)⁻¹,
    (contMDiff_const.mul (contMDiff_coord_proj 0)).inv₀ fun p ↦
      mul_ne_zero two_ne_zero (mem_halfPlaneOpen_iff p.1 |>.mp p.2).ne'⟩

@[simp] theorem invTwoU_apply (p : halfPlaneOpen) : invTwoU p = (2 * p.1 0)⁻¹ := by rfl

private theorem halfPlane_oneForm_ext {α β : SmoothForm I2 halfPlaneOpen ℝ 1}
    (hu : ∀ p, evalVectorField α coordVecU p = evalVectorField β coordVecU p)
    (hv : ∀ p, evalVectorField α coordVecV p = evalVectorField β coordVecV p) :
    α = β := by
  apply degreeOneEquiv.injective
  ext p v
  conv_lhs => rw [tangentSpace_halfPlane_decomp p v, map_add, map_smul, map_smul]
  conv_rhs => rw [tangentSpace_halfPlane_decomp p v, map_add, map_smul, map_smul]
  have hu' := hu p
  have hv' := hv p
  rw [evalVectorField_apply, evalVectorField_apply] at hu' hv'
  rw [hu', hv']

private theorem eval_covDerivOneForm_const
    (X Z : Cₛ^∞⟮I2; E2, (TangentSpace I2 : halfPlaneOpen → Type _)⟯)
    (α : SmoothForm I2 halfPlaneOpen ℝ 1) {c : ℝ}
    (hc : ∀ y, evalVectorField α Z y = c) (p : halfPlaneOpen) :
    evalVectorField (covDerivOneForm halfPlaneMetric X α) Z p =
      -degreeOneEquiv α p (halfPlaneMetric.leviCivitaConnection Z p (X p)) := by
  rw [evalVectorField_covDerivOneForm]
  have hfn : (evalVectorField α Z : halfPlaneOpen → ℝ) = fun _ ↦ c := funext hc
  rw [hfn, mvfderiv_const c, zero_apply, zero_sub]

@[simp]
theorem covDerivOneForm_coordVecU_coordFormU :
    covDerivOneForm halfPlaneMetric coordVecU coordFormU = -invTwoU • coordFormU := by
  refine halfPlane_oneForm_ext (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [eval_covDerivOneForm_const _ _ _ evalVectorField_coordFormU_coordVecU, christoffel_uu,
      map_smul, degreeOneEquiv_coordFormU]
    simp
  · rw [eval_covDerivOneForm_const _ _ _ evalVectorField_coordFormU_coordVecV, christoffel_uv,
      map_smul, degreeOneEquiv_coordFormU]
    simp

@[simp]
theorem covDerivOneForm_coordVecU_coordFormV :
    covDerivOneForm halfPlaneMetric coordVecU coordFormV = -invTwoU • coordFormV := by
  refine halfPlane_oneForm_ext (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [eval_covDerivOneForm_const _ _ _ evalVectorField_coordFormV_coordVecU, christoffel_uu,
      map_smul, degreeOneEquiv_coordFormV]
    simp
  · rw [eval_covDerivOneForm_const _ _ _ evalVectorField_coordFormV_coordVecV, christoffel_uv,
      map_smul, degreeOneEquiv_coordFormV]
    simp

@[simp]
theorem covDerivOneForm_coordVecV_coordFormU :
    covDerivOneForm halfPlaneMetric coordVecV coordFormU = invTwoU • coordFormV := by
  refine halfPlane_oneForm_ext (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [eval_covDerivOneForm_const _ _ _ evalVectorField_coordFormU_coordVecU, christoffel_vu,
      map_smul, degreeOneEquiv_coordFormU]
    simp
  · rw [eval_covDerivOneForm_const _ _ _ evalVectorField_coordFormU_coordVecV, christoffel_vv,
      map_smul, degreeOneEquiv_coordFormU]
    simp

@[simp]
theorem covDerivOneForm_coordVecV_coordFormV :
    covDerivOneForm halfPlaneMetric coordVecV coordFormV = -invTwoU • coordFormU := by
  refine halfPlane_oneForm_ext (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [eval_covDerivOneForm_const _ _ _ evalVectorField_coordFormV_coordVecU, christoffel_vu,
      map_smul, degreeOneEquiv_coordFormV]
    simp
  · rw [eval_covDerivOneForm_const _ _ _ evalVectorField_coordFormV_coordVecV, christoffel_vv,
      map_smul, degreeOneEquiv_coordFormV]
    simp

end LeviCivitaAndCovDeriv

end Papers.arxiv_2607_17407
