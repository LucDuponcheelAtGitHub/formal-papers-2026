module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anıl Zenginoğlu, Sebastiano Bernuzzi,
   Andrea Nützi, "Semilinear wave equations in homothetic hyperboloidal coordinates and tail
   decay", arXiv:2608.08863 (v1), https://arxiv.org/abs/2608.08863. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.ConformalRescale
public import Papers.arxiv_2608_08863.Defs
import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Semilinear Wave Equation and Conformal Transformation

Formalization of Section II ("Semilinear wave equation and conformal transformation") of
`arXiv:2608.08863v1` under standard Lean axioms:
- Minkowski metric geometry, scalar flatness, Lorentzian gradient and d'Alembertian bridge to
  `minkowskiWaveOp = -∂_t² + Δ`, and spherical-coordinate decomposition.
- Stress-energy tensor `T`, conserved energy current `J`, pointwise local energy conservation,
  global energy conservation for regular focusing solutions (with bounded-time locally compactly
  supported corollaries and a non-zero Talenti instanton witness), and indefiniteness of the
  focusing energy.
- Conformal rescaling `g = Ω² η` in `n` and `4` spacetime dimensions: Yamabe operator
  conformal covariance, conformal scalar curvature formula, and equivalence of the physical and
  conformal semilinear wave equations (including conformal invariance for `p = 3`).
-/

public section
noncomputable section
namespace Papers.arxiv_2608_08863
open Bundle FiberBundle InnerProductSpace Laplacian Manifold MeasureTheory Real TauCeti
open TauCeti.Manifold
open scoped ContDiff Gradient InnerProductSpace Manifold Topology

private local instance instFactFinrankSpace3CW : Fact (Module.finrank ℝ Space3 = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2
local notation "Sp4" => ℝ × Space3

/-! ### 1. Minkowski Metric Geometry, d'Alembertian Bridge, and Spherical Form -/

section MinkowskiGeometry

private theorem minkowskiMetric_apply' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p u v : ℝ × E) :
    minkowskiMetric p u v = -(u.1 * v.1) + ⟪u.2, v.2⟫_ℝ :=
  minkowskiMetric_apply p u v

/-- Equivalence between `minkowskiMetric` on `ℝ × E` and the constant nondegenerate metric
defined by `minkowskiBilinCLM` (evaluated via `WithLp.equiv 2 (ℝ × E)`). -/
theorem minkowskiMetric_eq_constNondegenerateMetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ∃ (B : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) →L[ℝ] ℝ)
      (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate),
      ∀ (p u v : ℝ × E),
        minkowskiMetric p u v =
          constNondegenerateMetric B hsymm hnd (WithLp.toLp 2 p)
            (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  let e : WithLp 2 (ℝ × E) ≃L[ℝ] ℝ × E := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
  let B : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) →L[ℝ] ℝ :=
    ((minkowskiBilinCLM (E := E)).comp e.toContinuousLinearMap).flip.comp e.toContinuousLinearMap
  have hB_apply (u v : WithLp 2 (ℝ × E)) : B u v = minkowskiBilinCLM (e u) (e v) := by
    simp only [B, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [← ContinuousLinearMap.toBilinForm_apply, minkowskiBilinCLM_isSymm.eq]; rfl
  have hsymm : B.toBilinForm.IsSymm := ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, hB_apply]
    rw [← ContinuousLinearMap.toBilinForm_apply, minkowskiBilinCLM_isSymm.eq]; rfl⟩
  have hnd : B.toBilinForm.Nondegenerate := by
    have hsep : ∀ u : WithLp 2 (ℝ × E), (∀ v, B.toBilinForm u v = 0) → u = 0 := fun u hu ↦ by
      have heu : e u = 0 := minkowskiBilinCLM_nondegenerate.1 (e u) fun w ↦ by
        simpa [hB_apply, ContinuousLinearEquiv.apply_symm_apply] using hu (e.symm w)
      exact e.injective (by simpa using heu)
    exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [hsymm.eq]; exact hv u⟩
  refine ⟨B, hsymm, hnd, fun p u v ↦ ?_⟩
  rw [minkowskiMetric_apply', constNondegenerateMetric_apply, hB_apply, minkowskiBilinCLM_apply]
  rfl

/-- On `ℝ × E` with `E` finite-dimensional, `minkowskiMetric` is a Lorentzian metric of
spatial dimension `Module.finrank ℝ E` (signature `(dim E, 1)`). -/
theorem isLorentzianMetric_minkowskiMetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsLorentzianMetric (Module.finrank ℝ E) (minkowskiMetric (E := E)) := by
  rw [isLorentzianMetric_iff]
  intro p
  let Q : QuadraticForm ℝ (ℝ × E) := (minkowskiBilinCLM (E := E)).toBilinForm.toQuadraticMap
  let eIso : (minkowskiMetric (E := E) p).toBilinForm.toQuadraticMap.IsometryEquiv Q :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace p).toLinearEquiv
      map_app' := fun v ↦ by
        simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
          Q, minkowskiMetric_apply, minkowskiBilinCLM_apply]
        rfl }
  let A : Submodule ℝ (ℝ × E) := Submodule.snd ℝ ℝ E
  let B : Submodule ℝ (ℝ × E) := Submodule.fst ℝ ℝ E
  have hQ_eq (v : ℝ × E) : Q v = -(v.1 ^ 2) + ‖v.2‖ ^ 2 := by
    change minkowskiBilinCLM v v = _
    rw [minkowskiBilinCLM_apply, real_inner_self_eq_norm_sq]; ring
  have hAB : IsCompl B A := Submodule.isCompl_fst_snd ℝ ℝ E
  have hAB' : IsCompl A B := hAB.symm
  have hA_pos : (Q.restrict A).PosDef := by
    intro ⟨v, hv⟩ hvne
    change 0 < Q v
    have hv1 : v.1 = 0 := (Submodule.mem_snd_iff).1 hv
    have hv2 : v.2 ≠ 0 := fun h0 ↦ hvne (Subtype.ext (Prod.ext hv1 h0))
    rw [hQ_eq, hv1]; simp [sq_pos_iff.mpr (norm_ne_zero_iff.mpr hv2)]
  have hB_le : ∀ v ∈ B, Q v ≤ 0 := fun v hv ↦ by
    have hv2 : v.2 = 0 := (Submodule.mem_fst_iff).1 hv
    rw [hQ_eq, hv2, norm_zero, zero_pow two_ne_zero, add_zero, Left.neg_nonpos_iff]
    positivity
  have hB_pos : ((-Q).restrict B).PosDef := by
    intro ⟨v, hv⟩ hvne
    change 0 < -Q v
    have hv2 : v.2 = 0 := (Submodule.mem_fst_iff).1 hv
    have hv1 : v.1 ≠ 0 := fun h0 ↦ hvne (Subtype.ext (Prod.ext h0 hv2))
    rw [hQ_eq, hv2]; simp [sq_pos_iff.mpr hv1]
  have hA_le : ∀ v ∈ A, 0 ≤ Q v := fun v hv ↦ by
    have hv1 : v.1 = 0 := (Submodule.mem_snd_iff).1 hv
    rw [hQ_eq, hv1]; simp
  have hdimB : Module.finrank ℝ B = 1 := by
    let e : ℝ ≃ₗ[ℝ] B :=
      { toFun := fun r ↦ ⟨(r, 0), (Submodule.mem_fst_iff).2 rfl⟩
        invFun := fun x ↦ x.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Prod.ext rfl ((Submodule.mem_fst_iff).1 hx).symm)
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
    rw [← e.finrank_eq, Module.finrank_self]
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨eIso⟩]
    exact (QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef Q hAB' hA_pos hB_le).trans (by
      let e : E ≃ₗ[ℝ] A :=
        { toFun := fun x ↦ ⟨(0, x), (Submodule.mem_snd_iff).2 rfl⟩
          invFun := fun y ↦ y.1.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (Prod.ext ((Submodule.mem_snd_iff).1 hy).symm rfl)
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp }
      exact e.finrank_eq.symm)
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨eIso⟩]
    exact (QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef Q hAB hB_pos hA_le).trans hdimB

/-- On `ℝ × Space3`, `minkowskiMetric` is a Lorentzian metric of signature `(3, 1)`. -/
theorem isLorentzianMetric_minkowskiMetric_space3 :
    IsLorentzianMetric 3 (minkowskiMetric (E := Space3)) := by
  have h := isLorentzianMetric_minkowskiMetric (E := Space3)
  rwa [finrank_euclideanSpace_fin] at h

private def flatCovariantDerivative (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CovariantDerivative 𝓘(ℝ, ℝ × E) (ℝ × E) (fun x : ℝ × E ↦ TangentSpace 𝓘(ℝ, ℝ × E) x) where
  toFun Y x := fderiv ℝ Y x
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ ↦
        fderiv_add (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hσ)
          (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hσ')
      leibniz := fun {σ g x} hσ hg _ ↦ by
        let σ' : ℝ × E → ℝ × E := σ
        have h1 : DifferentiableAt ℝ σ' x :=
          TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hσ
        have h2 : DifferentiableAt ℝ g x := mdifferentiableAt_iff_differentiableAt.1 hg
        ext v
        let v' : ℝ × E := v
        have hs := congrArg (fun L : (ℝ × E) →L[ℝ] (ℝ × E) ↦ L v') (fderiv_smul h2 h1)
        rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          TauCeti.mvfderiv_eq_fderiv_apply]
        change fderiv ℝ (g • σ') x v' = g x • fderiv ℝ σ' x v' + fderiv ℝ g x v' • σ' x
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hs
        exact hs }

private theorem isLeviCivitaConnection_flatCovariantDerivative {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (minkowskiMetric (E := E)).IsLeviCivitaConnection (flatCovariantDerivative E) := by
  refine ⟨(minkowskiMetric (E := E)).isMetricCompatible_def.2 fun x Y Z hY hZ v ↦ ?_,
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).1
      ((CovariantDerivative.isTorsionFree_iff _).2 fun {X Y x} _ _ ↦ ?_)⟩
  · let Y' : ℝ × E → ℝ × E := fun y ↦ Y y
    let Z' : ℝ × E → ℝ × E := fun y ↦ Z y
    let v' : ℝ × E := v
    have hYf : DifferentiableAt ℝ Y' x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    have hZf : DifferentiableAt ℝ Z' x :=
      TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
    have hd := ((minkowskiBilinCLM (E := E)).isBoundedBilinearMap.hasFDerivAt
      (p := (Y' x, Z' x))).comp x (hYf.hasFDerivAt.prodMk hZf.hasFDerivAt)
    have hfun : (fun y ↦ (minkowskiMetric (E := E)) y (Y y) (Z y)) =
        (fun q : (ℝ × E) × (ℝ × E) ↦ minkowskiBilinCLM q.1 q.2) ∘ fun y ↦ (Y' y, Z' y) := by
      funext y
      simp only [Function.comp_apply, minkowskiMetric_apply, minkowskiBilinCLM_apply]; rfl
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hfun, hd.fderiv, minkowskiMetric_apply,
      minkowskiMetric_apply]
    dsimp [flatCovariantDerivative]
    change (((minkowskiBilinCLM (E := E)).isBoundedBilinearMap.deriv (Y' x, Z' x)).comp
        ((fderiv ℝ Y' x).prod (fderiv ℝ Z' x))) v' =
      -((fderiv ℝ Y' x v').1 * (Z' x).1) + ⟪(fderiv ℝ Y' x v').2, (Z' x).2⟫_ℝ +
        (-((Y' x).1 * (fderiv ℝ Z' x v').1) + ⟪(Y' x).2, (fderiv ℝ Z' x v').2⟫_ℝ)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, minkowskiBilinCLM_apply, minkowskiBilinCLM_apply]
    ring
  · rw [VectorField.mlieBracket_eq_lieBracket]
    let X' : ℝ × E → ℝ × E := X
    let Y' : ℝ × E → ℝ × E := Y
    change fderiv ℝ Y' x (X' x) - fderiv ℝ X' x (Y' x) = VectorField.lieBracket ℝ X' Y' x
    rw [VectorField.lieBracket_eq]

/-- On `ℝ × E`, the Levi-Civita connection of `minkowskiMetric` agrees with `fderiv`. -/
theorem leviCivitaConnection_minkowskiMetric_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Y : Π y : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) y} {p : ℝ × E} (hY : DifferentiableAt ℝ Y p)
    (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    (minkowskiMetric (E := E)).leviCivitaConnection Y p v = fderiv ℝ Y p v :=
  (minkowskiMetric (E := E)).isLeviCivitaConnection_leviCivitaConnection.uniqueness
    isLeviCivitaConnection_flatCovariantDerivative
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hY) v

/-- Pointwise curvature tensor of `minkowskiMetric` vanishes everywhere. -/
theorem curvatureTensor_minkowskiMetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ × E) :
    (minkowskiMetric (E := E)).leviCivitaConnection.curvatureTensor p = 0 := by
  let g := minkowskiMetric (E := E)
  let X (a : ℝ × E) : Π y : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) y := fun _ ↦ a
  have hX (a : ℝ × E) : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E).tangent ∞ (T% (X a)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hX₀ (v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
      X (tangentSpaceCastModel 𝓘(ℝ, ℝ × E) p v) p = v := rfl
  have hpar (a : ℝ × E) : g.leviCivitaConnection (X a) = 0 := by
    funext y; ext w
    change g.leviCivitaConnection (X a) y w = 0
    rw [leviCivitaConnection_minkowskiMetric_apply (differentiableAt_const a) w, fderiv_const_apply]
    rfl
  have h0 : (fun y : ℝ × E ↦ (0 : TangentSpace 𝓘(ℝ, ℝ × E) y)) = X 0 := rfl
  ext u v w
  rw [← hX₀ u, ← hX₀ v, ← hX₀ w,
    g.leviCivitaConnection.curvatureTensor_apply p (hX _) (hX _) (hX _),
    CovariantDerivative.curvatureOperator_apply]
  simp only [hpar, Pi.zero_apply, zero_apply]; rw [h0, hpar]; simp

/-- Pointwise scalar curvature of `minkowskiMetric` vanishes everywhere. -/
theorem scalarCurvature_minkowskiMetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (p : ℝ × E) :
    (minkowskiMetric (E := E)).scalarCurvature
      (minkowskiMetric (E := E)).leviCivitaConnection p = 0 :=
  (minkowskiMetric (E := E)).scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ p
    (curvatureTensor_minkowskiMetric p)

/-- Minkowski spacetime `(ℝ × E, minkowskiMetric)` is globally scalar-flat. -/
theorem isScalarFlat_minkowskiMetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (minkowskiMetric (E := E)).IsScalarFlat (minkowskiMetric (E := E)).leviCivitaConnection :=
  ((minkowskiMetric (E := E)).isScalarFlat_iff _).2 scalarCurvature_minkowskiMetric

private theorem hasDerivAt_fst_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ : ℝ × E → ℝ} {t : ℝ} {x : E} (hϕ : DifferentiableAt ℝ ϕ (t, x)) :
    HasDerivAt (fun s ↦ ϕ (s, x)) (fderiv ℝ ϕ (t, x) (1, 0)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  simpa [Function.comp_def] using hϕ.hasFDerivAt.comp_hasDerivAt t h1

private theorem hasFDerivAt_snd_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ : ℝ × E → ℝ} {t : ℝ} {x : E} (hϕ : DifferentiableAt ℝ ϕ (t, x)) :
    HasFDerivAt (fun y ↦ ϕ (t, y)) ((fderiv ℝ ϕ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
  hϕ.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))

/-- Lorentzian gradient of a differentiable scalar field with respect to `minkowskiMetric`:
`grad_η ϕ(t, x) = (-∂_t ϕ(t, x), ∇_x ϕ(t, x))`. -/
theorem lorentzGrad_minkowskiMetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ × E → ℝ} {p : ℝ × E}
    (hϕ : DifferentiableAt ℝ ϕ p) :
    TauCeti.Manifold.lorentzGrad (minkowskiMetric (E := E)) ϕ p =
      (-deriv (fun t ↦ ϕ (t, p.2)) p.1, ∇ (fun x ↦ ϕ (p.1, x)) p.2) := by
  let w' : ℝ × E := (-deriv (fun t ↦ ϕ (t, p.2)) p.1, ∇ (fun x ↦ ϕ (p.1, x)) p.2)
  let w : TangentSpace 𝓘(ℝ, ℝ × E) p := w'
  refine ((eq_lorentzGrad_iff (minkowskiMetric (E := E)) ϕ p w).2 fun v ↦ ?_).symm
  rw [minkowskiMetric_apply, TauCeti.mvfderiv_eq_fderiv_apply]
  let v' : ℝ × E := v
  have hdt : deriv (fun t ↦ ϕ (t, p.2)) p.1 = fderiv ℝ ϕ p (1, 0) :=
    (hasDerivAt_fst_slice hϕ).deriv
  have hgx : ⟪∇ (fun x ↦ ϕ (p.1, x)) p.2, v'.2⟫_ℝ = fderiv ℝ ϕ p (0, v'.2) := by
    rw [inner_gradient_left, (hasFDerivAt_snd_slice hϕ).fderiv]; rfl
  have hv : v' = v'.1 • ((1 : ℝ), (0 : E)) + ((0 : ℝ), v'.2) := by
    ext <;> simp
  change -(w'.1 * v'.1) + ⟪w'.2, v'.2⟫_ℝ = fderiv ℝ ϕ p v'
  rw [show w'.1 = -deriv (fun t ↦ ϕ (t, p.2)) p.1 from rfl,
    show w'.2 = ∇ (fun x ↦ ϕ (p.1, x)) p.2 from rfl, hdt, neg_mul, neg_neg, hgx]
  conv_rhs => rw [hv, map_add, map_smul, smul_eq_mul]
  ring

/-- The intrinsic Lorentzian d'Alembertian of `minkowskiMetric` coincides with
`minkowskiWaveOp = -∂_t² + Δ` on every `C²` scalar field. -/
theorem dalembertian_minkowskiMetric_eq_minkowskiWaveOp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ × E → ℝ} {p : ℝ × E}
    (hϕ : ContDiffAt ℝ 2 ϕ p) :
    (minkowskiMetric (E := E)).dalembertian ϕ p = minkowskiWaveOp ϕ p := by
  let W := TauCeti.Manifold.lorentzGrad (minkowskiMetric (E := E)) ϕ
  let inrE := ContinuousLinearMap.inr ℝ ℝ E
  let dualSymm := (InnerProductSpace.toDual ℝ E).symm
  let dualSymmCLM : StrongDual ℝ E →L[ℝ] E :=
    dualSymm.toContinuousLinearEquiv.toContinuousLinearMap
  let W' : ℝ × E → ℝ × E := fun q ↦
    (-fderiv ℝ ϕ q (1, 0), dualSymm ((fderiv ℝ ϕ q).comp inrE))
  have hW_ev : W =ᶠ[𝓝 p] W' := by
    filter_upwards [hϕ.eventually (by simp)] with q hq
    have hqd : DifferentiableAt ℝ ϕ q := hq.differentiableAt (by simp)
    rw [show W q = (-deriv (fun t ↦ ϕ (t, q.2)) q.1, ∇ (fun x ↦ ϕ (q.1, x)) q.2) from
      lorentzGrad_minkowskiMetric hqd]
    refine Prod.ext ?_ ?_
    · rw [(hasDerivAt_fst_slice hqd).deriv]
    · exact (hasFDerivAt_iff_hasGradientAt.mp (hasFDerivAt_snd_slice hqd)).gradient
  have hDf : DifferentiableAt ℝ (fderiv ℝ ϕ) p :=
    (hϕ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hW'1 := (hDf.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) p)).neg
  let hcompL : ((ℝ × E) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip inrE
  have hW'2 : HasFDerivAt (fun q ↦ dualSymm ((fderiv ℝ ϕ q).comp inrE))
      (dualSymmCLM.comp (hcompL.comp (fderiv ℝ (fderiv ℝ ϕ) p))) p :=
    dualSymmCLM.hasFDerivAt.comp p
      ((hcompL.hasFDerivAt (x := fderiv ℝ ϕ p)).comp p hDf.hasFDerivAt)
  have hW'_has : HasFDerivAt W'
      ((-(fderiv ℝ (fderiv ℝ ϕ) p).flip (1, 0)).prod
        (dualSymmCLM.comp (hcompL.comp (fderiv ℝ (fderiv ℝ ϕ) p)))) p := by
    have h1 : HasFDerivAt (fun q ↦ -fderiv ℝ ϕ q (1, 0))
        (-(fderiv ℝ (fderiv ℝ ϕ) p).flip (1, 0)) p :=
      HasFDerivAt.congr_fderiv hW'1 (by simp)
    exact h1.prodMk hW'2
  have hW_diff : DifferentiableAt ℝ W p := (hW'_has.congr_of_eventuallyEq hW_ev).differentiableAt
  have hLC_eq : (minkowskiMetric (E := E)).leviCivitaConnection W p =
      (fderiv ℝ W' p : (ℝ × E) →L[ℝ] (ℝ × E)) := by
    ext v
    change (minkowskiMetric (E := E)).leviCivitaConnection W p v = fderiv ℝ W' p v
    rw [leviCivitaConnection_minkowskiMetric_apply hW_diff v, hW_ev.fderiv_eq]
  rw [ContMDiffNondegenerateMetric.dalembertian_def, divVec_def, hLC_eq]
  change LinearMap.trace ℝ (ℝ × E) (fderiv ℝ W' p).toLinearMap = minkowskiWaveOp ϕ p
  let b1 : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  let b : Module.Basis (Unit ⊕ Fin (Module.finrank ℝ E)) ℝ (ℝ × E) := b1.prod e.toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rw [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
  change b.repr (fderiv ℝ W' p (b (Sum.inl ()))) (Sum.inl ()) +
    ∑ j, b.repr (fderiv ℝ W' p (b (Sum.inr j))) (Sum.inr j) = minkowskiWaveOp ϕ p
  have hW_apply1 (u : ℝ × E) : (fderiv ℝ W' p u).1 = -fderiv ℝ (fderiv ℝ ϕ) p u (1, 0) := by
    rw [hW'_has.fderiv]; simp
  have hW_apply2 (u : ℝ × E) :
      (fderiv ℝ W' p u).2 = dualSymm ((fderiv ℝ (fderiv ℝ ϕ) p u).comp inrE) := by
    rw [hW'_has.fderiv]; rfl
  have hterm1 : b.repr (fderiv ℝ W' p (b (Sum.inl ()))) (Sum.inl ()) =
      -deriv (deriv (fun t ↦ ϕ (t, p.2))) p.1 := by
    have hb0 : b (Sum.inl ()) = ((1 : ℝ), (0 : E)) := by simp [b, b1]
    rw [hb0, show b.repr (fderiv ℝ W' p (1, 0)) (Sum.inl ()) = (fderiv ℝ W' p (1, 0)).1 by
      simp [b, b1], hW_apply1]
    congr 1
    have hslice_ev : deriv (fun s ↦ ϕ (s, p.2)) =ᶠ[𝓝 p.1] fun s ↦ fderiv ℝ ϕ (s, p.2) (1, 0) := by
      have hcont : ContinuousAt (fun s : ℝ ↦ (s, p.2)) p.1 :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [hcont.eventually (hϕ.eventually (by simp))] with s hs
      exact (hasDerivAt_fst_slice (hs.differentiableAt (by simp))).deriv
    rw [hslice_ev.deriv_eq]
    have hd : HasDerivAt (fun s ↦ fderiv ℝ ϕ (s, p.2) (1, 0))
        (fderiv ℝ (fderiv ℝ ϕ) p (1, 0) (1, 0)) p.1 := by
      have h1 := ((hDf.hasFDerivAt.comp p.1
        ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))).clm_apply
        (hasFDerivAt_const ((1 : ℝ), (0 : E)) p.1)).hasDerivAt
      exact h1.congr_deriv (by simp)
    exact hd.deriv.symm
  have hterm2 : ∑ j, b.repr (fderiv ℝ W' p (b (Sum.inr j))) (Sum.inr j) =
      laplacian (fun x ↦ ϕ (p.1, x)) p.2 := by
    have hϕx : ContDiffAt ℝ 2 (fun x ↦ ϕ (p.1, x)) p.2 :=
      hϕ.comp p.2 (contDiff_const.prodMk contDiff_id).contDiffAt
    have hDϕx : DifferentiableAt ℝ (fderiv ℝ (fun x ↦ ϕ (p.1, x))) p.2 :=
      (hϕx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hDϕx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbj : b (Sum.inr j) = ((0 : ℝ), e j) := by simp [b]
    rw [hbj, show b.repr (fderiv ℝ W' p (0, e j)) (Sum.inr j) =
        e.repr ((fderiv ℝ W' p (0, e j)).2) j by simp [b],
      e.repr_apply_apply, hW_apply2, real_inner_comm]
    change (InnerProductSpace.toDual ℝ E)
      (dualSymm ((fderiv ℝ (fderiv ℝ ϕ) p (0, e j)).comp inrE)) (e j) = _
    simp only [dualSymm, LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
      inrE, ContinuousLinearMap.inr_apply]
    have hslice_ev : (fun y ↦ fderiv ℝ (fun x ↦ ϕ (p.1, x)) y (e j)) =ᶠ[𝓝 p.2]
        fun y ↦ fderiv ℝ ϕ (p.1, y) (0, e j) := by
      have hcont : ContinuousAt (fun y : E ↦ (p.1, y)) p.2 :=
        (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [hcont.eventually (hϕ.eventually (by simp))] with y hy
      rw [(hasFDerivAt_snd_slice (hy.differentiableAt (by simp))).fderiv]; rfl
    rw [hslice_ev.fderiv_eq]
    have hd : HasFDerivAt (fun y ↦ fderiv ℝ ϕ (p.1, y) (0, e j))
        ((fderiv ℝ (fderiv ℝ ϕ) p).comp inrE |>.flip ((0 : ℝ), e j)) p.2 := by
      have h1 : HasFDerivAt (fun y ↦ fderiv ℝ ϕ (p.1, y))
          ((fderiv ℝ (fderiv ℝ ϕ) p).comp inrE) p.2 :=
        hDf.hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
      exact HasFDerivAt.congr_fderiv
        (h1.clm_apply (hasFDerivAt_const ((0 : ℝ), e j) p.2)) (by simp)
    rw [hd.fderiv]; rfl
  rw [hterm1, hterm2, minkowskiWaveOp_apply]

/-- Spherical-coordinate decomposition of `minkowskiWaveOp` on `ℝ × Space3`:
`□_η ϕ(t, r σ) = -∂_t² ϕ + ∂_r² ϕ + (2/r) ∂_r ϕ + (1/r²) Δ_{S²} ϕ`. -/
theorem minkowskiWaveOp_spherical {ϕ : Sp4 → ℝ} {t r : ℝ} (hr : 0 < r) {σ : UnitSphere2}
    (hϕ : ContDiffAt ℝ 2 ϕ (t, r • (σ : Space3))) :
    minkowskiWaveOp ϕ (t, r • (σ : Space3)) =
      -deriv (deriv (fun s ↦ ϕ (s, r • (σ : Space3)))) t +
        deriv (deriv (fun ρ ↦ ϕ (t, ρ • (σ : Space3)))) r +
        (2 / r) * deriv (fun ρ ↦ ϕ (t, ρ • (σ : Space3))) r +
        (1 / r ^ 2) *
          laplaceBeltrami (𝓡 2) (fun (q : UnitSphere2) ↦ ϕ (t, r • (q : Space3))) σ := by
  have hFx : ContDiffAt ℝ 2 (fun x : Space3 ↦ ϕ (t, x)) (r • (σ : Space3)) :=
    hϕ.comp (r • (σ : Space3)) (contDiff_const.prodMk contDiff_id).contDiffAt
  have hpol := TauCeti.laplacian_polar_decomp (n := 2) hr hFx
  rw [minkowskiWaveOp_apply, hpol]
  norm_num; ring

/-- Equivalence between `IsFocusingWaveSolution p ϕ` and vanishing of `focusingWaveResidual` for
odd `p`. -/
theorem isFocusingWaveSolution_iff_residual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} (hp : Odd p) (ϕ : ℝ × E → ℝ) :
    IsFocusingWaveSolution p ϕ ↔
      Odd p ∧ 3 ≤ p ∧ ContDiff ℝ 2 ϕ ∧ ∀ z, focusingWaveResidual p ϕ z = 0 := by
  simp only [isFocusingWaveSolution_iff, focusingWaveResidual_eq_add_pow_of_odd hp]

end MinkowskiGeometry

/-! ### 2. Stress-Energy Tensor, Local Conservation, Global Energy, and Indefiniteness -/

section StressEnergyAndConservation

/-- Stress-energy tensor of `ϕ` on `ℝ × Space3`:
`T(u, v) = (Dϕ u)(Dϕ v) - (1/2) η(u, v) η(∇_η ϕ, ∇_η ϕ) + (1/(p+1)) η(u, v) ϕ^{p+1}`. -/
def minkowskiStressEnergy (p : ℕ) (ϕ : Sp4 → ℝ) (z u v : Sp4) : ℝ :=
  fderiv ℝ ϕ z u * fderiv ℝ ϕ z v -
    (1 / 2) * minkowskiMetric z u v *
      minkowskiMetric z (TauCeti.Manifold.lorentzGrad minkowskiMetric ϕ z)
        (TauCeti.Manifold.lorentzGrad minkowskiMetric ϕ z) +
    (1 / ((p : ℝ) + 1)) * minkowskiMetric z u v * ϕ z ^ (p + 1)

theorem minkowskiStressEnergy_def (p : ℕ) (ϕ : Sp4 → ℝ) :
    minkowskiStressEnergy p ϕ = fun z u v ↦
      fderiv ℝ ϕ z u * fderiv ℝ ϕ z v -
        (1 / 2) * minkowskiMetric z u v *
          minkowskiMetric z (TauCeti.Manifold.lorentzGrad minkowskiMetric ϕ z)
            (TauCeti.Manifold.lorentzGrad minkowskiMetric ϕ z) +
        (1 / ((p : ℝ) + 1)) * minkowskiMetric z u v * ϕ z ^ (p + 1) := by rfl

@[simp, grind =] theorem minkowskiStressEnergy_apply (p : ℕ) (ϕ : Sp4 → ℝ) (z u v : Sp4) :
    minkowskiStressEnergy p ϕ z u v = fderiv ℝ ϕ z u * fderiv ℝ ϕ z v -
      (1 / 2) * minkowskiMetric z u v *
        minkowskiMetric z (TauCeti.Manifold.lorentzGrad minkowskiMetric ϕ z)
          (TauCeti.Manifold.lorentzGrad minkowskiMetric ϕ z) +
      (1 / ((p : ℝ) + 1)) * minkowskiMetric z u v * ϕ z ^ (p + 1) := by rfl

/-- Symmetry of the stress-energy tensor: `T(u, v) = T(v, u)`. -/
theorem minkowskiStressEnergy_comm (p : ℕ) (ϕ : Sp4 → ℝ) (z u v : Sp4) :
    minkowskiStressEnergy p ϕ z u v = minkowskiStressEnergy p ϕ z v u := by
  simp only [minkowskiStressEnergy_apply, minkowskiMetric.apply_comm z u v, mul_comm]

/-- For odd `p` and differentiable `ϕ`, `T((1, 0), (1, 0))` equals `minkowskiEnergyDensity`. -/
theorem minkowskiStressEnergy_time_time {p : ℕ} (hp : Odd p) {ϕ : Sp4 → ℝ} {t : ℝ} {x : Space3}
    (hϕ : DifferentiableAt ℝ ϕ (t, x)) :
    minkowskiStressEnergy p ϕ (t, x) (1, 0) (1, 0) = minkowskiEnergyDensity p ϕ t x := by
  have heven : Even (p + 1) := hp.add_odd odd_one
  rw [minkowskiStressEnergy_apply, minkowskiEnergyDensity_apply, minkowskiMetric_apply',
    minkowskiMetric_apply, lorentzGrad_minkowskiMetric hϕ, (hasDerivAt_fst_slice hϕ).deriv,
    ← heven.pow_abs (ϕ (t, x))]
  simp_rw [real_inner_self_eq_norm_sq]
  simp only [mul_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, neg_mul, mul_neg]
  ring

/-- For differentiable `ϕ` and spatial vector `w`, `-T((0, w), (1, 0))` equals
`⟪minkowskiEnergyFlux ϕ t x, w⟫_ℝ`. -/
theorem minkowskiStressEnergy_space_time (p : ℕ) {ϕ : Sp4 → ℝ} {t : ℝ} {x : Space3}
    (hϕ : DifferentiableAt ℝ ϕ (t, x)) (w : Space3) :
    -minkowskiStressEnergy p ϕ (t, x) (0, w) (1, 0) = ⟪minkowskiEnergyFlux ϕ t x, w⟫_ℝ := by
  rw [minkowskiStressEnergy_apply, minkowskiMetric_apply', minkowskiEnergyFlux_apply,
    inner_smul_left, (hasDerivAt_fst_slice hϕ).deriv, inner_gradient_left,
    (hasFDerivAt_snd_slice hϕ).fderiv]
  simp only [zero_mul, neg_zero, inner_zero_right, add_zero, mul_zero, sub_zero,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, RCLike.conj_to_real]
  ring

/-- Conserved energy current `J^μ = T^μ{}_ν (∂_t)^ν = (-e_p, -j)`. -/
def minkowskiEnergyCurrent (p : ℕ) (ϕ : Sp4 → ℝ) (z : Sp4) : Sp4 :=
  (-minkowskiEnergyDensity p ϕ z.1 z.2, -minkowskiEnergyFlux ϕ z.1 z.2)

theorem minkowskiEnergyCurrent_def (p : ℕ) (ϕ : Sp4 → ℝ) :
    minkowskiEnergyCurrent p ϕ = fun z ↦
      (-minkowskiEnergyDensity p ϕ z.1 z.2, -minkowskiEnergyFlux ϕ z.1 z.2) := by rfl

@[simp, grind =] theorem minkowskiEnergyCurrent_apply (p : ℕ) (ϕ : Sp4 → ℝ) (z : Sp4) :
    minkowskiEnergyCurrent p ϕ z =
      (-minkowskiEnergyDensity p ϕ z.1 z.2, -minkowskiEnergyFlux ϕ z.1 z.2) := by rfl

/-- Pairing `minkowskiEnergyCurrent` with any tangent vector `u` under `minkowskiMetric`
recovers `T(u, (1, 0))`. -/
theorem minkowskiMetric_minkowskiEnergyCurrent {p : ℕ} (hp : Odd p) {ϕ : Sp4 → ℝ} {z : Sp4}
    (hϕ : DifferentiableAt ℝ ϕ z) (u : Sp4) :
    minkowskiMetric z (minkowskiEnergyCurrent p ϕ z) u = minkowskiStressEnergy p ϕ z u (1, 0) := by
  rcases z with ⟨t, x⟩
  have h1 : u = u.1 • ((1 : ℝ), (0 : Space3)) + ((0 : ℝ), u.2) := by ext <;> simp
  have hT_lin : minkowskiStressEnergy p ϕ (t, x) u (1, 0) =
      u.1 * minkowskiStressEnergy p ϕ (t, x) (1, 0) (1, 0) +
        minkowskiStressEnergy p ϕ (t, x) (0, u.2) (1, 0) := by
    rw [minkowskiStressEnergy_apply, minkowskiStressEnergy_apply, minkowskiStressEnergy_apply]
    have hηu : minkowskiMetric (t, x) u (1, 0) = -u.1 := by
      rw [minkowskiMetric_apply']; simp
    have hη1 : minkowskiMetric (t, x) (1, 0) (1, 0) = -1 := by
      rw [minkowskiMetric_apply']; simp
    have hη0 : minkowskiMetric (t, x) (0, u.2) (1, 0) = 0 := by
      rw [minkowskiMetric_apply']; simp
    have hfd : fderiv ℝ ϕ (t, x) u =
        u.1 * fderiv ℝ ϕ (t, x) (1, 0) + fderiv ℝ ϕ (t, x) (0, u.2) := by
      conv_lhs => rw [h1, map_add, map_smul, smul_eq_mul]
    rw [hηu, hη1, hη0, hfd]; ring
  rw [hT_lin, minkowskiStressEnergy_time_time hp hϕ,
    show minkowskiStressEnergy p ϕ (t, x) (0, u.2) (1, 0) =
      -⟪minkowskiEnergyFlux ϕ t x, u.2⟫_ℝ from
      neg_eq_iff_eq_neg.mp (minkowskiStressEnergy_space_time p hϕ u.2),
    minkowskiMetric_apply', minkowskiEnergyCurrent_apply, inner_neg_left]
  ring

/-- Spatial divergence `div F(x) = tr(D F(x))` on `Space3`. -/
def spatialDivergence (F : Space3 → Space3) (x : Space3) : ℝ :=
  LinearMap.trace ℝ Space3 (fderiv ℝ F x).toLinearMap

theorem spatialDivergence_def (F : Space3 → Space3) :
    spatialDivergence F = fun x ↦ LinearMap.trace ℝ Space3 (fderiv ℝ F x).toLinearMap := by rfl

@[simp, grind =] theorem spatialDivergence_apply (F : Space3 → Space3) (x : Space3) :
    spatialDivergence F x = LinearMap.trace ℝ Space3 (fderiv ℝ F x).toLinearMap := by rfl

private theorem spatialDivergence_eq_sum_inner (F : Space3 → Space3) (x : Space3) :
    spatialDivergence F x =
      ∑ i : Fin (Module.finrank ℝ Space3), ⟪stdOrthonormalBasis ℝ Space3 i,
        fderiv ℝ F x (stdOrthonormalBasis ℝ Space3 i)⟫_ℝ := by
  rw [spatialDivergence_apply, LinearMap.trace_eq_sum_inner (b := stdOrthonormalBasis ℝ Space3)]
  rfl

private theorem hasDerivAt_abs_pow_succ {p : ℕ} (hp : 1 ≤ p) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ (p + 1)) (((p : ℝ) + 1) * |y| ^ (p - 1) * y) y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · have hev : (fun z : ℝ ↦ |z| ^ (p + 1)) =ᶠ[𝓝 y] fun z : ℝ ↦ (-z) ^ (p + 1) := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      rw [abs_of_neg hz]
    have hd : HasDerivAt (fun z : ℝ ↦ (-z) ^ (p + 1))
        (((p + 1 : ℕ) : ℝ) * (-y) ^ p * (-1)) y :=
      (hasDerivAt_pow (p + 1) (-y)).comp y (hasDerivAt_id y).neg
    refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [abs_of_neg hy, Nat.cast_add, Nat.cast_one]
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
    conv_lhs => enter [1, 2]; rw [hp1, pow_succ]
    ring
  · simp only [mul_zero]
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with z hz
    rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff] at hz
    have hpow : |z| ^ p ≤ |z| := by
      have : |z| ^ p ≤ |z| ^ 1 := pow_le_pow_of_le_one (abs_nonneg z) hz.1.le hp
      simpa using this
    simp only [abs_zero, sub_zero, zero_pow (Nat.succ_ne_zero p), smul_zero, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (abs_nonneg z) (p + 1))]
    calc |z| ^ (p + 1) = |z| ^ p * |z| := pow_succ |z| p
      _ ≤ |z| * |z| := mul_le_mul_of_nonneg_right hpow (abs_nonneg z)
      _ ≤ c * |z| := mul_le_mul_of_nonneg_right hz.2.le (abs_nonneg z)
  · have hev : (fun z : ℝ ↦ |z| ^ (p + 1)) =ᶠ[𝓝 y] fun z : ℝ ↦ z ^ (p + 1) := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      rw [abs_of_pos hz]
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ (p + 1)) (((p + 1 : ℕ) : ℝ) * y ^ p) y :=
      hasDerivAt_pow (p + 1) y
    refine hd.congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [abs_of_pos hy, Nat.cast_add, Nat.cast_one]
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
    conv_lhs => rhs; rw [hp1, pow_succ]
    ring

/-- Pointwise local energy conservation identity for `1 ≤ p` and `C²` fields:
`∂_t e_p + div j = -(∂_t ϕ) (□_η ϕ + |ϕ|^{p-1} ϕ)`. -/
theorem deriv_minkowskiEnergyDensity_add_spatialDivergence {p : ℕ} (hp : 1 ≤ p)
    {ϕ : Sp4 → ℝ} {t : ℝ} {x : Space3} (hϕ : ContDiffAt ℝ 2 ϕ (t, x)) :
    deriv (fun s ↦ minkowskiEnergyDensity p ϕ s x) t +
        spatialDivergence (minkowskiEnergyFlux ϕ t) x =
      -deriv (fun s ↦ ϕ (s, x)) t * focusingWaveResidual p ϕ (t, x) := by
  let dualSymm := (InnerProductSpace.toDual ℝ Space3).symm
  let dualSymmCLM : StrongDual ℝ Space3 →L[ℝ] Space3 :=
    dualSymm.toContinuousLinearEquiv.toContinuousLinearMap
  let inr3 := ContinuousLinearMap.inr ℝ ℝ Space3
  let u : Sp4 → ℝ := fun z ↦ fderiv ℝ ϕ z (1, 0)
  let V : Sp4 → Space3 := fun z ↦ dualSymm ((fderiv ℝ ϕ z).comp inr3)
  have hDf : DifferentiableAt ℝ (fderiv ℝ ϕ) (t, x) :=
    (hϕ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_u_has : HasFDerivAt u ((fderiv ℝ (fderiv ℝ ϕ) (t, x)).flip (1, 0)) (t, x) := by
    have h0 := hDf.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : Space3)) (t, x))
    exact HasFDerivAt.congr_fderiv h0 (by simp)
  have h_V_has : HasFDerivAt V
      (dualSymmCLM.comp
        (((ContinuousLinearMap.compL ℝ Space3 Sp4 ℝ).flip inr3).comp
          (fderiv ℝ (fderiv ℝ ϕ) (t, x)))) (t, x) :=
    dualSymmCLM.hasFDerivAt.comp (t, x)
      (((ContinuousLinearMap.compL ℝ Space3 Sp4 ℝ).flip inr3).hasFDerivAt.comp
        (t, x) hDf.hasFDerivAt)
  have ht_cont : ContinuousAt (fun s : ℝ ↦ (s, x)) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hx_cont : ContinuousAt (fun y : Space3 ↦ (t, y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hdt_ev : (fun s ↦ deriv (fun r ↦ ϕ (r, x)) s) =ᶠ[𝓝 t] fun s ↦ u (s, x) := by
    filter_upwards [ht_cont.eventually (hϕ.eventually (by simp))] with s hs
    exact (hasDerivAt_fst_slice (hs.differentiableAt (by simp))).deriv
  have hVt_ev : (fun s ↦ ∇ (fun y ↦ ϕ (s, y)) x) =ᶠ[𝓝 t] fun s ↦ V (s, x) := by
    filter_upwards [ht_cont.eventually (hϕ.eventually (by simp))] with s hs
    exact (hasFDerivAt_iff_hasGradientAt.mp
      (hasFDerivAt_snd_slice (hs.differentiableAt (by simp)))).gradient
  have hux_ev : (fun y ↦ deriv (fun s ↦ ϕ (s, y)) t) =ᶠ[𝓝 x] fun y ↦ u (t, y) := by
    filter_upwards [hx_cont.eventually (hϕ.eventually (by simp))] with y hy
    exact (hasDerivAt_fst_slice (hy.differentiableAt (by simp))).deriv
  have hVx_ev : (fun y ↦ ∇ (fun z ↦ ϕ (t, z)) y) =ᶠ[𝓝 x] fun y ↦ V (t, y) := by
    filter_upwards [hx_cont.eventually (hϕ.eventually (by simp))] with y hy
    exact (hasFDerivAt_iff_hasGradientAt.mp
      (hasFDerivAt_snd_slice (hy.differentiableAt (by simp)))).gradient
  have h_ut : HasDerivAt (fun s ↦ u (s, x))
      (fderiv ℝ (fderiv ℝ ϕ) (t, x) (1, 0) (1, 0)) t := by
    have hd := (h_u_has.comp t
      ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt)).hasDerivAt
    exact hd.congr_deriv (by simp)
  have h_Vt : HasDerivAt (fun s ↦ V (s, x)) (fderiv ℝ V (t, x) (1, 0)) t := by
    have hd := (h_V_has.comp t
      ((hasDerivAt_id t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt)).hasDerivAt
    exact hd.congr_deriv (by rw [← h_V_has.fderiv]; simp)
  have h_ϕt : HasDerivAt (fun s ↦ ϕ (s, x)) (u (t, x)) t :=
    hasDerivAt_fst_slice (hϕ.differentiableAt (by simp))
  have h_e1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (deriv (fun r ↦ ϕ (r, x)) s) ^ 2)
      (u (t, x) * fderiv ℝ (fderiv ℝ ϕ) (t, x) (1, 0) (1, 0)) t := by
    have hsq := ((h_ut.congr_of_eventuallyEq hdt_ev).pow 2).const_mul (1 / 2 : ℝ)
    refine hsq.congr_deriv ?_
    rw [(hasDerivAt_fst_slice (hϕ.differentiableAt (by simp))).deriv]
    change (1 / 2 : ℝ) * (↑2 * u (t, x) ^ (2 - 1) *
      fderiv ℝ (fderiv ℝ ϕ) (t, x) (1, 0) (1, 0)) = _
    ring
  have h_e2 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖∇ (fun y ↦ ϕ (s, y)) x‖ ^ 2)
      ⟪V (t, x), fderiv ℝ V (t, x) (1, 0)⟫_ℝ t := by
    have hnsq := ((h_Vt.congr_of_eventuallyEq hVt_ev).norm_sq).const_mul (1 / 2 : ℝ)
    refine hnsq.congr_deriv ?_
    rw [(hasFDerivAt_iff_hasGradientAt.mp
      (hasFDerivAt_snd_slice (hϕ.differentiableAt (by simp)))).gradient]
    change (1 / 2 : ℝ) * (2 * ⟪V (t, x), fderiv ℝ V (t, x) (1, 0)⟫_ℝ) = _
    ring
  have h_e3 : HasDerivAt (fun s ↦ (1 / ((p : ℝ) + 1)) * |ϕ (s, x)| ^ (p + 1))
      (|ϕ (t, x)| ^ (p - 1) * ϕ (t, x) * u (t, x)) t := by
    have hpow := ((hasDerivAt_abs_pow_succ hp (ϕ (t, x))).comp t h_ϕt).const_mul
      (1 / ((p : ℝ) + 1))
    have hp0 : (p : ℝ) + 1 ≠ 0 := by positivity
    exact hpow.congr_deriv (by field_simp)
  have h_ed : deriv (fun s ↦ minkowskiEnergyDensity p ϕ s x) t =
      u (t, x) * fderiv ℝ (fderiv ℝ ϕ) (t, x) (1, 0) (1, 0) +
        ⟪V (t, x), fderiv ℝ V (t, x) (1, 0)⟫_ℝ -
        |ϕ (t, x)| ^ (p - 1) * ϕ (t, x) * u (t, x) := by
    have hed_fun : (fun s ↦ minkowskiEnergyDensity p ϕ s x) = fun s ↦
        (1 / 2 : ℝ) * (deriv (fun r ↦ ϕ (r, x)) s) ^ 2 +
          (1 / 2 : ℝ) * ‖∇ (fun y ↦ ϕ (s, y)) x‖ ^ 2 -
          (1 / ((p : ℝ) + 1)) * |ϕ (s, x)| ^ (p + 1) :=
      funext fun s ↦ minkowskiEnergyDensity_apply p ϕ s x
    rw [hed_fun]
    exact ((h_e1.add h_e2).sub h_e3).deriv
  have h_ux : HasFDerivAt (fun y ↦ deriv (fun s ↦ ϕ (s, y)) t)
      ((fderiv ℝ u (t, x)).comp inr3) x := by
    have hd := (h_u_has.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)))
    refine HasFDerivAt.congr_fderiv (hd.congr_of_eventuallyEq hux_ev) ?_
    rw [← h_u_has.fderiv]; rfl
  have h_Vx : HasFDerivAt (fun y ↦ ∇ (fun z ↦ ϕ (t, z)) y)
      ((fderiv ℝ V (t, x)).comp inr3) x := by
    have hd := (h_V_has.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)))
    refine HasFDerivAt.congr_fderiv (hd.congr_of_eventuallyEq hVx_ev) ?_
    rw [← h_V_has.fderiv]; rfl
  have h_flux : HasFDerivAt (minkowskiEnergyFlux ϕ t)
      (-(u (t, x) • ((fderiv ℝ V (t, x)).comp inr3) +
        ((fderiv ℝ u (t, x)).comp inr3).smulRight (V (t, x)))) x := by
    rw [minkowskiEnergyFlux_def]
    have hsm := h_ux.neg.smul h_Vx
    refine HasFDerivAt.congr_fderiv hsm ?_
    dsimp only [Pi.neg_apply]
    rw [(hasDerivAt_fst_slice (hϕ.differentiableAt (by simp))).deriv,
      (hasFDerivAt_iff_hasGradientAt.mp
        (hasFDerivAt_snd_slice (hϕ.differentiableAt (by simp)))).gradient]
    change (-u (t, x)) • ((fderiv ℝ V (t, x)).comp inr3) +
      (-((fderiv ℝ u (t, x)).comp inr3)).smulRight (V (t, x)) = _
    ext1 y
    simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.smulRight_apply,
      neg_smul, ← neg_add]
  have h_div : spatialDivergence (minkowskiEnergyFlux ϕ t) x =
      -(u (t, x) * LinearMap.trace ℝ Space3 ((fderiv ℝ V (t, x)).comp inr3).toLinearMap +
        fderiv ℝ u (t, x) (0, V (t, x))) := by
    rw [spatialDivergence_apply, h_flux.fderiv]
    simp only [ContinuousLinearMap.toLinearMap_neg, ContinuousLinearMap.toLinearMap_add,
      ContinuousLinearMap.toLinearMap_smul, map_neg, map_add, map_smul, smul_eq_mul,
      show (((fderiv ℝ u (t, x)).comp inr3).smulRight (V (t, x))).toLinearMap =
        ((fderiv ℝ u (t, x)).comp inr3).toLinearMap.smulRight (V (t, x)) from rfl,
      LinearMap.trace_smulRight]
    rfl
  have h_mix : ⟪V (t, x), fderiv ℝ V (t, x) (1, 0)⟫_ℝ = fderiv ℝ u (t, x) (0, V (t, x)) := by
    have hV10 : fderiv ℝ V (t, x) (1, 0) =
        dualSymm ((fderiv ℝ (fderiv ℝ ϕ) (t, x) (1, 0)).comp inr3) := by
      rw [h_V_has.fderiv]; rfl
    have hu0V : fderiv ℝ u (t, x) (0, V (t, x)) =
        fderiv ℝ (fderiv ℝ ϕ) (t, x) (0, V (t, x)) (1, 0) := by
      rw [h_u_has.fderiv]; simp
    rw [hV10, hu0V, real_inner_comm]
    change (InnerProductSpace.toDual ℝ Space3)
      (dualSymm ((fderiv ℝ (fderiv ℝ ϕ) (t, x) (1, 0)).comp inr3)) (V (t, x)) = _
    simp only [dualSymm, LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
      inr3, ContinuousLinearMap.inr_apply]
    exact (hϕ.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, V (t, x))
  have h_lap : LinearMap.trace ℝ Space3 ((fderiv ℝ V (t, x)).comp inr3).toLinearMap =
      laplacian (fun y ↦ ϕ (t, y)) x := by
    let e := stdOrthonormalBasis ℝ Space3
    have hϕx : ContDiffAt ℝ 2 (fun y ↦ ϕ (t, y)) x :=
      hϕ.comp x (contDiff_const.prodMk contDiff_id).contDiffAt
    have hDϕx : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ ϕ (t, y))) x :=
      (hϕx.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [LinearMap.trace_eq_sum_inner (b := e), TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hDϕx]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ⟪e j, fderiv ℝ V (t, x) (0, e j)⟫_ℝ = _
    have hV0j : fderiv ℝ V (t, x) (0, e j) =
        dualSymm ((fderiv ℝ (fderiv ℝ ϕ) (t, x) (0, e j)).comp inr3) := by
      rw [h_V_has.fderiv]; rfl
    rw [hV0j, real_inner_comm]
    change (InnerProductSpace.toDual ℝ Space3)
      (dualSymm ((fderiv ℝ (fderiv ℝ ϕ) (t, x) (0, e j)).comp inr3)) (e j) = _
    simp only [dualSymm, LinearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
      inr3, ContinuousLinearMap.inr_apply]
    have hslice_ev : (fun y ↦ fderiv ℝ (fun z ↦ ϕ (t, z)) y (e j)) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ ϕ (t, y) (0, e j) := by
      filter_upwards [hx_cont.eventually (hϕ.eventually (by simp))] with y hy
      rw [(hasFDerivAt_snd_slice (hy.differentiableAt (by simp))).fderiv]; rfl
    rw [hslice_ev.fderiv_eq]
    have hd : HasFDerivAt (fun y ↦ fderiv ℝ ϕ (t, y) (0, e j))
        ((fderiv ℝ (fderiv ℝ ϕ) (t, x)).comp inr3 |>.flip ((0 : ℝ), e j)) x := by
      have h1 : HasFDerivAt (fun y ↦ fderiv ℝ ϕ (t, y))
          ((fderiv ℝ (fderiv ℝ ϕ) (t, x)).comp inr3) x :=
        hDf.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      exact HasFDerivAt.congr_fderiv
        (h1.clm_apply (hasFDerivAt_const ((0 : ℝ), e j) x)) (by simp)
    rw [hd.fderiv]; rfl
  have hdt0 : deriv (fun s ↦ ϕ (s, x)) t = u (t, x) := h_ϕt.deriv
  have hdtt : deriv (deriv (fun s ↦ ϕ (s, x))) t =
      fderiv ℝ (fderiv ℝ ϕ) (t, x) (1, 0) (1, 0) :=
    (h_ut.congr_of_eventuallyEq hdt_ev).deriv
  rw [h_ed, h_div, h_mix, h_lap, focusingWaveResidual_apply, minkowskiWaveOp_apply, hdt0, hdtt]
  ring

/-- Local energy conservation `∂_t e_p + div j = 0` for any focusing wave solution. -/
theorem local_energy_conservation_of_isFocusingWaveSolution {p : ℕ} {ϕ : Sp4 → ℝ}
    (hsol : IsFocusingWaveSolution p ϕ) (t : ℝ) (x : Space3) :
    deriv (fun s ↦ minkowskiEnergyDensity p ϕ s x) t +
        spatialDivergence (minkowskiEnergyFlux ϕ t) x = 0 := by
  obtain ⟨hp_odd, hp3, hϕ, heq⟩ := (isFocusingWaveSolution_iff p ϕ).1 hsol
  rw [deriv_minkowskiEnergyDensity_add_spatialDivergence (by omega) hϕ.contDiffAt,
    focusingWaveResidual_eq_add_pow_of_odd hp_odd, heq (t, x), mul_zero]

/-- Spacetime divergence of `J` vanishes identically on focusing wave solutions: `∂_μ J^μ = 0`. -/
theorem spacetime_divergence_minkowskiEnergyCurrent_eq_zero {p : ℕ} {ϕ : Sp4 → ℝ}
    (hsol : IsFocusingWaveSolution p ϕ) (t : ℝ) (x : Space3) :
    deriv (fun s ↦ (minkowskiEnergyCurrent p ϕ (s, x)).1) t +
        spatialDivergence (fun y ↦ (minkowskiEnergyCurrent p ϕ (t, y)).2) x = 0 := by
  have h1 : (fun s ↦ (minkowskiEnergyCurrent p ϕ (s, x)).1) =
      -(fun s ↦ minkowskiEnergyDensity p ϕ s x) := rfl
  have h2 : (fun y ↦ (minkowskiEnergyCurrent p ϕ (t, y)).2) = -(minkowskiEnergyFlux ϕ t) := rfl
  rw [h1, h2, deriv.neg, spatialDivergence_apply, fderiv_neg,
    ContinuousLinearMap.toLinearMap_neg, map_neg, ← spatialDivergence_apply]
  linarith [local_energy_conservation_of_isFocusingWaveSolution hsol t x]

private theorem contDiff_minkowskiEnergyDensity_of_odd {p : ℕ} (hp : Odd p) {ϕ : Sp4 → ℝ}
    (hϕ : ContDiff ℝ 2 ϕ) :
    ContDiff ℝ 1 (Function.uncurry (minkowskiEnergyDensity p ϕ)) := by
  let dualSymm := (InnerProductSpace.toDual ℝ Space3).symm.toContinuousLinearEquiv
  let inr3 := ContinuousLinearMap.inr ℝ ℝ Space3
  have hDf : ContDiff ℝ 1 (fderiv ℝ ϕ) := hϕ.fderiv_right (m := 1) (by norm_num)
  have heven : Even (p + 1) := hp.add_odd odd_one
  have heq : Function.uncurry (minkowskiEnergyDensity p ϕ) = fun z : Sp4 ↦
      (1 / 2 : ℝ) * (fderiv ℝ ϕ z (1, 0)) ^ 2 +
        (1 / 2 : ℝ) * ‖dualSymm ((fderiv ℝ ϕ z).comp inr3)‖ ^ 2 -
        (1 / ((p : ℝ) + 1)) * ϕ z ^ (p + 1) := by
    ext ⟨t, x⟩
    have hϕd : DifferentiableAt ℝ ϕ (t, x) := (hϕ.differentiable (by norm_num)).differentiableAt
    simp only [Function.uncurry_apply_pair, minkowskiEnergyDensity_apply,
      (hasDerivAt_fst_slice hϕd).deriv,
      (hasFDerivAt_iff_hasGradientAt.mp (hasFDerivAt_snd_slice hϕd)).gradient,
      ← heven.pow_abs (ϕ (t, x))]
    rfl
  rw [heq]
  have h1 : ContDiff ℝ 1 (fun z : Sp4 ↦ fderiv ℝ ϕ z (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space3))).contDiff.comp hDf
  have h2 : ContDiff ℝ 1 (fun z : Sp4 ↦ dualSymm ((fderiv ℝ ϕ z).comp inr3)) :=
    dualSymm.toContinuousLinearMap.contDiff.comp
      (((ContinuousLinearMap.compL ℝ Space3 Sp4 ℝ).flip inr3).contDiff.comp hDf)
  have h3 : ContDiff ℝ 1 (fun z : Sp4 ↦ ϕ z ^ (p + 1)) :=
    (hϕ.of_le (by norm_num)).pow (p + 1)
  exact ((contDiff_const.mul (h1.pow 2)).add
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp h2))).sub (contDiff_const.mul h3)

private theorem contDiff_minkowskiEnergyFlux {ϕ : Sp4 → ℝ} (hϕ : ContDiff ℝ 2 ϕ) (t : ℝ) :
    ContDiff ℝ 1 (minkowskiEnergyFlux ϕ t) := by
  let dualSymm := (InnerProductSpace.toDual ℝ Space3).symm.toContinuousLinearEquiv
  let inr3 := ContinuousLinearMap.inr ℝ ℝ Space3
  have hDf : ContDiff ℝ 1 (fderiv ℝ ϕ) := hϕ.fderiv_right (m := 1) (by norm_num)
  have heq : minkowskiEnergyFlux ϕ t = fun x : Space3 ↦
      -(fderiv ℝ ϕ (t, x) (1, 0)) • dualSymm ((fderiv ℝ ϕ (t, x)).comp inr3) := by
    ext x
    have hϕd : DifferentiableAt ℝ ϕ (t, x) := (hϕ.differentiable (by norm_num)).differentiableAt
    simp only [minkowskiEnergyFlux_apply, (hasDerivAt_fst_slice hϕd).deriv,
      (hasFDerivAt_iff_hasGradientAt.mp (hasFDerivAt_snd_slice hϕd)).gradient]
    rfl
  rw [heq]
  have hslice : ContDiff ℝ 1 (fun x : Space3 ↦ fderiv ℝ ϕ (t, x)) :=
    hDf.comp (contDiff_const.prodMk contDiff_id)
  have h1 : ContDiff ℝ 1 (fun x : Space3 ↦ -(fderiv ℝ ϕ (t, x) (1, 0))) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space3))).contDiff.comp hslice).neg
  have h2 : ContDiff ℝ 1 (fun x : Space3 ↦ dualSymm ((fderiv ℝ ϕ (t, x)).comp inr3)) :=
    dualSymm.toContinuousLinearMap.contDiff.comp
      (((ContinuousLinearMap.compL ℝ Space3 Sp4 ℝ).flip inr3).contDiff.comp hslice)
  exact h1.smul h2

private theorem hasCompactSupport_of_eq_zero_notMem {α β : Type*} [TopologicalSpace α] [T2Space α]
    [Zero β] {K : Set α} (hK : IsCompact K) {f : α → β} (hf : ∀ x ∉ K, f x = 0) :
    HasCompactSupport f :=
  hK.of_isClosed_subset isClosed_closure
    (hK.isClosed.closure_subset_iff.mpr fun x hx ↦ by by_contra h; exact hx (hf x h))

private theorem minkowskiEnergyDensity_eq_zero_of_notMem {p : ℕ} {ϕ : Sp4 → ℝ} {K : Set Space3}
    (hK : IsCompact K) {t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (hsupp : ∀ r ∈ s, ∀ x ∉ K, ϕ (r, x) = 0) {x : Space3} (hx : x ∉ K) :
    minkowskiEnergyDensity p ϕ t x = 0 := by
  have hKc : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hx
  have h0_t : (fun u ↦ ϕ (u, x)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [hs] with r hr
    exact hsupp r hr x hx
  have h0_x : (fun y ↦ ϕ (t, y)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hKc] with y hy
    exact hsupp t (mem_of_mem_nhds hs) y hy
  rw [minkowskiEnergyDensity_apply, h0_t.deriv_eq, deriv_const', h0_x.gradient_eq,
    gradient_fun_const, hsupp t (mem_of_mem_nhds hs) x hx]
  simp

private theorem minkowskiEnergyFlux_eq_zero_of_notMem {ϕ : Sp4 → ℝ} {K : Set Space3} {t : ℝ}
    {s : Set ℝ} (hs : s ∈ 𝓝 t) (hsupp : ∀ r ∈ s, ∀ x ∉ K, ϕ (r, x) = 0) {x : Space3}
    (hx : x ∉ K) : minkowskiEnergyFlux ϕ t x = 0 := by
  have h0_t : (fun u ↦ ϕ (u, x)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
    filter_upwards [hs] with r hr
    exact hsupp r hr x hx
  rw [minkowskiEnergyFlux_apply, h0_t.deriv_eq, deriv_const', neg_zero, zero_smul]

/-- Global energy conservation in differential form (`eq:E`): for any regular focusing wave
solution with integrable energy density, integrable flux and flux derivative, and a locally
uniform integrable domination of `∂_t e_p` near `t`, `d/dt E_p(t) = 0`. -/
theorem hasDerivAt_minkowskiEnergy {p : ℕ} {ϕ : Sp4 → ℝ} (hsol : IsFocusingWaveSolution p ϕ)
    {t : ℝ}
    (hE : Integrable (minkowskiEnergyDensity p ϕ t) volume)
    (hF : Integrable (minkowskiEnergyFlux ϕ t) volume)
    (hdF : Integrable (fun x ↦ fderiv ℝ (minkowskiEnergyFlux ϕ t) x) volume)
    (hdom : ∃ s ∈ 𝓝 t, ∃ bound : Space3 → ℝ, Integrable bound volume ∧
      ∀ x, ∀ r ∈ s, ‖deriv (fun u ↦ minkowskiEnergyDensity p ϕ u x) r‖ ≤ bound x) :
    HasDerivAt (minkowskiEnergy p ϕ) 0 t := by
  obtain ⟨hp_odd, _, hϕ, _⟩ := (isFocusingWaveSolution_iff p ϕ).1 hsol
  obtain ⟨s, hs, bound, hbound_int, hbound_le⟩ := hdom
  have hF_cd : ContDiff ℝ 1 (Function.uncurry (minkowskiEnergyDensity p ϕ)) :=
    contDiff_minkowskiEnergyDensity_of_odd hp_odd hϕ
  have hE_meas : ∀ r, AEStronglyMeasurable (minkowskiEnergyDensity p ϕ r) volume := fun r ↦
    (hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hFlux_cd : ContDiff ℝ 1 (minkowskiEnergyFlux ϕ t) := contDiff_minkowskiEnergyFlux hϕ t
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ deriv (fun u ↦ minkowskiEnergyDensity p ϕ u x) t) volume := by
    simp_rw [show ∀ x : Space3, deriv (fun u ↦ minkowskiEnergyDensity p ϕ u x) t =
        -spatialDivergence (minkowskiEnergyFlux ϕ t) x from fun x ↦
      eq_neg_of_add_eq_zero_left (local_energy_conservation_of_isFocusingWaveSolution hsol t x)]
    have hdiv_cont : Continuous (fun x ↦ spatialDivergence (minkowskiEnergyFlux ϕ t) x) := by
      rw [show (fun x ↦ spatialDivergence (minkowskiEnergyFlux ϕ t) x) =
          fun x ↦ ∑ i : Fin (Module.finrank ℝ Space3), ⟪stdOrthonormalBasis ℝ Space3 i,
            fderiv ℝ (minkowskiEnergyFlux ϕ t) x (stdOrthonormalBasis ℝ Space3 i)⟫_ℝ from
        funext (spatialDivergence_eq_sum_inner _)]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        (innerSL ℝ (stdOrthonormalBasis ℝ Space3 i)).continuous.comp
          ((hFlux_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact hdiv_cont.neg.aestronglyMeasurable
  have hdiff : ∀ x, ∀ r ∈ s, HasDerivAt (fun u ↦ minkowskiEnergyDensity p ϕ u x)
      (deriv (fun u ↦ minkowskiEnergyDensity p ϕ u x) r) r := fun x r _ ↦ by
    have hd : DifferentiableAt ℝ (fun u ↦ minkowskiEnergyDensity p ϕ u x) r :=
      (hF_cd.differentiable one_ne_zero).differentiableAt.comp r
        (differentiableAt_id.prodMk (differentiableAt_const x))
    exact hd.hasDerivAt
  have h_int_deriv : HasDerivAt (minkowskiEnergy p ϕ)
      (∫ x : Space3, deriv (fun u ↦ minkowskiEnergyDensity p ϕ u x) t) t := by
    rw [minkowskiEnergy_def]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs (.of_forall hE_meas) hE hF'_meas
      (.of_forall hbound_le) hbound_int (.of_forall hdiff)).2
  have h_div_int : ∫ x : Space3, spatialDivergence (minkowskiEnergyFlux ϕ t) x = 0 := by
    let F := minkowskiEnergyFlux ϕ t
    let e := stdOrthonormalBasis ℝ Space3
    let ui (i : Fin (Module.finrank ℝ Space3)) (y : Space3) : ℝ := ⟪e i, F y⟫_ℝ
    have hF_diff (x : Space3) : DifferentiableAt ℝ F x :=
      (hFlux_cd.differentiable one_ne_zero).differentiableAt
    have hui_diff (i) (x : Space3) : DifferentiableAt ℝ (ui i) x :=
      (innerSL ℝ (e i)).differentiableAt.comp x (hF_diff x)
    have hui_int (i) : Integrable (ui i) volume := (innerSL ℝ (e i)).integrable_comp hF
    have hui_fd (i) (x : Space3) : ⟪e i, fderiv ℝ F x (e i)⟫_ℝ = fderiv ℝ (ui i) x (e i) :=
      ((innerSL ℝ (e i)).hasFDerivAt.comp x (hF_diff x).hasFDerivAt).fderiv.symm ▸ rfl
    have hdui_int (i) : Integrable (fun x ↦ fderiv ℝ (ui i) x (e i)) volume := by
      simp_rw [← hui_fd i]
      exact (innerSL ℝ (e i)).integrable_comp
        ((ContinuousLinearMap.apply ℝ Space3 (e i)).integrable_comp hdF)
    rw [show (fun x ↦ spatialDivergence F x) =
        fun x ↦ ∑ i : Fin (Module.finrank ℝ Space3), ⟪e i, fderiv ℝ F x (e i)⟫_ℝ from
      funext (spatialDivergence_eq_sum_inner F)]
    rw [integral_finsetSum _ fun i _ ↦ by simp_rw [hui_fd i]; exact hdui_int i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [hui_fd i]
    have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := (volume : Measure Space3)) (f := fun _ ↦ (1 : ℝ)) (g := ui i) (v := e i)
      (by simp) (by simpa using hdui_int i) (by simpa using hui_int i)
      (fun _ _ ↦ differentiableAt_const _) (fun x _ ↦ hui_diff i x)
    simpa using hibp
  have h_rhs0 : (∫ x : Space3, deriv (fun u ↦ minkowskiEnergyDensity p ϕ u x) t) = 0 := by
    simp_rw [show ∀ x : Space3, deriv (fun u ↦ minkowskiEnergyDensity p ϕ u x) t =
        -spatialDivergence (minkowskiEnergyFlux ϕ t) x from fun x ↦
      eq_neg_of_add_eq_zero_left (local_energy_conservation_of_isFocusingWaveSolution hsol t x)]
    rw [integral_neg, h_div_int, neg_zero]
  rwa [h_rhs0] at h_int_deriv

/-- Global energy conservation (`eq:E`): `E_p(t₁) = E_p(t₂)` for regular focusing solutions. -/
theorem minkowskiEnergy_eq {p : ℕ} {ϕ : Sp4 → ℝ} (hsol : IsFocusingWaveSolution p ϕ)
    {t₁ t₂ : ℝ}
    (hE : ∀ t ∈ Set.uIcc t₁ t₂, Integrable (minkowskiEnergyDensity p ϕ t) volume)
    (hF : ∀ t ∈ Set.uIcc t₁ t₂, Integrable (minkowskiEnergyFlux ϕ t) volume)
    (hdF : ∀ t ∈ Set.uIcc t₁ t₂, Integrable (fun x ↦ fderiv ℝ (minkowskiEnergyFlux ϕ t) x) volume)
    (hdom : ∀ t ∈ Set.uIcc t₁ t₂, ∃ s ∈ 𝓝 t, ∃ bound : Space3 → ℝ, Integrable bound volume ∧
      ∀ x, ∀ r ∈ s, ‖deriv (fun u ↦ minkowskiEnergyDensity p ϕ u x) r‖ ≤ bound x) :
    minkowskiEnergy p ϕ t₁ = minkowskiEnergy p ϕ t₂ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_minkowskiEnergy hsol (hE t ht) (hF t ht) (hdF t ht) (hdom t ht))
    intervalIntegrable_const
  exact (sub_eq_zero.mp (by simpa using h.symm)).symm

/-- Global energy conservation relative to initial time (`eq:E`): `E_p(t) = E_p(0)` for regular
focusing solutions. -/
theorem minkowskiEnergy_eq_zero {p : ℕ} {ϕ : Sp4 → ℝ} (hsol : IsFocusingWaveSolution p ϕ)
    {t : ℝ}
    (hE : ∀ s ∈ Set.uIcc t 0, Integrable (minkowskiEnergyDensity p ϕ s) volume)
    (hF : ∀ s ∈ Set.uIcc t 0, Integrable (minkowskiEnergyFlux ϕ s) volume)
    (hdF : ∀ s ∈ Set.uIcc t 0, Integrable (fun x ↦ fderiv ℝ (minkowskiEnergyFlux ϕ s) x) volume)
    (hdom : ∀ s ∈ Set.uIcc t 0, ∃ u ∈ 𝓝 s, ∃ bound : Space3 → ℝ, Integrable bound volume ∧
      ∀ x, ∀ r ∈ u, ‖deriv (fun v ↦ minkowskiEnergyDensity p ϕ v x) r‖ ≤ bound x) :
    minkowskiEnergy p ϕ t = minkowskiEnergy p ϕ 0 :=
  minkowskiEnergy_eq hsol hE hF hdF hdom

/-- Global energy conservation in differential form for solutions with locally uniform compact
spatial support near `t` (covering finite-speed-of-propagation solutions with compactly supported
initial data). -/
theorem hasDerivAt_minkowskiEnergy_of_locallyCompactSupport {p : ℕ} {ϕ : Sp4 → ℝ}
    (hsol : IsFocusingWaveSolution p ϕ) {t : ℝ} {K : Set Space3} (hK : IsCompact K)
    {s : Set ℝ} (hs : s ∈ 𝓝 t) (hsupp : ∀ r ∈ s, ∀ x ∉ K, ϕ (r, x) = 0) :
    HasDerivAt (minkowskiEnergy p ϕ) 0 t := by
  obtain ⟨hp_odd, _, hϕ, _⟩ := (isFocusingWaveSolution_iff p ϕ).1 hsol
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let B : Set ℝ := Metric.closedBall t δ
  have hB_comp : IsCompact B := isCompact_closedBall t δ
  have hball_nhds : Metric.ball t δ ∈ 𝓝 t := Metric.ball_mem_nhds t hδ
  have hball_sub : Metric.ball t δ ⊆ s :=
    (Metric.ball_subset_ball (half_lt_self hε).le).trans hball
  have hF_cd : ContDiff ℝ 1 (Function.uncurry (minkowskiEnergyDensity p ϕ)) :=
    contDiff_minkowskiEnergyDensity_of_odd hp_odd hϕ
  have hFlux_cd : ContDiff ℝ 1 (minkowskiEnergyFlux ϕ t) := contDiff_minkowskiEnergyFlux hϕ t
  have hE : Integrable (minkowskiEnergyDensity p ϕ t) volume :=
    (hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero_notMem hK fun x hx ↦
        minkowskiEnergyDensity_eq_zero_of_notMem hK hs hsupp hx)
  have hF : Integrable (minkowskiEnergyFlux ϕ t) volume :=
    hFlux_cd.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero_notMem hK fun x hx ↦
        minkowskiEnergyFlux_eq_zero_of_notMem hs hsupp hx)
  have hdF : Integrable (fun x ↦ fderiv ℝ (minkowskiEnergyFlux ϕ t) x) volume := by
    refine (hFlux_cd.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
      (hasCompactSupport_of_eq_zero_notMem hK fun x hx ↦ ?_)
    have hKc : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hx
    have hF_ev : minkowskiEnergyFlux ϕ t =ᶠ[𝓝 x] 0 := by
      filter_upwards [hKc] with y hy
      exact minkowskiEnergyFlux_eq_zero_of_notMem hs hsupp hy
    rw [hF_ev.fderiv_eq]
    simp
  let G : Sp4 → ℝ := fun z ↦ fderiv ℝ (Function.uncurry (minkowskiEnergyDensity p ϕ)) z (1, 0)
  have hG_cont : Continuous G :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space3))).continuous.comp
      (hF_cd.continuous_fderiv one_ne_zero)
  have hG_eq : ∀ r x, deriv (fun u ↦ minkowskiEnergyDensity p ϕ u x) r = G (r, x) := by
    intro r x
    have hd1 : DifferentiableAt ℝ (Function.uncurry (minkowskiEnergyDensity p ϕ)) (r, x) :=
      (hF_cd.differentiable one_ne_zero).differentiableAt
    exact (hasDerivAt_fst_slice hd1).deriv
  obtain ⟨M, hM⟩ := (hB_comp.prod hK).exists_bound_of_continuousOn hG_cont.continuousOn
  let M₀ : ℝ := max M 0
  let bound : Space3 → ℝ := K.indicator (fun _ ↦ M₀)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff hK.measurableSet).mpr
      (integrableOn_const (hs := hK.measure_lt_top.ne))
  have hdom : ∃ s' ∈ 𝓝 t, ∃ b : Space3 → ℝ, Integrable b volume ∧
      ∀ x, ∀ r ∈ s', ‖deriv (fun u ↦ minkowskiEnergyDensity p ϕ u x) r‖ ≤ b x := by
    refine ⟨Metric.ball t δ, hball_nhds, bound, hbound_int, fun x r hr ↦ ?_⟩
    by_cases hx : x ∈ K
    · rw [hG_eq r x]
      have hmem : (r, x) ∈ B ×ˢ K := ⟨Metric.ball_subset_closedBall hr, hx⟩
      rw [show bound x = M₀ from Set.indicator_of_mem hx _]
      exact (hM (r, x) hmem).trans (le_max_left M 0)
    · have hball_nhds_r : Metric.ball t δ ∈ 𝓝 r := Metric.isOpen_ball.mem_nhds hr
      have h0_u : (fun u ↦ minkowskiEnergyDensity p ϕ u x) =ᶠ[𝓝 r] fun _ ↦ 0 := by
        filter_upwards [hball_nhds_r] with u hu
        exact minkowskiEnergyDensity_eq_zero_of_notMem hK
          (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hu) hball_sub)
          (fun w hw y hy ↦ hsupp w hw y hy) hx
      rw [h0_u.deriv_eq, deriv_const', norm_zero]
      simp [bound, hx]
  exact hasDerivAt_minkowskiEnergy hsol hE hF hdF hdom

/-- Global energy conservation `E_p(t₁) = E_p(t₂)` for solutions with compact spatial support on an
open time interval `s` containing `Set.uIcc t₁ t₂` (matching finite speed of propagation for
compactly supported initial data). -/
theorem minkowskiEnergy_eq_of_locallyCompactSupport {p : ℕ} {ϕ : Sp4 → ℝ}
    (hsol : IsFocusingWaveSolution p ϕ) {t₁ t₂ : ℝ} {K : Set Space3} (hK : IsCompact K)
    {s : Set ℝ} (hs : IsOpen s) (hts : Set.uIcc t₁ t₂ ⊆ s)
    (hsupp : ∀ r ∈ s, ∀ x ∉ K, ϕ (r, x) = 0) :
    minkowskiEnergy p ϕ t₁ = minkowskiEnergy p ϕ t₂ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_minkowskiEnergy_of_locallyCompactSupport hsol hK
      (hs.mem_nhds (hts ht)) hsupp)
    intervalIntegrable_const
  exact (sub_eq_zero.mp (by simpa using h.symm)).symm

/-- Global energy conservation relative to initial time `E_p(t) = E_p(0)` for solutions with
compact spatial support on an open time interval `s` containing `Set.uIcc t 0`. -/
theorem minkowskiEnergy_eq_zero_of_locallyCompactSupport {p : ℕ} {ϕ : Sp4 → ℝ}
    (hsol : IsFocusingWaveSolution p ϕ) {t : ℝ} {K : Set Space3} (hK : IsCompact K)
    {s : Set ℝ} (hs : IsOpen s) (hts : Set.uIcc t 0 ⊆ s)
    (hsupp : ∀ r ∈ s, ∀ x ∉ K, ϕ (r, x) = 0) :
    minkowskiEnergy p ϕ t = minkowskiEnergy p ϕ 0 :=
  minkowskiEnergy_eq_of_locallyCompactSupport hsol hK hs hts hsupp

/-- Non-vacuity witness: the non-zero, non-constant static quintic (`p = 5`) Aubin–Talenti
bubble `ϕ(t, x) = 3^{1/4} (1 + ‖x‖²)^{-1/2}` is a global classical focusing wave solution satisfying
all hypotheses of `hasDerivAt_minkowskiEnergy`, `minkowskiEnergy_eq`, `minkowskiEnergy_eq_zero`. -/
theorem talentiInstanton_minkowskiEnergy_conservation :
    let ϕ : Sp4 → ℝ := fun p ↦ (3 : ℝ) ^ (1 / 4 : ℝ) * (1 + ‖p.2‖ ^ 2) ^ (-(1 / 2 : ℝ))
    ϕ (0, 0) ≠ 0 ∧ (∃ x : Space3, ϕ (0, x) ≠ ϕ (0, 0)) ∧
    IsFocusingWaveSolution 5 ϕ ∧
    (∀ t : ℝ, Integrable (minkowskiEnergyDensity 5 ϕ t) volume ∧
      Integrable (minkowskiEnergyFlux ϕ t) volume ∧
      Integrable (fun x ↦ fderiv ℝ (minkowskiEnergyFlux ϕ t) x) volume ∧
      (∃ s ∈ 𝓝 t, ∃ bound : Space3 → ℝ, Integrable bound volume ∧
        ∀ x, ∀ r ∈ s, ‖deriv (fun u ↦ minkowskiEnergyDensity 5 ϕ u x) r‖ ≤ bound x) ∧
      HasDerivAt (minkowskiEnergy 5 ϕ) 0 t ∧
      minkowskiEnergy 5 ϕ t = minkowskiEnergy 5 ϕ 0) ∧
    (∀ t₁ t₂ : ℝ, minkowskiEnergy 5 ϕ t₁ = minkowskiEnergy 5 ϕ t₂) := by
  intro ϕ
  have hϕ_cd : ContDiff ℝ 2 ϕ := (((contDiff_const (c := (3 : ℝ) ^ (1 / 4 : ℝ))).mul
    (((contDiff_const (c := (1 : ℝ))).add ((contDiff_norm_sq ℝ).comp contDiff_snd)).rpow_const_of_ne
      fun p ↦ ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖p.2‖ ^ 2)) : ContDiff ℝ ∞ ϕ).of_le
    (by norm_num))
  have hϕ_sol : ∀ z : Sp4, minkowskiWaveOp ϕ z + ϕ z ^ 5 = 0 := fun ⟨t, x⟩ ↦ by
    let F : ℝ → ℝ := fun u ↦ u ^ (-(1 / 2 : ℝ))
    let q : Space3 → ℝ := fun y ↦ 1 + ‖y‖ ^ 2
    have hu_pos : 0 < q x := by dsimp [q]; positivity
    have hq_cd : ContDiffAt ℝ 2 q x := (contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt
    have hF_cd : ContDiffAt ℝ 2 F (q x) := Real.contDiffAt_rpow_const_of_ne hu_pos.ne'
    have hgrad_at : HasGradientAt q ((2 : ℝ) • x) x := hasGradientAt_iff_hasFDerivAt.2
      (((hasFDerivAt_const (1 : ℝ) x).fun_add
        (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [InnerProductSpace.toDual_apply_apply, two_smul]))
    have hΔq : laplacian q x = 6 := by
      rw [show q = (fun _ ↦ (1 : ℝ)) + (fun y : Space3 ↦ ‖y‖ ^ 2) from rfl,
        ContDiffAt.laplacian_add contDiffAt_const (contDiff_norm_sq ℝ).contDiffAt,
        laplacian_const, TauCeti.laplacian_norm_sq x, finrank_euclideanSpace_fin]; norm_num
    have hF_d1 : ∀ᶠ s in 𝓝 (q x), deriv F s = -(1 / 2 : ℝ) * s ^ (-(3 / 2 : ℝ)) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu_pos) fun s hs ↦ by
        have h := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hs.ne')).deriv
        rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num] at h; exact h
    have hd2 : deriv (deriv F) (q x) = (3 / 4 : ℝ) * (q x) ^ (-(5 / 2 : ℝ)) := by
      rw [Filter.EventuallyEq.deriv_eq hF_d1]
      have h := ((Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ))
        (Or.inl hu_pos.ne')).const_mul (-(1 / 2 : ℝ))).deriv
      rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num] at h; rw [h]; ring
    have hlap : laplacian (F ∘ q) x = -3 * (q x) ^ (-(5 / 2 : ℝ)) := by
      rw [hF_cd.laplacian_comp hq_cd, hd2, hF_d1.self_of_nhds, hgrad_at.gradient, hΔq, norm_smul,
        Real.norm_of_nonneg zero_le_two]
      have hpow : (q x) ^ (-(3 / 2 : ℝ)) = q x * (q x) ^ (-(5 / 2 : ℝ)) := by
        conv_rhs => lhs; rw [← Real.rpow_one (q x)]
        rw [← Real.rpow_add hu_pos]; norm_num
      rw [hpow]; dsimp [q]; ring
    have hΔϕ : laplacian (fun y ↦ ϕ (t, y)) x =
        -3 * (3 : ℝ) ^ (1 / 4 : ℝ) * (q x) ^ (-(5 / 2 : ℝ)) := by
      rw [show (fun y ↦ ϕ (t, y)) = (3 : ℝ) ^ (1 / 4 : ℝ) • (F ∘ q) from rfl,
        InnerProductSpace.laplacian_smul _ (hF_cd.comp x hq_cd), hlap, smul_eq_mul]; ring
    have hpow5 : ϕ (t, x) ^ 5 = 3 * (3 : ℝ) ^ (1 / 4 : ℝ) * (q x) ^ (-(5 / 2 : ℝ)) := by
      have h1 : (q x ^ (-(1 / 2 : ℝ))) ^ (5 : ℕ) = q x ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
      have h2 : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (5 : ℕ) = 3 * (3 : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (1 / 4 : ℝ) * (5 : ℕ) = 1 + (1 / 4 : ℝ) by norm_num, Real.rpow_add (by norm_num),
          Real.rpow_one]
      rw [show ϕ (t, x) = (3 : ℝ) ^ (1 / 4 : ℝ) * q x ^ (-(1 / 2 : ℝ)) from rfl, mul_pow, h1, h2]
    have hdt : deriv (deriv (fun s ↦ ϕ (s, x))) t = 0 := by simp [ϕ]
    rw [minkowskiWaveOp_apply, hdt, neg_zero, zero_add, hΔϕ, hpow5]; ring
  have hsol : IsFocusingWaveSolution 5 ϕ :=
    (isFocusingWaveSolution_iff 5 ϕ).mpr ⟨⟨2, rfl⟩, by omega, hϕ_cd, hϕ_sol⟩
  have hbase : Integrable (fun x : Space3 ↦ (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) volume := by
    simpa [show (-4 : ℝ) / 2 = -2 by norm_num] using integrable_rpow_neg_one_add_norm_sq
      (E := Space3) (μ := volume) (r := 4) (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hE (t : ℝ) : Integrable (minkowskiEnergyDensity 5 ϕ t) volume := by
    have hmeas : AEStronglyMeasurable (minkowskiEnergyDensity 5 ϕ t) volume :=
      ((contDiff_minkowskiEnergyDensity_of_odd ⟨2, rfl⟩ hϕ_cd).continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    refine (hbase.const_mul ((3 : ℝ) ^ (1 / 2 : ℝ) + (3 : ℝ) ^ (3 / 2 : ℝ))).mono' hmeas
      (.of_forall fun x ↦ ?_)
    have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hdt : deriv (fun u ↦ ϕ (u, x)) t = 0 := by simp [ϕ]
    have hgrad : ∇ (fun y ↦ ϕ (t, y)) x =
        (-(3 : ℝ) ^ (1 / 4 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ))) • x := by
      have hq : HasFDerivAt (fun y : Space3 ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
        simpa [two_smul] using (hasFDerivAt_const (1 : ℝ) x).fun_add
          (hasStrictFDerivAt_norm_sq x).hasFDerivAt
      have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp_hasFDerivAt
        x hq
      rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num] at hd
      refine (hasFDerivAt_iff_hasGradientAt.mp
        (hd.const_mul ((3 : ℝ) ^ (1 / 4 : ℝ)))).gradient.trans ?_
      rw [map_smul, map_smul, map_smul, show innerSL ℝ x = InnerProductSpace.toDual ℝ Space3 x
        from rfl, (InnerProductSpace.toDual ℝ Space3).symm_apply_apply]
      rw [smul_smul, smul_smul]; congr 1; ring
    have h1 : (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * ‖x‖ ^ 2 ≤ (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
      have hle := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one :
        ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2) (Real.rpow_nonneg hpos.le (-3 : ℝ))
      rwa [← Real.rpow_add_one hpos.ne', show (-3 : ℝ) + 1 = -2 by norm_num] at hle
    have h2 : (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg ‖x‖)) (by norm_num)
    have hgrad_sq : ‖∇ (fun y ↦ ϕ (t, y)) x‖ ^ 2 =
        (3 : ℝ) ^ (1 / 2 : ℝ) * ((1 + ‖x‖ ^ 2) ^ (-3 : ℝ) * ‖x‖ ^ 2) := by
      rw [hgrad, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
        abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
        abs_of_pos (Real.rpow_pos_of_pos hpos _), mul_pow, mul_pow,
        ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hpos.le]
      norm_num; ring
    have hpot_pow : |ϕ (t, x)| ^ (5 + 1) = (3 : ℝ) ^ (3 / 2 : ℝ) * (1 + ‖x‖ ^ 2) ^ (-3 : ℝ) := by
      simp only [ϕ]
      rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos hpos _)), mul_pow,
        ← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) 6, ← Real.rpow_mul hpos.le]
      norm_num
    rw [minkowskiEnergyDensity_apply, hdt, zero_pow two_ne_zero, mul_zero, zero_add, hgrad_sq,
      hpot_pow, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), add_mul]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right (by norm_num : (1 / 2 : ℝ) ≤ 1) (by positivity)).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_left h1 (by positivity)))
      ((mul_le_mul_of_nonneg_right (by norm_num : 1 / ((5 : ℝ) + 1) ≤ 1) (by positivity)).trans
        (by rw [one_mul]; exact mul_le_mul_of_nonneg_left h2 (by positivity)))
  have hF0 (t : ℝ) : minkowskiEnergyFlux ϕ t = 0 := by ext x; simp [minkowskiEnergyFlux_apply, ϕ]
  have hF (t : ℝ) : Integrable (minkowskiEnergyFlux ϕ t) volume := hF0 t ▸ integrable_zero _ _ _
  have hdF (t : ℝ) : Integrable (fun x ↦ fderiv ℝ (minkowskiEnergyFlux ϕ t) x) volume := by
    simp_rw [hF0]; simp
  have hdom : ∀ t : ℝ, ∃ s ∈ 𝓝 t, ∃ bound : Space3 → ℝ, Integrable bound volume ∧
      ∀ x, ∀ r ∈ s, ‖deriv (fun u ↦ minkowskiEnergyDensity 5 ϕ u x) r‖ ≤ bound x := fun t ↦
    ⟨Set.univ, Filter.univ_mem, 0, integrable_zero _ _ _, fun x r _ ↦ by
      have hc : (fun u ↦ minkowskiEnergyDensity 5 ϕ u x) =
          fun _ ↦ minkowskiEnergyDensity 5 ϕ 0 x := by ext u; simp [minkowskiEnergyDensity_apply, ϕ]
      rw [hc, deriv_const', norm_zero]; rfl⟩
  have hne0 : ϕ (0, 0) ≠ 0 := by simp [ϕ]
  have hnc : ∃ x : Space3, ϕ (0, x) ≠ ϕ (0, 0) := by
    let x : Space3 := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
    have hx : ‖x‖ ^ 2 = 3 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; norm_num
    refine ⟨x, fun heq ↦ ?_⟩
    simp only [ϕ, hx, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.one_rpow, mul_one] at heq
    rw [show (1 + (3 : ℝ)) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)] at heq
    norm_num at heq
  exact ⟨hne0, hnc, hsol, fun t ↦ ⟨hE t, hF t, hdF t, hdom t,
    hasDerivAt_minkowskiEnergy hsol (hE t) (hF t) (hdF t) (hdom t),
    minkowskiEnergy_eq_zero hsol (fun s _ ↦ hE s) (fun s _ ↦ hF s) (fun s _ ↦ hdF s)
      (fun s _ ↦ hdom s)⟩,
    fun t₁ t₂ ↦ minkowskiEnergy_eq hsol (fun s _ ↦ hE s) (fun s _ ↦ hF s) (fun s _ ↦ hdF s)
      (fun s _ ↦ hdom s)⟩

/-- Pointwise indefiniteness of the focusing energy density for every `p ≥ 3`. -/
theorem exists_minkowskiEnergyDensity_neg {p : ℕ} (_hp : 3 ≤ p) :
    ∃ (ϕ : Sp4 → ℝ) (K : Set Space3), ContDiff ℝ ∞ ϕ ∧ IsCompact K ∧
      (∀ t x, x ∉ K → ϕ (t, x) = 0) ∧ ∀ t, minkowskiEnergyDensity p ϕ t 0 < 0 := by
  let f : ContDiffBump (0 : Space3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨fun z ↦ f z.2, Metric.closedBall 0 2, f.contDiff.comp contDiff_snd,
    isCompact_closedBall 0 2, fun t x hx ↦ ?_, fun t ↦ ?_⟩
  · exact f.zero_of_le_dist (le_of_lt (by simpa [Metric.mem_closedBall, not_le] using hx))
  · have hgrad0 : ∇ (f : Space3 → ℝ) 0 = 0 := by
      rw [f.eventuallyEq_one.gradient_eq]
      exact (hasGradientAt_const (c := (1 : ℝ)) (x := (0 : Space3))).gradient
    have hf0 : f 0 = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    rw [minkowskiEnergyDensity_apply]
    dsimp only
    rw [deriv_const', hgrad0, hf0]
    norm_num; positivity

/-- Global indefiniteness of the focusing energy: for every `p ≥ 3`, there exists a smooth
spatially compactly supported field `ϕ` with `E_p(t) < 0` at every time `t`. -/
theorem exists_minkowskiEnergy_neg {p : ℕ} (hp : 3 ≤ p) :
    ∃ (ϕ : Sp4 → ℝ) (K : Set Space3), ContDiff ℝ ∞ ϕ ∧ IsCompact K ∧
      (∀ t x, x ∉ K → ϕ (t, x) = 0) ∧ ∀ t, minkowskiEnergy p ϕ t < 0 := by
  let f : ContDiffBump (0 : Space3) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let b : Space3 → ℝ := f
  let K : Set Space3 := Metric.closedBall 0 2
  have hK : IsCompact K := isCompact_closedBall 0 2
  have hb_cd : ContDiff ℝ ∞ b := f.contDiff
  let gradNormSq : Space3 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖∇ b x‖ ^ 2
  let potTerm : Space3 → ℝ := fun x ↦ (1 / ((p : ℝ) + 1)) * (b x) ^ (p + 1)
  have hgrad_cd : ContDiff ℝ 1 gradNormSq := by
    have hgrad_eq : ∇ b = fun x ↦ (InnerProductSpace.toDual ℝ Space3).symm (fderiv ℝ b x) := by
      ext1 x
      exact (hasFDerivAt_iff_hasGradientAt.mp
        ((hb_cd.differentiable (by simp)).differentiableAt.hasFDerivAt)).gradient
    have hgb : ContDiff ℝ 1 (∇ b) := by
      rw [hgrad_eq]
      let toDualSymm := (InnerProductSpace.toDual ℝ Space3).symm.toContinuousLinearEquiv
      exact toDualSymm.toContinuousLinearMap.contDiff.comp (hb_cd.fderiv_right (m := 1) (by simp))
    exact contDiff_const.mul ((contDiff_norm_sq ℝ).comp hgb)
  have hgrad_supp : HasCompactSupport gradNormSq := by
    refine hasCompactSupport_of_eq_zero_notMem hK fun x hx ↦ ?_
    have hKc : Kᶜ ∈ 𝓝 x := hK.isClosed.isOpen_compl.mem_nhds hx
    have hev : b =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [hKc] with y hy
      exact f.zero_of_le_dist (le_of_lt (by simpa [K, Metric.mem_closedBall, not_le] using hy))
    dsimp only [gradNormSq]
    rw [hev.gradient_eq, gradient_fun_const]
    simp
  have hpot_cd : ContDiff ℝ 1 potTerm :=
    contDiff_const.mul ((hb_cd.of_le (by simp)).pow (p + 1))
  have hpot_supp : HasCompactSupport potTerm := by
    refine hasCompactSupport_of_eq_zero_notMem hK fun x hx ↦ ?_
    have hb0 : b x = 0 :=
      f.zero_of_le_dist (le_of_lt (by simpa [K, Metric.mem_closedBall, not_le] using hx))
    simp [potTerm, hb0]
  have hA_int : Integrable gradNormSq volume :=
    hgrad_cd.continuous.integrable_of_hasCompactSupport hgrad_supp
  have hB_int : Integrable potTerm volume :=
    hpot_cd.continuous.integrable_of_hasCompactSupport hpot_supp
  let A : ℝ := ∫ x : Space3, gradNormSq x
  let B : ℝ := ∫ x : Space3, potTerm x
  have hB_pos : 0 < B := by
    have hball_le : ∫ x in Metric.ball (0 : Space3) 1, potTerm x ≤ B :=
      setIntegral_le_integral hB_int (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (by positivity) (pow_nonneg f.nonneg _))
    have hball_eq : ∫ x in Metric.ball (0 : Space3) 1, potTerm x =
        (volume (Metric.ball (0 : Space3) 1)).toReal * (1 / ((p : ℝ) + 1)) := by
      have hcon : Set.EqOn potTerm (fun _ ↦ (1 / ((p : ℝ) + 1))) (Metric.ball (0 : Space3) 1) :=
        fun x hx ↦ by
          have hx1 : b x = 1 := f.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
          simp [potTerm, hx1]
      rw [setIntegral_congr_fun measurableSet_ball hcon, setIntegral_const, smul_eq_mul,
        MeasureTheory.measureReal_def]
    have hvol_pos : 0 < (volume (Metric.ball (0 : Space3) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
        (MeasureTheory.measure_ball_lt_top).ne
    linarith [mul_pos hvol_pos (by positivity : 0 < (1 / ((p : ℝ) + 1)))]
  let M : ℝ := max 1 (|A| / B + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hM_gt : |A| / B < M := lt_of_lt_of_le (lt_add_one (|A| / B)) (le_max_right _ _)
  refine ⟨fun z ↦ M * b z.2, K, contDiff_const.mul (hb_cd.comp contDiff_snd), hK,
    fun t x hx ↦ ?_, fun t ↦ ?_⟩
  · have hb0 : b x = 0 :=
      f.zero_of_le_dist (le_of_lt (by simpa [K, Metric.mem_closedBall, not_le] using hx))
    simp [hb0]
  · have h_ed (x : Space3) :
        minkowskiEnergyDensity p (fun z ↦ M * b z.2) t x =
          M ^ 2 * gradNormSq x - M ^ (p + 1) * potTerm x := by
      have hgrad_smul : ∇ (fun y ↦ M * b y) x = M • ∇ b x := by
        have hbd : DifferentiableAt ℝ b x := (hb_cd.differentiable (by simp)).differentiableAt
        rw [(hasFDerivAt_iff_hasGradientAt.mp (hbd.hasFDerivAt.const_mul M)).gradient, map_smul,
          ← (hasFDerivAt_iff_hasGradientAt.mp hbd.hasFDerivAt).gradient]
      have habs : |M * b x| ^ (p + 1) = M ^ (p + 1) * (b x) ^ (p + 1) := by
        rw [abs_mul, abs_of_pos hM0, abs_of_nonneg f.nonneg, mul_pow]
      rw [minkowskiEnergyDensity_apply]
      dsimp only
      rw [deriv_const', zero_pow two_ne_zero, mul_zero, zero_add, hgrad_smul, norm_smul,
        Real.norm_eq_abs, abs_of_pos hM0, mul_pow, habs]
      simp only [gradNormSq, potTerm]; ring
    have hE_eq : minkowskiEnergy p (fun z ↦ M * b z.2) t = M ^ 2 * A - M ^ (p + 1) * B := by
      rw [minkowskiEnergy_apply]
      simp_rw [h_ed]
      rw [integral_sub (hA_int.const_mul _) (hB_int.const_mul _),
        integral_const_mul (M ^ 2), integral_const_mul (M ^ (p + 1))]
    rw [hE_eq]
    have hpow_ge : M ≤ M ^ (p - 1) := by
      simpa using pow_le_pow_right₀ hM1 (by omega : 1 ≤ p - 1)
    have hMB : A < M ^ (p - 1) * B := by
      calc A ≤ |A| := le_abs_self A
        _ = (|A| / B) * B := by field_simp [hB_pos.ne']
        _ < M * B := mul_lt_mul_of_pos_right hM_gt hB_pos
        _ ≤ M ^ (p - 1) * B := mul_le_mul_of_nonneg_right hpow_ge hB_pos.le
    have hfac : M ^ 2 * A - M ^ (p + 1) * B = M ^ 2 * (A - M ^ (p - 1) * B) := by
      have hp1 : p + 1 = 2 + (p - 1) := by omega
      rw [hp1, pow_add]; ring
    rw [hfac]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hM0) (sub_neg.mpr hMB)

end StressEnergyAndConservation

/-! ### 3. Conformal Transformation in `n` and `4` Dimensions -/

section ConformalTransformation

/-- On `ℝ × E`, the Yamabe operator of `minkowskiMetric` coincides with `minkowskiWaveOp` on `C²`
functions because Minkowski space is scalar-flat. -/
theorem yamabeOperator_minkowskiMetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ × E → ℝ} {p : ℝ × E}
    (hϕ : ContDiffAt ℝ 2 ϕ p) :
    (minkowskiMetric (E := E)).yamabeOperator ϕ p = minkowskiWaveOp ϕ p := by
  rw [ContMDiffNondegenerateMetric.yamabeOperator_apply, scalarCurvature_minkowskiMetric p,
    mul_zero, zero_mul, sub_zero, dalembertian_minkowskiMetric_eq_minkowskiWaveOp hϕ]

/-- Scalar curvature of the conformally rescaled metric `g = Ω² η` in `n` spacetime dimensions
(Eq. `eq:Ricci-conformal-n-Omega`). -/
theorem scalarCurvature_minkowskiMetric_rescaleSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : ℝ × E → ℝ}
    (hΩ : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ p, 0 < Ω p) (p : ℝ × E) :
    let n : ℕ := Module.finrank ℝ (ℝ × E)
    let g := (minkowskiMetric (E := E)).rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne'
    g.scalarCurvature g.leviCivitaConnection p =
      -2 * ((n : ℝ) - 1) * (Ω p)⁻¹ ^ 3 * minkowskiWaveOp Ω p -
        ((n : ℝ) - 1) * ((n : ℝ) - 4) * (Ω p)⁻¹ ^ 4 *
          minkowskiMetric p (TauCeti.Manifold.lorentzGrad minkowskiMetric Ω p)
            (TauCeti.Manifold.lorentzGrad minkowskiMetric Ω p) := by
  intro n g
  have hΩ_cd : ContDiff ℝ ∞ Ω := contMDiff_iff_contDiff.mp hΩ
  have hdal : (minkowskiMetric (E := E)).dalembertian Ω p = minkowskiWaveOp Ω p :=
    dalembertian_minkowskiMetric_eq_minkowskiWaveOp ((hΩ_cd.of_le (by simp)).contDiffAt)
  rw [ContMDiffNondegenerateMetric.scalarCurvature_rescaleSq_of_isScalarFlat
    (minkowskiMetric (E := E)) isScalarFlat_minkowskiMetric hΩ hΩ_pos p, hdal]
  simp only [div_eq_mul_inv, inv_pow, n]; ring

/-- Conformal covariance of the wave operator in `n ≥ 2` dimensions
(Eq. `eq:conformal-covariance-n`): `□_η ϕ = Ω^{(n+2)/2} P_g(Ω^{-(n-2)/2} ϕ)`. -/
theorem conformal_covariance_minkowskiMetric_n {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hn : 2 ≤ Module.finrank ℝ (ℝ × E))
    {Ω ϕ : ℝ × E → ℝ} (hΩ : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ p, 0 < Ω p)
    (hϕ : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞ ϕ) (p : ℝ × E) :
    let n : ℕ := Module.finrank ℝ (ℝ × E)
    let g := (minkowskiMetric (E := E)).rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne'
    minkowskiWaveOp ϕ p =
      Ω p ^ (((n : ℝ) + 2) / 2) * g.yamabeOperator (conformalFieldN n Ω ϕ) p := by
  intro n g
  have hϕ_cd : ContDiff ℝ ∞ ϕ := contMDiff_iff_contDiff.mp hϕ
  rw [← yamabeOperator_minkowskiMetric ((hϕ_cd.of_le (by simp)).contDiffAt), conformalFieldN_def]
  exact (minkowskiMetric (E := E)).yamabeOperator_rescaleSq hn hΩ hΩ_pos hϕ p

/-- Equivalence between the physical semilinear wave equation `□_η ϕ + ϕ^p = 0` and the
conformal semilinear wave equation `P_g ψ + Ω^{((n-2)p - (n+2))/2} ψ^p = 0` in `n ≥ 2`
dimensions (Eq. `eq:conformal-semilinear-n`). -/
theorem conformal_semilinear_n_equiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hn : 2 ≤ Module.finrank ℝ (ℝ × E))
    {p : ℕ} {Ω ϕ : ℝ × E → ℝ} (hΩ : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ z, 0 < Ω z)
    (hϕ : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞ ϕ) (z : ℝ × E) :
    let n : ℕ := Module.finrank ℝ (ℝ × E)
    let g := (minkowskiMetric (E := E)).rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne'
    let ψ := conformalFieldN n Ω ϕ
    minkowskiWaveOp ϕ z + ϕ z ^ p = 0 ↔
      g.yamabeOperator ψ z +
        Ω z ^ ((((n : ℝ) - 2) * p - ((n : ℝ) + 2)) / 2) * ψ z ^ p = 0 := by
  intro n g ψ
  have hcov := conformal_covariance_minkowskiMetric_n hn hΩ hΩ_pos hϕ z
  have hΩz : 0 < Ω z := hΩ_pos z
  have hϕ_eq : ϕ z = Ω z ^ (((n : ℝ) - 2) / 2) * ψ z := by
    simp only [ψ, conformalFieldN_apply]
    rw [← mul_assoc, ← Real.rpow_add hΩz, add_neg_cancel, Real.rpow_zero, one_mul]
  have hpow : ϕ z ^ p =
      Ω z ^ (((n : ℝ) + 2) / 2) *
        (Ω z ^ ((((n : ℝ) - 2) * p - ((n : ℝ) + 2)) / 2) * ψ z ^ p) := by
    rw [hϕ_eq, mul_pow, ← Real.rpow_natCast (Ω z ^ (((n : ℝ) - 2) / 2)) p,
      ← Real.rpow_mul hΩz.le, ← mul_assoc, ← Real.rpow_add hΩz]
    congr 2; ring
  have hsum : minkowskiWaveOp ϕ z + ϕ z ^ p =
      Ω z ^ (((n : ℝ) + 2) / 2) *
        (g.yamabeOperator ψ z +
          Ω z ^ ((((n : ℝ) - 2) * p - ((n : ℝ) + 2)) / 2) * ψ z ^ p) := by
    rw [hcov, hpow, mul_add]
  rw [hsum, mul_eq_zero, or_iff_right (Real.rpow_pos_of_pos hΩz _).ne']

private theorem finrank_sp4 : Module.finrank ℝ Sp4 = 4 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

/-- In four spacetime dimensions, the scalar curvature of `g = Ω² η` is
`R[g] = -6 Ω⁻³ □_η Ω`. -/
theorem scalarCurvature_minkowskiMetric_rescaleSq_four {Ω : Sp4 → ℝ}
    (hΩ : ContMDiff 𝓘(ℝ, Sp4) 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ z, 0 < Ω z) (z : Sp4) :
    let g := (minkowskiMetric (E := Space3)).rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne'
    g.scalarCurvature g.leviCivitaConnection z = -6 * (Ω z)⁻¹ ^ 3 * minkowskiWaveOp Ω z := by
  have h := scalarCurvature_minkowskiMetric_rescaleSq hΩ hΩ_pos z
  rw [finrank_sp4] at h
  norm_num at h
  simpa using h

/-- In four spacetime dimensions, `□_η ϕ = Ω³ (□_g ψ + Ω⁻³ (□_η Ω) ψ)` with `ψ = Ω⁻¹ ϕ`. -/
theorem yamabeOperator_minkowskiMetric_rescaleSq_four {Ω ϕ : Sp4 → ℝ}
    (hΩ : ContMDiff 𝓘(ℝ, Sp4) 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ z, 0 < Ω z)
    (hϕ : ContMDiff 𝓘(ℝ, Sp4) 𝓘(ℝ) ∞ ϕ) (z : Sp4) :
    let g := (minkowskiMetric (E := Space3)).rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne'
    minkowskiWaveOp ϕ z =
      Ω z ^ 3 * (g.dalembertian (conformalField4 Ω ϕ) z +
        (Ω z)⁻¹ ^ 3 * minkowskiWaveOp Ω z * conformalField4 Ω ϕ z) := by
  intro g
  have hϕ_cd : ContDiff ℝ ∞ ϕ := contMDiff_iff_contDiff.mp hϕ
  have hΩ_cd : ContDiff ℝ ∞ Ω := contMDiff_iff_contDiff.mp hΩ
  have hcov := ((minkowskiMetric (E := Space3)).yamabeOperator_rescaleSq_of_finrank_eq_four
    finrank_sp4 hΩ hΩ_pos hϕ z).symm
  rw [yamabeOperator_minkowskiMetric ((hϕ_cd.of_le (by simp)).contDiffAt),
    (minkowskiMetric (E := Space3)).yamabeOperator_rescaleSq_of_finrank_eq_four_of_isScalarFlat
      finrank_sp4 isScalarFlat_minkowskiMetric hΩ hΩ_pos _ z,
    dalembertian_minkowskiMetric_eq_minkowskiWaveOp ((hΩ_cd.of_le (by simp)).contDiffAt),
    ← conformalField4_def] at hcov
  rw [hcov, conformalField4_apply]
  simp only [div_eq_mul_inv, inv_pow, g]
  ring

/-- Four-dimensional conformal semilinear wave equivalence (Eq. `eq:conformal-semilinear`):
for `3 ≤ p` and `ψ = Ω⁻¹ ϕ`, `□_η ϕ + ϕ^p = 0 ↔ □_g ψ + Ω⁻³ (□_η Ω) ψ + Ω^{p-3} ψ^p = 0`. -/
theorem conformal_semilinear_four_equiv {p : ℕ} (hp : 3 ≤ p) {Ω ϕ : Sp4 → ℝ}
    (hΩ : ContMDiff 𝓘(ℝ, Sp4) 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ z, 0 < Ω z)
    (hϕ : ContMDiff 𝓘(ℝ, Sp4) 𝓘(ℝ) ∞ ϕ) (z : Sp4) :
    let g := (minkowskiMetric (E := Space3)).rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne'
    let ψ := conformalField4 Ω ϕ
    minkowskiWaveOp ϕ z + ϕ z ^ p = 0 ↔
      g.dalembertian ψ z + (Ω z)⁻¹ ^ 3 * minkowskiWaveOp Ω z * ψ z +
        Ω z ^ (p - 3) * ψ z ^ p = 0 := by
  intro g ψ
  have hΩz : 0 < Ω z := hΩ_pos z
  have hcov := yamabeOperator_minkowskiMetric_rescaleSq_four hΩ hΩ_pos hϕ z
  have hϕ_eq : ϕ z = Ω z * ψ z := by
    simp only [ψ, conformalField4_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hΩz.ne', one_mul]
  have hp_eq : p = 3 + (p - 3) := (Nat.add_sub_of_le hp).symm
  have hpow : ϕ z ^ p = Ω z ^ 3 * (Ω z ^ (p - 3) * ψ z ^ p) := by
    rw [hϕ_eq, mul_pow]
    conv_lhs => lhs; rw [hp_eq, pow_add]
    ring
  have hsum : minkowskiWaveOp ϕ z + ϕ z ^ p =
      Ω z ^ 3 * (g.dalembertian ψ z + (Ω z)⁻¹ ^ 3 * minkowskiWaveOp Ω z * ψ z +
        Ω z ^ (p - 3) * ψ z ^ p) := by
    rw [hcov, hpow]; ring
  rw [hsum, mul_eq_zero, or_iff_right (pow_pos hΩz 3).ne']

/-- Conformal invariance of the cubic (`p = 3`) focusing semilinear wave equation in four
spacetime dimensions: `□_η ϕ + ϕ^3 = 0 ↔ □_g ψ + Ω⁻³ (□_η Ω) ψ + ψ^3 = 0`. -/
theorem conformal_semilinear_cubic_invariant {Ω ϕ : Sp4 → ℝ}
    (hΩ : ContMDiff 𝓘(ℝ, Sp4) 𝓘(ℝ) ∞ Ω) (hΩ_pos : ∀ z, 0 < Ω z)
    (hϕ : ContMDiff 𝓘(ℝ, Sp4) 𝓘(ℝ) ∞ ϕ) (z : Sp4) :
    let g := (minkowskiMetric (E := Space3)).rescaleSq Ω hΩ fun y ↦ (hΩ_pos y).ne'
    let ψ := conformalField4 Ω ϕ
    minkowskiWaveOp ϕ z + ϕ z ^ 3 = 0 ↔
      g.dalembertian ψ z + (Ω z)⁻¹ ^ 3 * minkowskiWaveOp Ω z * ψ z + ψ z ^ 3 = 0 := by
  simpa using conformal_semilinear_four_equiv (p := 3) le_rfl hΩ hΩ_pos hϕ z

end ConformalTransformation

end Papers.arxiv_2608_08863
